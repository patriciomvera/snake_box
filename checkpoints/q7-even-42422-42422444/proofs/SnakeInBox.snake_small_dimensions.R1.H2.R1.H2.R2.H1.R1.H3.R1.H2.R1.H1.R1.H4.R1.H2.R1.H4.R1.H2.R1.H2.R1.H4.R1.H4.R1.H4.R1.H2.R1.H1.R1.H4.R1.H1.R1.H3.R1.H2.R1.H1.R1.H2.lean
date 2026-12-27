import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s23863 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9371657643955939688476) (lf 1106053) (lf 1106053)) (node (lf 59927477723173) (lf 9224047651573859532808) (lf 59927477723173) (lf 59927477723173)) (node (lf 131406606491851) (lf 891795197510860822) (lf 131406606491851) (lf 131406606491851)) (lf 13872528070709319761976)) (node (node (lf 918828892453732493) (lf 9371909846634584522782) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 34638307581975) (lf 7453160222693544607756) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885001) (lf 891802890870865956) (lf 16711885001) (lf 16711885001)) (lf 3293461)) (node (node (lf 84628054252200188107210760) (lf 1157532865769537548) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325167) (lf 7453178238191565750286) (lf 17114325167) (lf 17114325167)) (node (lf 1826977) (lf 111058593857586) (lf 1826977) (lf 1826977)) (lf 3490125)) (node (node (lf 270361) (lf 88521021767706) (lf 270361) (lf 270361)) (node (lf 128106595147913) (lf 108856349179924) (lf 128106595147913) (lf 128106595147913)) (lf 139104127393965) (lf 7379409277394614468624))) (node (node (node (lf 13355835527) (lf 8855256896282189807644) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488437388) (lf 7231871349203642138632) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965201) (lf 8707601877799440515098) (lf 7583965201) (lf 7583965201)) (lf 138555311210682)) (node (node (lf 927828394321764486) (lf 7379508373079091216430) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416622761) (lf 7453223273088327909388) (lf 12416622761) (lf 12416622761)) (node (lf 138003407790235) (lf 8707773020082839044132) (lf 138003407790235) (lf 138003407790235)) (lf 3408159)) (node (node (lf 6107160603) (lf 891801246435426318) (lf 6107160603) (lf 6107160603)) (node (lf 1515697) (lf 909805195020877838) (lf 1515697) (lf 1515697)) (node (lf 15906676901) (lf 1126007667170394180) (lf 15906676901) (lf 15906676901)) (lf 3228009)) (node (node (lf 1026919682362613892) (lf 909818394999078950) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119860593524939) (lf 1044946171204288532) (lf 119860593524939) (lf 119860593524939)) (lf 140203907735759) (lf 9298059812248247402512))) (node (node (node (lf 110511187370117) (lf 9371927859933582409756) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781505959783715618958) (lf 8781532959386884407304) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14631485586) (lf 1062934181702942746) (lf 14631485586) (lf 14631485586)) (lf 69826975227999)) (node (node (lf 7674638256168252833928) (lf 8855419042361449857082) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124077) (lf 909804095509250060) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 1125991174495420454) (lf 14832803997) (lf 14832803997)) (lf 3506477)) (node (node (lf 51129237069845) (lf 107762944606228) (lf 51129237069845) (lf 51129237069845)) (node (lf 1026937276696404100) (lf 909805197973864462) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1621357445551554600) (lf 3506545)) (node (node (lf 22542605918217) (lf 141304022384690) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082829) (lf 738672805616582678) (lf 114912724082829) (lf 114912724082829)) (lf 111225898279995991730552880) (lf 8043492068447412797464))) (node (node (node (lf 1155085) (lf 8043600158137004769310) (lf 1155085) (lf 1155085)) (node (lf 1378133375436881971) (lf 7231763265011608305676) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14564384919) (lf 1044919783864991770) (lf 14564384919) (lf 14564384919)) (lf 3350935)) (node (node (lf 1252030385236410391) (lf 882794046778015752) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16980091053) (lf 909805195020632078) (lf 16980091053) (lf 16980091053)) (node (lf 14967038159) (lf 1125991174495977510) (lf 14967038159) (lf 14967038159)) (lf 3522881)) (node (node (lf 52228882915343) (lf 1044923634303172630) (lf 52228882915343) (lf 52228882915343)) (node (lf 1035945575865442438) (lf 909811792090447892) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 9150666052578913616040) (lf 3506557)) (node (node (lf 128104447385737) (lf 141304022384758) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028331806791) (lf 1044917583901769750) (lf 61028331806791) (lf 61028331806791)) (lf 16980418741) (lf 8855401009271242670104)))) (node (node (node (node (lf 9463472261) (lf 8043537106642709839900) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307602444) (lf 8707556831907562078216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405532684431) (lf 909809596020375574) (lf 131405532684431) (lf 131405532684431)) (lf 2056315)) (node (node (lf 3154255887) (lf 9371927861033094037534) (lf 3154255887) (lf 3154255887)) (node (lf 104465954168998) (lf 9224047653772882788364) (lf 104465954168998) (lf 104465954168998)) (node (lf 67626072629275) (lf 1071946878650040356) (lf 67626072629275) (lf 67626072629275)) (lf 3293463)) (node (node (lf 828750302635278472) (lf 1062938032141598732) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516145) (lf 6125057700878335901710) (lf 516145) (lf 516145)) (node (lf 1777873) (lf 129750291808306) (lf 1777873) (lf 1777873)) (lf 3539285)) (node (node (lf 1319065) (lf 90170758414372) (lf 1319065) (lf 1319065)) (node (lf 119310502109321) (lf 130849266090004) (lf 119310502109321) (lf 119310502109321)) (lf 1135039063399170220) (lf 6715371526736136437776))) (node (node (node (lf 1122313) (lf 9150422815860589019164) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 747672312853348360) (lf 11879702695) (lf 11879702695)) (node (lf 14027448465) (lf 747682203894595610) (lf 14027448465) (lf 14027448465)) (lf 14020102025499227553852)) (node (node (lf 1187857) (lf 8855274923874838855732) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 738667312621846540) (lf 16711622825) (lf 16711622825)) (node (lf 8389369947) (lf 8781695104366632828964) (lf 8389369947) (lf 8389369947)) (lf 3227941)) (node (node (lf 120409073885339) (lf 1044923633766301710) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 78073244827662) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 8707908146763358076998) (lf 16040927463) (lf 16040927463)) (lf 3244397)) (node (node (lf 161631296618535) (lf 91270270599206) (lf 161631296618535) (lf 161631296618535)) (node (lf 14631420107) (lf 1126027458379579412) (lf 14631420107) (lf 14631420107)) (lf 140203773452463) (lf 6641530511643681980440))) (node (node (node (lf 6198790635083801870468) (lf 7600815249972386922526) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288670225) (lf 8560181037701221892104) (lf 3288670225) (lf 3288670225)) (node (lf 1531274456747122708) (lf 7453367395972985421850) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 9445881521099197104318)) (node (node (lf 29139004497941) (lf 9372062999808240975958) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074909) (lf 1125976880844259340) (lf 4094074909) (lf 4094074909)) (node (lf 6376087631) (lf 8781532975879558823974) (lf 6376087631) (lf 6376087631)) (lf 3195187)) (node (node (lf 85837127537679366701088780) (lf 129753177489428) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 179225630408775) (lf 1062927585304739854) (lf 179225630408775) (lf 179225630408775)) (lf 136904835915977) (lf 3408249)) (node (node (lf 57728185999397) (lf 909835987185123398) (lf 57728185999397) (lf 57728185999397)) (node (lf 121509793849485) (lf 8781388851895389683734) (lf 121509793849485) (lf 121509793849485)) (lf 9445818464107210014928) (lf 7527028270378879615000))) (node (node (node (lf 42334217707533) (lf 8855274911780210950174) (lf 42334217707533) (lf 42334217707533)) (node (lf 29140480991253) (lf 639588120819515404) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917878962077846) (lf 9224443978236673507354) (lf 999917878962077846) (lf 999917878962077846)) (lf 3547567)) (node (node (lf 100615985488019) (lf 1071945231127920648) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228341791) (lf 675618012786769934) (lf 4228341791) (lf 4228341791)) (node (lf 14966972575) (lf 1062957271447273522) (lf 14966972575) (lf 14966972575)) (lf 3227973)) (node (node (lf 86441664369572614550798350) (lf 88520753332246) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729259986953) (lf 84670314397716) (lf 57729259986953) (lf 57729259986953)) (lf 62129722466349) (lf 3441023)) (node (node (lf 8560118009301034123428) (lf 7453124191697502322696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61028197556239) (lf 1125982378402398230) (lf 61028197556239) (lf 61028197556239)) (lf 138555109966004) (lf 6420178592157042720796)))) (node (node (node (node (lf 13221601413) (lf 6715425576528734748700) (lf 13221601413) (lf 13221601413)) (node (lf 12684992677) (lf 738665109035188232) (lf 12684992677) (lf 12684992677)) (node (lf 8781587041621250719886) (lf 9224443976037650251798) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8389615675)) (node (node (lf 43433863553039) (lf 7896026211044618059816) (lf 43433863553039) (lf 43433863553039)) (node (lf 104465886920854) (lf 7231817308207136849932) (lf 104465886920854) (lf 104465886920854)) (node (lf 138003542139083) (lf 8560172045895129923620) (lf 138003542139083) (lf 138003542139083)) (lf 3490073)) (node (node (lf 1269787) (lf 88520215658510) (lf 1269787) (lf 1269787)) (node (lf 96718788214909369626001440) (lf 8560027918612425900046) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1892581) (lf 137447141720114) (lf 1892581) (lf 1892581)) (lf 3408225)) (node (node (lf 160531650773029) (lf 1044925284308811812) (lf 160531650773029) (lf 160531650773029)) (node (lf 7969930299079227113608) (lf 1062957271447273492) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 69826572574767) (lf 7379508356586416799760))) (node (node (node (lf 40134926082057) (lf 8855337961075482624028) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226791) (lf 909801896485994504) (lf 12819226791) (lf 12819226791)) (node (lf 16174948553) (lf 8707610884998695272474) (lf 16174948553) (lf 16174948553)) (lf 16980599021)) (node (node (lf 82209907429036952849072140) (lf 8855401025763917086774) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67624193450011) (lf 7453232280287582666764) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241755165) (lf 1125990074984349732) (lf 6241755165) (lf 6241755165)) (lf 3162407)) (node (node (lf 120409073868947) (lf 1125988427059118094) (lf 120409073868947) (lf 120409073868947)) (node (lf 178126521466949) (lf 8560172033800502018062) (lf 178126521466949) (lf 178126521466949)) (node (lf 16040911015) (lf 8707908148962381332554) (lf 16040911015) (lf 16040911015)) (lf 3211631)) (node (node (lf 127005338443943) (lf 111061479538738) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551710733) (lf 6125012669280108625942) (lf 59928551710733) (lf 59928551710733)) (lf 1144046262788341934) (lf 7895909108658213191704))) (node (node (node (lf 7379454317793767399558) (lf 7379481342685233922078) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879702673) (lf 1044909888260341768) (lf 11879702673) (lf 11879702673)) (node (lf 1810645) (lf 9224254827052323602458) (lf 1810645) (lf 1810645)) (lf 1056889)) (node (node (lf 1243022086335823893) (lf 725156514947497992) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685107381) (lf 8560199054298754662412) (lf 12685107381) (lf 12685107381)) (node (lf 8523604055) (lf 9224263840848648126502) (lf 8523604055) (lf 8523604055)) (lf 3424565)) (node (node (lf 846764701413228684) (lf 738678859641421846) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 127007486189767) (lf 693636807732150292) (lf 127007486189767) (lf 127007486189767)) (lf 136905372803273) (lf 3539321)) (node (node (lf 92919941079177) (lf 1071967772794011722) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886822541) (lf 7305658333195195957270) (lf 130305886822541) (lf 130305886822541)) (lf 9445818463007429755056) (lf 7379508360984463310872))) (node (node (node (lf 112710479126669) (lf 7600959365160463040542) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416622757) (lf 882782497342128140) (lf 12416622757) (lf 12416622757)) (node (lf 8120901657) (lf 7305658340891777351716) (lf 8120901657) (lf 8120901657)) (lf 3293449)) (node (node (lf 7895918115861830975622) (lf 88520081440780) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341855) (lf 8707538820807587446798) (lf 8523341855) (lf 8523341855)) (node (lf 778321) (lf 909835981346619442) (lf 778321) (lf 778321)) (lf 3211591)) (node (node (lf 122606218043535) (lf 88521021210650) (lf 122606218043535) (lf 122606218043535)) (node (lf 114912455614661) (lf 91262820859924) (lf 114912455614661) (lf 114912455614661)) (lf 1639378441399271468) (lf 7895891089861657165840)) (node (node (lf 8560118009301034107016) (lf 9224011622776840503304) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912858300615) (lf 8707745990788493377558) (lf 114912858300615) (lf 114912858300615)) (lf 8121147479) (lf 7526983236581629083676)))) (node (node (node (node (lf 11208302727) (lf 8855247889082935050268) (lf 11208302727) (lf 11208302727)) (node (lf 15906349229) (lf 8781388844198808289288) (lf 15906349229) (lf 15906349229)) (node (lf 7583965263) (lf 7231862351899992031258) (lf 7583965263) (lf 7583965263)) (lf 140204578660539)) (node (node (lf 113811198713999) (lf 7822320299542938452008) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639157) (lf 9224065668171392303116) (lf 12416639157) (lf 12416639157)) (node (lf 138003676356811) (lf 9224254832549881741348) (lf 138003676356811) (lf 138003676356811)) (lf 3440925)) (node (node (lf 3959660571) (lf 747686058359308302) (lf 3959660571) (lf 3959660571)) (node (lf 1564833) (lf 747675611388231694) (lf 1564833) (lf 1564833)) (node (lf 15638241477) (lf 1044942873609175108) (lf 15638241477) (lf 15638241477)) (lf 3514795)) (node (node (lf 95119098552453) (lf 1125990077601628196) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560262142083443753096) (lf 1044943972181000212) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1648386740299874350) (lf 7822320286348798918672))) (node (node (node (lf 1188989886728962057) (lf 8043744272225569259548) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16040452239) (lf 74774709944328) (lf 16040452239) (lf 16040452239)) (node (lf 14698602643) (lf 882790193923768346) (lf 14698602643) (lf 14698602643)) (lf 16980484285)) (node (node (lf 97316511015049) (lf 9371846811632964010042) (lf 97316511015049) (lf 97316511015049)) (node (lf 16845889723) (lf 747674511876603916) (lf 16845889723) (lf 16845889723)) (node (lf 16980353243) (lf 1044926379994791974) (lf 16980353243) (lf 16980353243)) (lf 3309863)) (node (node (lf 981886983818403986) (lf 141298250317844) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 117111747289221) (lf 891790799464349710) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642313) (lf 1126010965705277514) (lf 66528037642313) (lf 66528037642313)) (lf 3342703)) (node (node (lf 1035923583082487942) (lf 130852689133618) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100344827939109294114947084) (lf 7453178242589612261398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1974385) (lf 6715326495137909162008))) (node (node (node (lf 614413) (lf 7379508364282998194206) (lf 614413) (lf 614413)) (node (lf 16174686381) (lf 5682236762817187397644) (lf 16174686381) (lf 16174686381)) (node (lf 52232641372183) (lf 8707773014585280905242) (lf 52232641372183) (lf 52232641372183)) (lf 2105593)) (node (node (lf 30238650343447) (lf 725164211529007112) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058221) (lf 9224416948942327840780) (lf 12685058221) (lf 12685058221)) (node (lf 14967070935) (lf 8707908129171172032550) (lf 14967070935) (lf 14967070935)) (lf 3408193)) (node (node (lf 17044242358287) (lf 891801246972297238) (lf 17044242358287) (lf 17044242358287)) (node (lf 118211393151111) (lf 747682203089190932) (lf 118211393151111) (lf 118211393151111)) (lf 9150666052579048063176) (lf 3391869)) (node (node (lf 128105521160359) (lf 127554154315880) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854109071898132620) (lf 747680009434742806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980582613) (lf 8043618169236979400728))) (node (node (node (lf 112711552966797) (lf 8855364983772758523934) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772796951) (lf 5682272791614206427148) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384921) (lf 8781397866791225835556) (lf 14564384921) (lf 14564384921)) (lf 3490065)) (node (node (lf 13745439023113) (lf 1157515273583230988) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325179) (lf 6125012664882062114830) (lf 17114325179) (lf 17114325179)) (node (lf 106390194915959185433296928) (lf 1126008766681628722) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3342663)) (node (node (lf 8191210140627843072142) (lf 909815645750247450) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107132035271) (lf 1062940778772611092) (lf 128107132035271) (lf 128107132035271)) (lf 132507057627309) (lf 7379400270195359711248)) (node (node (lf 1523884) (lf 1062924286098046984) (lf 1523884) (lf 1523884)) (node (lf 131405666967695) (lf 7453376400973216923670) (lf 131405666967695) (lf 131405666967695)) (lf 8523800631) (lf 8043492070646436053020))))) (node (node (node (node (node (lf 1204357) (lf 6862945485923151052828) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 693629112761401352) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609439694991) (lf 9224263832052555104278) (lf 122609439694991) (lf 122609439694991)) (lf 16712016089)) (node (node (lf 918828892453707908) (lf 8855419026968287068190) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424633159703) (lf 8559964867118130970636) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564270233) (lf 909817289648783396) (lf 14564270233) (lf 14564270233)) (lf 3326229)) (node (node (lf 84628054252200188107194376) (lf 891801246301208588) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325151) (lf 8559982882616152113166) (lf 17114325151) (lf 17114325151)) (node (lf 1810649) (lf 1126010965704917042) (lf 1810649) (lf 1810649)) (lf 3359055)) (node (node (lf 270353) (lf 141297579900954) (lf 270353) (lf 270353)) (node (lf 128107132035269) (lf 111055640870932) (lf 128107132035269) (lf 128107132035269)) (lf 1135039063399366860) (lf 7895918111459421437968))) (node (node (node (lf 11208417415) (lf 7822257242551085383708) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 8560036922513145774088) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 8781388854094412939290) (lf 14027448525) (lf 14027448525)) (lf 139654822838458)) (node (node (lf 927837190414786694) (lf 8043618181331607306286) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416622745) (lf 8560027917512914272268) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029609626) (lf 909817292601770020) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440927)) (node (node (lf 50031738740763) (lf 909805195020738574) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515681) (lf 1044913185855258638) (lf 1515681) (lf 1515681)) (node (lf 1876165) (lf 8560199086184591867974) (lf 1876165) (lf 1876165)) (lf 3309929)) (node (node (lf 1026919682631049348) (lf 1044926383820439590) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119860593524939) (lf 1062960569982205972) (lf 119860593524939) (lf 119860593524939)) (lf 140203907735727) (lf 9371846788543219826704))) (node (node (node (lf 110512261111941) (lf 6715371534432717832222) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288719377) (lf 882780301674709000) (lf 3288719377) (lf 3288719377)) (node (lf 1744981) (lf 1071941381091901466) (lf 1744981) (lf 1744981)) (lf 115457138711704186634616894)) (node (node (lf 10403111059) (lf 9150566947541339553850) (lf 10403111059) (lf 10403111059)) (node (lf 4094124061) (lf 1044912086343630860) (lf 4094124061) (lf 4094124061)) (node (lf 16980353229) (lf 7453367402570055188518) (lf 16980353229) (lf 16980353229)) (lf 3522861)) (node (node (lf 33537051025421) (lf 108862456250388) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026937276964839556) (lf 9224281842053018107918) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1621361843598065704) (lf 3539313)) (node (node (lf 57727112241189) (lf 909834887673495620) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793849541) (lf 7305649325995941199894) (lf 121509793849541) (lf 121509793849541)) (lf 111225898279994892218925104) (lf 6641584554839210524696))) (node (node (node (lf 1946296333) (lf 7379535385880762466334) (lf 1946296333) (lf 1946296333)) (node (lf 1482805) (lf 7453124193896525578252) (lf 1482805) (lf 1482805)) (node (lf 14967038151) (lf 9224416956638909235226) (lf 14967038151) (lf 14967038151)) (lf 3449251)) (node (node (lf 1252047979033067543) (lf 891801246032773128) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091037) (lf 78073244581902) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 891820483057057842) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 52231030431771) (lf 1157552657650221078) (lf 52231030431771) (lf 52231030431771)) (node (lf 1646665) (lf 1044919782924828692) (lf 1646665) (lf 1646665)) (lf 1941613) (lf 3539325)) (node (node (lf 128104984289417) (lf 630578717978099720) (lf 128104984289417) (lf 128104984289417)) (node (lf 61028197556295) (lf 1062931982679687190) (lf 61028197556295) (lf 61028197556295)) (lf 16980287669) (lf 9371909843336049639448)))) (node (node (node (node (lf 11074084997) (lf 8043555121041219354652) (lf 11074084997) (lf 11074084997)) (node (lf 11879686309) (lf 693629117324804104) (lf 11879686309) (lf 11879686309)) (node (lf 131406606491791) (lf 1044917584841736214) (lf 131406606491791) (lf 131406606491791)) (lf 8523849851)) (node (node (lf 5301739535) (lf 7379508369780556333096) (lf 5301739535) (lf 5301739535)) (node (lf 104465954168982) (lf 6051225687487578062860) (lf 104465954168982) (lf 104465954168982)) (node (lf 14832853195) (lf 90167872733220) (lf 14832853195) (lf 14832853195)) (lf 3326231)) (node (node (lf 972865490711134344) (lf 1071945231396356108) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 499769) (lf 738668407570071566) (lf 499769) (lf 499769)) (node (lf 1777825) (lf 1126029657402867762) (lf 1777825) (lf 1777825)) (lf 3359063)) (node (node (lf 1319057) (lf 882795697723179044) (lf 1319057) (lf 1319057)) (node (lf 128106595131529) (lf 7919255572) (lf 128106595131529) (lf 128106595131529)) (lf 1135037413527748780) (lf 7379454313390888255504))) (node (node (node (lf 22541666230281) (lf 9297996768450533867548) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702671) (lf 9224119709167897591816) (lf 11879702671) (lf 11879702671)) (node (lf 14027432137) (lf 7231871359099246788634) (lf 14027432137) (lf 14027432137)) (lf 14020102025499227422780)) (node (node (lf 9346855575561) (lf 8855419039062914973748) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622809) (lf 9224110704167666089996) (lf 16711622809) (lf 16711622809)) (node (lf 6241869853) (lf 1044925281423130660) (lf 6241869853) (lf 6241869853)) (lf 3260709)) (node (node (lf 102815008776339) (lf 1071945231530573838) (lf 102815008776339) (lf 102815008776339)) (node (lf 1459212463857270853) (lf 1125977980355887118) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 15638257863) (lf 8781695123058330501190) (lf 15638257863) (lf 15638257863)) (lf 3309933)) (node (node (lf 161631833489447) (lf 1125991177113255974) (lf 161631833489447) (lf 161631833489447)) (node (lf 1679437) (lf 130849803452436) (lf 1679437) (lf 1679437)) (lf 131407143362735) (lf 6715317487938654404632))) (node (node (node (lf 7379382255801213173892) (lf 8043537107742221467678) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583703057) (lf 8560199052099731406856) (lf 7583703057) (lf 7583703057)) (node (lf 14564368581) (lf 8560172040397571784730) (lf 14564368581) (lf 14564368581)) (lf 1153061708313116862)) (node (node (lf 46731190542357) (lf 88519813898248) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 7453367388276404027404) (lf 4094009373) (lf 4094009373)) (node (lf 8523604059) (lf 882796794349125670) (lf 8523604059) (lf 8523604059)) (lf 3277107)) (node (node (lf 85837127663781805736280076) (lf 10805493780) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 179226167279687) (lf 1071934784559497230) (lf 179226167279687) (lf 179226167279687)) (lf 136904835915945) (lf 3424633)) (node (node (lf 57727112224777) (lf 1044943976006484038) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871693) (lf 738672810179985430) (lf 130305886871693) (lf 130305886871693)) (lf 9445818464107210014896) (lf 7895963151853741735960))) (node (node (node (lf 86321394720901) (lf 9150422816960100646942) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638464533) (lf 9224011624975863758860) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901717) (lf 1125984577426210842) (lf 8120901717) (lf 8120901717)) (lf 3178761)) (node (node (lf 118208171532435) (lf 88519813808136) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341883) (lf 7231799294908138962958) (lf 8523341883) (lf 8523341883)) (node (lf 17114587295) (lf 1071964470836232242) (lf 17114587295) (lf 17114587295)) (lf 3293509)) (node (node (lf 86441664369572614550765582) (lf 1125988427595989014) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729796874309) (lf 1125984577425457172) (lf 57729796874309) (lf 57729796874309)) (lf 1639378441600868428) (lf 3539327)) (node (node (lf 8560081976655523119240) (lf 8559928836122088685576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61028197523471) (lf 7305793441184017317910) (lf 61028197523471) (lf 61028197523471)) (lf 136354744402100) (lf 6641539521041959993372)))) (node (node (node (node (lf 13221798021) (lf 6862999529118679597084) (lf 13221798021) (lf 13221798021)) (node (lf 11611185293) (lf 7231862342004387381256) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125297806) (lf 1125982378402955286) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 68727731871803)) (node (node (lf 3154370575) (lf 7600896320263237877800) (lf 3154370575) (lf 3154370575)) (node (lf 3825639449) (lf 7453178237092054122508) (lf 3825639449) (lf 3825639449)) (node (lf 14967070923) (lf 8707745998485074772004) (lf 14967070923) (lf 14967070923)) (lf 3522841)) (node (node (lf 2080612379) (lf 725162012908371982) (lf 2080612379) (lf 2080612379)) (node (lf 1564861) (lf 738668412133474318) (lf 1564861) (lf 1564861)) (node (lf 1884388) (lf 891820486278299716) (lf 1884388) (lf 1884388)) (lf 3440993)) (node (node (lf 160532187643941) (lf 1062939682818326564) (lf 160532187643941) (lf 160532187643941)) (node (lf 8560226109437932765320) (lf 1071964470836232212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129856700463) (lf 7379517363785671557136))) (node (node (node (lf 1188972293469110281) (lf 8043699236229295472668) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11745419407) (lf 1044909887320375304) (lf 11745419407) (lf 11745419407)) (node (lf 14027399313) (lf 8781397861293667696666) (lf 14027399313) (lf 14027399313)) (lf 16980599005)) (node (node (lf 82209907429036952849072136) (lf 9371909859828724056118) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67623924949019) (lf 8560036924712169029644) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369885) (lf 882796790993535014) (lf 8389369885) (lf 8389369885)) (lf 3211559)) (node (node (lf 837756402579759250) (lf 88520752545812) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 117111747322053) (lf 882783600209592334) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 1044946172144058442) (lf 15503777959) (lf 15503777959)) (lf 3244399)) (node (node (lf 127005875364007) (lf 141300800766002) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162629) (lf 693636809342795798) (lf 59928820162629) (lf 59928820162629)) (lf 1080995317645164718) (lf 8043483061248158040088))) (node (node (node (lf 7379454317793767399556) (lf 8043564129339985739806) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16174686383) (lf 9224416946743304585224) (lf 16174686383) (lf 16174686383)) (node (lf 1745093) (lf 8560181047596826542106) (lf 1745093) (lf 1745093)) (lf 1056881)) (node (node (lf 1243039680132481045) (lf 725157614459142152) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12685107373) (lf 909804098462236684) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 8560199068592405823526) (lf 6376054815) (lf 6376054815)) (lf 3506485)) (node (node (lf 990895282853224602) (lf 747686058896179222) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 127008023060679) (lf 891795194289242132) (lf 127008023060679) (lf 127008023060679)) (lf 136905372803241) (lf 3187075)) (node (node (lf 128104447402149) (lf 111061479899210) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132676) (lf 8560036930209727168534) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1007735) (lf 7896017195049270280216))) (node (node (node (lf 112711552868493) (lf 8043681222930297585694) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058213) (lf 909804095509004300) (lf 12685058213) (lf 12685058213)) (node (lf 14564384981) (lf 7453232293481722200100) (lf 14564384981) (lf 14564384981)) (lf 3326217)) (node (node (lf 7896026202252887867526) (lf 725162012774154252) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819325111) (lf 675618017350172686) (lf 12819325111) (lf 12819325111)) (node (lf 761945) (lf 1044943972181000242) (lf 761945) (lf 761945)) (lf 3227975)) (node (node (lf 7010483411371519295630) (lf 141297579343898) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 119310502125765) (lf 882796790993436692) (lf 119310502125765) (lf 119310502125765)) (lf 132507057823917) (lf 5829873768000938803216)) (node (node (lf 12550791341) (lf 693629111150739464) (lf 12550791341) (lf 12550791341)) (node (lf 131405666967755) (lf 8781532967083465801750) (lf 131405666967755) (lf 131405666967755)) (lf 8121147447) (lf 7600770212876601507868)))) (node (node (node (node (lf 13355786375) (lf 7379517370382741323804) (lf 13355786375) (lf 13355786375)) (node (lf 15906218125) (lf 738665113598590984) (lf 15906218125) (lf 15906218125)) (node (lf 5436465169) (lf 7305649328194964455450) (lf 5436465169) (lf 5436465169)) (lf 139654890217690)) (node (node (lf 96217938911367) (lf 8043681228427855724584) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416639145) (lf 6125057699778824273932) (lf 12416639145) (lf 12416639145)) (node (lf 16846119115) (lf 7453376408669798318116) (lf 16846119115) (lf 16846119115)) (lf 3473693)) (node (node (lf 6107144219) (lf 88520215904270) (lf 6107144219) (lf 6107144219)) (node (lf 1548473) (lf 9224119712466432475150) (lf 1548473) (lf 1548473)) (node (lf 15638241445) (lf 9224416979728653418564) (lf 15638241445) (lf 15638241445)) (lf 3539297)) (node (node (lf 99517413499013) (lf 91270270042150) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 1062958370958917652) (lf 1663051) (lf 1663051)) (lf 140203907735783) (lf 7896107262643771342864))) (node (node (node (lf 84122371432581) (lf 8855419025868775440412) (lf 84122371432581) (lf 84122371432581)) (node (lf 105015105872015) (lf 1125974681821003784) (lf 105015105872015) (lf 105015105872015)) (node (lf 14631485652) (lf 891797393312727066) (lf 14631485652) (lf 14631485652)) (lf 9445872513899808129212)) (node (node (lf 114908697059465) (lf 8043699252721969889338) (lf 114908697059465) (lf 114908697059465)) (node (lf 16845856923) (lf 9224119711366920847372) (lf 16845856923) (lf 16845856923)) (node (lf 14832853149) (lf 1062940778772709414) (lf 14832853149) (lf 14832853149)) (lf 3326247)) (node (node (lf 981886983952621714) (lf 91270269943828) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1026937276964864197) (lf 8560199055398266290190) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 66528037642281) (lf 1126027458379694184) (lf 66528037642281) (lf 66528037642281)) (lf 3408241)) (node (node (lf 1035927981128999046) (lf 10805493810) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100344827939109294114897932) (lf 8559982887014198624278) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129856946281) (lf 6862900447727854010392))) (node (node (node (lf 221199) (lf 7896017198347805163550) (lf 221199) (lf 221199)) (node (lf 11879653521) (lf 6051171644292049518604) (lf 11879653521) (lf 11879653521)) (node (lf 65426780905495) (lf 8781559990880253329434) (lf 65426780905495) (lf 65426780905495)) (lf 2105585)) (node (node (lf 47830836387863) (lf 738678858701897736) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058205) (lf 1125976880844816396) (lf 12685058205) (lf 12685058205)) (node (lf 14967070927) (lf 1044926380934758438) (lf 14967070927) (lf 14967070927)) (lf 3440961)) (node (node (lf 34636696870935) (lf 909809593067249686) (lf 34636696870935) (lf 34636696870935)) (node (lf 963883583378350214) (lf 84665750994964) (lf 963883583378350214) (lf 963883583378350214)) (lf 8855486620552901755048) (lf 3416479)) (node (node (lf 128104447402121) (lf 1126029660020228204) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854107422429315212) (lf 882787994900512790) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16980582581) (lf 7527172385566955733016))) (node (node (node (lf 774704907479523460) (lf 8043735266125826129950) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 30239992635415) (lf 6124994649384040972300) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368585) (lf 747687706016137252) (lf 14564368585) (lf 14564368585)) (lf 3522833)) (node (node (lf 31337759301653) (lf 747686058225090572) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292335) (lf 693632411296284686) (lf 12819292335) (lf 12819292335)) (node (lf 1827037) (lf 1044946171204288562) (lf 1827037) (lf 1827037)) (lf 3195211)) (node (node (lf 1318945) (lf 1044923634571608090) (lf 1318945) (lf 1318945)) (node (lf 114912455614601) (lf 1071947978161569812) (lf 114912455614601) (lf 114912455614601)) (lf 139104127590605) (lf 8043483056850111528976)) (node (node (lf 1523886) (lf 1125974681820758024) (lf 1523886) (lf 1523886)) (node (lf 122609439695047) (lf 8560181045397803286550) (lf 122609439695047) (lf 122609439695047)) (lf 7986667575) (lf 8855148809891132719132))))) (node (node (node (node (node (lf 1204359) (lf 7379454319987958022172) (lf 1204359) (lf 1204359)) (node (lf 11068316686594672459788) (lf 7453178234893030866952) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 131405532717199) (lf 8560199059796312801302) (lf 131405532717199) (lf 131405532717199)) (lf 16712016057)) (node (node (lf 1171471) (lf 9150566932148176764958) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 8707538819708075819020) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711884953) (lf 1044925280483164196) (lf 16711884953) (lf 16711884953)) (lf 3162391)) (node (node (lf 101715094462601) (lf 909815644810723340) (lf 101715094462601) (lf 101715094462601)) (node (lf 516157) (lf 8707556835206096961550) (lf 516157) (lf 516157)) (node (lf 1810641) (lf 127551268519986) (lf 1810641) (lf 1810641)) (lf 3391829)) (node (node (lf 1319071) (lf 1125988427864424474) (lf 1319071) (lf 1319071)) (node (lf 114912455598217) (lf 127550328553492) (lf 114912455598217) (lf 114912455598217)) (lf 1135039063399366828) (lf 8043492064049366286352))) (node (node (node (lf 13355901063) (lf 8043618171436002656284) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 8707610875103090622472) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448521) (lf 738675009203240986) (lf 14027448521) (lf 14027448521)) (lf 2072701)) (node (node (lf 927837191354318991) (lf 7896026217641687826484) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622837) (lf 8707601870102859120652) (lf 16711622837) (lf 16711622837)) (node (lf 6241869909) (lf 9224281854147646013476) (lf 6241869909) (lf 6241869909)) (lf 3178789)) (node (node (lf 6107389979) (lf 909815644944941070) (lf 6107389979) (lf 6107389979)) (node (lf 1450145) (lf 1062927584633176078) (lf 1450145) (lf 1450145)) (node (lf 1876133) (lf 8707773038774536716358) (lf 1876133) (lf 1876133)) (lf 3342697)) (node (node (lf 1368103) (lf 1062940782329954342) (lf 1368103) (lf 1368103)) (node (lf 13826097355) (lf 111058593857556) (lf 13826097355) (lf 13826097355)) (lf 132507191861423) (lf 5829873772398985314328))) (node (node (node (lf 92919001391241) (lf 6862945487022662680606) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288703017) (lf 9224254817156718952456) (lf 3288703017) (lf 3288703017)) (node (lf 48933972254741) (lf 84670314594330) (lf 48933972254741) (lf 48933972254741)) (lf 115457138711704186097745982)) (node (node (lf 1237139) (lf 9298140900131284402234) (lf 1237139) (lf 1237139)) (node (lf 8389107771) (lf 1062926485121548300) (lf 8389107771) (lf 8389107771)) (node (lf 14832738461) (lf 8560172046994641551398) (lf 14832738461) (lf 14832738461)) (lf 3359023)) (node (node (lf 51129237069837) (lf 111061479538708) (lf 51129237069837) (lf 51129237069837)) (node (lf 1630279) (lf 1044913186795225102) (lf 1630279) (lf 1630279)) (lf 136905372803303) (lf 3252619)) (node (node (lf 57727112241161) (lf 1044942876494856260) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871749) (lf 8560027923010472411158) (lf 130305886871749) (lf 130305886871749)) (lf 132507192107241) (lf 6715371531134182948888))) (node (node (node (lf 24740957921293) (lf 7822257243650597011486) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579221) (lf 8559928838321111941132) (lf 31339638579221) (lf 31339638579221)) (node (lf 14967038103) (lf 1062934182374506522) (lf 14967038103) (lf 14967038103)) (lf 3482023)) (node (node (lf 1252047979033116695) (lf 909815644542287880) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228341815) (lf 1125977980355641358) (lf 4228341815) (lf 4228341815)) (node (lf 14967038111) (lf 909834881834975282) (lf 14967038111) (lf 14967038111)) (lf 3178821)) (node (node (lf 34636696838159) (lf 1062938032812687382) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729259987013) (lf 1062934181702746132) (lf 57729259987013) (lf 57729259987013)) (lf 68727060930637) (lf 3359103)) (node (node (lf 128105521160329) (lf 630578722541502472) (lf 128105521160329) (lf 128105521160329)) (node (lf 43435743043599) (lf 1071939182068645910) (lf 43435743043599) (lf 43435743043599)) (lf 15369674933) (lf 6198817663272125448220)))) (node (node (node (node (lf 13221568645) (lf 7379481341585722294300) (lf 13221568645) (lf 13221568645)) (node (lf 11879686285) (lf 9224065665972369047560) (lf 11879686285) (lf 11879686285)) (node (lf 8781650092566125297862) (lf 9224416954439885979670) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69827377979483)) (node (node (lf 25840603766799) (lf 7379517376979811090472) (lf 25840603766799) (lf 25840603766799)) (node (lf 101167352037526) (lf 6125012663782550487052) (lf 101167352037526) (lf 101167352037526)) (node (lf 16846135515) (lf 1125990074983792676) (lf 16846135515) (lf 16846135515)) (lf 3408153)) (node (node (lf 972878685320454294) (lf 88520082243596) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 499761) (lf 7231862345302922264590) (lf 499761) (lf 499761)) (node (lf 1712289) (lf 130849803452466) (lf 1712289) (lf 1712289)) (lf 3318163)) (node (node (lf 1351717) (lf 891802896977936420) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 137447141163028) (lf 128107668906121) (lf 128107668906121)) (lf 1957999) (lf 7527028265980833103888))) (node (node (node (lf 40133852274697) (lf 9371783744745506291740) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040468655) (lf 882780298319118344) (lf 16040468655) (lf 16040468655)) (node (lf 16174948557) (lf 7453232287984164061210) (lf 16174948557) (lf 16174948557)) (lf 114852675792889672121417788)) (node (node (lf 44531361882121) (lf 8043618185729653817398) (lf 44531361882121) (lf 44531361882121)) (node (lf 1531963) (lf 747674507313201164) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 9224416962136467374116) (lf 8389369941) (lf 8389369941)) (lf 3309861)) (node (node (lf 120407194820755) (lf 1071934785297694734) (lf 120407194820755) (lf 120407194820755)) (node (lf 178125984563269) (lf 7305793436785970806798) (lf 178125984563269) (lf 178125984563269)) (node (lf 15638257831) (lf 1044943973120802886) (lf 15638257831) (lf 15638257831)) (lf 3342701)) (node (node (lf 161631833538599) (lf 107762944606258) (lf 161631833538599) (lf 161631833538599)) (node (lf 59928551710789) (lf 137447141720084) (lf 59928551710789) (lf 59928551710789)) (lf 140203773255855) (lf 6862891440528599253016))) (node (node (node (lf 7379454313395251101828) (lf 6862963501421172195358) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879702701) (lf 909801899438981128) (lf 11879702701) (lf 11879702701)) (node (lf 1777877) (lf 8707745992987516633114) (lf 1777877) (lf 1777877)) (lf 1056895)) (node (node (lf 46732801155093) (lf 88520082333708) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107757) (lf 8560172032700990390284) (lf 8389107757) (lf 8389107757)) (node (lf 6376087583) (lf 9224254833649393369126) (lf 6376087583) (lf 6376087583)) (lf 3309875)) (node (node (lf 85837127663781805736230924) (lf 137449758998548) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 179226167328839) (lf 9224443971639603740686) (lf 179226167328839) (lf 179226167328839)) (lf 128108608430249) (lf 3449251)) (node (node (lf 97318121824421) (lf 108862456643654) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323589) (lf 9224110709665224228886) (lf 130306155323589) (lf 130306155323589)) (lf 9445818464107209818288) (lf 7379472332187444281368))) (node (node (node (lf 95117487743109) (lf 9297996769550045495326) (lf 95117487743109) (lf 95117487743109)) (node (lf 11363464596172608782356) (lf 693631310173995020) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5973385241) (lf 747687701452734500) (lf 5973385241) (lf 5973385241)) (lf 3211529)) (node (node (lf 118208171532423) (lf 1125988426656464904) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228309023) (lf 7305586271203111387150) (lf 4228309023) (lf 4228309023)) (node (lf 778333) (lf 107760058925106) (lf 778333) (lf 778333)) (lf 3342661)) (node (node (lf 87421577519247) (lf 738678859909857306) (lf 87421577519247) (lf 87421577519247)) (node (lf 57730333745221) (lf 90163309215764) (lf 57730333745221) (lf 57730333745221)) (lf 1639378441600868396) (lf 6641512492847125954576)) (node (node (lf 8560118005452542083208) (lf 8781289765007005958152) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 61029271330831) (lf 7453367393773962166294) (lf 61029271330831) (lf 61029271330831)) (lf 138553767657652) (lf 6862900449926877265948)))) (node (node (node (node (lf 9597689991) (lf 7379508363183486566428) (lf 9597689991) (lf 9597689991)) (node (lf 15906218149) (lf 8560027915313891016712) (lf 15906218149) (lf 15906218149)) (node (lf 8781650092566125265038) (lf 6125057707475405668378) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 69827243499579)) (node (node (lf 5301854223) (lf 8043618178033072422952) (lf 5301854223) (lf 5301854223)) (node (lf 3825541145) (lf 8559982881516640485388) (lf 3825541145) (lf 3825541145)) (node (lf 16846151899) (lf 8781532974780047196196) (lf 16846151899) (lf 16846151899)) (lf 3375389)) (node (node (lf 32437673631771) (lf 725164211931660302) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564857) (lf 9224110705267177717774) (lf 1564857) (lf 1564857)) (node (lf 15906709733) (lf 8560199085085080240196) (lf 15906709733) (lf 15906709733)) (lf 3473761)) (node (node (lf 160532187676709) (lf 1071946882073083940) (lf 160532187676709) (lf 160532187676709)) (node (lf 8560262138234951729288) (lf 107760058925076) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1648386740367253582) (lf 7896026197850478526480))) (node (node (node (lf 1188989885655154697) (lf 8043708243428550230044) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 16040452263) (lf 1062924286098292744) (lf 16040452263) (lf 16040452263)) (node (lf 14698602709) (lf 747682208457998362) (lf 14698602709) (lf 14698602709)) (lf 16980598973)) (node (node (lf 82209907429036952849055752) (lf 7600959380553625829434) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16845873339) (lf 8707610877302113878028) (lf 16845873339) (lf 16845873339)) (node (lf 14832853205) (lf 891803990382493734) (lf 14832853205) (lf 14832853205)) (lf 3227943)) (node (node (lf 981871590655615122) (lf 88521021014036) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 125907840344261) (lf 7453376396575170412558) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071984270166769830) (lf 1062960570653573194) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3285391)) (node (node (lf 819750800968704134) (lf 127554154201138) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 59929625468997) (lf 7231817313704694988822) (lf 59929625468997) (lf 59929625468997)) (lf 1144046262788145326) (lf 6198817661073102192664))) (node (node (node (lf 122893) (lf 6715425577628246376478) (lf 122893) (lf 122893)) (node (lf 11879686313) (lf 1125974681821560840) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 891797396534116378) (lf 1761367) (lf 1761367)) (lf 2105599)) (node (node (lf 1243039680132513813) (lf 88519813005320) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685107357) (lf 9224281840953506480140) (lf 12685107357) (lf 12685107357)) (node (lf 6375989279) (lf 8707773021182350671910) (lf 6375989279) (lf 6375989279)) (lf 3350935)) (node (node (lf 990895282853224588) (lf 88520752775190) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 127007083520135) (lf 909809593067159572) (lf 127007083520135) (lf 127007083520135)) (lf 132506789159081) (lf 3219847)) (node (node (lf 97318121824393) (lf 141300801126474) (lf 97318121824393) (lf 97318121824393)) (node (lf 8117504253868195217548) (lf 8707610882799672016918) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974899) (lf 7379517368183718068248))) (node (node (node (lf 95118293049477) (lf 8043699237328807100446) (lf 95118293049477) (lf 95118293049477)) (node (lf 103366442524836) (lf 1044912086343385100) (lf 103366442524836) (lf 103366442524836)) (node (lf 14564384969) (lf 8560036937906308562980) (lf 14564384969) (lf 14564384969)) (lf 3440913)) (node (node (lf 7896026205551422750854) (lf 725164211797442572) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325103) (lf 9224047654872394416142) (lf 12819325103) (lf 12819325103)) (node (lf 761937) (lf 1071965570347876402) (lf 761937) (lf 761937)) (lf 3260743)) (node (node (lf 8191075032088930599054) (lf 882794047985975322) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128106595147973) (lf 909818389160312852) (lf 128106595147973) (lf 128106595147973)) (lf 139104396091597) (lf 6715317483540607893520)) (node (node (lf 12483674284) (lf 747672307484491784) (lf 12483674284) (lf 12483674284)) (node (lf 114912858300559) (lf 882787998256103446) (lf 114912858300559) (lf 114912858300559)) (lf 69827109511255) (lf 7822131141761518780444)))) (node (node (node (node (lf 10134610055) (lf 7527091322972686172188) (lf 10134610055) (lf 10134610055)) (node (lf 97318390243469) (lf 9224110701968642834440) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448785) (lf 7453223280784909303834) (lf 5436448785) (lf 5436448785)) (lf 139654890217658)) (node (node (lf 113811198828687) (lf 8855337967672552390696) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639129) (lf 738667308058443788) (lf 12416639129) (lf 12416639129)) (node (lf 14698504347) (lf 891802894092255268) (lf 14698504347) (lf 14698504347)) (lf 3490077)) (node (node (lf 50031738724379) (lf 882794047180668942) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548465) (lf 882783596854001678) (lf 1548465) (lf 1548465)) (node (lf 1941733) (lf 1062957272118689860) (lf 1941733) (lf 1941733)) (lf 3178857)) (node (node (lf 1026919682631073957) (lf 882796797234806822) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1486237360290627659) (lf 1071965570347876372) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 132507192058063) (lf 8043681215233716191248))) (node (node (node (lf 92918464454789) (lf 9150566931048665137180) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384938639) (lf 8560172030501967134728) (lf 131403384938639) (lf 131403384938639)) (node (lf 14363033746) (lf 909811792090644506) (lf 14363033746) (lf 14363033746)) (lf 2089087)) (node (node (lf 7674638256168252850316) (lf 8043708259921224646714) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004373065261210) (lf 882782497342373900) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832804045) (lf 1071947978161668134) (lf 14832804045) (lf 14832804045)) (lf 3391789)) (node (node (lf 15944730714125) (lf 141298384551956) (lf 15944730714125) (lf 15944730714125)) (node (lf 954875284611965060) (lf 8707773007988211138574) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1621361844068098120) (lf 1126029657402949740) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3457393)) (node (node (lf 1035927981531652230) (lf 17247944754) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082885) (lf 8707556839604143472662) (lf 114912724082885) (lf 114912724082885)) (lf 62129856913457) (lf 7379409281792660979736))) (node (node (node (lf 614415) (lf 8043591150937750011934) (lf 614415) (lf 614415)) (node (lf 16174686377) (lf 6124958620587021942796) (lf 16174686377) (lf 16174686377)) (node (lf 12618104422856315822102) (lf 909811795043631130) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3187075)) (node (node (lf 47832447000599) (lf 747686057956655112) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091061) (lf 693632409685622798) (lf 16980091061) (lf 16980091061)) (node (lf 17114587355) (lf 1062940779444273190) (lf 17114587355) (lf 17114587355)) (lf 3473729)) (node (node (lf 52228882915351) (lf 909815645481811990) (lf 52228882915351) (lf 52228882915351)) (node (lf 1035941177416278150) (lf 882790193923571732) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 9150634525732254580904) (lf 3441021)) (node (node (lf 97318121808009) (lf 130852689199214) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707854109071898083468) (lf 891795194289471510) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16711852213) (lf 7822320290746845429784))) (node (node (node (lf 918820095555379332) (lf 8043744273325080887326) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 65424633258023) (lf 675616913275142156) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885013) (lf 9224119724561060380708) (lf 16711885013) (lf 16711885013)) (lf 3195157)) (node (node (lf 31337759301641) (lf 88520081686540) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819292319) (lf 7231817309306648477710) (lf 12819292319) (lf 12819292319)) (node (lf 1827033) (lf 1062960569982206002) (lf 1827033) (lf 1827033)) (lf 3293515)) (node (node (lf 270367) (lf 1062938033081122842) (lf 270367) (lf 270367)) (node (lf 128107668906183) (lf 91267384262676) (lf 128107668906183) (lf 128107668906183)) (lf 139104127590573) (lf 6715326490739862650896)) (node (node (lf 1417261) (lf 675614714251886600) (lf 1417261) (lf 1417261)) (node (lf 131405532717255) (lf 8707754997987748134934) (lf 131405532717255) (lf 131405532717255)) (lf 2039929) (lf 9150296715071022415900))))) (node (node (node (node (node (lf 9798992004) (lf 7600815248872875294748) (lf 9798992004) (lf 9798992004)) (node (lf 11068532865974057410572) (lf 8559982879317617229832) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 122609439662223) (lf 8707773012386257649686) (lf 122609439662223) (lf 122609439662223)) (lf 1153058409375531192)) (node (node (lf 2080514063) (lf 9298140884738121613342) (lf 2080514063) (lf 2080514063)) (node (lf 855785096552431766) (lf 675616917838544908) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1794139) (lf 1062939679261081636) (lf 1794139) (lf 1794139)) (lf 3277079)) (node (node (lf 119309428007049) (lf 1044923633632083980) (lf 119309428007049) (lf 119309428007049)) (node (lf 516153) (lf 693632415859687438) (lf 516153) (lf 516153)) (node (lf 1810593) (lf 1126027458379579442) (lf 1810593) (lf 1810593)) (lf 3424597)) (node (node (lf 1319069) (lf 747687708901818404) (lf 1319069) (lf 1319069)) (node (lf 128107668906181) (lf 129749620244500) (lf 128107668906181) (lf 128107668906181)) (lf 1080994217999302828) (lf 6641584550441164013584))) (node (node (node (lf 13356032135) (lf 8855274910680699322396) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 8781397851398063046664) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948559) (lf 9224110711864247484442) (lf 16174948559) (lf 16174948559)) (lf 14020102025499227553884)) (node (node (lf 927837191354310790) (lf 8043618184630142189620) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12416524441) (lf 8781388846397831544844) (lf 12416524441) (lf 12416524441)) (node (lf 6241869901) (lf 8707908128071660404772) (lf 6241869901) (lf 6241869901)) (lf 3195173)) (node (node (lf 120407060603027) (lf 909805198712061966) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445588753034933305504) (lf 1071934784022134798) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15369543845) (lf 909835984299442246) (lf 15369543845) (lf 15369543845)) (lf 3178861)) (node (node (lf 1324087980348211239) (lf 1071947981584711718) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14631403723) (lf 1126010965704917012) (lf 14631403723) (lf 14631403723)) (lf 140203773452495) (lf 6198808653873847435288))) (node (node (node (lf 110511187435657) (lf 7379454321087469649950) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288702993) (lf 7453376393276635529224) (lf 3288702993) (lf 3288702993)) (node (lf 51132995510293) (lf 1125984577425653786) (lf 51132995510293) (lf 51132995510293)) (lf 1153061709118423230)) (node (node (lf 1269907) (lf 9371927876426256826426) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 76973733199884) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 8707745999584586399782) (lf 16980353181) (lf 16980353181)) (lf 3162419)) (node (node (lf 85835946946058649289785356) (lf 127554154201108) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1468220762757857351) (lf 9224416950041839468558) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 132506789404873) (lf 3375481)) (node (node (lf 26940786647049) (lf 107762945015876) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 8707601875600417259542) (lf 112713566560397) (lf 112713566560397)) (lf 132507192107217) (lf 7379454317788934766616))) (node (node (node (lf 42333143965709) (lf 8043618172535514284062) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661834773) (lf 8781289767206029213708) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430036119) (lf 1071941381629263898) (lf 14430036119) (lf 14430036119)) (lf 3514795)) (node (node (lf 118207768879251) (lf 1044923633363648520) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341807) (lf 5682272792713718054926) (lf 4228341807) (lf 4228341807)) (node (lf 17114587343) (lf 1044942872669356082) (lf 17114587343) (lf 17114587343)) (lf 3195205)) (node (node (lf 86441664369572614550798358) (lf 1071945232067444758) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 40136939708425) (lf 1071941381091704852) (lf 40136939708425) (lf 40136939708425)) (lf 68727060930605) (lf 3383707)) (node (node (lf 6789194545579406164104) (lf 9224002615577585745928) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 52232104534031) (lf 82471291338774) (lf 52232104534031) (lf 52232104534031)) (lf 138555109966036) (lf 6346391615862070296604)))) (node (node (node (node (lf 11074117765) (lf 8043564128240474112028) (lf 11074117765) (lf 11074117765)) (node (lf 15906250925) (lf 6125057697579801018376) (lf 15906250925) (lf 15906250925)) (node (lf 8191291231262545068174) (lf 1071939182606008342) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69827377979451)) (node (node (lf 43432789811215) (lf 7600878305864728363048) (lf 43432789811215) (lf 43432789811215)) (node (lf 855785096552431766) (lf 693631311784656908) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832853147) (lf 7453367401470543560740) (lf 14832853147) (lf 14832853147)) (lf 3424537)) (node (node (lf 972878685320454280) (lf 1125988426924900364) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1056825) (lf 7305649321597894688782) (lf 1056825) (lf 1056825)) (node (lf 9445732885817342951584) (lf 1126030756914511922) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375457)) (node (node (lf 29140078370853) (lf 909817295487451172) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769540) (lf 1044942872669356052) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 69826572574799) (lf 7379481334988652527632))) (node (node (node (lf 40134926016521) (lf 8043681221830785957916) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318524477583) (lf 891787497708077064) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432081) (lf 8560036932408750424090) (lf 14027432081) (lf 14027432081)) (lf 14020102025498287898684)) (node (node (lf 82208726765350394861289480) (lf 8855355989767643299894) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 33539064487963) (lf 7231871351402665394188) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241820701) (lf 1062939679932645412) (lf 6241820701) (lf 6241820701)) (lf 3326245)) (node (node (lf 120409073901723) (lf 88520216461326) (lf 120409073901723) (lf 120409073901723)) (node (lf 178126521434181) (lf 7453367389375915655182) (lf 178126521434181) (lf 178126521434181)) (node (lf 16040911047) (lf 1126008766682021958) (lf 16040911047) (lf 16040911047)) (lf 3162479)) (node (node (lf 100617059377319) (lf 108862456250418) (lf 100617059377319) (lf 100617059377319)) (node (lf 42336231399437) (lf 6051225692985136201750) (lf 42336231399437) (lf 42336231399437)) (lf 1144046262788341966) (lf 7379400274593406222360))) (node (node (node (lf 7379454317793297612932) (lf 8043555122140730982430) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879702697) (lf 9224281838754483224584) (lf 11879702697) (lf 11879702697)) (node (lf 14832804037) (lf 882790197279359002) (lf 14832804037) (lf 14832804037)) (lf 1056893)) (node (node (lf 46732801187861) (lf 10805583892) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107741) (lf 882782500697964556) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 891803993603883046) (lf 6376054863) (lf 6376054863)) (lf 3326259)) (node (node (lf 121506572230797) (lf 725164212468531222) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393167559) (lf 1125977980356444174) (lf 118211393167559) (lf 118211393167559)) (lf 128108474212521) (lf 3506553)) (node (node (lf 101716168335525) (lf 1044946175029739594) (lf 101716168335525) (lf 101716168335525)) (node (lf 121509793800333) (lf 747680004871340054) (lf 121509793800333) (lf 121509793800333)) (lf 9445818464106941382832) (lf 6715425574329711493144))) (node (node (node (lf 112709673787525) (lf 9371783745845017919518) (lf 112709673787525) (lf 112709673787525)) (node (lf 11363464596172608667668) (lf 76969169551372) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5973286937) (lf 7231871364596804927524) (lf 5973286937) (lf 5973286937)) (lf 3260681)) (node (node (lf 6715326495144419672198) (lf 725157614727577612) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228243487) (lf 7453160223793056235534) (lf 4228243487) (lf 4228243487)) (node (lf 778329) (lf 1126007667169984562) (lf 778329) (lf 778329)) (lf 3162439)) (node (node (lf 122606218076303) (lf 747686059164614682) (lf 122606218076303) (lf 122606218076303)) (node (lf 57729259970569) (lf 909817289648668692) (lf 57729259970569) (lf 57729259970569)) (lf 1639371844329504812) (lf 7379382255796850196496)) (node (node (lf 8560118009301034123400) (lf 639585921796259848) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100949364644900102929465358) (lf 8560172038198548529174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523817079) (lf 7379409283991684235292)))) (node (node (node (node (lf 10134560903) (lf 8043591149838238384156) (lf 10134560903) (lf 10134560903)) (node (lf 12684992653) (lf 8707601867903835865096) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092016033906830) (lf 738675004639838234) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139105067032763)) (node (node (lf 5301985295) (lf 7527172394363048755240) (lf 5301985295) (lf 5301985295)) (node (lf 8120639513) (lf 693631316348059660) (lf 8120639513) (lf 8120639513)) (node (lf 14967070875) (lf 882795694837497892) (lf 14967070875) (lf 14967070875)) (lf 3391773)) (node (node (lf 50029859676187) (lf 738678859104550926) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564849) (lf 747675606824828942) (lf 1564849) (lf 1564849)) (node (lf 1908965) (lf 909834884787814468) (lf 1908965) (lf 1908965)) (lf 3490145)) (node (node (lf 99517413531813) (lf 90170758971428) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769480) (lf 909835981346619412) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1648379043718479918) (lf 8043618164838932889616))) (node (node (node (lf 1188989886728896521) (lf 8043735265026314502172) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12819226767) (lf 1071931485487251464) (lf 12819226767) (lf 12819226767)) (node (lf 14698586259) (lf 9224119719063502241818) (lf 14698586259) (lf 14698586259)) (lf 16980484317)) (node (node (lf 79724190736521) (lf 8043681238323460374586) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819325083) (lf 8781397853597086302220) (lf 12819325083) (lf 12819325083)) (node (lf 14832853197) (lf 909818389160411174) (lf 14832853197) (lf 14832853197)) (lf 3260711)) (node (node (lf 981886983952629915) (lf 90170758299668) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 112713432342661) (lf 8560181040999756775438) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 1071967769908330570) (lf 1908841) (lf 1908841)) (lf 3309935)) (node (node (lf 1035927981531660455) (lf 129753177489458) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 59928551661581) (lf 7305604289999667413014) (lf 59928551661581) (lf 59928551661581)) (lf 1144045712428351662) (lf 6641539518842936737816))) (node (node (node (lf 221197) (lf 6862999530218191224862) (lf 221197) (lf 221197)) (node (lf 11879686289) (lf 5534662810227242549260) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 8560199061995336056858) (lf 48934106488855) (lf 48934106488855)) (lf 2105597)) (node (node (lf 1237015) (lf 725162012505718792) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 1044912087283597324) (lf 16980091067) (lf 16980091067)) (node (lf 8523603999) (lf 909818392113397798) (lf 8523603999) (lf 8523603999)) (lf 3375425)) (node (node (lf 1302559) (lf 882794047717539862) (lf 1302559) (lf 1302559)) (node (lf 127008023109831) (lf 1125982378402168852) (lf 127008023109831) (lf 127008023109831)) (lf 136904835670185) (lf 3375485)) (node (node (lf 101716168335497) (lf 1126010968322555978) (lf 101716168335497) (lf 101716168335497)) (node (lf 8707800064226900869260) (lf 8781397859094644441110) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1007667) (lf 7896026202248525037592))) (node (node (node (lf 112711552835717) (lf 8043708244528061857822) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 1125976880844013580) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 8707610890496253411364) (lf 16711885015) (lf 16711885015)) (lf 3457297)) (node (node (lf 1253401) (lf 738678858970333196) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 6051225688587089690638) (lf 12819325087) (lf 12819325087)) (node (lf 729169) (lf 108859570569266) (lf 729169) (lf 729169)) (lf 3293511)) (node (node (lf 8191210140627843104918) (lf 891801247240732698) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 110514274869385) (lf 1044926379994693652) (lf 110514274869385) (lf 110514274869385)) (lf 139104396091565) (lf 6862891436130552741904)) (node (node (lf 1425580) (lf 882780298318872584) (lf 1425580) (lf 1425580)) (node (lf 114912858267791) (lf 9224254824853300346902) (lf 114912858267791) (lf 114912858267791)) (lf 66528440148023) (lf 7895918118056491204636)))) (node (node (node (node (lf 11208351879) (lf 8043600157037493141532) (lf 11208351879) (lf 11208351879)) (node (lf 103915460010125) (lf 747672308289945608) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416017) (lf 8560027925209495666714) (lf 5436416017) (lf 5436416017)) (lf 1144052860663316666)) (node (node (lf 783713206245908614) (lf 8043618180232095678508) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16711622839) (lf 7231862344203410636812) (lf 16711622839) (lf 16711622839)) (node (lf 16846119067) (lf 8560199067492894195748) (lf 16846119067) (lf 16846119067)) (lf 3359007)) (node (node (lf 3959676955) (lf 1157532865903755278) (lf 3959676955) (lf 3959676955)) (node (lf 1548449) (lf 891790796242960398) (lf 1548449) (lf 1548449)) (node (lf 15906676933) (lf 1071964471373447236) (lf 15906676933) (lf 15906676933)) (lf 3211625)) (node (node (lf 1026915284316102788) (lf 891803996489564198) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 120410416455883) (lf 1126008766681628692) (lf 120410416455883) (lf 120410416455883)) (lf 132507192058031) (lf 9150485859658302554128))) (node (node (node (lf 110510650499205) (lf 9298140883638609985564) (lf 110510650499205) (lf 110510650499205)) (node (lf 131404458745999) (lf 8707745983091911983112) (lf 131404458745999) (lf 131404458745999)) (node (lf 14631469202) (lf 1044919782925025306) (lf 14631469202) (lf 14631469202)) (lf 69827243729007)) (node (node (lf 7674638256168252850312) (lf 8043735281518988918842) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124085) (lf 891789696731332620) (lf 4094124085) (lf 4094124085)) (node (lf 16980353237) (lf 91267384360998) (lf 16980353237) (lf 16980353237)) (lf 3457325)) (node (node (lf 33537051025429) (lf 10804936724) (lf 33537051025429) (lf 33537051025429)) (node (lf 1026932878649892996) (lf 8781559984283183562766) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1621361844068098088) (lf 1126030756914577518) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3482023)) (node (node (lf 1384489) (lf 137449758998578) (lf 1384489) (lf 1384489)) (node (lf 130306155323595) (lf 693636813906198550) (lf 130306155323595) (lf 130306155323595)) (lf 111225898279995991998988336) (lf 7895918115857467949080))) (node (node (node (lf 614427) (lf 8855247890182446678046) (lf 614427) (lf 614427)) (node (lf 3691421747) (lf 639588116256112652) (lf 3691421747) (lf 3691421747)) (node (lf 14564384967) (lf 8707908122574102265882) (lf 14564384967) (lf 14564384967)) (lf 3285391)) (node (node (lf 47832447049751) (lf 88519813251080) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 882783596853755918) (lf 12684992669) (lf 12684992669)) (node (lf 14967070879) (lf 1071947978699030566) (lf 14967070879) (lf 14967070879)) (lf 3506497)) (node (node (lf 34636696870927) (lf 909809596758573078) (lf 34636696870927) (lf 34636696870927)) (node (lf 1035945575462789254) (lf 891797393312530452) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 9150666052579047833768) (lf 3473789)) (node (node (lf 101716168319113) (lf 137449758998646) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 909809593067388950) (lf 1695823) (lf 1695823)) (lf 16980418773) (lf 7896107267041817853976))) (node (node (node (lf 918828891648401540) (lf 8855401012569777553438) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 65424633258007) (lf 7231799293808627335180) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564368537) (lf 882795691481907236) (lf 14564368537) (lf 14564368537)) (lf 3277077)) (node (node (lf 84628054252200188107210772) (lf 882794047046451212) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819226783) (lf 7305604285601620901902) (lf 12819226783) (lf 12819226783)) (node (lf 1827025) (lf 1071967769371164722) (lf 1827025) (lf 1827025)) (lf 3457357)) (node (node (lf 270365) (lf 1071945232335880218) (lf 270365) (lf 270365)) (node (lf 119310502125705) (lf 107756703334420) (lf 119310502125705) (lf 119310502125705)) (lf 130307497500845) (lf 6862900443329807499280)) (node (node (lf 59926672416805) (lf 7305586267904576503816) (lf 59926672416805) (lf 59926672416805)) (node (lf 113813078204559) (lf 8781541974282720559126) (lf 113813078204559) (lf 113813078204559)) (lf 13872528070710259286072) (lf 9297870667660967264284))))))
set_option maxRecDepth 524288 in
private def p23863 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x190a322c64d0c8902be0c180ae8bff19442ff46298c9e18a205ac183016902c60c180b08b87194c2e141038302040a07fc18101fd04060c081008c57193c315462f8c9e18ba313c64f0c4d18b6327862c8b7f194c2df46c38dc61b0a367c6d50d9d1a2e36a868a8d071b5434146738daa19ca344c70d0d111a0638686808ce31c3433846ff8e7e1bfa35fc73f0d7d1c1e3a687068cff1cd433f471d8e8a1ca238dc7550e3d19b63aa866c8e2b1d4c38e44f98e3613e2388c71509f11c3e38884f88dbf1c3c27c43118dbe0c4236ec6dd0621059e0be816682d305f40b440b3830602ca0b5c17d02d501d603a8dec9b1b136c6cb43958caa0e5232cc6591b1902f60c580bc9b97062c6f4471980221c626d8c1891bb9368e0098dca9b3f060c6eb4d9b8ca636c26b9c0251b451c5e23d8d9a8cb70a846cf4657801e35ca060c18b018102fe0c580be82a3061c0a84179830a05e20bbc18502ed173e32d85ce8b9b196c2e645cb8cb6172a2e4c65b0b91043e0c4810e82170624085410d83120432325c6550c95181e32c860682eb06140ba46498caa1922323c6550c8d18ee32b863a8dc30c4427c87170dc11b5e36b83109c370c4437186e09c3305b40504e178a5e102470ac02106c11d9e05b807e882f02dc0504411882e13fc20846c58ece1b12709c3c70441384637886a69c1f08cc00f80a69c1b086c0fc4e0b83e200f404f4e0984662782703c233003e06f2702c2bb03f536de6db83488087005c021432b86ca0caa701c5170a25380622d834c9bff00646ae4dfd838a06aa4eac00d13a926f6036822092e7195c32a897313791bce39986f29abf357c0d647338e8a1cca6fdcd430dcd37e600e80c302da03d26fbc0c302da04ea2ccc63f0b31278600e816d014d1cc63aa8730938335940d649bd937a27842ea89c09beb11541a649bd8ba6175c4de4df38c162312048c3650659014e047809110a50146029800100a137c60bf80cb052a040a6f7c5df0a2537b616f8154817b095c05e439589ba192a1c9c3930a120e526cbc4231b2d37ae21584b70a1d170632985c09bd310cc05e4155830e05526f3c2cf0c590c0e27583030c95379627d84ff07b1378e23a84e1084a143a6f0c01d013d377e0bf82cb00ca053233bc29708e213e433b80fe9bbb11e40864ddb8d7606aa6ecc23303f51a5e34b832e8e330f1c03e46798e3219e26ebc24b084202c26e9c0091b41371624e83a68d3b12cc6e2869d0c5d231e23380f08d3b1d8438c869c908312741d4482d86c20d6c29583989003231c420882d02462002463cdd310de045c4634dd587fe0ea26a2c0c51a8935d66ba85c29ba7047408a88889ba3006c0034dcf86ee012a6e6c45307b9372e29383408d1f1d3434746db8db60c426cec6011b3a0c426e4c181020602d433ac68f0e9a19d2348c7190d21371e00f80069b8b0b3c0a647138a3a161233bc68f0e9a1c4a332c6650ced1a7e3b3869e9b5336a41974dc38a4a17a26e0c32d1b7f36a40c9467b846606e2334c6690cf536f629281a08eb70cb434bcda903211a3634b875b0d191cf6332873c8ac30024110455f8ac214442af4dbb801e001a6dcc34b1b6f0cbc6dac6e50ddd36ce22d88b29b63092c21085c28e930b3c25986010c5e1d243acc75b0eb136be1988dad8dda1abc0ca4dab9ace06aa6d4c6ad0dd71c3437546938cd21a4a021c043000d369e29783609b4b05b409a4d638d6219ae3a9866a92e7186c24f89728d771aec6b1834a9b47119c1b04da1818e001a6cfc255032e079a6cec6630db5366e2158d9a82a7061c0a9457b8af6144a6cdc33307211d2e21284db12721d2c287839f08f60d0a2e8c65b08621742480c8ff12020c9a2a7c54d0a9d366632d85d0927312d425b8342926f24e449b83269b2f0e7c20746d98db20c426cac5bb0b2d1d2e212874b0a1d364e1cf83d89b23079c0f8852d0379363e6c783108e970dcc20747178cd21c6a331c6630e951af63ad86bc8e0b1d6c38246678cce1c5c27c47018e321c026c7c6d70ecb1d9c3b24d8d8902181a6c5c2f305ea35fe0138d7e9b1314641a04d878a66144a47cc2b903f523de47c88f7064d361617981fa9b07155c2f346d18e9a1b422a7c54f0a2524f629685129277145428946f585b209541934109831204220b9c18502e51a1e49d893d064d197e343865f0dea0d2a6c0c453087d35fe29981bc9afb148c2894d7b859e193c2598311029a1b646bcc75b0d2d35de32985c11aeb0c4439e873f0db935ce109807a9ae31494289470b8ece1c2a381c7670e051c9e3a987268cbb1974393856a8d6f1adc6b7c7350d0d35b600483dc9abf357c1a446f78e1a1bda6b5c015014135a60d481931acf1a9435846618cc21aea6b2c6bb069a358e33086f89ac3119c01280f49abf1bdc38686b89abb00340034d5b818a001a4b9c6570caa25cc30d46af8cc21aba6acc011078e0d0a4eac017000d260e11281ac92e7126c4b989830baa27524c1c05f0baa260a6abc3650691355600880069aa710dc00346b38eaa1acc0d546c984c206b46a186c89aa31b1c352c7530d491b2e39a86ca9a9f02dc00a80a28dfb1c3437e4d4d8042001a372c7530dc9352e22983429a9300740034d47802a001a378c7550de1351623384409a871d5435949b387c60d324b9c97300be26ca6a0c34f071d) (ReplayFast.packedGroup 6 0x77c0cf4f2986de0cb2793c213001e3a5415081a29e4b001400e8f23888210fc23984689daf009c76b40ab815600da790c00b03a23c6278fc01f0a6208f40de4f1d99e60d9c6734f1b897a143a78cc19f05b2068278bc1d30a5a067c00081ba9e2b009c1b043db8a2206ea1ebc3db0a0a0f5a789c2110cae003c16d81a29e230b5403d4f0f8ce61bb2709c3c51c253c361b3832c9ce3139c7384f0b81f200e276cced90a853c262ab81f09e0f13842204ef58466007c2988ef51bb13c162968e029e07126c22042d383f60b4c0fb4f01845209640fb4e7b846a07da0edc1db1cf53bfe23a8dea9dfb0aec3114efb87aa161a10cc2191df30ad40fc41298436383404082d50252054a77bc533004e07ec77ac1b91de707dc179829b1de105e6272817889d713a427585b69de3095416983269ddf14b42ae4eed9b0a06d2775c01f1dc93ba60c581890032002c0e880489dcf062c0c28ee58466027a6e7cdcf1236016c4b880c7030e01744d8805b12e206147714ee1837e0d8c0284dcf831606140c38dcf013e3b84002865711fa015c02c897113623b8e24e81349b9f07cc0c58185030e3b8c6e7865711fa015c02c89711362127409b4ee38466266c0f9822307563b944d88ee311fa015c6e289709dc707f40c58187042601f44c480091dc53b960c58185030e016402f88fd12e201f400181329dc307f40c58185014a0f7c7704dcf83fa26240c581851b9e0f7c70780a50142266c11180151dc7237c717c1c1035238bc3584dcf83fa26240c581891dc2088c11981f31336373c35386f11a8606a474881bf038226d446f805106c60e041a489ae9b9f266c0fe818b030a061c286850703123b8c4d7802101420ffc4d8805900be23f44b8821b0266000c03e8df107a6373c46f4ee39336062c0c48191037e070c0e089b511be01441b1838b069226b437786e506593b864c4832303160614192809f1bc2008400a801f12aa26bc46f81e713363b7e0e087b50d4e37c23dac18503121bc46a1834d0356037406f87b49dbb109c2d282530b9d3b6e1b2854106923b6637b87229daf14cc1ae4ed58b0a3b4e21685ce8d1703941a6868b0df13b462398ecf89c2143a766c00300021bc43368d43069600e40d5845501ee09dc0794ecb89360e9a764c2f709be04bc0bb49bd84ae26f22fbcd430de20d2c2fb81aa8ecf02dc004876700fa3b1e16f81529d8b030412881f69d8711dc3034ec18a52380a75fc6bd040d3af61e283a49d770b842c0863a9d731214086468d8d1a03fa75bc51b03393ad611a8e849d6707dc17a81f89d6312dc25e843e9cab020c03e8257017d25ce4b98e549c6b25cc71a4d7392e635ca0a7c973029d38ee4b98e3a9c6325cc7184deb92e637aa6f1c9731bc51d2e4b9874a8dab25cc36a450f92e6143a193c973064d3abe2e785c904a63ab610781f6868f11541a34eab87560f7c1d24ea99d3e221a415c117105536fe1ef8348917736fc197484f87b200441e947b18fee03643d84833906621d408a88ba909b031c24f81348fcf1f9c427811d10993a9e05b804a9d4b0aec0fc4ea38cca1a6a750c013033d376e22d82831bb53a7e4628115107d1d9e00487668dfb1bf43564e9d8e3a15ba74dc1c11bb522e600c800690df183443748b5916a163c45c4e99878e0e9274bc02706bd3a56109800f033d17be2f786428e9b1d343874e938032002c0e8804e9d1f002c7474e91838606a2747c1d1033d3a3610d83d49d1719843924e89803638f26d6cdad06593a1e0e181aa9d0b086c0fb4e838a3a144a740c0e902ed39fe1a486730df139f61e583a49cf700640dc4e7986ca39de1968db5069139d629085129ce71d843174e718b5a192a737c29f0c0d39b625a84a29cd7004c19f4e6984a6173248fc0270379247648e891f0a1d399e24f80c7087d399605380a112c70944060496192c625841934e63818a2f92730c4551cbf110c21e4e5d8a52144a72dc4430875396624f80c70881395e0bb80a69cab0b6412683269ca714bc1ae4e518a0e14340c3818b07a601f2727c3b1075a2af2726c3b1075a2aba725c2590b9939162968e449c93198c3004e47884e0d72722c1d30371363e6c786448e930dbc3a44e43854207ba05ec42f0179390622a835e9c7f14ac1ae4e3d8012001a6f6c38b1bd935ce2338d7306be10941af844106fa38c271dc43f087a117c7184e39887e10ec001845506820a461b1834a851b0a4418a828c9c6f189431e861a9c6b0de41be8e31088210fc23184510a1d352e2918d4a9c6711542204e299c5210fa718c48d092a143a717c6a51be138b62298e2b887a38a60018342836f0a2c0db4e27862e0c841454e258b7615020a7c135030e053c2874e2387163622710c2830359387e0068377068138761b8835c9be307040c84ded801a36226f4c5190a25379e312856a9bbb0da41a54dd784ee06fc0dd4d9782da37826bdc29b05151d5613881cf1b791ca629387288ea710bc05f474d8eb218aa1e7c3cf06851d261d6832c8e8b098c2f5473f8396064239ac52700260d0a394c01303451c7e0618d488e2316fc39e87108cef060433b469d82fe1a7232ac64f0e910c0e32a83028e1b05fc6bd46f588da37c2371c64f1bcd1b5615086f48c031944300414b82fe052a0a3c17f028d05260bf8148829b05fc0a646438c9a)) (q (ReplayFast.packedGroup 6 0x62c0c2878103121dbc078879b01b624ca044c9010012003c468800300020c8c18f83250632063c46a8941126e13bc015869b011613d425584af11761a5c16482470112021c08980b11d46051a044c8d500560c8c1928185108e0224439408b8002000c480800f0012063c277869b030a061c383808b026a21cc08d89348e0f00040018901001e00240c784ef0d3606140c3808b026a044c49a469b91aa00ac1918185030e0c940c487ef100a079c34d81af01de206c06c89328d37061c0c287ef0316027c383880c81172404004818f11aa13bc0158323001e0c9446880030002061434d88470113079c0c581850112022c77289108117062c0c2818700b601740458935128a21c43e681328113062c0c2809f10a20224488469b92820c7c1918325063224dc0c58185030e143428380870226244449a81490142027c099869b0d7e1ebc3ad81fd0596091c040839f07a6158c10347af8316061c1d581f3010113be0c481870f5e06143de811309dd1c1e046891089ef062c28383cb025113be0c481870f5e0c7c4808323001e0c9418c818f126e002446a88d1000213dc25784ee89ef06240c287bd12820c8c18f832506320cbc373866d0072021c0e089111dce1a1a277c18f0312061c3d781490d36199434c87070d2a1a7c0c287bd089213bc27b87d102d20c2405847d1830a062404387bc8f9b07cc1cf808085030b3c315418f9202002446880010a1614040c581850a1a141c0c482810f7a021c0c788991dca24720c7c189030a0a043de81870f5e24040898087001e000c0008323063e063c4b68917026a21643ee8951030a061c09a81890f7a0c8c18c84350fbe037c3ea8ee7050d063e14089010012003c0c787cd065e1bb434180d304d2237a3e6c189030e22843d7418f8312061414087bd030e1ebc4808113010e003c191831f0fa20cbc37386ed0cda1a0c01c80d304920b240c787cd00ee1f6c258841d02963a8c05848a186460c7c3e8488b8506265a42cc189030e1ebc1918185063e03c421a87dd8fba1f4606782750fa10a064688281102b26b42ea89c6850300040018901001e00240c28189102a00ac45080cb01920cbc3738d430502235c07782771ec621640d688dc850324040008003001e002445080c9102a00ac14088dd10b3062c0c288591dca234a42cc323030a0c7c42c4281914200040018901001e002444580c901960cbc37686af032a0b2c3738d43102a092401582950646061418f8f6305022166043827510b10a06465817b015e19e4188828103593d8e0c581850446022404f88d2914300040018901001e002440a802b11160c8c0c3831f1142237a40ac88b064606140c3831f064a062447b87ef100a079c7b181af01de206c06c8275030e205413489549ec7061c0c287ef11160c8c0c5831f013e2034046891b114309d4134881491170c8c0c58185030e0c940c488db01f200ac4a880ef11161fbc40281e7035e027c7b2880c911706240c288db01f22544077802b0646062c19280c91ec6222c42c81e7035e027c4508f65811a245a7b1c323063e09d27b0c6e50d4a0cbc0668192920323f42ea890c91ef032c06488ba911b062c0c4888d0faa00ac3c948d180060004191818b030a061c19281890026003400888f111a223dc3bc87ef0f5e03e401588f3100a03bc0f381af1bc23d8c40648f7801a00444688319064a0c8c18f801311ee3d840df81c1120223ea7b0c00d00222344478801300060004191818b030a0c7c19281891ec203e406488f301de09d43c888591116079c0d78de111423d8e04688ee9ec300440098f609203004418c832506460c7c00988f71202072c483852d1bd13d864788319064a0c8c18f88f7031209d447e82690fa124064788323063e062448048998646061c18f83250632062444c8013002223dc0f388f111a223ec0e0880512031f1c0648275111522660018001064606140c3831f064a0c640c48901133a2384007898b03ce25040e08805108e1f1c08980f9019625d44ab8899026a10d40784f5f86de0d944714f5d85420a640dd47838702006c1ae47718f0603643b84f5b8a2a39727acc04f009211d4219850e9aaf0fac6ab45c1849610842e046758b46192a080c29708e2040433a80b282d70234177816a9eaf0a6c12781af03dd247e14b85fe843f11ec239835e843b087410f8326847714cc013823b013e0bf448f4f4f8dd61c8a723c3ff074917462e88e471b313c5e20283a49d2706ec17d829912e5372e7a78b2287b700640058dcb05460a741ed81a09b9701246e58e9287d33c5c7ab83e907d633c27abccff07ca33d27aacc41188616ec61f4f53897218ea7a8c42901813d3e2dd8b249e9b18ec2f64eb7845207cc75b4f3583f207ec108820b04620c9a78bcb27163e0f8c5904eb783a6146c0fb81f91e2e3adc11882991e693d2e10981f703f23acc7964f3f89863cfa7a4c213042a0f7226ec4dd0c32191a7a3c30105f207ea7a2c48108fa368a7a1c2fb1b093d061808e709e7f3aec31d82d703f13cf617c86469e770e9479cc3a906ba0d8477fc4d91dfd3cde10a85210b153cb600782131d2a3c9c79681a29e6b0b441934f33844607da797c0011e5707e40fb819f03463cac1688f2e9e5b0b447964f3183f207dc797c2f51e5b093c1934f2b83460a840cf41df8016) (q (ReplayFast.packedGroup 6 0x108c1d4479b8c6218823ccc4b707b11e4e1b781cb0e7e150438d86a68b3b167421385ce8f23000c6d242378016351a115c23704560c9a1e7c011079d1e3e2f382a50bd91e3627e84ff10591e2e0fe82ad03f11e062908f2e8ef30dcc1a0476f88463ac42208ed1087d1c362258d888d5719fc35547078012351a37ece710c451bee15c8f470c451a8e01080a08d430c8c0c283190312009414480ee8d371a6c02a805b11e91a6e477805712291a66028804b001607a234ac5070a1a1404285891d00c200241cc88d30d1b0dbc04446118a6208d42d945e583160624004808b0095178e0c28189116221fc06c87e08b3306140c488b3110203643f144f7803a0282243c8fd00aa246a0a6c18b030a35aa099c50b031614340c4804900a200341c740fd81fa04cc280818b030a0c640a6805b00ae23bc0a38eeb0936243c3238487121608e420280a4890f23ec481890d0a16140419183190c7e121c00e88f3051e11a41418db2890f062c0c28189013e028411183df0b321cdc39c86f70cc238040d688f304ee031407741478316061401083ff0141022e00d850b031614340c4838f0116014207ec0fd0266126c0a6805b028d0536099849d0936052e4c285d3130103f609984f70316061c32b8719030a03f40a68223046608e40fe81f30296126c2f283ab073e01dc0508d4700421a54243899f0bc6238a243c50b0a1a0e440fe84870d1a0d9c28083190c9205a44c9899513320cb4374871d0ade15c430888b48bcb062c0c3871900c2142c286807d1c8e00241c880890bca1a56470898b1c5e26722f2c48706ce267c2f1ce2f131913be6b38190890f23b42e988ea82d307043ad414b831606140c38003000a052c03e416792ee0d9c46c414d831606140c3807b010200040a5c39f014104ce0998185030e052c492805b0299052e0c2818700be017448a884d028f24c42eb891a8267062c0c28187029604cc11c809f03ee000403e814700b2017c47a8e0502ce243a0a3c1f70316061404f8021002a007c00081fb1bc2051c70289d702cf175c6e74133829614040c58185030e14340b4840d014a0284000800500fa13bc0c2818700b2017c47a8167026505a60a5818b030a061c010809f1dce05a402c805f090e23d44268148890f0c8c0c58185030e141c19281890cae020403e812903fa07cc0018009002204cc46c81e712ea25bc4b6897d03820eb43c687c9005a1d6a1cec3670111052e0c58185029602841ef809f04460eac280850d090e3b9c11c840d02d2178c1ca818b030e017c0c28ee701420f7c1d58487073a1bec6a185e512de2134346c9ab0bae266a2f2c18b030a027c1118187035a06a42f28003018e01ec6e7827b129d17960c581870cae001c004866304f61792331c8d7038225422f2c8df038226222f1c05911f60e54479839d0df623f46a1827b035905a60c2818702d213be4828057029b25e4426814c82d30e54191818b030e0c940c4865702d20024024804b070207a21cac1850312031446341c78646062c192818900120124025818f8a9e07a20b4c95d0316061c32b898f13420c8c1928319031223940f381c1050e26c413d894501f21f120a5c3ab0316061c2438001003e0054010801d029605a40fc81fb03fa088c11c818f12f226844728057120a195c717898e831f0c8c0c58187064a016402f894f11ea25bc46c897712fe195c1f181e712da0e740e087b50df505a6191818b030a061c192814700b2017c4a788f512de23644bb807b0cae07cc0f3896d014a07041ef87b50df60e720a3c18b030a061c4bc8057120a01ec32b81fd03e602941ef814682cf0aec0c5818703e601ec0a4414b800a061c0c2813302960aec0a48059029b275c2eb89b08293243c2eb88fc828f0c8c19281e7134223944e4895d131e05240a3414b803e00840028187030a04cc0008015031601ec0fe801d0756121c32b8dcf057607cc05283df029627244c6899f11c637c437e839c82970c8c19281e70296175c4d5414b8bae25ac4cc8edf11d905260e087b50d4d051e4d088e51be2263a07ec18b030a061c04f80a500020e7c03e408b86460c940f8801903d102260c58185030e0624000800311a22404007800901121de43b787810116032c06487990f2217742f185e50f3e1e8414b8471059e12cc07e8435026a1e7408b814b12ea23644b6869911ee198c0e5860081fb062c0c2878103121dbc0c3877906460c7c192831901e21e6c06d895111ae255c47b81bf039607044b08eef12a5022e0c5818501121e040c4876f030e1de400180010632022c0a3843501fa1e64257846d029205340b48167126a135c09984dd0f4505a60c581850f02061c089877882cb1a3c36d414d8d421a8c6bc868f029a0c2c07f4149860a0c1c346814c828f062c0c28781030e1de409a879d022e24d207ec187031602243bc89010002000c04584350f3212bc191831f06320c940078937001223540a381c10d0e06fc0e589470a5a06e40c287810226052434a869f01fa244411e83950f46135c178816881fb000c0c381851202062c04487810ef2044c49a81330012235418f8323001e0c9418c89370002051c0e381890ede03f4283805d02ca251438682bb09ee18ec3d04147831606143c081890ede03643c98323064a1e2c0f381af013e1e3c04989108117) (ReplayFast.packedGroup 6 0xc8c0c58185030e062408e81230ee61e9417688010c2a132c175859b0ffe0b1431487570ebe1d9439e86450b1a181c29b8d9b0ff6154c2a885610fc9166e0c28189030e1e942ec85db0fea1fac066894c8a7706140c3883b022a220a018c185030e04dc28083190c8e200428583230c0e1ecc046818b031217142a9855100a2166c29d802b00621e722cdc185030e202408a884a8acf142c191860703161e5c0c487d9011a17142a98551112a1586028802b0a7723b4475863f11d1134e09b84d31185135609b8185030e3aa2269c185030e1f8a0a5c5291bd104de046879b030a061c09b814a895b10141d4446f849616fa1c5c24b08421c42177c3cb074d0bb628083190c8d059e4ba850b0a1a059c14ac391011102360c28187026e0234124c9810baa25c20b1c223013d049609286130c1e2222092c86f10cd02360b181250119058e0468185030e058c08d87ec82c7048404641018a020c64325408d811a143419281011182057e2e68ec11b3104060c4808d0fb209244618471052e0e2c0c3882503161e5c0c28867064605ec192824b0842058c74f810102c20b24165813f0286229c44f8dc90bc200a40158895032e196c49e81f0820306243ec818b0f2e0614433818705e2057c0ad82ef05da200408088a3115a12b4014802b1eae22520b0c1610842092c37083110282051433c86911b3e056407f4161849605820b1c24b08e20a5c167829502c3058c0b0815d062219e4348880c852b0b3c2598421049611c414b86e109f2057c0ad86691b3e04f433b4249871602340c487d9030e062c3cb818510ce1f7c2698249052a0a4c44a88a70fc209bc46088010842135c0c487d9030e20940c2886702f617742ed88bf1d3e12bc236874c871702340c281870a1a0c94329864d118220042e68d990b36380a124c08d02ca134c12481890fb2061c412818b0f2e061443387df02f60c4436c86910eb211bc44a802b0dea0e2c45f446f811a0594269824903161e5c3ef87e108de10844604165830a219c0c382f102c9134e0c3808d104a061443382c9059e229c2ed8e9e88df06243ec8187104a0614433817b06221b643488759071622fc257846d01961b840ae80fe82d71a4433c846f02d50e2e2ec8e9f096618aa124c18b0f2e092412588950fc22302174c1850526177442e41b1830a1d8c2ec81b0857f06140c382eb02cb09bc40040b3852a09240158311016619e40b242af830a061c08a826f1002062c3c284210586142c191817b0bb6181c3e088870c3e14dc4ef862b0ebe1d8439e86670c821702137c50b0a020c8c18c87c90c0d089e3108648811b046404641b18c56221a0b5c02d083e040c0b2c13d016902363d98323031606140bd8187064a1fe43bd82e9071620fc04685db0bb2205c41b82bf0526033423688cf016620243f0883b04961b6c34786d1020609bc014802d031a3c2441740b3805609240b28102811b061c1c5883f030a1fe417487b30a1a0c9441e85611b3220ec2b3808d05820afc157880b102e178428980b3101214ec4da40b386460c940cb81e9036207ea046c18703161dec210824b08e20a5c328817b1c361b5c18887510d3e1b1433c8601123e14e429d882f011a061c0c5877b030a1fe4285850d09aa134c0b08835107202cc1a78029072d023628083190c9616340c3880903161dec12581850ff20c8c2f9881f1056203c0b5808d044e035c0d2828e90570c8c19285a9035e1da66b881e88acf061c1c5883f0a0e0c7c311863a8ac3141c18f863b0c4612b628083190f910e2e0c281870ff20ba40c5877b0f66143431282c5071620f414b84710ac2187c25685370ace091c121824b1016203c41d85a31c95159e23882970c9e05ec6ce44ad8c4a0a5c23885610c3e193c0c3818b0ef614040bd850d064a0c646cc883b0496108470d84ad1aee15962c6864a895b1d8c312861f0fbe18a40c383250a1a366441d8539105e1d8c0c287df0aca20cc315850b0a02061c2868507063212b441b83330c960f4c1c783fd07511586327818703161dec0c287f90fbe14040bd850d064a0c644ed86471002135c2b085371b3220ec12585bb1b1d15860c3864f03161dec0bd85611076092c6ce4561830a061c3fc84d70a1a0c942e6858d0c8a39243b4438b8c4a1ecc28583231056187c30387df13b6061c0c5877b030a1fe4416883b0aca159c419880b071623b4016802b105e155c404438b83161434283818910a215842ab838b1ada01222b0c18b063e0c940c48051009607842b04851802a005c498815912d520b60c3818b0ef606243f085511012014401588ec9057189428083190c42191a3efc5010632182432387de9053062c0c2877f049621a240dc185030e21ac08b88288fb706140c387da8f5b06140c381890f5a045c3dd480d9b3e04f407f47e3907a045444247c1822a12cc44347b3830a061c0c487c1022a1eca3f0c50d064a154c6cc47df830a061c4008507063e182431d87dd0c1a37ca3eec185030e18543078ea88c1b06140c3860d0fb720ac43647d5878e004474c83a71c8e1d2c19f46fd89361bf41d447d1800a126c765843b097a087c28740cf819e0cc2126c24d04411f3625d8ec68f933b0432547bd89ca05da12bc25701811ed611c81fa8f5f369c77f8e528f470d7c21283608f430b6413a479f874e)))) (q (q (ReplayFast.packedGroup 6 0x2b408e81850312061c09187a5052e11c40c587730ca202342b1817b058a18b470d87610496091c33387fb0fce10742bc87f08163019409b8031015a04740c28189030e048c3d2829708e2062c3b98651011a158c0bd861509960bac05887ff09520b1431687610ec6199c70d841d0842091c3f887fb0af21f9a058c0ad05d600c4265861500ca04dc08e81850312061c09187a5052e062c3b98651011a158c285817b0a1a02c425384a50fe21fd42ba85810ff61f9c12582c10892386c29b85390ed61fbc32286430666163c2fa838f0fe60d3c3fb40b1811a04dc01880ad023a048c05782eb0996185403281850312061c3d284710ca205ec36f87650bdd02be0c3818b030a1dcc20e84210fe215d43fd40ad806204dc08d8137006206140c381210fd902062c081f880cb02bc018813700ca045c0c2811d10d612ac0468563030e1434192879b05da02b440087db09961834167862f0eae1d940408309105219142a9858d0b9d020603281370062047408b818510d602b43ed82cf095602342b1862f0ebe1cf4057818b0efe142c19186070a6e154c04085c310d102be018813700ca045c0c2811d10d606243dd818b0efe12ac0468563030e2114015879b05da02b440087db0c1a0b3c317875d0d1e1bd443285dd10ae03244a640818842107c434855110c501960188137019a06140c3881b02461ff2018c1870062209409b8185023e1fe2029c025072900c609b808d0ac6062c0c280cb0f6604543c28053010200c418382b1057e134c238806509aa1f04371875d0ebe1a3c33280b1020604f402d80ae816304dc0658115030a062c3c287b300a602040188307011a158c15880650f821354371876102d621cc3af873d05ce214c1728861005200ac4258f570a6e15546cd853a80cb04dc06587b3022a014c0408031057e134c2388185030e0bac40082e710a60b94430818b0f0a0b0c04685630a0205ec28681250a76108403287e70b0221d403384b1016a1d0433c87010cce02c41dc83e7010a0e6c43b85ad082502d60c581850f0a108428083190aca11ba032c42100ca081c36086bd0cf21cec05a85c3005200ac29b8f571095049628083190ce902060c58185026e032c08a8785011a061c329864f0a76221c2ba857710ea020403388cc80a7062c0c28137019604543c2808d0a02061c18c82470486092c3f388530a7615dc02980b38b46089a029c18b030a04dc06581150f0a092c29d808d030e091c3f3857910ea019c2bb84d50c3e0494706890e8063061409b80cb022a0b0c3d9817b030e00c4279846d08e221ec269826f05d2200470d81b10bb21f72018c185026e032c08a87b3030e014c14b829309a6217413788010bb6187c3ee8031055e14ea029c18b030a04dc06581150f0a0b0c3d9808d0ac6142c0bd81870a1a1b7470d86d906221afc37f873d0ec635e4348816b10e604fc059814300a61b843e084b1028212bc419810310f615d401483330a760e6429b844880a704dc0658115030a212c439818b0f0a0b0c04685630a1a0c9427681450b7e14ec2aa85cf02c2135431681250b42168c029887682c3062c0c28137019604543c282c30f6602342b181870aee15d43f3887500ca08246ef88f7077505162768085030a04dc065811503161e1404685630a02061c28683190b1a0fb443b8413082a0e6c1a7835110fa134440086490c4215ec43a80670771050e0bd80cb05861b6409f8e1b0ec61b7439e86650316061409b81150f0a02342b18501030e0c640a280b109da019403387e7106616042bc84d50a7618b42378609024a1634324413f8316061409b80cb022a1e14161808d0ac6061c20e8421106614ec2bc87e700ca3afa065c137011a062c0c2817b030e0c940c488670fb21e5c09f80cb0286134c32884710a3a1e6c176880105e2058446081650a6e0b2445e859d0a250b260bd8137030a219c0c5879703121f640a184d30ca211c4065813f030e02343cd82ed10020bc40b088c109ae158c20d808f028a091c44f857709aa12cc3338e72828b1b743708665028a02c20b2c6510ac6195430088c50ea215dc70d8247113d050e09b8165019604fc0c5879703121f640c28867011a158c0bd81870f360bb4400864d0286230412581611c3613cc2368763117e18bc2ec88c4828706140c38137011a1e6c17685671001032e09f818b0f2e06243ec818510ce04dc046856302f6061c18782970526134c453826f1002135c2ed85dd09aa22fc259846d019618bc34e876100ca019c333889f106610842bc88c0827f04dc046830b061a0b2c0a182c9027e0b3c44f88a7118a15dc460848903161e5c21081890fb237242368471117e17742694489913e229c0c5879703121f641918325005200ac0168895116e065c2a781f08893092c2108d74815b06140c38137011a1e6c2cd80cd022e0bb440084cb0c9a062c3bf84ab0f5a05ec2ec85db10ca215c23680cb052602b2066c1370b361eb4046879b0ac6062c0c2817b030e1ddc3f682ed099a200432685610bb2176c4118813094a11b414980cd015b2534244894508920bbc384870511e21a4c38780ad020515860c281870fda0bc4266818b0eee1eb4285832303121f6c30684a90c4e1d5c3af87650e7a19142c686070a6e366c41385530aa21584401459b811a1e6c09b85630a16) (q (ReplayFast.packedGroup 6 0x170c2e28483032609a44fc45c5800a14440df81c30372175c51545c38a2228dc51a8e25037e070c0dc8a1e8b8328cc2eb8a528b53145c1d283df000a14442d18ecb00f202a404c85a906ce0d24377866b006e06fc0dc85ad0b7f17542eb8cb08b5b32140e28c6c8b5328442eb8a1c8b4702dc03c44d1800a14441a486ef0cd61a9401b803509a206fc0e581b916ee03e45e944d1800607046f884d1006d16862bc859d963e15f62ea8b388843012c0248363037e1d6a093c4210add01c600183a7074a01e421480bf1caa0c7409380708af315e4291857d0b2f2c742c7c5d5166515f61d585170b1e165c2be85171646166e2ea8b448b2f0eac28b80050a22165c04886ed0d5e1b3c2b285d715ca09a40ca819303fa06fc0e18b1b03f206ec156827704c1165e59185d7168d163e5858b110bae0d9458a832d09361b9c1d486f11b7d15f624d857b87520f7c73c45799d9615c62b285698baa175c5a745659656174c59440798006159403f807d05be01e22b3c6ab01a5159600183a7024e01f22b0c39f09f114e605b8003074e14e43b34335899213ec27f84fd0ece154419a838f0a2a0f4a2a8c0b7000a000c2a8455586ce0d222a9c3691cfe1352254c4a909d205dc17b809d03f515460d880cb81960132254c005016e027c11c855109521d9a2a8c4fb0a0a1032084c109009113e600284f88a773a7437440ad8b2e02b47484539897601f2278c367038203e42788f0c89f302dc26484df014113d66f181b089e7072c07c836f019a13c6787803889db0b242b744dd86d2072c44e44c9800a132226bc5bb0b2a18f426944d586d2072c78544d3874e186c1d58de6845b147428b8511047208b46cc85b289a307f4054807e899b08e40fb44cb86621b9c37487310e3a165471b856a899302dc6a780a1098b0bfc0bb448386ca1a943728715032202442b4854085630d940e182b105921a5a086c235037901e60a98079021901c60a98071021b12ec1d3410982120434241804c897f01ec03f84c502a512ce26d8e6c8963070c0e089ea89570a0428783f1074912a621183d2894f0fec14044a580f61d4c041404f800a000c1c0804e860b0f2c1828e7c8837061c0c5807a85b70b6c16c841b063a0b6c16c80bf00f5122633886ac860b136c75a83050a0a1052238c2d908df0b440fc446d83860d940c98e11069511260ca857108431c74354441f9c220d2220ec1f9083a0ee41e98082883b07e41dc841b810610bc03d43f3800a14441838235045a06f40fd83ed85e60c9a140c3c105010f9e1fd84630f190f6e1b3834a87770f041d2842900fa3b1c03f42ed88720ea43cf82ec872b14441ca43b985aa054a1cac45f043e10f21c5c3a90f3e3b3a187c8a510aa036c3e7430d89be05d206fc0191ba5037606e885b01b21f4a06ec0df01ba1eda185c251017d0c261cf843a860f08d4169430589b63ad409482f188521052176c4e108290bae1fe83a90f5e0e92174c1c100710b9e25a84bd074d0b961b2834a859f0fcc1e083a48597118421e42c983fa3cca162c49b1d961dbc1d442c3866236d41a642c1896a143a15fc01b07020d7a158c3651d2237ec19742af95de0eb4578429783860d9445d4293842e3be2140c3c90a1d08b6106822d03ed09be0108f24849714ac6b942478dfa07ea121c1d107b5089e008869484130bd4796420784623bb20f6c2571d8907ae77b8d7e83630024753417b8a4638b20b5c4b30501059600f867a82c307b419081ea828b0e1c3864143842a1e020a0cef51e3d04fe2998f14826f14ac3c141258a663a5a091c2ab1d71047617c84dc8237130c75d41038a4e39aa03ac4c100e904061b285f70a8503361b7832e81970a9c08640c9875a39e205ac2e1097e18ea059c52504e60672058c453087a000c1a040af87d608944e040ad8e661ad2046c321063a09d2034c511077a0cfc032c425074900c62808185030e0c640468563026e00c4056811d024602c4400806900ca13b427884c90fe602bc3ff82c50c5a1d7c39e8227030e062c0c287730b1a168423787fa815f06140c381370162200401880ad02460474046806900ca13243f980af0a2615f40fc40af8a020c64040c5a70c9501a630482ec80cb06140c38137016220040328031015a04740c481230f4a11c40c587730ca202342b1850102f60c6405a830505ce1fa406480690ffe18b43b08667084202cc3fd4069811a01943288137006202b408e8123030a06240c387a508e202d418280b110020b9c3f480c9015e1b0c184818b0ee6158c280817b063202043f8806901961f9a034c069040d03260c28187095212943ff87f5020216a46f740b5830a061c09b80b11002019401880ad023a062409187a508e2062c3b98651011a158c2808319016a1d0c06487e70582091c05784f50952129c3ff87f10aea1fec2b285be815f1d8c2b1818502f6061c27c862d015e1ffa064c187031606143b9817b019213e420e84210fe215e43fd40c9830a061c06640b580ca04dc01880ad023a06140c4818702461e9414b818b0ee61944046817b01921f9c05a80cd8952129c3ff85810fe102d609b8187030a00c4056812302f60194328811d03161dcc0c487a5052e03243f380b1100211c404685630a020c6405a87ff019715dc3fd85650715032616082471c3502d603281370062) (ReplayFast.packedGroup 6 0x16b603c861f0b59183e2eb865b0c1e1bdc375822d00ae031c314851718c5183e32d86ad0d72031c30785f700ae01543228269032a080c28e8675960a184c618460f80ae031c3078269032a080c334c5170a3a317a307c0c70c1d196e2eb80790cb61bdc375822d0c52145c56c46299d96126c1d583a906620f7c22186290699196e2eb80790d5a1b343958737018e196c33482690bea06540df81fd0a2e147433a81c300b6175c288800503f207dc156826104ee06ec55a8a5d157608e40b58ab68ceb016c0fc8a65055a184c130827b156519a653b85171d96126c2bd8a748cb72a6428b8ecb093615ec54a464d8c1a1582322cadd0c262d6230fc517018e015c61f460f8a2e015c5b144ed89da177e0638a8e8b93148c53f45c38a462af2277c1c309de3a422d6c5171585164e2928a9c89db01e4306805b09d915e66368613161515be3098bb089f313e406185619852184c57d44f9979e184c57444dd89ba2c8a278c51d16c913b6556861314bd13763098cb885bf2bdc2028c2282a3054416a82df03f10b3628880050599135e615861315f9134602b8055182a184c57b44bb8a4a147455243c184b236621ddc5250a2e2a8a178ca570c2629ea176c3b701210b3611a830703ee06e412a822080f3148c03c424589f20ea2116c3650dee1bac30f420583fa01ea0e3c269032a3544130416b89360ea41ef84d682b312841d4407985e208b428e85170a4a0d140638079078217240b58c911316324c64a85bb02b2184c27a8c6f072605845098369038a22720acc22d05e214940b58c950a3a324c28b8c9118fe01e41e080c5018e0d142bc82ed02b105ae11685170a3a149403c83c10b920f241d580c5018e0bc4030834507760d9425d85a10c26071c1c980910dce1ba46a1871b0e3a13740b58c87142216b4712416b8a3a14940b58bc718ee134450b416b8b7638942b7856b0bae07f412282cd03f208141dc86bf10621d7c0b544dd99122f2463c8a1909a309ec6fe44bb8a4a12ec6ab86ef0dca024225dc0c700b6308a1ddc52500f20eac06280c70a2e14746548c85194e26445e283bb0c2613d463a8a150b8609ec78686e7061a1bc46a183490b2606b21ddc5170a4a031c2bc86450936175c656430d8dce1ba46a1871d09da06b2178c22d0a4a0c3403cc345074e0e94268807909260214178430d8776031406384f1045a147428b8525068a0eac1e085c9061a184c0e381610726177c2b085bb09761374516456197222fc466385a9147d12ee2dd84bb09ba28840e185610be912ee5b989f7038612ea2efcb9317e6332452085a98c1a19c426a430d87820eec06384f1045a14942bc8643068a0bb406280c70a3a16a40ac805b189905661f585170a3a17241a285bb0baa175c2ef849b061a0e7c5fb8c5102b221e22efc3a9087610542ef84e70c3634822d4c5d51a3d0eee063822d0a4a0d1430783a7074a16a4249848b0775183e06280c709e208b429283450756024437386eb0de219b4306860f0c9a168430981c7143e2dc426a8bce8c9b016c6ab8c428c1f13c41d580910dd61834373871b0cda08b428e8365018a031c29283450c1e168430981c70c9a196c71281cb0ccb1754514465b96f22f5426a8a248c9b2dec5eb84d5144d183e04886e70de2031c02d8d571cf20f7c1d485d7093631a22fac2690325158635386a91a861c742768e9089eb0f2406280050ac20ea420184f489e3031406385170a4a0d1432680850c2613440e384f1147a17d46738bef0c1e09a413d86558382193e6d5819289e314941a2808509a20eac30980c50a2e193c5198be1170a13c465c464f8a2e17542eb864f093634ea327c525068a021426883ab07520f7c2e2851714a1071e06285610752100c1e48525000a071c27ac281089a10ec23c84f48c9b031c11685170a4a15e4326805b1895193629285790c8a126c28b862f0a2e175c02d8c628c8b0d1417680c50a2e0ea41d3843b07be0eac22183310dce016c63086f11c022eea320c3630c57088c6af43bb80060eec20a422d8a4a0d14315822d0b4118ae292862b018e190402d8c168c831754292805b184918b664285d5195518ae063862d0c561904321c05b187119062ea863d80b6313a315c3650c4e016c35786610c7a25c41f9862b185118f600185d5018a18f41348193032a070c0fe841b07e630d231ec93516a20fcc2fb8b588c5b031c28b862d0c5f016c61f462d8a2e175402d8c608c57183474886f7012e0d22314c4550875189e1b286f90dda187e1a48eab01211866226843a8af70eac2bd46158bee070c24186b089770da444e408380060f241d384bb0105184e00285dc8c1f27142ed8cc48b6f144420287b504720ea430c85b6845b0b3c116460d83861ab435c860183220b2474845f784f63a1a1f9c511000a0fcc11a81bd837a0a6c0dc45a38b460ea22fac5170a462e3a2f7c0b7009117860e18e248bbb3b9c2edc5110466381c0b28ef31bb108b6202822c8b8b0d9c73b45c386ce0d9450a45a38f6a08e476480a689a316841d283df0a2e148c2d485c30b4603147658079015202642e284d106d2339c2eb8d1a8b8b28b42eb8a448b8731fc76585c18bae32622d4c51d0a2e0e9420283df0b52168c0628ecb00f202a404c85c106ce13422e0c3a507be17041b2834906ca001437786a50e2a))) (q (ReplayFast.packedGroup 6 0x19a61b186538a7a1542328c511000a0bb402d8b0a8a7f1444002899b0a7e2c5a326c59319fe16ec3268223015a3a441ef86b106ba1c541b185e08c9b07dc26881fd0f2628c2322c61300b62c822e4c2ed0a6e158c7aa897118862bec79d822507be02b2255c5c90932124425546158a2e33ca308c0050f6a08e4204812b014d174628b8b988b930ea425383a68b6f0dfc1af42ed87fe051c79d42cd80060bb472882cc8b5309ec4c1439f87520e7c1d245a38a22001417683fd064a17443084593800a10243da8e170472029c17b87bc8adf001420285a2873f0e7c76b8eff027d14fe72383ff1e7114f6281850907a61d9a19ac1c5035101e6292807881931474643407980f20cd428e80c9018e017c6204079866a032403c84f98a3a33f2276c0c517810cd603c83350192320c274c0c700be305a26ec0c517c10cd6291833489af1ccc6ca44d1816e00146a7809f03f613a4267c2f702ed12a60638c3e866b032419a84a9018a2f6a25dc0c7018a2eca254c4a9075a017c064851709762f840618c3e89770324048805d0dd6183427c44a9819201e422ec0c517bd0cd622e8335019211b6063805f1871117619a83ad00be03241f9809100ba1bac063864c87e7031c28b8c3e87c3145c26e433587c2158c1f9805707c2044406b80c900f22b045c1805b1642184c19a8cb70b5228c21f9c0c900f2145c67d43e180f2032416fc0c718790326291852505be03241dac5d5192d0b7e29180c905be031c1da80c505be032403c805f17d90ed60628bb4861b194c328853e85bf148c18682df076a031c30f805f0192017426b43b5818e032428b852300be312a16fc30d019201e416f861f018e148c064807919863124309805b165d0c3629185d501922e52178cf010b950bb61f982cc85bf145c2918d148563149428b8c1e82ff05fc0c080d0845b031c33441c99e2212fa064c0c90392175428e8525195d072628e81c900be032411680c7018a2ef2116c22d0562187c0e480c9018e017433a42b183920324063805f0cd1072628e81c9045a032403c80c7018a316460382b10a4a3282158c61f00f2016c15841c9819201e40e4422d819208b428e80c700be2d92116c0c900f208b2158ccd50c262cf2116c51d1745072628b851d1a610326064805f0a4a145c0e480c900f208b415882df00ae2a8216fc07905be0bb4062807900ae2a02176c0570c2a2ac216fc0790c260ba4375805b05da298a158c0c900f2015c539422d8392032403c805715a1072628b82df0bae1754064822d00f2328c1b2807904d203140e482f10c1a070c158846d0dee1bac2418445088e0d2404886b1099e0ecc2fb845d12be256c38586de85e301e466b42af89aa072c33686a70be90726062826906ca158c03c861305d21bdc3758091065e0ed422181c900b60aba0e4c61306ca04442b1832900f2000c02d8925124e248c5a183f3167e16ec1a4834b099e0f8422a84570cce10ec3a7848d083a07f40ca86a70e36150429e81c90bfd0ba61348511000a1ab41868dd70be908b603c8b6f019201e40628b55045a01e4309805b15c10b7e06481110ac60ca403c82f1018a30145d0826905be334c13d830d0ce2016c59d833514960d9c07c82e8866b01e41a2833485bf01e4309805b167508b630a8b7481931494064822d018e2a2c03c8059183908b606480c7045a0eb416f809100ba1b9c3768d430d5e031425485f504d2070c0ca820314b2184c54644a996a217dc32242df845a016428b8a94845b01e4549822d076e080c1b2875b0386015416f40c98192031c1ddc5d518490bc628b8c9e8193031c1788511000a0eec13484a900ba0eb4064809107c61bb437586af0c1a0c342fa819504ee06fc0fe81bb03ee2be411c8c32895301e40628bb90c2a01e44bc8511000a0b7c61683f318b6355c2dd83eb0dee3b6c6eb830c87770eec02e83ad01221bac3068644877701e45b042f180f208b402e8079045a0eb406285c905e209a428b8563065201e41a28b030c2630bc13d830d0dd63c34503833589520cd2186c6ad0d9a06543c5826085e3145c5b142df9602184c616422d8a2e315a03cc22d05e201e416f80570b250b7e11680c705e2149460b422d845a0bc403c82df00ae14942b742df845a031c178852509d908b629282f100f208b416f805709750b7e11680c705e21474610422d85e201e42eb82df00ae016c5558a5b077616dc1168aa70e561cdc0b542df8bae031406382f100f22ebc5458c270a2e13441db80550936307c13d809107520c342dd82de8adf148c54f44ed8a463062178c0c5018e0bc4276856f00ae148c5da456f818a031c17884ed0cee08b402b805515ce18342b7467785e213b406380c500ae172628b8bba8b5b031453e42f180f213b42d680c7018a29e42e4805b05e2170e116860c8b5b031428b8a8289db031c27685ad0b86148c02b8c388b8716b427680790b8518a627481768b5b148c2d684ed018e01e42eb805716ba314428e82691d96126c62683a90f3e080c1ef83dd032a0b9c353843b0de237d22d6c5ad018e13b403c86288cb7184c1668a668c53148c5488a7100b629843098aaf0c3f17dc0e1860f8d621a942fa45ad818e13b42d6852300ae145c62545ad89da01e428b8523159913b630780c70b5a08b4276805700aa1932276c07909d9) (q (ReplayFast.packedGroup 6 0x5ae1f0816a84f309e42ff43e18baa01c419483e1088e0eb41cf852f0a66031c2b1853704a626046338c351e9616ec06283d7051a2efc13d88ae888f031c62e43e180be0f82129c5cb0416094c0fb43e1822217542b1807106520e7c29989d319ae0314604828d04f63d2c0a883d715a60eee09e83b710390e7e038851282d717540b58173818e30920b5c5d500be328a038c07900e205cc0b580c516a505ae03c807102e605ac06280c7176d05ae03c816b02e601c40628bdc82d703140b9807100f205ac28b8bfa82d705cc038807907760e7c0b9807100f214945e1816b17a2184c02d8aec82d701e40e1805b0bea2bb435386a90ade1cc438e8bff0bae05ac60143bb8a3a2ff21cfc07900e205cc02f8bf882e705cc03884bb018a0e7a1d9cf4f1c490e7e0b98071073e19dc02d8ae8873f05cc038831180be2f7a175c61b0572192a0b9c0c5018e17540b98071177d03ae00280ea834f070c0c9819104be07f479981a6844b070c2fa417380be05ca075c4090472385c07580a682e701c402d85d50192031433b8af2819317540628c0880e3149403c80c900e20802064c1730a4a01c406481730a4a0c420b9c22502e61494038805d0af208940b980710a4a01742ea8c7b0c262c4a112c2250a4a031c038805f05630eec60b42258a4a031c0388511000a0e7c60b896d183a3cec33b82eb07be2bdc61185a9044a1ad426b82b0873f01c4292839f00b61754589867719450e7e3288c8286d7031c57d431180e2175428e8cae85e3175463d42e999060b362ea8ca2840332040ffc5d5193905ce2928173018e01c403c8c7118e6305433b805b161105ce292817300e207fc1008613045b1754589420180e207fc063805b077507fe0638c830ca2305a0b9c525018e01c403c898d1836176c0aec05b161d02b6308859280e301c4116811101ae1444002815d03fe05cc100805f00ae02b459084f90c9a2b02056c693038614dc28880050cee1b4428e8f3b164e2c941ef8dcb015a088c0fb81fd03221a9c35487310e3a16540b5856d0c162caa100c2010cee145c159c05f19f5080628b8b2282e707fc0ae81a500e208b4088818d00f21a5c5c089af0c2a2c7c33881c300be015c6788abf02e628bc0e3c36f1e1505ce27a853882bb08b402f807102ba05cc0ff8201038e08b2100c51d0a6e063428880050a7e19dc2d1891b164a2c9c0f58f3b1b96088c1ef8d950e5e1c9c10084ab0ac9080633b843916523d042e984d3165507fe02d822c838f191465b417380e208b403c8cb50c26016c58f415d80e208b402d83e080e308b4038815d00b6017c0b9861f0baa2b8c33b8ba482e708b4038815d00b6017c0b986770baa145c69941738baa1a3a0aec07902e6017c02d815c82e7129c30f86aa82bb06340ae81730c3e175428b80791a5905ce06b8079172e17442b785f7173a175c33084f082bb01e42d08b3480e301c40ae851d0baa33720aec071045a016c28e8613024317545a440d58a1e38c4228843a80e308b403880d500be036207dc1cb0be903662ea8cd681ab01c406b822d0b92016c33c82690ac604440c6832905d2184c16686810dd6145c178859b06da0dac07d85bb01b2048442f805f124e0352090c511000a1b0208fc2750f4211ba07dc613065206342b182cd076501c611685c900b601c433b80838baa2c62038c5c90cee035c116805b0cf209a42b18111031a144400286c10da2145c17886bd00e216ec041885f01b306140b9823103d5020e088811f0226048445488191156122c1dc407185d21bac1b5836d0da2015c340867704d2158c088818d01ae24b4495865b073e0fec0ba80d5010627b4038836f07560cb2041c67712560e7c1f883fb03d6144400282b310ae07cc041850f08be16da06ac26902fe047c089815b02ba034406a80fb01b2111c0e3866703fe080418846d1800a0bac1fe80fd07511b062388f5d04e90ece2ea8b4a856708c415682b3048e2d321b5c36b07660cb235ec6770b3519e633c867b8baa2df233cc6130ceb175457146698baa2e922e4c22d00b601e42ea8679199d13c639c872d172e05ac5cf44a78a3a1af21f9c40707ee143a116c32901ae129c063822d07e61b0428e84f105be0eb402e8afb00b2177c30686eb0e920cb43348a0289e301e461d89710a22001417585c8845b19d4116861f09e119d619480d70ac61b441cd83ad00ba016433d85f70c3e1ae456e8a6d0dd61d2433a832c8da301e436880050cf617dc30f86b10d6a24d45b087270e660bac2eb8b6702d62daa33dc5d50cf51b465af85170c3e314a253c4a70d2b031c2b0cc290baa30d2255c0050a221b5c1b044a7818e129c02e85610baa184c58344458dd60d8c196436d86da111419744a7818e1b4428884a7187a25c433b839f15f60fec1f880550bbe1a542558c468d2b174c62244a7818e1b442ea85d7094e1a5462e44a798ba2da417486eb00aa31ac765849b07560ea419884430876117c4c084a7152d1b5e3d183fb0fa11b4603c86cf98761b162ea8c5489571f4422f84aa8d8712841d346c18a3a310235fcf4109423bf235ec5171a511aae28e8b9a8d3f015c531469d9e9e178234bc079196a320428b860d19e51a5633b8b068d27000c47e8dcf08351a3e28b8b448cf7145c630467980f2184c59c46778a220014176467593e6) (ReplayFast.packedGroup 6 0x36c2387cf450c0d0ee626083b88e1b3d4c228863a8e1711e423f843c8e1311d46a0470584b603022c1c01701dd082e288858283bb082c0ee819e8e0309d42f5445188a210fa1f6c29907d91bfe6fe81c51ac6071a056c0ad000d0c3e295851281bb0374187455b8a320e0c2ad447385ce11ca37ec4270b4a39a237ac4b709451bce28184688c53027c31480a28dd3007c0da46e5841608a40fb46e38cd607047b080388dc3001421e80010a461b5a36fc5ed0bce1204152860681a703e406946dd88a610f2239c47307151b5e36b83408db70a6414f85e88db33bfc1e18de307511b5e1a18eff087d1b461a0833f08e63c6a360c3c7067d1afe2958e02859307046f882c90351184e1318dbc82b3184c0ac46bd8a5632aa355c3671d35193600c864c8ca3003c328424b804a092a329c51d0ca5013e295804e894f13e425342438642090a113c537044d1076290841c821b14c408640b18a4602c20d8c015036105060a0801f1dcd1aa600480b7002a013234bc2350a6206e20b2ce0702ca37641798d7a81d7009c77380ea8d2718c430d40ab86de072c055468f8386158a2eec01f0bb9074e28d81d283b314b40ec468187fe3852176c02105d919e6318858a8cb7365437983488ca718c410d858a83b33b9c1198dd902ca07dc15c81d91de119367908ee903a23a3c105864c8ca306840d181cf043905f60be818101c1191621686448c9b081c193464584ba17320e9c52d03a50c1618282ee8c2b19842fe46138d7e3812300c6310b05178602e8055158114fe10d83cb0b0d0bae31882eb0f3513d61bf835a857f18c42f6412381f2038a073c3af1569013e09182bf03c2039c02744cb80e20ca4001841d042a141c286841b1df510e610a8e7a883b000c10a8f2a873f0ebc542416b82d610741cf852b018e180430984cb0ba613d4141853f1a0e311c0e181ab0d721bac21c805b165514fe30084cb02d610741cf861309ea0a0c063852b093614fc1d486e707fe350c0d581c30c5e2c8a27ac52b0a6614bc65e8cb90bc2135a265c6130c02031c1cf852b0a6614bc20e816b00e231146828cbf1a1a16ec26584f503fa07e40fb82f5057a0b5c18d84710bda17a422686068c2718041cf852b083a05ac2eb85d50c2a184c32284470c3e34ea322c52b093614fc1d486e707fe350c02d85f71689185629585330a5e336c66f85e119c11806062839f0a5614bc20e86011cc613745f385bb0ba6132c5f446018a5614bc2eb85d51826303c60585e18b76132a2d1cbd90baa2f3a2b1cdab032113d608880d71a1a341427785bb00b6015c111879316522b1c2688a38883b05ac2b18329018a10742d1839f0a5e14ac2ef82df08ba33fc6808cfb0506070c0d586b10e2a016c02b85e116422b041b1836f09ea28c22efc5d518122e9430f8d328b4710741cf853301b3036465b441d818a031c0b586010c2a0e7c297852b00be0eb42b18329000612ec5ad8c4509523d5414181c3024e168c0d581fd0406280c35c85df0dd61074196805d0a060d8c2a8836a8c2b18040b585d5073e14ac02f8613818a031c5df85db0c3e3182300c39f0a66184c06386011851184e2ea839f0a66031c02f8c34824f049c0c8461183fa182e11184ee8acf159c0c945a386de168c3a4460180be32da2fec1c30c0114fe24d8ecb07520eac29f425384fe094a2f7c005000617ba2edc0c716d117464e98f4b15a517262fe87448b6f016454645a39e1e3c2a1c0c2130345048e0f083810246013a05ac5eb016a17a215bc2b703e9048e091855c8a73175c5b544f98baa175c69f41d39c8a074c0d08e93033d134e26985d50bae31aa0b5c5a302d6158c0388329073e14ac27c8d05190a26d42e98d071e963b2c24d879f0b6e0ea227cc52b018e01c419485d50bae13e44ec85391a76126c3cf83a91e9616de1fd835707ba140c06a45a38b46031c0b5839f0a5612a42d4c5d518c1168e0b5839f0a560acc2ea805f1a65168668185d31a01165617c864a83d7130c1ee40eb846607aa056c0eb0159164e2f685e7054a3b0a29fc33106ae396a21cc00507fe391c1d483ab08720cb41b1835a84a72efc13d8c3482d7094c038816b0a2614bc5c485d5175505ae129816b0b760e7c29f8b8b0ba6132c5c6453f8996111a237c46f088f17542eb8bac87c30d8c71242538a7e05ac1cf852f04a626e422384a684a70314299828d0a5e031c29b856300e216ec26584d70ada164c2e98be9050626fc62382531e9605441f08ac88b2731144dd80711e9615e602b8ac689973b2c1d584ca8adb322c2b2c5d3191914fe0b585d70baa0e7c29784f90a7e27742238d3e8a7f0314299828d0a5e031c29b856300e216ec29c83ab099633846098c6b13be09ec1298f4b02a20f8456d44cb89360ea41ef83570876110c26545399d96391c635805b169d13e62eb85d51962265c223c49b07521e7c1ab83fb0876113406a416b82d6111c5c180c700be2d6a237cb8d0ba62e2a223c16b0cd21754063805f16d105ae038816b088e11bc02f80590bbe031c4b88f4a89eb0314063865289e32f9c274c5d317d1135e66085d3197d134e62284ab8ba6311a253cd0d0ba6343a237c44702d613a2223c16b00e2320c1cf852f0a660b7c29b8563018a117467f8cb71a020a342dd8283136204447a5825302a22b041f0c13d1041))))) (q (q (q (ReplayFast.packedGroup 6 0x24ca01bcea512e100be28683250b9e0c8c0f7818b030e141c32b802f01120f640c7803706c6040c033836f1386016447f418f91f601644d040898316061c32b850d0a0e08542908587033e004c1ea40378316061c32b8223006e019e4e78059120d00de0c581870cae143419285cf038a06a435c86b50ce21ccc78580371b2a274402c890a806f062c0c386570a161434283818f07320f544028897006e022447f89090996001a01bc067006d063e0098527033e08544a4402f802e257402c88f28057021c1ac818b030a3bac00b850b0a0211a401786b90d9a044c01584f71336045e13f89a88057044c0c581851dd600ac15681fb044606b4210402b86460c6400b828f0316061401589a9137606b40d58223037e070404f89970002184c130402b8316062422d85d50f2a1f5c4cd802b0355044e00b854e805f062c0c28eeb010e1bdc0d7818f069a0d2c1ef80a1000a045c191818b030a061c19281890ee21ec4016802f0f7e1f2c0f3865701fa018c089843511e9063e08b845b031e26a208bc017022d06be37b818b030a3bac1918319002e0a3c0d7818b03121e543eb802d069506be37b818b030a3bac1918319002e0a3c2808187109a06cc0d7834907be028407e826e8367005c4a7845b130106be0c28187031206bc3d581130f7106be0c58185030e00b43ba81130ef9022e280818b030a14340508687013d021e46f85d511d5014e030850b0a1a004414a4017818a06dc0c3818b0116005c4d6871901fa198c24383a70672352200bc08b002e237c02989af036e0d9c3318443065e1b9c37880fd075211041ef8346802f014c0db818b030a005c775808703ee08d4280850d082a06cc1d44017831606240d7805106c6061400b808b018a03c422a858304ee021c0fb822313361a844d786bb035906be0c48185018a160c04381f706460c640d78288810f022c00b80871312002c6ad4087836e022c0c68087074e014c0d9c0c50312061400b8583036e0c8c18f8319093a126c15e81b305111a8e0c58187001201f2043c077010e26b20dbc08b136206dc02e891a836f014c280818b030a14340db8de10d0f08e420645918b221cac4d14591838207144c8439d8a1614341a28391073906ce774831f064a001c0fd81f9001206bc0d98221127604ca21ac185030e04d2077c339087d022e07785d5086a022c22989c6811703142858323030a0c7c18c818911d6271c2c1800d0a460a247118ee904ea022a21ac0c501de175c2ea83230316061418c8189086a10fc47589df0b06126c14489d300ba3bac4974435818a110c07785d50646062c0c28319031223ac4a58583002e09dc14480f11dd210d44cb803104d20ab413086cd0d8e1bac352832f1dc2064a077c5d70baa03142c889df01de271c1b3866308860cbc37386f1069603f4719466381fa10fa077c053018a0c8c0c283190312114c21f849b13a60174497801d01de1c44144459180a627322a7c9550baa25a227bc27b050626ea210c99b0baa26a21acc9af0baa27320c7c27b137505a60c5818508121a8a08bc96912a609f44aa40cf8312012c2a780488117181c2f54087863e0c9470940778756143428383291e92045c03b80c503fa022c194850b06461434192831906b2079c143808711b625444c4818f130e09ec0a38391131a0d9c4464087864a0c8c0f3818b063e09d404388d712a6198c4aa893302d2033c134802d0f0d021e191831f064a0c6413a842111aa1a1c49f8169018e021c1b3872688430c8c18c8287030a061c21088df11ba031c134827b11b22154089881088430c8c18c8287064a079c2858501030a062407c80c7019e266c0438269028e11a406e40cf830e06240e08df10f4e1f0c35686eb019d0d660c581851dd6063c1ac8913018e016c4a74359831606147758dcf018e021e1918185030e0c7c0c4808711a6245413a891101f209a43db81130f51021e191818b030a0c7c0c4827500b6236449a80f904d21db404387b6831f245c063805b12d9022e0028003031606140c4804b00921084063896d01163bac02d891681170c8c192818e80ef045c194850d0a0e3d240c2818700ee03f401883a9026a07cc0c5818501160004004809f0d35022e19485010a1a001c6a3808b00363b0420a4077822e03f403b41b78316061427b41178652020628685071d1a0f4a03bc185030e00c409a81f3065214342838f4903fa0eac04080770436001c2c8811711a6016c46c4117875606140c38135000e16441d48031063e0c6408b82bd000e0d6478141178a020c8c28683250632105476081f1022e008c29881b68b230ea41ef83290a160c8c0c581850a1a0c9418c81471dd60074202839103ce16442f1828f0e5a0d9c4c68959139a070414185628e5b05a4446888b12a1178e2e2899e8b23143419285cd0aff238c46e88e911ae142c280832306320a3c234864b11d60a0c22d89c10bc616444594081865214342838f49063e0c94110857f0b02020208bc3250646079c28683290a160e440c281870e2a1cb4395875b108e201444d811712d91cb64c8816913451cae0e581c5130d02060408319063e00c40c28187026a0af2040c3a90a020c6428980810c351c9e0a389428e2b3d7c473836713951c46280818b030a143400f809f014208f420644218316062421042a7854e) (q (ReplayFast.packedGroup 6 0x113c203c5231c510ff60e083f384fa0b121f6c33d000610fa179c475011504d6179813487ab0b5c04443b1857202221c8c391080e1e321cec7910e3d0e6625e838b8856022a03bc42f00ed0d662118d9286ab118c0628d4509be03c21a3c2d105ea0222093c203076216ec09343438896022a19cc4a105761882193c28308b6038a104c45304110c96214870486473c741b4836f19c50c7e5f58bfb06de27fa18ccccb05c7175465942c58c1e06aa160c3d106850a766d48194852b12441d3428f99d20ebc67e428789b61e3207ac533027e1e8c26d808a80a703c407a847f00a50a0600e816d01e1075e03c851281cb06b435b80e483ab07540eb808884df131c17181528497108c1c1833e849310f42598440802f114c21e80170dad08ae00b86d0844f005c239421d802e0e2a104c0170dc107a600b83ec83a7005c36c41bb802e19420dbc01703a506ce00b841c835f005c7a540d5802e03520c7c01707e5062e00b82c48313005c1404187802e1f520c2c017043905a600b8f348287005c0a14167802e3d620a7c0170455053600b8efe8293005c75b4147802e3cc209ac0171de104ce00b8208822f005c4b94113802e38d2087c017049503fe00b8e3a81fb005c71840ef802e37aa06dc0171bc5033e00b874a811f005c36a408b802e143a044c017064d020600b851106c2136c3d1843d072a0b0203dc3bd074901de039825680a70a74087403185f6029200bc185030e033c00b402f8a563a0a016c5271d4100ae0068d46802f00bc28580170a0200ac23480fd087500ae0158319063e00c401682bc80571404283802b005a128a015c02b005b00b4029402b8632140432380770a5e0ff42d7802b0a1a0c9475e80671b3101de18c831f057a051c19281fb048214cc029c0530a25019e2958de880a7148c0154051800603ba01bc003086e0d0a017c4530057014c03380530226005c28585010646062c0c2831901fa00dc017869b028e0ea44bb840500563bac4bf89850c9211a44c0828f036618fc2cc402f806e03f4029808f102a01dc285850d00c2014420d88d902ce0ea40fb802f0a66380c1cc868d12f500de047881500ee015c02d808100a2106c01b88d3044e0e7449486bf124100de40a805700b6014c0408051011e01dc20d803701b60f2c03d83ab0226005c191818b030a143419283190312051c04483df080a173477581e7051e15fc04580f90bc60a0c0e087c481172054475839d1399020602b808080f7016c02b807a81031a6c015814880f7014c047881500ee23c448880510836051c46a839d1285014e02980fd00f5014e040808f102a01dc283850d07aa0f4c20d80ff011600ac7428325063200b402987151eb614b412040ff8a0e143404783d507a603fc70640818a0e143404783d500a2205203dc08f0a1614040c58185030e143428383d50102053c001807a81ff0c7c18c82bc811f023c765808f01fe09240c281871099040e28e867881ff023c015805b00be249206dc91711b6051c1ce898c805f0c9418c8147005d023e0478185030e033e07e80c70269023e18c831f057a03f40184067818e019a028c00900a21a8a045c50d0a0e144c6be851d07a502260c581850142000420d40878d2203fa033c185030e3b8a028c077083500de0c581870cad00b619283190a6600ac297824103ee1404325850b0a560c8c303802d06aa144418f80370bd2179c30d82750336354a01bc325063214cc015852f048207ec702802d06a60d4429586310c2e0ea4286850b0a0e10ec229839907a61a8c34d402f87fa0902016c6bf002e0c8c18c828b005a14cc76b802700561404286810d0376104c017869b0646062c0c383250cae1c642f281f0805b005c0c58189006e0144033802d11be235c46e88e711b6187c46a402d802e019c01b8087005a03f402d80310576253a016c0370b22005c1918319050e00b404484f71335022600b832306320a1c2c88089022d00b60c58189005902260c5818504f602244218789011e223a043c5910056005c191818b0632062448c8913050e246c13d802d911a1e2401687c480cf35c40c581870cae00ac19283190a5e0904702869a806f0c8c0c58325031207bc0f4801b0016012a015c3230316061419281891dd600ac00a814d006e019c04383510d31021e286850b006e00ac0c58015031206147758323064a04cc0f4800b00960e3c1b180670116144404f8239044605341ef8ecb09360f1401882ad03e6068c1318087135e26d44dc865b136d021e00b80cf134a021c4b240cf802e0c8c18f83250632033c4ac89670cb62582067c087133e269c32d89a2810f09ec3644067806e00ac00a818b030a3bac19181870a1a141c192851300ce04cc04581e91d96195c73a852707b9019e191818b030a3bac0c4802b006e00540a6832500ce08dc0f48051069e03f422040678646062c192818900061da402440378056005435f808b002e142c2808037000611a478140378316033a017c2bb094200c2015c02b0d7e062c0c28eeb0842062c0c28eeb010e00ac010814702d2027c05083df005e1644191832503de088c0338089136a26c44c484ef03fa017c01b4089802e0c8c0c581850632062413d82870f8a210c3c480db005a22441a7888c80cf005c191831f064a0c644b089511d221ac44aa86a50bea) (ReplayFast.packedGroup 6 0x148c2298d4b079e0e2c1a043cf889e0f3a287c1230a1e3c2a139c3351d1609ca32bc621041e186a328c37106820cec00084231c39192e0018071068118fe062846883d3101c0f4805083a7101c0e980508c5b04ec0608963062e395a2c1c3c30b05183e209808a80cb019419d45819c8e12dc6ea448588a6040a07ec08b01fa119422040278a6610f40138440839b14ac3d181cd06bd0df6307848506fa072c66243b7876e14ee29d832c8ae737ec794439989260e621bec1c1090909ce0e28540839b0df404541bb839a073c29281bb04e602222b1c5dd0a25038e78580f906c6390407142c7807e07b2136c05f00ba296207ac089029e0054043c0b90c51009e01380f480730dbc6fe85630c9e1ae435882c70ce21b8c1368039010e1b4a276c19308db38446ee43d580e21bdc375813885eb072c1b48ed91bb90b9e038800b11710b3e0108da08523115414842c98d5a1ae4164425985ea0f5205ec0730179078e17085810499039674c83f505cd029618b846c812f12b478b84050f6a08e476481f700ee029204ac1f705a615cc12c83c1059e0882049c09301ca025c345409381261be404a834c8127198404981ac830f0f8c700417380e2061a034c17303c618fc001862d09da31fc6428c8100d214a42968c89191631b40578b0b05ce015c54e42e780e2356414d8e9905ce11ec324c4030115191603886448c5b05cc0f185d50c5919166ac83c7086e0e9a316c071192e015c55484531ab1078e0f1817382e6031c268c5d5182d078e31f862d0a5214b42688c9d03c6015c55441e3818a2f2c2968c7b00b62c4c645827b0222078c2eb86b9196206b424d8ecb04460ea41d581fb07be17143098a1a83c7175c2398cb106c60d9c24d829314361aa437d81e503c60222268c111018a17542768c81191231b422d80af05062c2c2e98c8d09363b2c1d483ab07be17144e08a1100ae088c2688a9c8c7f192431f852b0c89192635e864580e2144a31fc5d5190918ce1b9845f06bd01c6291807088db096c31440798baa3172038c6330baa01e431f807100b611b230ec5d5189d01e603c863300e214941da46118baa345a236c0c7189d01e630e846d0c22175403880791a2610745fa861f0bba332a31fc0710b1e18ce038846d163a031c32146158d5e1852236c07100f2338c33b846d19c918760388b950baa01c45bf41c980060722308c5170c2108a611484a48c27001405b85af05ee027a308c0711a3201c42e6c5d519cd15762ae86450ab112d61d48e0f1d92376223ec41b03f10e66245808a872317a42f6847d1cdd0bf617e8e80866712dc6f284a285b3038c35b81ac843f0e64199871700420b6207ac4b5043e03d2195c365065639841a541938396064a16cc4ff0721094e12982d88137127c04d40ad804202b2129c0d704a503d601380f486ab00941aa4075800601d2203c453080d0a06061828086b312dc1ac4425884a1c2214dc0110d81077600581dc83b3007c0ec404f8a36013a087c0c5021d04d614d81348b3310242e6459585ae166227bc4b709ed089e0638226883b031420e439988f60e620edc52d03b516161148eac8287050c0d980068603006c0058006845714ac11540a1800a000c05380a104960c044b1451d88ee022a125c00504963992128c2031be109061288eb304810f4e21783d907a601bc1a0412182422c92271caad0baa2ae2205c4750866022a15fc0a108160afa19fca8704f62b1a180c42f067d0b665d8827d177d0afe1fc808a841f138c2ca411794be007c55641038c620afc28e85e7054a040c16c820f01120ae430e81fb0602045a2a2c4b709b2022a081c51d0c6216142f381030a8a24ea081c1031d05167e6d182748207040c28e86310b0a10b4757859f03ed183e2428a3d038628822f2c0091a99178e07e843a8267148470681331d09173e11c81f700ee028a2e6c0211ca516be00a80b70c5115ee01385330371131613e81aa86eb18c431983d8815f116c14180ae84570dd411542ff8c621c4a0bccecb093615ea09dc0a1098a028a00bc523002d026e03a82bb1c0a001c09d809b05fe05e2242ca131922071463742ab890a0aac30345998c2e3d4a2c8c013036d0fde1fb802106e20d6a2c1c3bd01150afe28e82be8aff070c327407b87e201ea03fc463089e022a03ec07d0f9a01fa0f4c42b07b1023604681e885ab14442f5424b884a10cc050422b8a320d7c1ae824b0a3208aa0c1c0c50db901462918453067601441a0413982720d2a0aac39d1bee0b540aa4181803a35520bfc181030605fc01a866d0cf9153e25e808a813310a404c450f8cd61a12286ca05075a2822285c9e50baa278a283c4d90945141678984be82a7129405fc0bf0a0a054a280c44105a310f41b087a309b612d410f808a83d30b440f444f789b6108c045422b89c208aa265c3691e15131e0b58d4c86170edc786409981320c2a259c27d1bf9107e1b4841f0e7d128675286111c090e7e1d6839e8273115472f832e81db03b409d40759cce127c75282bb00ea04e2248c36703823702243c1c3032511ce37b86eb06923aac1964227893a089c220441d88ce1072040c081088110d62eb85d51a41108660484671a4d089e24e8227087d107622080250101103e26d80050002363419e8425081e10f424580da88370af417a81f68827))) (q (ReplayFast.packedGroup 6 0x7dc0fe8297032a36b4353831f00b6350c59b85f7163d0aae24d81d304d60e9c1e4879f07520bbc0af82ab0311057e288844d0c0610ec2f382d501b618d413a83210542057c2af42ab8806016c2ce429780b62cb20e9c1d307d909ae24d81a51d960ea410285350b4e186c34981ea840b1e7c1d4852905d607ac1ee86210c3613ec17c87c8830f03140c541638a9e11a42f141278a2601c40c541018b1a069429a403980b22a5a012c4d3012200940938079012200940ab82b10d1600e428881010d3a1a1c1f181630baa313c229848516d231941348187000603143258d4b177e10ac36f83ab0aa601741ba862504de11245058b07016e08120c3c4530412144400386dd001a115417a8a0a82c7144461c816308a616ec1358003018a192c6a581870dbe0eac37786250cb909ae22982090a22001c36e800d08aa0bd450140398072049e298856080731a74343867900b20eac1d680390baa2a5c3298c6482030d1434e40258d1601e40488157056200942978101024e1754627820916d2016430f8a97177e03146aa41278a22311461c8c3b0412114c30a86f91c72049c2bf868f04c607f42f6861703f1049e2fd835f1bba03146ae8a028203024403c815705621a2c012852f0386069408085d518aa0d94135825f04a601742438297018a2c1c02c86a70d5a110c00e8007152e1bc437581031d9a1c1c286832a8203311461d810106ca1b9c1968039875a0c0a012c1c3034a14d401c8687024e17545b4861f04d22efc32780c50049049e0e185111872058c2298127151e004430a83410e4a0f8201cc1a50a6a00e4062816b055617542ed861f177d0aae62081030d32185422186ed066100e60d2853500721754012826b8baa070c1628b68804b070c0d2827704a60094233843d01e6110c5b480cb81ee032a01cc1a50a6a311415581c30afe06ac35c86710dd62d6c135836d00b200e402e82d08073070c0e3803886071a6462042ab84ee17e42fd85f306be0e540128467060603cc15588c88d17055c3454187830e311207ec0c501f91a762b085330d9d1a462ea8bbe85a30b442ea8b07152e1794505468b8b5230fa29ec4531c3d143e1b7869d0e91055e0ab84d2888b046c23e4157812214b42b0807901220ac42968157088a2da462282690412114c6f68a0b0caa094c02c80c51aaa2a5a222c52b18aa01e42948c6707c6313c6228b6904d21554505805d00b22c1c54b80b70526002438384bf018a07f410d819518ca14f435683ad088a15420abc07901220ac4295869102ae17545ad820908a637b450181c100b22a3c0088d551b12031425d836306be116c2874163890a31020abc079012214a429582b10d22175462185d518720f8c2ea805d00b22bec5478b5b0d4a155450186a1002a02dc22d868b1382055c0b1455586ce1a8c2aa46a58baa0a0c2fd86a113660d9c351c6e30ddd1a8625d82d08d3706f46c2828a8d1b007c6aa446d88da1cfa33cc3e31cf1024604880790cf2144c2ee805d160d19e604880790a2617742ea805d15f50de604583790405194662085bb1885141e00a8d5489a3114c02880b10676136437a44ab88a61b746c083cf0a0d02466be809081ff114c32880fe86c319e41b044838382038a0c3cc3b1766061c62141018e3630fc61d81c302010d7e13e828317650d762ea84aa840700841ae835e812301e410184d118aa309461a8c4f1c0631840e18c451d0631941d6848301221ac43768e870d5e097c24344d184061344346469987560ebc3298a8e89a3134470182b10a261a4434c836507aa183234cc5d5187d1a462ea8c3a85a3280c57d8707151d080e7018203184a30d46308c4505a22efc30f8b6885a300942338d45018a0b42101c20309a3175461c42039c063a0c268868d00f2144c03885d5187e310420e8bb305063a1c34786b904061bac54787491d12280a346c5d518511a1e63385d5188517261b3832e85eb0bd42e484ec8d0b110c6dc467d801a005a319c0f9064d0d8610483ed02f618cc27b83608cf3118c22f852308a60f3c328808a8b1703346fd833486bb162c1ae407980f230f233bc4b90945198e29281ae8cb705ac6e8464986de09ca31dc48d08a1159e61385d3184907ae1d3879f03d5038e0d586b90ce21a2407140cb84d2159a025c0cb009511fe23f847b0095153e211854e8c1f09f413d8c088a3b136428e40938506024a179c4d905e515ae38e856a8c0f175c500458b88be063a264c5d718210c266b281aa854f031c06285510d5206c428184fd054e11fc3b3830909910bae34984e705d5162610a81f882171c2c08545158b16162428a8edc884f148c229817b01b60cea1e0c4270dfa07dc1e08ec11c95104e1c1833a87430fd4324400180020e82040c07101010e560628d60867b122c209400188960dcc325833b067a00041ca43a180f60e841cc83fb0c1d10de21b864a868712f41a142a587e2181c18d82a51e990fc616a83f10bcd096e00e8e18807b096c217806f007a03022c1c01b06b509ce2dd8272889f112c1cc42dd823618ec16e872887e30b7431d43ed88a610ea1c7c42b071d0d3e6c1859280ff117c23185830742118c22f858307e20d3c03f839907d90e8603d8399074105ce0b98d5487470de41cc808b0746062475880c70c590f3e2918593098612e4203438b8022) (q (ReplayFast.packedGroup 6 0x33604d806101da01a4066835707b6070c0f18ac10592353400886711706071c672435780d201d40c0c0570049033604d806906be33c204dc0f700d20d5c67d406180d2018425d805f08b9018607b806117c201a41af8bde80c3026c066806101da01a422483db19ca0604560444981da01a41af840195820cac3838a3080c303b4034806100ae009424f81551ccd033604d80f701da01a403a802500ae2b0c16f81810656339a04dc0cd01360fde02f84ba87b701a41abc075064d026e034835701350de655f8707145d0d5e02f80cc85773514246846707ee0d5a066c37900d203b4066802517be0aec67840cd88ba2f7c6788467087a110c30a86ed00ae078c22980cd19c90de603480f719f50d7e03484a1064f017c01242f98dd60b2216fcac30e0e28ca0f1c1e3146103fe17c855081ef03dc07f82d980d20a7602f80c700490a5e67e816b19c903de07f800301da01a407b8e03052e031406380250c1e2e9413482c5037e070452683271a2e015c5698293016e1aa42f780f5097e0d8c2a482a303fa0a7422182d4852f175407bc0ff00d22e0c35f8cf101ee28c422e8d01059203e414b40f780d203fc35f8cf101da0b7c088845d1a02031422d828300ae2b0414980f5062a07942d785ef044603dc16c425380ae2b0207fc07501fd0876295846306f105561ce84c102a9078e56085e519e103fe034802501da078c01580ff043a017c03480ed04a6015c1af81c107c20b1413d827d07b50f86034866886bf03b401580690409094e0158b831a0228c4164868900ae2b040c0863317bd087602f8d27172e33c41fe8a4683c701a4012821d00be078a10ec25300d20094076805f06560874102432b85920cac375835e843b1c1c02b821c8407175456941138a5618ec089820284a701a4012805f07c201a435f825287c301a435f8cf087b730240c08ad286eb3394560850714610cae19583da867328c43838ac081db01a419c8025018e03b21b6c05d00aa2b2a15dc4671cb103b603483390137009403ac49f1cb201d415d809b01da001a1b5c011002d0d7e22a8e5f0b910d5e22580fc8673017c02d806902b903fe295851901fd0c9e2298dec8613147c19d43038a320cea158c5d51a65094e2ea8d26843b2b4c2ea8ac0843333fc2ea8d36840b28c42ea8a4c83c71844672415d9642051e2ea8b40815f017c02d869e80d302bc24d81470536062c1d380c7078e01a40ae8c1b02023062034c18b015e01c428980690a6e126c14d81a5095a14d20aec49b028e0e9c1e3818b015e0574080805b1619057614d80af02b9051e24d8147031601c428984ad1baa0694057830900d1051e0a380af0316031c545805515ed059e24d800300e23b2c1d482b1078610ec06d834082bf13841ab8414828f02bc1934145831604060bc8146815f0404057849b1baa062c0388513095a06941818166820302bc0c580710a26126c6ea84ad034a14d40c580710a26000c765849b028a0812057c1010316031c057835f015e078c0c58101018e3b2c1e3861d05360864057818b0202126c0638ecb07520f7c1d58e790b5202bc0f1818b00e2144c76583c90756031c062849b0202069472e815f043a094c21d844306621b9c6a189830d0d0a6e0c5807105350866057818b0202031c36240af83c63b2c1e3818b018e01c424d82ef020212ec1b58c41187205ac61d8179187e397462180af1889078e0f1810104320ce402a835f8baa2c1a19cc5d5152d0a6e06a851284330404547805515f5033e00880cf0535025e04b801d0431078e3618e051d4a078c19c4219880a173c78b414f843202240a78eac81df0dfc077432780ae016c52d43098a6e14d2135c36708e5051e03481d682030694080834504d6051c0b3849b031612b40eb830382be14d217cc0b708fd057e24d83a905de1424281815e852f1a2419342958506116c184416782ce0e941d484990311059e20183a103120a520a3c26b02020a5c0c580c50c8a051c02d82f90b86166a0a3c16709363b2c1d483df0756062c038879f0c8a0a4c1a28e5d082a13f427084e70bc6186c22185d90782016c2c782ab066236dc37683630d5e157c2ea814713dd0be65988aeb0c3e2b7a14bc26b0202062c24d86451d960ea43cf83ab06be0c0c14b862705f10d7e1ef80c500e20d1472e841506be138472d435f852e0cc402d86e715d22ca43788e00828f06fc0f2819103fa051a195c6f705910c0e30a82f980b62c8a14bc05b16390916122870684d7040402b829705a217541358ad70b862b3a14bc29700ae062c2d680d70ade01c408083030656062c001814589363b2c0a282f88607015c0808303157a05e4561432b868a0c860d2831f8a6a144a181c18b00e2126c76582050a250be61e182d787420ea214bc2d1052e016c2cb42d18936074a158c3bd097a0f146e642ab86ce11cc164429782020a5c2e1805700b6299214bc329020209ae24d818b03ae0814765416785de0f2c73e8e0d1d0a086c30b8514823b04742da41278baa300207ac0f5029e23e2080c1270202035624d816707521e7c1ab83fb01a9059e22f86188203062c06282ab0202059c67a8b9d17fe187c69541678556126c0e9826b074e0f241d583a9031603140028003095a169c20085ab0c46186c0c482d7089a10ec23c847705aa098c13a82a102ce) (ReplayFast.packedGroup 6 0x6c16c85e5018e0ab414b406f805e01ec037810301222f0400e84e881230e6c295807b005e038c02f8091037b01d42b240e3850601ec00d8021003a06f40e085d301c62e320dec5d31475040e00d807b005e01bc01f810317ca2f045f18be113fa007428780a117b5040e00d839b007e06f414180ad0206321450886ff16d9040e00e85d3094e342c683850f147502b663f801d015901be1cd801b053a1792017c07b003600bc0b28bce805f01ec00d806f01d60d8465b821d00f6006c03780eb1c1a086c5b88081143e00bc0818cb3090a0282081cc6d197213cc221810309ad020600d85e5018e0332037c07b003601bc0b28aad00b20bb2037c07b00360084040806f02e6059465b406f8102006c03d81650036008465d8cb3196e131c1ff8e471baa124c420806f0275020600d839b010206f600882cf064d020600d81c700f6174c18781bd197632cc04084d6837b14ac01082331c0e07640de8cef1a160a2c26383131b1608ec4de81f4861f059465c8c6d197632cc5b88a1f0e923c3c20441c780f6006c0e3816505db32dc14d835e855b0ffc12241c7803601ec01081c7043a14cc1b9421d80b22ab20e3c01b05b201ec2f28165197605ac659407b8baa0bb40d2828d043a01ec0008c090392149403a81af007101ee000827b0bae01ec0998589042a14840a182ad03ee0c3c0058013044606b436486b904c619c40ce81bf068634cc5d28d17038e29321a1c37f022501ee18080010bae09ec1a18d35174a34e403a852500f6198c03c85d11a2e0f5c0a883ba86ef0b6405080a506fd0d0e2eb8001034a006c0108377014a0d0c1bfc075007102961e1800f1b76084c038819f014a068a1bbc01b001608dc16780710072002c10980b70a0900061b080008073017c01c421d85da17541bb81370bae0dfc295821d00be055a1bbc01b01aa0bb42ea8377179600740e4437785da17542eb837706ff328c00e8d3886ef175c1f881e31962187c5d642ed8baa006c1bb80eb05da04cc1b08ab900b2335a176c00106fe335a000c01b00420ffc1768e471baa1604000437f8a4a06bc02c8ab886ef175400d816506ee03561ff884101a90dde66b83f101fd0dce119869b1c0d0dc600783808003124c2888227027606bc000842f07b90d4671e8009016e031c1a8810886c3006c01083ff10820dda1a9c01b00420ffc4208e4707ce01dc09d41658a6605921a8c3150c51028626a80a0839b08746224137803600840e6852b07fe1a0471f813708c60e8a03dc52708a60d840098da30ef20dc421b4001803600841ff807b000237540b984930c59028600d82d90a460d8406a842106ae000c1a883531a960fb449c84a306e6137c1e880a0814b02947214377874a375473e83bf09260e64316845f09e903561bb801b00420ffc6ea8581074a0354249813b085e0e6422f844d06b60dfc240862d1cfa0cf21bbc2ed00350876063801b004208721a1cd390227016456d408182d6044a00dc01b010215c200dc05b0102134c113801a81df0d6c24980ee81030a6c00dc01b08a2057203fc48f1a05006e03f801b08a2130403fc45100ea016c03c401b88a234e42eb8d008003000403f807b003600341bb858301020d041fd834289ab031c210c52306c2114c36e824f08be118c1a9808b08420a921b9c52306c2114c05883730549134602a8ad48983174c2ea8d028953037c56a44a183160f8224fcc830bae329224cc5a10bae123e2ea8d38890f01c46c3447f8bae2b9223dc5d7157511e62ea8a5488e710d405c4451879e112e02e844b00be01d457d444b80ba0f3c224c5d500ea017c583443786a6178a0e6c50309fa117c0e64421879a0cea204c1cb038d10061cd83f180ea0c9a1f0c07507b7016c01243cf80ba15c21e1c00f1b410ef602e808286eb1754665408381062c5a1afc5d509ad0c0628d830e8457004c115404f809e0c021abc52309a10cf628883f0849f114c1e740a5849e0292050c071014101961de8064858f10cc16342dd89860b7210fc47b043d0a1e26c828686570b9c32642d98a4614f2164c3c3067909b602c826c806f01c401b401d831a007210ec0f30a02117c10e40f7859203dc66042c98bae135a116c22d16150ace63e85d318f50ac666685d3199509de2eb8c0c84a7175465841e38bae175469d41c98bae175460940ff8bae03de2ea8ce081e7031c247845081972b242e98ac6819328ec2e98a38817333b4056c5d319dd00fe29780ad0812166411c80210b66028c0fb8431007e01b412b4061800a000c07f401d803a03dc0348061017201d60638074817301a419340618562018200ec35f003a0f84030409b8172378200ec0c901360184076806906be072400e81c30bea1a9c37885d504d20b1413b80cb08aa108427682e5149a00ac68b40cb887a03cc22180ca839301842ea80691811032604d806100d20b6406440cd816e072204dc06101ae03dc034835f0bbd018604d80f700d2018415984a880c3026c03080ed00d2031c01280cd06be2e0a066c05f04a6183433880c70386001400180d7019a28c40e38f0b19ca0d8c21b8050819b0a4c05b80f5097e0c540fe860b0c5100ce07c80328137033403080690136078c1af860d0ce213545c141e38136078c1ab80ed00d20d7c1ba41e386ae033407b80ed00d210041af832b05bd)))) (q (q (ReplayFast.packedGroup 6 0xaf418a8f43040e0bdc0718d9080e708cc0fb81fb025604c47758073074d029e00f823d0a623c7c2568405014e04b427582fc807b00f46e3409f8466383c7758429013d04de154829f0dd104ce0bb8e0e824b08cc00f8dc703f6158c169852d057a0c5418b820705ee382a04dc22f0135002605b80090211012605b80090091048e32f8122807b14c4202823d007a3c5a08ec5d71a5d00f600f80a3007a06e204fc01f013e0c940608e270dd1023e15081f1011e097417f410f818e19f203bc23303ee376415c801f00ea062c76580c500ee18a2082c04700020802072c18b01ca059a081c00101f9009e01389e081e30d9409c406b80d605b40788102808f0204200804682030e6c19340478102011c082810f0202320a087c10105990416040818b1906062c16640f19c1205b403784db1dd602ec206409d844606fc1a84053818a3522023c04700a601d404e82d1064d027616882e8808f0274023856701d6017c24f40eb807603ac0784047818e08240108d55093e016402341039c1e3bac21481ec80d705b438f8e0f1dd610a4035840d092e0e72078c3450a46114c0e980f10592192c03281d70926022c240833c81e3148c07840fd818e1274420879f1e0e1052078c4531b021b741648513092611a4077c477067903ae062852308a6360436e82c900ca124c230808a81cf007c6ec82330ac607dc16982270a5a0af418a8317040e0bdc0f8822101c702dc77540d585de086c1e58e85048204a2056c3ad0b89029622682ca814314b449d409d8b8231fa048c441087e115434240818b7e15b2037c155087d014e1da8c7e808f2aa42ea8a9c808710bc27b825a80770f14164803a808339f474283cb0436145201dc4271d7900c62dc811c804f258c12d4021893a031c6c0401b990631b4034856c800f017402c8a5e80030004062846700360084003802707fe391c1ad821f0879009e00080c508ce1b7402980078062006c000846700420314003803b004d00c60008467003600841ff8dd501de391a013c0271a8a10f41248e6d06b605c41aa8395020a011c0188288807705b438f82811bf2041401d828905f63782003c00108ce049409f80c5003600840038043008215ec04e80f080a7009c00080c508ce006c0108d45087a0a1c736816d00a5009e048801b00420004062810f0536119c013843d057601bc72c80790102110c220848d089a03f40c7835b06c60dec21980a304460cbc3738d43040a162c0d68d3304fa33ea048c001018a01bc233802705360362040ccc3003a323c6dd8057159501be040806f0002031400d802108ce10f42218441091a396414d810f089a03f40c7835b06c60dec21980a304460c9c6dd832f0dce350c02c850b0b1606b456b827d158502060008467018a009c72c807b80be1582037c001018a006c0108467087a0aec220848d004e043c70b841d089a03f40c7835b06c60dec21884330856028c3008223063201bc68c8d1f148609cc68e406f8b9a17546758a2d04e633a2027ce4d01cd00fe2eb8a88805f11ec55640018036008403d802f01d6000401f8d01009e33b41158376809f006c0278059158d013e099800f098e342201fc02f0002006c075802100f600fc11582d9014a006c00982cf009e2b0402b8078809f006c00982cf00b2017c547403f805e0c0403d802f003603ac146806f0102013c000803f17be0a0c071403f803600bc03d80eb051a01bc040804f007e0244050821503ee088c0568be113fa29f419a83af0ae502b671086b9015a1bac14180d51e521bfc1d78a6e814302440508be517c62f844fe839f1e5207141b783b281430284056c0591585028614180a11c9e02b406ac05913c502865c386ff1469024602c8abc809f000400d803f009e002c11b82cf028601c414b83d703ba172c048865b17c62e1c6208ac5050604f41478151103902465ed8ce919d6339c1418e4f0b7622ba040c001043a32da037c01b0042019e6dd8071035d00be03d802f191601bc65f801d00ce01ec0178081158e0244682813700b23402048c07b005e322c0408ac700de32fc0488a39027634041d782f91e51024603d802f01022b1c02c8d0106c205ca040c07b005e322c0378cbf003a0204033c06719d9020603d802f1716322c0378cbf17ce020451c80911a0a04dc680852b00be0732048c4090ce21832040c01b010217940b58d0880df059400d402f80f601bc1b080a1005e0242056c5731bf900be03d80a1005e01bc1b080d4814301bc1b0807b0142320c02f81bd182d0286017801d015a019e03380a0815b1afc0378e850446040c017807b003a13a400e80ad1c421ae42e98671171a341c2048a3a820701bc1b0807b0102040c048c0911905040e037808106c200bc03d80d5803a035426040819c1a086c040406f805e01ec037810303ea071c09dc01b00420ffc7238dd509262104316842f027507d60e3817380360b6401083ff1c8e37542c0849310820f7405d813a820701ec017806f012201ec06ac01d0ba60164564409180b22a72037c02f00f6006c010806f0122040c06a8173038f320c00e84c08207006c010852b026e320c5ef8b8314620a0c24140d580f601bc048802f003600fc06a8be517c62f844fe8bdb17be19241a98f3281ab00bc00d807b05060354071cb831462339437f8cfa8123) (q (ReplayFast.packedGroup 6 0x30c037404f8652013a021c5090085012600a804880fb090c00c403380660062035c4bd1b99006e00d822c807b148c0a5803c80cb00ec032401b80fa01ac168801a80cb148c22981d30a2601941648399067a120428e80b0803716fc035839b0032006a03ec00104020064040806b00d20514637406b87c20202025c0011a5d008e37686f901e1006603580470032027c2b8401980fa027c00c8b1d00d601d457d80dd093602a41d483a70a5a0f7c1d58e7916450066055806b003201f404f858f009614b4011809b0baa2d0402c8a688097006403e809f0b1e144c741806b013e145c011c59b0baa04845a5812b16810066035802300fa027c2c7849b00320d140c5818701520ea41d3800300e614b43cf83df075610540af84fd08760e3c221804b066202f437381f70e62088c2ea8121169636545a240ab80460064067409f8156008c06f805b013e178206fc07d0156008c00c806b068a033c07e80df01cf016c26940df815214b432181790c5d02ae2eb802301560f8402d805d00aa12a401240ab8156175c2ea8023003201ac1a280cf01fa016c6358179015214b463040ab804601f405585d500fa008c0358019068a033c07e863c8157016c1b6809f81be009203ec023013e01f40758b2101ce017c57d409f8046027c0878100813f01f403585d501d22d0203ec02300d6039c07483da804701f401180750ae101f602e802300ea089c24c4023804601ac1a2809f15f6280c01280e91e0a30e461f807d0396189c621867307d602ac76d8a8f060a194204fc02300b6027c06ec05f1641027e035802301d23c1458e8b2302f215c203ec531015201f204ac005031501f62988235060e144c0fd82bd012a3d1c2d84023813e03bc03e810d004a008c02f8ae08047008c134805f13d22bbc59780dd1e0a2cea086c07d013e0014035818b00463c1423f85d713e22bd41578b4680fb0f6c035809f00b600140c585390bae01f2077c209013d03ae03580e985a203aa04fc5d7013e03a4572805b16d503a604f806b0ad201f6134834500ba015402d8a0d153201e403e8c5104d61ab40c98f0518c5027e06780e90cea03a403580ef013e009402f8146813f09a41a2818b05a2126c765800307521e7c1d5841502be139c21d86230c36110c1dc863103d6027c0fe8daf0b1d03be054802500be02bc4f4851303ae3554597836707aa1ab407d8e03167503a6067806b00b60094074852d01de2d8c168817916b903be1348025068a021c168849b1d96000c1d4879f075610540af84fb09ce10ec311861b08860ee43188dcd013e07f46d7861c81d3016c03581d7010d02a60eb818a80d70004054806b011d039e0638dfe81bb064c2448408819f08d434b810d1cf604d40fd409f845207da03ec011078e3a6404f8d55074e3714207844f085201f2053c5d7014d02a62eb800100d6029e2ea8d2e8143004428f82c080d701ac0508b1f00ea016c61d40a1890e01ac00084a1163d027e0388e99078e033c1d3406b80d6121c04f83e10af9027e24385d502b22ce402d8c5480d700040c5808700d6016c59a409b8142194c10d85851da60bfa043c07503160092035c00100ba017c03a8afe808b0004093403380660e6c1f88001008a023c019839b053a050411980450066129c03587070056076c043406b80660e6c1938dc704660504019839b000201ac6ec81f701363bac036809e813700040b7812f1e45023e67c808d8ba633da043c08d0ba634146768087158d02366838ac919de021e1d78678808b00cc1cd829d046605042df8033000217542eb84f91a5e0f8c78281e303ee07f420f8a550e0e044a01ec08f0a2500ce019808d0066126401e804500e7126c17583a8808b0414000801f010e031c062803b008a08cc2b181fb03ee12d4169852d03fa0f7c15e8207037e064435386af0de201cc67b8d050c4e33b2039c5d319f238045f44045810e00ec06280c7020a000400f82330ac607ec0fb8073096a0b4c29681fd08060af42678315040e3d0c775809f04ea06fc02281910d4e1bc42ea8447086a078c0e485d704d20374697845505c9021e113812480ef14c428940338002026c03b80a7018e039c0198cf11a02117422d81d9046607dc1698dd919f607f415c846d010e28c2019c001013601dc07380c7018a007c2ea8ba5181209a40ec823303ee0b4c6ec8d3303fa0ae40ca8629010e1a9c05482050cda072c01940e7808e326a053c09b00ee000405380e719e233f40748ce50282076411981f719fe33ec0fe83650b761e4c1db833881d3000467884530a4600ac36e820508aa0bd47828cfa81cf026c03b80010baa349c69a80e71a2e076411981f71a6607f41b280e9028216ec69b40e98f260edc56987070409039e229868d1cce060456940a781360ba403bc001093603940c58ecb1e0a0ea43cf80c50806058c281844d07ba10ec21282a700ed00f6053803c8137039c24c408f8a22114c047843d087638ac06384b7094613f4152408f88a6144412780ef0549021e00f81d5036a023c30980870441023e14280e901360222046c08f0466376415c82d30bba0764318808c811f08cc6ec82b9029e04dc2ee81d90c621b6c2f4808f0dd1023600f81d5036a02341c84087803e08bc043412b875a19e2071c5311af901ce11982d303ee07ec00f820d00e6) (ReplayFast.packedGroup 6 0x640a24079807603b403c805d05a20364071821880f300ec07682d1090a114c7338523041200042c6841100aa036403c80190b22004c07887351b461b7c0808755018a10ac312826f00fa1c3c1cb83170bd613f423a84a502ea10ec0cb861700f60fac4038849022a224a03dcd2300f6349202ac44b0077082401d806700a901ee71285bb0ad61c8202ac45301ca399c01280330289012e66785d5196900ee24284530a46082400081010006004c6c0843d0c76125401d80db05e6102c05183830b2618d430b824d03f100ee29180010202000c00980e508a60cec31d848507a608246c08359014604f40824037807200dc00e8104806f000401b8cf9009600de032807f00ca00ec01b803900aa01ec14e867c80f727ec0668a5507e628ea02ac03708a637b452a85d5147500ee01c8c8d0072094a01bc0b30072082403d8065006e00446d0815700be2e9c69c83fd1a0500de229803b0df200dc02a817b05220c2202ac45300f600a401b80430a4600ec37c8e3900ca00e427b84b7079a151404580b10dba125c26f8157049602ba021c523070e180c18185e700aa17aa01bc4530a4600ec37c8e3900f6019401b843d08aa0d2c1b183030f32142403d806508a6148c01d86f91c7200dc0a58042806f031c19980368087114c291803b0df238e403d8065000210f422a834b069a0d8c18183571d62010c1f480d50ad101ee01480390a46114c03d80ab08aa0522055c52308a6000405886dd07da38ac06384b7085603a4086407b888e114c291802901f61be40e083fd058a02ac13d8ddd182611540c1403b8d5e051c03d84790166198435781c1098a2b6c1288d3d00b200ec69c407b8d5e051c059807b13ce03a402c8a4e80f7053c33086af038206ac6888ac9050609445f4807b1a15053e35781470cc200e4291845301f6341c2fe8c8c81f700e407d8ba91a7632b41fe8a5281f7198407d80c5087a115423c803909660bd465841499476341c17a8c8c81f700e407d89fb143a187c50040fb8cc21abc01c8dfd04f62d5c07d8bcc828f00e433e80c708a637b40a38b6b184e311c1128c62828f015c02f80e915a9044e33e800d0225051602f80d8828300042ea8cce827f017c2db413d847201ca04ac18b03660252089c071022504ee039804718e1012615182a1009104e60e083ad06ce0cb424886e704be1aca091c45b04fe048a077c57101db03bc07680190a4a057409c81af000d04e6077844902b903be07680ef003204de3aa810881db020c01c80ec826b08cc0fb412b835e00ca04bc097057904a64f08f511b2d02ae68383fd1a7501f600785250eaa06ec055400b83a20b9c195800b034201f414c82330dd1043e3728439042a14840fb81f90292043c12c81cf04e20672087c521042a3b5479b409388b6024a084c6e501fd025604a80670171041e01c806881ff05a415a83b0817b02f408440f581ea007401c804681eb000400e803903fd035602e84d0819b070c0e08a528177070c0e08a488173062c168807100d502a6168806480f702647414073831a00cc03d8073196e02a40c684008153063401980f68133114c062843d1b02118404c83cd0a89026618483830a8e0bcc31b820a80f7063401985d500e6335c07b807500f501ce00080730132063401980e9196902660c6803300e60264039818d006632cc65f80f70152061c0ac849b1d9614445e7856107520eac22d83df05d60b0c2e2806b0886016c50f8293079210ec58b80f505ae036c08381b08133000465a407380020634019807305a203fa039c18d006601cc2ea8ccb199e03dc0ac80a9030e062c24d8ecb0ac214441d483ab00d60f7c2e286fb00b628a41238b19019a07cc3094073831a00cc03980f680833a1402083cb05de39f425c812901aa02dc04c40b380720412052c01d011d025e11f82f71bc101be00e80b880ab18e42ba859f0542157a00ac0f300de05b424b80a5002a022c05d82be8087136404584690086104a01cc66300aa069401c8525042a04b40fc81b31d06062c113841b063a0c6c23886390166370c2a581ee80ab00e4292809700d600e402a85d50bae03ac113805718d50156000803900aa04ac087412780ae134a087c0390196015c11384d2812f025c01c405580aa149419040df874a0e9c24583a080ab00e4292805501be025c03585d319f1025e009810f00c9015601c8097034a03a40938039044e04d402a8570826b297c02d8a8e82631c3c2f340398cc600e409a813100ea01e402b8202826b00e4560813100ae01d403c413180721262097c05901d500e602c812f0262175401c413180ea03aa097c05900be2a3c03a80ca80d73b2c24d851307521e7c0f5862100d610ec30d85a7041d04b60ee800b03ee07e40ef83470345049e093812b8a3603bc24d810f1cba3b2c3cf81eb00d6195c21d4127893602a41d481eb0c36169c29a80a8812f025c005809b80a6026a055c00f015504960a984be8243175c025c5d50095044e0008100821f059c00b4101890a0402086c0fd072d040622980171a960d0406281671bca10ac3cc83d90de60fb207ec4fd08ea128c1f640f18026005a077c003031503ae2eb85d515b5009e013842f04b5037e0008cf681bb02bc136807881870b7c59140ab830a067a04fc5b90b65026e04b856f1a8d002600a800880df))) (q (ReplayFast.packedGroup 6 0x2601380130bae1754004801d00be34e2004c027002600b4134805b00ae006413d80710baa0b140df86550bae00740d280c701ae006c5a78a5501d600dc004831b0c0a012405a847c8037004c01680190baa187c2eb801a805b004c00e8446804f004c063801d09a5008600e81208037007469d40138042010c0138013005a00d400d85d50066001400181b700e2015c0958ad68037018c00d803300061d542ea85d702122952031c01906d2048c01980f900c606fc265866f0ce219ac02d805f0cfe35bc36587230dde150c2a0830d1bba0d2420c845900ca115c132826704be17fc070817d0e8e1d440ad87031c3616f41f74065803203e40bf80d301a212bc08c846b0cce09843a7827880c7000c0388f19000a1b941038755011100d60098033018e000c09b84d2805b009c009802d0baa00cc0018137175900b62eb80268027009c33d8027004200b41788013006901560068a20806b051434a40138086199400985d5001a332a009c69500e200d4009812d0426015c559401382f2175c038812d0426004a01ac0030286078401a80b901ed00d60388e94805b003401380210086031c001802d00aa04140328a8d006a050c618403586ce006407c807100060c2c37386ed0cda1a0c7858035037e018c0d0826301a1019603880570366017c06c806b08f501563318104805b009c01080c718de30ac2eb805f199a025406c40278042031c0138c2918da01c402b81af1559006e00d8032804f00cc02a80c700e2001404a8109005a06bc0e78299004e037202ac0c700e204ac022c1270195010e0008043196a011464040518002023a022c001000633dc2e9813719f1010e0a08001000604142ea85d7026e34ba010c18d0066031c2b081450042016c041403d807a0034020818d00660dd2020c01d086900f60c6800d006601bc65940379d0a14fc73e85a5008100660628018805b01c400181a3034209540e780fe804f08cc0da4019804e00b402f8019181100b62ea802c803701c400d800a805b00641fb8bde8033003400c80278976031c3484019803201140008bdc8043000c04d80728037074474a40198042006c08885a300e200cc00b812b003202e40e44021803600140018bcf17b600cc0db84dd02f213c200dc03900d2006c27840118a06004200dc03900d2072200cc215026a03ba00bc09501cd003600686090a46114c1048001002e0064054801b01621b741f68e2b066e031c25b807301fa041401b81b305ba010c19985e70aae3a5200dc01b0032005c00686090a46114c010802709f613fc26c843f00a201cc08281b305ba0f641a78e9480430064006860908a611d42308da306ae00cc0104027803600b400b800d0c120004234838b011603144ea83cd084636040788333004e00cc041803b80ba0362016c0010a0618fc758401b8032005c22980010e6a00cc09d4019802e00343048209019e03da00bc00d0c12148c229802d0296019401e801701621b7471586df018e006200bc00d0c1200b4032803d0296148c2298593049e00ec0638d8109b2005c3da84cd04723cf408d8577084e16d200bc017005a052c29184530b2600ec0638d8109b219f401c800d0c12019401e8639049e000400d80bb00f2022c1e685c70612109c2c3805503fa0c5432385b5044613bc6968a4919e60ff45cc40798c12148c23a8477067617ac08d826303ee088c6b44017805a052c29184530b2600343048065002e046c2668499001a18241e74017805a052c29184530b2600ec0638d8109b219f401c8017001a1824032803d0c72093c22a80a100020c24213836308ea0e5c163834b08d2171c12d86f90036198430a8055062a191c2da822303520704258805d1495015632c8700807700343048065007a052c25580190006352a016c039034a148c2298055018a10f41b5846500f202a401d802d0f1e01fa01dc1a500aa01ec03c8453018a10f4230846500720034304852301e600ec045833d0706181419d8f3f00ff047c2f6403b834a015403d807908a6031421e846108ca36044ea80390a4603cc0458383067610b42ae855b0c0a079c12a831d0076167c2f6407b80f2114c062843d1b02003430485230b261c342ca82e103f101e60008e83013214d202ac00d0002015422981a5008637b40108039020a003430480e906ae00941b185d7062201e402f8d0080f3376c0e0805f146101562eb808c8087148c000831e807716540fc40218a46114c00080c701e6008400b8d81087a1364234850908ea0cec42780430a6a3a0a016c00d0c120d5c0168677080d00b60a684c303d1006631c844480230cf42ac400d80220064008800d08a6082400080030c96352c0168033006f10ac29185910eaa0e5c747811b026100b6229864b018e00b4006850301f900b60068064803303c40194011806e00340008cd1002203a406c4011806e003400c801100b22aea00cc037001a005c063805f186d004e02b8aba801b00dc291820905a2004c006867d1a96031401680190076036200cc0191d1e07443aa80bc807700dc02a402d88a6148c0068341070a0e242f1867d018a0824000846902261394270841680270b442298e670076004c1b18da300f5004e01d82d10a46000403f83ab00f206fc02a80d90032004c0168213020101fe01d82d108a6399c39a807b804a) (q (ReplayFast.packedGroup 6 0x24000800b0006001400e812e8003002c0008053000a007400384cd04721ed410b806d1b2e025a003c00706520042003c00d00060014020800a8003000c0038001000a002c00e85d7001a2fda003c003000a0004005801d0012001c0098059007d001e0058003001e0004002801d003e001c7608276800f002c0018001000a00742648003001600140078001003a00241f180070aaa181a001c00f0002002c00b8003001a3b045ed801517c1000e002803900120e6c00c8025002e08e4266805313c2365c1fc806d0006095a00cc05f0011003e005800f00420012007c00f0009000600085171cba005e0068010801f002c00e80508003005c007801b001a001406b800b001200e40d280010046070c0158b8100b200640148026805700540054023802e003c00d8085001a001406b800b001200e40d2800119e62e1402c8035005207041b380f90045005e0068016804f03e419180238726058401587c6801f0034002800b003a11cc002827b0baa175c00d808500160074004800100b2008c01385171cba129c00780eb1a5e34f41f18a551d0a0d9c3154027800a17542eb800b003a000469780050016007400f8d3a8047001400480590036021400580010baa175c00e800f1a5e04e452a401b800a002c00e857100ba0026004801a803f001401186af0cc2069a00dc0050036007424c401b800a00e400d8c8280230044002800b003a129a008c0010016004400f80a50009007e0058005003a002424c8005001600741e780170016001402c800707c61554008801d0192004c0654015802a001200bc0050016007423940118002001c0058009000a00740088498802b18540114011803a11cc2ea85d7003a004405383e30aaa2952008c01d00ba0164007c5d50bae2d3c00980ea801702cc0024009801200040028107011e175400281070239002600680050072011c0838009055611ca004c227000a041c00485d50016003c269805701d5003e2eb801314a9002e002810709a6016c2b44009844e00140838045000a041c26980c90026016c2b84007800a00e4082801d08dd00160028033000a0024003800b0bba198c06e400b800e0014372800b06560054109800f06e2009c25282db00210056002800b000e1b9400480dd004e00540cc8134802b08cc00f820705a60222005c00b000e0014004831506363c9c15e8dd901b9002e00380050012042418a81cf002a3a5400580dd003e04d411986e9050a18a412b84ff085204ca00ac0050636001c37280090bba0b9c06e8213001e0492008c0bf097d001e03a8005002a001c03e8231056d001e0088005002a04d4004800700b2017453585d7022d00460028015026a00240338010802b001437282150426002c00a801f0bba08cc094802703360664374820705160a7c05a401584260024008c011000f001c06a8b428023016402e8a6b000f175c2f0800716410016002800100950016006801500520044002800901b2005c28885170a4a3314637837d06d200b40fe8191083e1a9c1ef83e50e36020c2a08239013d00b6004802f01b1005e006801500520044002800901b239746658cc5002e31bc1be802d03fa00be26683bc805b0da40c8846d0d4e1c6c2f88542802f004400681af155e0ac403a80571855005600480d9077a004402a80170022332c008801705c500460088ec10009004600a80830012036401d83df002200b4511801300b22aca016c005002a020c26681fd04721ed400480d906ce00dc02c8ab3043633641d680310a75004600a8083000a13340fe800901b2016400880230d5e1cfc02f802d042604fc03a802e805b00b415940118012036400a8083000a13340fe836500b200442718213002627d45078dad04d2287a008c4cd001203641d780110436138a01dc01501060014266800901b2016402f803b1cf200f40c6802d01ed00f600480d9075a00f454d8215009d00f6109821b18ed00ee00480d91566004c10d8a23015a336200ac009007500461d6804f00262892002c00500ea03da002c011002a1494004800501b1005600481448023000409d400980120042001c003002900de0018090806b000c06140238006008a016c003010d00ae001810a804f000c6e3401980060de200bc0030055004e00187068023000c0c580f6801300cc087801100ee004409580b90026089c0048570802700cc0428103002d0026001803300161b9400440118a4a00ca004c01f1b8e04d411981990422081c3748089050a12d431483f5018100161cd8025035e04fa001c0270026041c0048001011e00b40048013004e00e4082803d055628e40638c450032016c59485c31a0a069406b80710a26000c002833f006e091420183c100220e340c480de802301c400981a5004e00dc083801901ae1aa403085510a960042002c02d0012031c02b8c44800701c40138513002600b400480c7188a00e4082805b165200f42e18d050af2004c01c801901ae000c2a6854b03ca018408f82d48007009c00c80d7018e09141ef80b70026001400183510c820132016c0130072041401e8009004e041c063801901ae0014141845b01261aac1ae85d30ae228ec02b8ac9048a0f7c14a809d1381009e00480130072031c012802700be320a013c0130072031c012801d00be1262004c0130012006e01c80f50101) (ReplayFast.packedGroup 0 0x4805d01de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23863 : (runProg 6 (evenMask 217) (s23863,get4 s23863 0) p23863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h69 h74 h85 h89 h105 h117 h122 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s23863 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5072,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1113,Z6778,Z1113,Z1113⟩,⟨Z2017,(R Z7368 u123 123),Z2017,Z2017⟩,(R Z3078 u58 58)⟩,⟨⟨(R Z297 u69 69),Z5302,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1377,Z6924,Z1377,Z1377⟩,⟨(R u112 Z2285 112),(R Z7513 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3418⟩,⟨⟨Z590,Z6064,Z590,Z590⟩,⟨(R u96 Z1607 96),Z7074,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2476 112),(R (R Z7710 u89 89) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3677⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6342 u123 123),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1854,(R (R Z7239 u74 74) u89 89),Z1854,Z1854⟩,Z2780,Z4774⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5134,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1147,Z6808,Z1147,Z1147⟩,⟨(R u48 Z2050 48),Z7406,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨(R Z348 u69 69),Z5511,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1450 96),Z6951,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2341,Z7541,Z2341,Z2341⟩,Z3462⟩,⟨⟨(R u5 Z633 5),Z6134,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1652 96),(R Z7120 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2555 113),(R Z7768 u123 123),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3795⟩,⟨⟨(R Z933 u81 81),Z6418,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7266 u74 74),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2821,Z4866⟩⟩,⟨⟨⟨Z182,Z5186,Z182,Z182⟩,⟨Z1199,Z6844,Z1199,Z1199⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),(R Z7439 u89 89),(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,Z3228⟩,⟨⟨Z405,Z5743,Z405,Z405⟩,⟨(R u32 Z1521 32),(R Z6984 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2387 112),(R Z7587 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3533⟩,⟨⟨Z678,(R Z6194 u74 74),Z678,Z678⟩,⟨(R Z1762 u97 97),(R Z7150 u123 123),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R (R Z2651 u50 50) u51 51),Z3831⟩,⟨⟨Z992,(R Z6532 u89 89),Z992,Z992⟩,⟨Z1954,(R Z7309 u89 89),Z1954,Z1954⟩,Z2865,Z4932⟩⟩,⟨⟨⟨Z247,Z5253,Z247,Z247⟩,⟨(R (R Z1275 u9 9) u17 17),Z6891,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u105 Z2219 105),(R Z7477 u123 123),(R u105 Z2219 105),(R u105 Z2219 105)⟩,Z3328⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5990,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),(R Z7045 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2432 112),(R Z7632 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3619⟩,⟨⟨Z739,Z6270,Z739,Z739⟩,⟨(R Z1817 u97 97),(R Z7194 u74 74),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2680,Z3878⟩,⟨⟨Z1031,(R Z6712 u123 123),Z1031,Z1031⟩,⟨Z1983,(R Z7347 u89 89),Z1983,Z1983⟩,(R u122 Z2990 122),Z5043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5083,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1121,Z6788,Z1121,Z1121⟩,⟨Z2022,(R Z7375 u123 123),Z2022,Z2022⟩,Z3105⟩,⟨⟨(R u5 Z303 5),Z5306,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R (R Z1408 u89 89) u123 123),Z6931,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨Z2315,(R Z7518 u89 89),Z2315,Z2315⟩,Z3428⟩,⟨⟨(R Z612 u74 74),Z6082,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1629 32),Z7082,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2481 112),(R (R Z7725 u89 89) u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3715⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6358 u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1859,(R (R Z7244 u74 74) u89 89),Z1859,Z1859⟩,(R Z2784 u117 117),Z4787⟩⟩,⟨⟨⟨Z141,Z5145,Z141,Z141⟩,⟨(R u85 Z1175 85),(R Z6816 u123 123),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2065 112),(R Z7412 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3180 u58 58)⟩,⟨⟨Z353,Z5604,Z353,Z353⟩,⟨(R u96 Z1457 96),(R Z6957 u123 123),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2351 48),Z7553,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3491⟩,⟨⟨Z654,Z6146,Z654,Z654⟩,⟨Z1712,(R (R Z7126 u89 89) u123 123),Z1712,Z1712⟩,⟨(R u113 Z2602 113),Z7782,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3813⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6442 u123 123),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z7282 u74 74),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z2831,Z4908⟩⟩,⟨⟨⟨Z188,Z5200,Z188,Z188⟩,⟨(R u32 Z1218 32),Z6850,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2159 u41 41) u58 58),Z7445,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,Z3261⟩,⟨⟨Z471,Z5861,Z471,Z471⟩,⟨(R u32 Z1531 32),(R Z6991 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2403 48),Z7593,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3555⟩,⟨⟨Z693,(R Z6214 u74 74),Z693,Z693⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7165 u123 123),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2662,Z3859⟩,⟨⟨Z1004,Z6570,Z1004,Z1004⟩,⟨Z1959,Z7316,Z1959,Z1959⟩,Z2887,Z4943⟩⟩,⟨⟨⟨Z263,Z5264,Z263,Z263⟩,⟨Z1315,(R Z6899 u123 123),Z1315,Z1315⟩,⟨(R Z2240 u123 123),Z7485,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3339⟩,⟨⟨Z550,Z6014,Z550,Z550⟩,⟨(R u32 Z1575 32),(R Z7057 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2436 112),(R Z7692 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3635⟩,⟨⟨Z748,(R Z6286 u123 123),Z748,Z748⟩,⟨Z1828,(R (R Z7200 u74 74) u123 123),Z1828,Z1828⟩,Z2750,Z3883⟩,⟨⟨Z1037,Z6740,Z1037,Z1037⟩,⟨Z1993,(R Z7352 u89 89),Z1993,Z1993⟩,(R u122 (R Z2994 u121 121) 122),Z5059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5115,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1126 85),(R Z6795 u89 89),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2026,Z7394,Z2026,Z2026⟩,(R u57 Z3112 57)⟩,⟨⟨Z310,Z5357,Z310,Z310⟩,⟨(R (R Z1412 u89 89) u123 123),Z6936,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨Z2329,Z7525,Z2329,Z2329⟩,Z3437⟩,⟨⟨Z618,(R Z6102 u74 74),Z618,Z618⟩,⟨(R u32 Z1642 32),Z7089,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2506 113),(R (R Z7732 u89 89) u123 123),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3759⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6378,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1866,(R Z7252 u74 74),Z1866,Z1866⟩,Z2796,Z4828⟩⟩,⟨⟨⟨Z161,Z5153,Z161,Z161⟩,⟨(R u85 Z1185 85),(R Z6831 u89 89),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2073 112),Z7418,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u122 Z3189 122)⟩,⟨⟨Z377,Z5694,Z377,Z377⟩,⟨Z1482,Z6963,Z1482,Z1482⟩,⟨(R u48 Z2363 48),(R Z7566 u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3498⟩,⟨⟨Z663,Z6166,Z663,Z663⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7131,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2614 113),Z7803,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3820⟩,⟨⟨Z969,(R Z6502 u89 89),Z969,Z969⟩,⟨Z1934,Z7294,Z1934,Z1934⟩,(R Z2835 u117 117),Z4915⟩⟩,⟨⟨⟨Z192,Z5225,Z192,Z192⟩,⟨(R u96 Z1235 96),(R Z6872 u123 123),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u122 (R u105 Z2168 105) 122),Z7452,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5954,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1546 96),Z7010,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2407 48),Z7604,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3566⟩,⟨⟨(R Z718 u74 74),Z6238,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1797,(R Z7173 u74 74),Z1797,Z1797⟩,Z2671,Z3864⟩,⟨⟨Z1018,Z6614,Z1018,Z1018⟩,⟨Z1969,Z7323,Z1969,Z1969⟩,Z2892,Z4981⟩⟩,⟨⟨⟨Z288,Z5269,Z288,Z288⟩,⟨(R u122 Z1348 122),(R Z6907 u74 74),(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2261 48),Z7492,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3357⟩,⟨⟨Z560,(R Z6034 u74 74),Z560,Z560⟩,⟨(R u32 Z1582 32),Z7063,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2458 48),(R Z7697 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3644⟩,⟨⟨Z768,(R Z6306 u89 89),Z768,Z768⟩,⟨Z1845,(R (R Z7216 u74 74) u89 89),Z1845,Z1845⟩,(R (R Z2759 u50 50) u53 53),Z4745⟩,⟨⟨Z1041,Z6747,Z1041,Z1041⟩,⟨Z2004,Z7357,Z2004,Z2004⟩,(R u57 Z3002 57),Z5064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5123,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1130 85),Z6802,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u48 Z2038 48),Z7401,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3147⟩,⟨⟨Z336,Z5375,Z336,Z336⟩,⟨(R u96 Z1440 96),Z6945,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2335,Z7530,Z2335,Z2335⟩,Z3454⟩,⟨⟨(R u5 Z626 5),Z6118,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u96 Z1646 96),(R Z7105 u123 123),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2551 113),(R Z7757 u123 123),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3763⟩,⟨⟨Z921,Z6398,Z921,Z921⟩,⟨Z1870,(R Z7259 u74 74),Z1870,Z1870⟩,(R (R Z2813 u51 51) u53 53),Z4861⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5178,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1190 85),(R (R Z6837 u89 89) u123 123),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u105 Z2122 105),(R Z7434 u89 89),(R u105 Z2122 105),(R u105 Z2122 105)⟩,(R u122 Z3202 122)⟩,⟨⟨Z385,Z5716,Z385,Z385⟩,⟨(R u85 Z1507 85),(R Z6969 u123 123),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2377 112),(R Z7582 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3505⟩,⟨⟨(R Z669 u69 69),(R Z6180 u74 74),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1756,(R Z7143 u123 123),Z1756,Z1756⟩,⟨Z2645,(R Z7817 u123 123),Z2645,Z2645⟩,Z3825⟩,⟨⟨(R Z985 u81 81),(R Z6518 u89 89),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1948,Z7299,Z1948,Z1948⟩,Z2840,Z4925⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5237,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u96 Z1242 96),Z6886,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2207,Z7463,Z2207,Z2207⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z518,Z5970,Z518,Z518⟩,⟨(R u96 Z1556 96),Z7026,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2428 112),Z7618,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3615⟩,⟨⟨Z735,Z6258,Z735,Z735⟩,⟨Z1809,(R Z7189 u74 74),Z1809,Z1809⟩,Z2675,Z3874⟩,⟨⟨Z1024,(R Z6666 u123 123),Z1024,Z1024⟩,⟨Z1974,(R Z7330 u123 123),Z1974,Z1974⟩,(R u122 Z2984 122),Z5007⟩⟩,⟨⟨⟨Z293,Z5288,Z293,Z293⟩,⟨Z1363,Z6917,Z1363,Z1363⟩,⟨(R u112 Z2275 112),Z7497,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3397⟩,⟨⟨Z567,Z6048,Z567,Z567⟩,⟨(R u96 Z1602 96),Z7069,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2471 48),(R Z7704 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3651⟩,⟨⟨Z775,Z6318,Z775,Z775⟩,⟨Z1850,(R Z7222 u74 74),Z1850,Z1850⟩,Z2776,Z4758⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z6759 u74 74),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2013,Z7362,Z2013,Z2013⟩,(R u57 Z3012 57),Z5068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5077,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z6782 u89 89),Z1114,Z1114⟩,⟨Z2018,Z7369,Z2018,Z2018⟩,(R u122 Z3092 122)⟩,⟨⟨(R Z298 u69 69),Z5303,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1380,Z6926,Z1380,Z1380⟩,⟨(R u112 Z2286 112),(R Z7514 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3420⟩,⟨⟨Z591,Z6066,Z591,Z591⟩,⟨(R u96 Z1608 96),Z7076,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2477 112),(R Z7711 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3680⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6344 u123 123),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1856,(R (R Z7240 u74 74) u89 89),Z1856,Z1856⟩,(R Z2781 u117 117),Z4778⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5141,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,Z6812,Z1148,Z1148⟩,⟨(R u112 Z2058 112),Z7407,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨(R Z349 u69 69),Z5537,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1451 96),Z6953,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2345,(R Z7544 u123 123),Z2345,Z2345⟩,Z3463⟩,⟨⟨Z634,Z6137,Z634,Z634⟩,⟨(R u96 Z1653 96),(R Z7122 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u122 (R u113 Z2556 113) 122),Z7770,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,Z3799⟩,⟨⟨(R Z934 u81 81),Z6426,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7267 u74 74),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2822,Z4867⟩⟩,⟨⟨⟨Z183,Z5196,Z183,Z183⟩,⟨(R u32 Z1209 32),(R Z6846 u123 123),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2136,(R Z7440 u89 89),Z2136,Z2136⟩,Z3234⟩,⟨⟨(R u65 Z443 65),Z5744,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1522 32),(R Z6986 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2388 112),Z7589,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3534⟩,⟨⟨Z679,(R Z6198 u74 74),Z679,Z679⟩,⟨(R Z1763 u97 97),Z7151,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R (R Z2652 u50 50) u51 51),Z3832⟩,⟨⟨Z993,Z6538,Z993,Z993⟩,⟨Z1955,Z7311,Z1955,Z1955⟩,Z2866,Z4939⟩⟩,⟨⟨⟨(R u5 Z249 5),Z5258,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1307,Z6893,Z1307,Z1307⟩,⟨(R u105 Z2226 105),Z7478,(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3333⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5994,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),(R (R Z7051 u74 74) u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2433 112),(R Z7688 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3620⟩,⟨⟨Z740,Z6272,Z740,Z740⟩,⟨Z1818,(R Z7196 u74 74),Z1818,Z1818⟩,Z2734,Z3879⟩,⟨⟨Z1034,(R Z6720 u89 89),Z1034,Z1034⟩,⟨Z1989,(R Z7348 u89 89),Z1989,Z1989⟩,(R u122 Z2991 122),Z5046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5097,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1122 85),(R Z6791 u123 123),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2023,(R Z7386 u123 123),Z2023,Z2023⟩,(R u57 Z3106 57)⟩,⟨⟨(R u5 Z304 5),Z5342,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R (R Z1409 u89 89) u123 123),Z6932,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u105 Z2326 105),(R (R Z7520 u89 89) u123 123),(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3430⟩,⟨⟨(R Z613 u74 74),Z6086,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1632 32),(R Z7084 u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2483 112),(R Z7726 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3716⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6362,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1860,(R (R (R Z7246 u74 74) u89 89) u123 123),Z1860,Z1860⟩,(R Z2785 u117 117),Z4789⟩⟩,⟨⟨⟨Z158,Z5146,Z158,Z158⟩,⟨(R u85 Z1177 85),Z6817,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2067 112),Z7413,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3181 u58 58)⟩,⟨⟨Z354,Z5643,Z354,Z354⟩,⟨(R u96 Z1458 96),Z6958,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2352 48),(R Z7555 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3493⟩,⟨⟨Z656,Z6154,Z656,Z656⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7127 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2604 113),Z7783,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3816⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6446,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1924,(R (R Z7288 u74 74) u123 123),Z1924,Z1924⟩,Z2832,Z4909⟩⟩,⟨⟨⟨Z189,Z5203,Z189,Z189⟩,⟨(R u32 Z1221 32),Z6857,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u105 Z2164 105),Z7447,(R u105 Z2164 105),(R u105 Z2164 105)⟩,(R Z3262 u123 123)⟩,⟨⟨Z472,Z5875,Z472,Z472⟩,⟨(R u32 Z1533 32),Z6993,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2404 48),(R Z7595 u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3559⟩,⟨⟨Z695,(R (R Z6226 u74 74) u123 123),Z695,Z695⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7168 u123 123),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2663,Z3860⟩,⟨⟨Z1005,Z6578,Z1005,Z1005⟩,⟨Z1960,(R Z7318 u123 123),Z1960,Z1960⟩,Z2888,Z4946⟩⟩,⟨⟨⟨Z284,Z5265,Z284,Z284⟩,⟨Z1321,Z6900,Z1321,Z1321⟩,⟨(R u48 Z2254 48),(R Z7488 u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3351⟩,⟨⟨Z551,(R Z6022 u123 123),Z551,Z551⟩,⟨(R u32 Z1576 32),Z7058,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2437 112),(R Z7693 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3639⟩,⟨⟨Z749,Z6290,Z749,Z749⟩,⟨Z1830,(R Z7201 u74 74),Z1830,Z1830⟩,(R (R Z2755 u50 50) u53 53),Z3886⟩,⟨⟨Z1038,Z6742,Z1038,Z1038⟩,⟨Z1996,Z7353,Z1996,Z1996⟩,(R u122 (R Z2996 u121 121) 122),Z5060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5116,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1127 85),Z6796,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2027,(R Z7397 u123 123),Z2027,Z2027⟩,Z3115⟩,⟨⟨(R u5 Z314 5),Z5365,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u32 Z1425 32),Z6938,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2332 105),Z7526,(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3439⟩,⟨⟨(R u5 Z620 5),Z6106,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1643 96),(R Z7093 u123 123),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R Z7739 u123 123),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,Z3760⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6382,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1867,(R Z7253 u74 74),Z1867,Z1867⟩,Z2797,Z4839⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5160,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1186 85),(R Z6833 u89 89),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2074 112),Z7419,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u122 Z3190 122)⟩,⟨⟨Z378,Z5697,Z378,Z378⟩,⟨Z1485,Z6965,Z1485,Z1485⟩,⟨(R u48 Z2364 48),(R Z7578 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3500⟩,⟨⟨(R Z665 u69 69),(R Z6170 u74 74),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1749,(R Z7135 u123 123),Z1749,Z1749⟩,⟨(R u113 Z2617 113),(R Z7806 u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3821⟩,⟨⟨Z980,(R Z6504 u89 89),Z980,Z980⟩,⟨Z1936,(R Z7296 u89 89),Z1936,Z1936⟩,(R Z2836 u117 117),Z4916⟩⟩,⟨⟨⟨Z193,Z5230,Z193,Z193⟩,⟨(R u96 Z1236 96),Z6873,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u122 (R u105 Z2170 105) 122),Z7455,(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5958,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1547 96),(R Z7014 u123 123),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2408 48),Z7606,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3569⟩,⟨⟨(R Z720 u74 74),Z6242,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1799,(R Z7179 u74 74),Z1799,Z1799⟩,Z2672,Z3866⟩,⟨⟨Z1019,(R Z6622 u123 123),Z1019,Z1019⟩,⟨Z1971,Z7326,Z1971,Z1971⟩,(R u57 (R u49 Z2904 49) 57),Z4985⟩⟩,⟨⟨⟨Z289,Z5272,Z289,Z289⟩,⟨(R u122 Z1351 122),(R Z6909 u74 74),(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2269 112),Z7493,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3359⟩,⟨⟨Z562,Z6038,Z562,Z562⟩,⟨(R u96 Z1599 96),(R Z7066 u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2461 48),(R Z7699 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3645⟩,⟨⟨Z771,(R Z6308 u89 89),Z771,Z771⟩,⟨Z1846,(R Z7217 u74 74),Z1846,Z1846⟩,Z2773,Z4751⟩,⟨⟨(R u85 Z1070 85),(R Z6749 u74 74),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2006,Z7358,Z2006,Z2006⟩,(R u57 Z3003 57),Z5065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5128,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1131 85),(R Z6804 u123 123),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u48 Z2039 48),Z7402,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z343,Z5377,Z343,Z343⟩,⟨(R u96 Z1444 96),Z6946,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2338 105),Z7531,(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3455⟩,⟨⟨(R u5 Z627 5),(R Z6126 u89 89),(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1648 96),Z7106,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2552 113),Z7758,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3764⟩,⟨⟨Z926,(R Z6406 u89 89),Z926,Z926⟩,⟨Z1871,(R Z7260 u74 74),Z1871,Z1871⟩,Z2818,Z4862⟩⟩,⟨⟨⟨Z178,Z5183,Z178,Z178⟩,⟨Z1191,(R Z6838 u89 89),Z1191,Z1191⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z7435 u89 89),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,Z3208⟩,⟨⟨Z386,Z5720,Z386,Z386⟩,⟨(R u85 Z1512 85),Z6970,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2378 112),(R Z7583 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3506⟩,⟨⟨(R Z670 u69 69),(R Z6182 u74 74),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1759 u97 97),Z7146,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2646,(R Z7842 u123 123),Z2646,Z2646⟩,Z3827⟩,⟨⟨(R Z986 u81 81),(R (R Z6526 u89 89) u123 123),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1950,Z7301,Z1950,Z1950⟩,Z2841,Z4926⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5241,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u96 Z1244 96),Z6887,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2209,Z7464,Z2209,Z2209⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z519,Z5974,Z519,Z519⟩,⟨(R u96 Z1557 96),(R Z7036 u123 123),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2429 112),(R Z7621 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3616⟩,⟨⟨Z736,Z6261,Z736,Z736⟩,⟨(R Z1813 u97 97),(R (R Z7191 u74 74) u89 89),(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2677,Z3875⟩,⟨⟨Z1025,Z6686,Z1025,Z1025⟩,⟨Z1975,(R Z7343 u89 89),Z1975,Z1975⟩,(R u122 Z2985 122),Z5012⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5293,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1374,Z6919,Z1374,Z1374⟩,⟨(R u112 Z2279 112),(R Z7499 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3399⟩,⟨⟨Z568,Z6050,Z568,Z568⟩,⟨(R u96 Z1603 96),(R Z7071 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2472 112),(R Z7706 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3663⟩,⟨⟨Z777,Z6326,Z777,Z777⟩,⟨Z1851,(R Z7223 u74 74),Z1851,Z1851⟩,Z2777,Z4763⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z6763 u74 74),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2014,Z7364,Z2014,Z2014⟩,(R u57 Z3015 57),Z5069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5078,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1116 u21 21),Z6785,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2019,Z7371,Z2019,Z2019⟩,(R u122 Z3093 122)⟩,⟨⟨Z300,Z5304,Z300,Z300⟩,⟨Z1394,Z6927,Z1394,Z1394⟩,⟨(R u112 Z2287 112),(R Z7516 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3422⟩,⟨⟨Z599,Z6070,Z599,Z599⟩,⟨(R u32 Z1627 32),Z7077,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2478 112),(R (R Z7721 u89 89) u123 123),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3708⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6346,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1857,(R (R Z7242 u74 74) u89 89),Z1857,Z1857⟩,(R Z2782 u117 117),Z4779⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5143,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,Z6813,Z1167,Z1167⟩,⟨(R u112 Z2061 112),(R Z7409 u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3158⟩,⟨⟨(R Z350 u69 69),Z5592,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1452 96),Z6954,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2349 48),Z7545,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3488⟩,⟨⟨(R u5 Z638 5),Z6138,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1655 96),(R Z7123 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u122 (R u113 Z2557 113) 122),Z7771,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,Z3800⟩,⟨⟨Z936,Z6430,Z936,Z936⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z7270 u74 74) u123 123),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z2823,Z4904⟩⟩,⟨⟨⟨Z184,Z5197,Z184,Z184⟩,⟨(R u32 Z1212 32),Z6847,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2151,(R (R Z7442 u89 89) u123 123),Z2151,Z2151⟩,Z3235⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z5745,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u32 Z1523 32),(R Z6987 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2389 112),Z7591,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3536⟩,⟨⟨Z680,(R Z6202 u74 74),Z680,Z680⟩,⟨Z1765,(R Z7161 u123 123),Z1765,Z1765⟩,Z2659,Z3854⟩,⟨⟨Z999,Z6546,Z999,Z999⟩,⟨Z1956,Z7314,Z1956,Z1956⟩,Z2867,Z4940⟩⟩,⟨⟨⟨Z261,Z5261,Z261,Z261⟩,⟨Z1310,Z6895,Z1310,Z1310⟩,⟨(R u105 Z2228 105),(R Z7481 u123 123),(R u105 Z2228 105),(R u105 Z2228 105)⟩,Z3335⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5998,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),(R Z7052 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2434 112),(R Z7689 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3632⟩,⟨⟨Z741,Z6274,Z741,Z741⟩,⟨Z1821,(R Z7197 u74 74),Z1821,Z1821⟩,Z2748,Z3880⟩,⟨⟨Z1035,(R Z6729 u123 123),Z1035,Z1035⟩,⟨Z1990,(R Z7349 u89 89),Z1990,Z1990⟩,(R u122 Z2992 122),Z5057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5105,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1124 85),Z6792,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2024,Z7387,Z2024,Z2024⟩,Z3108⟩,⟨⟨Z308,Z5353,Z308,Z308⟩,⟨(R (R Z1410 u89 89) u123 123),Z6933,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R u105 Z2327 105),(R Z7521 u89 89),(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3433⟩,⟨⟨(R Z614 u74 74),(R Z6094 u123 123),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1633 32),Z7085,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2485 112),(R (R Z7728 u89 89) u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3756⟩,⟨⟨Z883,Z6366,Z883,Z883⟩,⟨Z1864,(R (R Z7247 u74 74) u89 89),Z1864,Z1864⟩,Z2787,Z4790⟩⟩,⟨⟨⟨Z159,Z5147,Z159,Z159⟩,⟨(R u85 Z1178 85),(R Z6829 u89 89),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u112 Z2070 112),Z7415,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3182⟩,⟨⟨Z366,Z5658,Z366,Z366⟩,⟨Z1466,(R Z6960 u89 89),Z1466,Z1466⟩,⟨(R u48 Z2360 48),Z7556,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3495⟩,⟨⟨Z657,Z6155,Z657,Z657⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7128,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2605 113),(R Z7785 u123 123),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3817⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6494 u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1930,(R (R Z7292 u74 74) u123 123),Z1930,Z1930⟩,Z2833,Z4910⟩⟩,⟨⟨⟨Z190,Z5211,Z190,Z190⟩,⟨(R u96 Z1229 96),(R Z6861 u123 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u122 (R u105 Z2165 105) 122),Z7448,(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z475,Z5879,Z475,Z475⟩,⟨(R u32 Z1534 32),Z6995,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2405 48),Z7596,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3560⟩,⟨⟨Z697,(R Z6230 u74 74),Z697,Z697⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7169,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2664,Z3861⟩,⟨⟨Z1016,(R Z6594 u123 123),Z1016,Z1016⟩,⟨Z1962,Z7319,Z1962,Z1962⟩,Z2890,Z4956⟩⟩,⟨⟨⟨Z285,Z5266,Z285,Z285⟩,⟨(R Z1330 u58 58),(R Z6902 u74 74),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u48 Z2255 48),(R Z7490 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3352⟩,⟨⟨Z556,Z6026,Z556,Z556⟩,⟨(R u32 Z1578 32),Z7059,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2456 48),(R (R Z7695 u89 89) u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3641⟩,⟨⟨Z761,Z6294,Z761,Z761⟩,⟨Z1832,(R (R Z7204 u74 74) u89 89),Z1832,Z1832⟩,(R (R Z2756 u50 50) u53 53),Z4738⟩,⟨⟨Z1039,Z6744,Z1039,Z1039⟩,⟨Z1997,Z7354,Z1997,Z1997⟩,(R u122 (R Z2997 u121 121) 122),Z5062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5117,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1128 85),Z6800,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2028,Z7398,Z2028,Z2028⟩,Z3121⟩,⟨⟨(R u5 Z315 5),Z5368,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u32 Z1430 32),Z6940,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2333 105),Z7527,(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3451⟩,⟨⟨Z621,Z6110,Z621,Z621⟩,⟨(R u96 Z1644 96),Z7094,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2549 113),Z7742,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3761⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6386,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1868,(R (R Z7255 u74 74) u123 123),Z1868,Z1868⟩,(R (R Z2808 u51 51) u53 53),Z4843⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5167,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u85 Z1187 85),(R Z6834 u89 89),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u105 Z2110 105),(R Z7421 u123 123),(R u105 Z2110 105),(R u105 Z2110 105)⟩,(R u122 Z3191 122)⟩,⟨⟨Z379,Z5709,Z379,Z379⟩,⟨(R u85 Z1501 85),Z6966,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2375 112),(R Z7579 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3501⟩,⟨⟨(R Z666 u69 69),(R Z6174 u74 74),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1750,Z7137,Z1750,Z1750⟩,⟨(R Z2626 u123 123),(R Z7810 u123 123),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3823⟩,⟨⟨(R Z983 u81 81),(R Z6510 u89 89),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1941,Z7297,Z1941,Z1941⟩,(R Z2837 u117 117),Z4921⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5235,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u96 Z1238 96),(R Z6883 u123 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2189,(R Z7459 u123 123),Z2189,Z2189⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z5962 u74 74),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1548 96),Z7015,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2410 48),Z7607,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3613⟩,⟨⟨(R Z723 u74 74),(R Z6250 u89 89),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1801,(R Z7180 u74 74),Z1801,Z1801⟩,Z2673,Z3868⟩,⟨⟨Z1021,(R Z6624 u123 123),Z1021,Z1021⟩,⟨Z1972,Z7327,Z1972,Z1972⟩,(R u57 (R u49 Z2908 49) 57),Z4992⟩⟩,⟨⟨⟨Z290,Z5280,Z290,Z290⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6911 u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2273 112),Z7495,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3394⟩,⟨⟨Z564,Z6042,Z564,Z564⟩,⟨(R u96 Z1600 96),Z7067,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2462 48),(R Z7701 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3647⟩,⟨⟨Z772,Z6310,Z772,Z772⟩,⟨Z1847,(R Z7219 u74 74),Z1847,Z1847⟩,Z2774,Z4756⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z6751 u74 74),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2007,(R Z7360 u123 123),Z2007,Z2007⟩,Z3005,Z5066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z5129,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1133,Z6805,Z1133,Z1133⟩,⟨(R u48 Z2045 48),Z7403,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z346,Z5378,Z346,Z346⟩,⟨(R u96 Z1445 96),(R Z6948 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2339 105),(R Z7537 u123 123),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3456⟩,⟨⟨Z628,Z6130,Z628,Z628⟩,⟨(R u96 Z1649 96),(R Z7118 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z7761 u123 123),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,Z3793⟩,⟨⟨(R Z931 u81 81),Z6410,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7261 u74 74),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z2819,Z4863⟩⟩,⟨⟨⟨Z179,Z5184,Z179,Z179⟩,⟨Z1193,Z6842,Z1193,Z1193⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),(R Z7436 u89 89),(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,Z3211⟩,⟨⟨Z403,Z5727,Z403,Z403⟩,⟨(R Z1515 u89 89),(R Z6982 u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2385 112),(R Z7584 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3528⟩,⟨⟨Z676,(R Z6184 u74 74),Z676,Z676⟩,⟨(R Z1760 u97 97),Z7147,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7848 u123 123),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3829⟩,⟨⟨(R Z988 u81 81),(R (R Z6528 u89 89) u123 123),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1951,Z7302,Z1951,Z1951⟩,Z2847,Z4927⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5242,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1245 96),Z6888,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2212 u41 41),(R Z7466 u123 123),(R Z2212 u41 41),(R Z2212 u41 41)⟩,Z3318⟩,⟨⟨Z522,Z5978,Z522,Z522⟩,⟨(R u96 Z1558 96),(R Z7038 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2430 112),(R Z7625 u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3617⟩,⟨⟨Z737,Z6262,Z737,Z737⟩,⟨(R Z1814 u97 97),(R Z7192 u74 74),(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2678,Z3876⟩,⟨⟨Z1027,(R Z6694 u123 123),Z1027,Z1027⟩,⟨Z1976,(R Z7344 u89 89),Z1976,Z1976⟩,(R u122 Z2988 122),Z5014⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5298,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1375,(R Z6921 u89 89),Z1375,Z1375⟩,⟨(R u112 Z2280 112),Z7500,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3413⟩,⟨⟨Z573,(R Z6058 u89 89),Z573,Z573⟩,⟨(R u96 Z1604 96),Z7072,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2473 112),(R Z7707 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3668⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6330,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1852,(R (R Z7225 u74 74) u123 123),Z1852,Z1852⟩,Z2778,Z4772⟩,⟨⟨Z1095,(R Z6768 u89 89),Z1095,Z1095⟩,⟨Z2015,Z7365,Z2015,Z2015⟩,Z3052,Z5070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z5080,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z1119 u21 21),Z6787,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2021,Z7372,Z2021,Z2021⟩,(R Z3103 u123 123)⟩,⟨⟨(R u5 Z302 5),Z5305,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R Z1407 u89 89),(R Z6930 u123 123),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2295,(R Z7517 u89 89),Z2295,Z2295⟩,Z3427⟩,⟨⟨Z611,Z6078,Z611,Z611⟩,⟨(R u32 Z1628 32),(R Z7080 u123 123),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2480 112),(R Z7722 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3710⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6350,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1858,(R (R Z7243 u74 74) u89 89),Z1858,Z1858⟩,(R Z2783 u117 117),Z4786⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5144,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1173,Z6814,Z1173,Z1173⟩,⟨(R u112 Z2064 112),Z7410,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3179 u58 58)⟩,⟨⟨(R Z352 u69 69),Z5603,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1456 96),Z6955,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2350 48),Z7552,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3489⟩,⟨⟨Z651,Z6139,Z651,Z651⟩,⟨(R u96 Z1658 96),(R Z7124 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2558 113),(R Z7774 u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3810⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6434,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7271 u74 74),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z2830,Z4905⟩⟩,⟨⟨⟨Z185,Z5198,Z185,Z185⟩,⟨(R u32 Z1215 32),Z6848,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2154,(R Z7443 u89 89),Z2154,Z2154⟩,(R Z3260 u123 123)⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z5746,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u32 Z1530 32),(R (R Z6990 u89 89) u123 123),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2390 112),Z7592,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3553⟩,⟨⟨Z692,(R Z6210 u74 74),Z692,Z692⟩,⟨(R (R Z1787 u3 3) u33 33),Z7162,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2660,Z3858⟩,⟨⟨Z1001,(R Z6562 u123 123),Z1001,Z1001⟩,⟨Z1957,Z7315,Z1957,Z1957⟩,Z2869,Z4942⟩⟩,⟨⟨⟨Z262,Z5263,Z262,Z262⟩,⟨Z1313,Z6897,Z1313,Z1313⟩,⟨(R u105 Z2230 105),(R Z7484 u123 123),(R u105 Z2230 105),(R u105 Z2230 105)⟩,Z3337⟩,⟨⟨Z542,Z6006,Z542,Z542⟩,⟨(R u32 Z1574 32),Z7053,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2435 112),(R Z7691 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3633⟩,⟨⟨Z747,Z6278,Z747,Z747⟩,⟨Z1822,(R Z7198 u74 74),Z1822,Z1822⟩,Z2749,Z3881⟩,⟨⟨Z1036,Z6730,Z1036,Z1036⟩,⟨Z1992,(R (R Z7351 u89 89) u123 123),Z1992,Z1992⟩,(R u122 (R Z2993 u121 121) 122),Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5110,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1125 85),Z6793,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2025,(R Z7393 u123 123),Z2025,Z2025⟩,Z3109⟩,⟨⟨Z309,Z5355,Z309,Z309⟩,⟨(R Z1411 u123 123),(R Z6935 u89 89),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u105 Z2328 105),Z7523,(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3434⟩,⟨⟨(R Z617 u74 74),Z6098,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1638 32),Z7086,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2487 112),(R Z7729 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3758⟩,⟨⟨Z894,Z6370,Z894,Z894⟩,⟨Z1865,(R Z7251 u74 74),Z1865,Z1865⟩,Z2795,Z4816⟩⟩,⟨⟨⟨Z160,Z5152,Z160,Z160⟩,⟨Z1180,(R Z6830 u89 89),Z1180,Z1180⟩,⟨(R u112 Z2071 112),Z7417,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3184 u58 58)⟩,⟨⟨Z374,Z5676,Z374,Z374⟩,⟨Z1472,Z6961,Z1472,Z1472⟩,⟨(R u48 Z2361 48),(R Z7559 u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3496⟩,⟨⟨Z660,(R Z6162 u123 123),Z660,Z660⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7129,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2613 113),(R Z7796 u123 123),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3818⟩,⟨⟨Z967,(R Z6498 u89 89),Z967,Z967⟩,⟨Z1931,Z7293,Z1931,Z1931⟩,(R Z2834 u117 117),Z4911⟩⟩,⟨⟨⟨Z191,Z5217,Z191,Z191⟩,⟨(R u96 Z1232 96),Z6862,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u105 Z2167 105),(R Z7451 u123 123),(R u105 Z2167 105),(R u105 Z2167 105)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z478,(R Z5887 u74 74),Z478,Z478⟩,⟨(R u32 Z1535 32),(R Z6999 u123 123),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2406 48),(R Z7603 u123 123),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3561⟩,⟨⟨Z706,Z6234,Z706,Z706⟩,⟨Z1796,(R Z7172 u123 123),Z1796,Z1796⟩,Z2670,Z3863⟩,⟨⟨Z1017,Z6606,Z1017,Z1017⟩,⟨Z1968,(R Z7321 u89 89),Z1968,Z1968⟩,Z2891,Z4979⟩⟩,⟨⟨⟨Z286,Z5267,Z286,Z286⟩,⟨(R Z1333 u58 58),(R (R Z6906 u74 74) u89 89),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2260 48),Z7491,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3355⟩,⟨⟨Z559,Z6030,Z559,Z559⟩,⟨(R u32 Z1580 32),Z7060,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2457 48),(R Z7696 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3642⟩,⟨⟨Z765,Z6298,Z765,Z765⟩,⟨Z1834,(R Z7207 u74 74),Z1834,Z1834⟩,(R (R Z2757 u50 50) u53 53),Z4741⟩,⟨⟨Z1040,(R Z6746 u123 123),Z1040,Z1040⟩,⟨Z2001,Z7356,Z2001,Z2001⟩,(R u57 Z3000 57),Z5063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5122,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1129 85),Z6801,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2029,(R Z7400 u89 89),Z2029,Z2029⟩,Z3141⟩,⟨⟨(R u5 Z316 5),Z5373,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u32 Z1432 32),(R Z6944 u123 123),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2334 105),(R Z7529 u123 123),(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3452⟩,⟨⟨Z622,Z6114,Z622,Z622⟩,⟨(R u96 Z1645 96),(R Z7096 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z7746 u123 123),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,Z3762⟩,⟨⟨Z920,(R Z6394 u123 123),Z920,Z920⟩,⟨Z1869,(R Z7257 u74 74),Z1869,Z1869⟩,(R (R Z2810 u51 51) u53 53),Z4854⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5173,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1188 85),(R Z6835 u89 89),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u105 Z2116 105),Z7422,(R u105 Z2116 105),(R u105 Z2116 105)⟩,(R u122 Z3201 122)⟩,⟨⟨Z380,Z5712,Z380,Z380⟩,⟨(R u85 Z1506 85),Z6967,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2376 112),(R Z7580 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3503⟩,⟨⟨(R Z668 u69 69),(R Z6178 u74 74),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1751,Z7139,Z1751,Z1751⟩,⟨Z2628,(R Z7813 u123 123),Z2628,Z2628⟩,Z3824⟩,⟨⟨(R Z984 u81 81),(R Z6514 u89 89),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1943,Z7298,Z1943,Z1943⟩,(R Z2839 u117 117),Z4924⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5236,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u96 Z1241 96),Z6885,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2198,Z7462,Z2198,Z2198⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z512,Z5966,Z512,Z512⟩,⟨(R u96 Z1549 96),(R Z7025 u123 123),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2411 48),(R Z7610 u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3614⟩,⟨⟨Z724,Z6254,Z724,Z724⟩,⟨Z1808,(R Z7187 u74 74),Z1808,Z1808⟩,Z2674,Z3873⟩,⟨⟨Z1023,Z6626,Z1023,Z1023⟩,⟨Z1973,Z7328,Z1973,Z1973⟩,(R u57 (R u49 Z2911 49) 57),Z4996⟩⟩,⟨⟨⟨Z292,Z5287,Z292,Z292⟩,⟨Z1360,(R Z6916 u74 74),Z1360,Z1360⟩,⟨(R u112 Z2274 112),Z7496,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3395⟩,⟨⟨Z565,Z6046,Z565,Z565⟩,⟨(R u96 Z1601 96),Z7068,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2465 48),(R (R Z7703 u89 89) u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3649⟩,⟨⟨Z773,Z6314,Z773,Z773⟩,⟨Z1848,(R Z7221 u74 74),Z1848,Z1848⟩,Z2775,Z4757⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z6754 u74 74),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2010,Z7361,Z2010,Z2010⟩,Z3009,Z5067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5133,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1138,(R Z6807 u89 89),Z1138,Z1138⟩,⟨(R u48 Z2048 48),Z7405,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3154 u121 121)⟩,⟨⟨(R Z347 u69 69),Z5459,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1446 96),Z6949,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2340 105),Z7540,(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3460⟩,⟨⟨(R u5 Z632 5),Z6132,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1650 96),(R Z7119 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2554 113),(R Z7764 u123 123),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3794⟩,⟨⟨(R Z932 u81 81),Z6414,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1899,(R Z7264 u74 74),Z1899,Z1899⟩,Z2820,Z4865⟩⟩,⟨⟨⟨Z180,Z5185,Z180,Z180⟩,⟨Z1194,Z6843,Z1194,Z1194⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),(R Z7438 u89 89),(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,Z3222⟩,⟨⟨Z404,Z5733,Z404,Z404⟩,⟨(R u32 Z1520 32),(R Z6983 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2386 112),(R (R Z7586 u89 89) u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3531⟩,⟨⟨Z677,(R (R Z6190 u74 74) u89 89),Z677,Z677⟩,⟨(R Z1761 u97 97),Z7148,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7851 u123 123),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3830⟩,⟨⟨Z989,(R Z6530 u89 89),Z989,Z989⟩,⟨Z1953,(R Z7305 u123 123),Z1953,Z1953⟩,Z2864,Z4931⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5243,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u57 Z1258 57),(R Z6890 u89 89),(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u105 Z2217 105),Z7474,(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3324⟩,⟨⟨Z531,(R Z5986 u89 89),Z531,Z531⟩,⟨(R u96 Z1559 96),(R Z7043 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2431 112),(R Z7628 u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3618⟩,⟨⟨Z738,Z6263,Z738,Z738⟩,⟨(R Z1815 u97 97),(R Z7193 u74 74),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2679,Z3877⟩,⟨⟨Z1029,(R Z6710 u123 123),Z1029,Z1029⟩,⟨Z1977,(R Z7345 u89 89),Z1977,Z1977⟩,(R u122 Z2989 122),Z5015⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5299,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1376,Z6922,Z1376,Z1376⟩,⟨(R u112 Z2281 112),(R Z7512 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3417⟩,⟨⟨Z588,Z6062,Z588,Z588⟩,⟨(R u96 Z1606 96),Z7073,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2474 112),(R Z7708 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3675⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6334,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1853,(R (R Z7238 u74 74) u89 89),Z1853,Z1853⟩,Z2779,Z4773⟩,⟨⟨Z1108,Z6770,Z1108,Z1108⟩,⟨Z2016,Z7366,Z2016,Z2016⟩,(R Z3075 u58 58),Z5071⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23863 ok23863)
