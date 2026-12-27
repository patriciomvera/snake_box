import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s30816 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3441023) (lf 2113540) (lf 2113540)) (node (lf 61026184060971) (lf 9372026953419035902006) (lf 61026184060971) (lf 61026184060971)) (node (lf 52232104501263) (lf 1062930883167813646) (lf 52232104501263) (lf 52232104501263)) (node (lf 1648386740367253550) (lf 8781559997477323096102) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1450129) (lf 9371864807339775852568) (lf 1450129) (lf 1450129)) (node (lf 1499287) (lf 9372026973210245202010) (lf 1499287) (lf 1499287)) (node (lf 47834326425623) (lf 7231817312605183361044) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615707) (lf 107760327753796) (lf 8389615707) (lf 8389615707))) (node (node (lf 837756402579759242) (lf 8043564129339985739806) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325087) (lf 1157555956185153558) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 8560172038198548529174) (lf 14832804045) (lf 14832804045)) (lf 3490065)) (node (node (lf 100617059377319) (lf 7527172396562072010796) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466154191170060422) (lf 1157554858015686698) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908967) (lf 8707610890496253411364) (lf 1908967) (lf 1908967)) (lf 3227975))) (node (node (node (lf 13490069639) (lf 954870335063883822) (lf 13490069639) (lf 13490069639)) (node (lf 3288719405) (lf 9298140900131284402234) (lf 3288719405) (lf 3288719405)) (node (lf 5436465169) (lf 1044925280483049486) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 91267653337126) (lf 1974385) (lf 1974385))) (node (node (lf 116560313385109) (lf 9150296715071022415900) (lf 116560313385109) (lf 116560313385109)) (node (lf 12416524441) (lf 90170758299662) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 8781397857995132813332) (lf 8120901717) (lf 8120901717)) (node (lf 140754468831420) (lf 1071965571153510470) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 8117414157133615939732) (lf 9297996769550045495326) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788214909369626001440) (lf 1157552657918656538) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070927) (lf 1044917585110171670) (lf 14967070927) (lf 14967070927)) (lf 3490077)) (node (node (lf 128104984289447) (lf 7600869301964008489006) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668906181) (lf 141300398456900) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803301) (lf 882795694703280164) (lf 136905372803301) (lf 136905372803301)) (lf 3490125))) (node (node (node (lf 11476885643) (lf 1144052856904466556) (lf 11476885643) (lf 11476885643)) (node (lf 16174686381) (lf 9372081006510169096264) (lf 16174686381) (lf 16174686381)) (node (lf 8855378520966094717072) (lf 909834881834975246) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1007733) (lf 8781559999676346351658) (lf 1007733) (lf 1007733))) (node (node (lf 118208171532423) (lf 9371765730346996776988) (lf 118208171532423) (lf 118208171532423)) (node (lf 855787295844155546) (lf 130852689133582) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232909840411) (lf 891794097865015316) (lf 52232909840411) (lf 52232909840411)) (node (lf 1056893) (lf 1071972167820623954) (lf 1056893) (lf 1056893))) (node (node (lf 999903581619609754) (lf 7379481348182792060968) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 9445588753034933305504) (lf 1157554857613033508) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 663585) (lf 8560054946807259938842) (lf 663585) (lf 663585)) (lf 3457321)) (node (node (lf 102816082665643) (lf 8855364992568851546158) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043708269824413548682) (lf 1157552661139882058) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943819) (lf 945846089486581796) (lf 16040943819) (lf 16040943819)) (lf 3178861))) (node (node (node (lf 112161730035850) (lf 8043708236831480463376) (lf 112161730035850) (lf 112161730035850)) (node (lf 12416622741) (lf 8855392031758801862734) (lf 12416622741) (lf 12416622741)) (node (lf 102762974726248130400632852) (lf 115456506216462) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139654621610198) (lf 891820486144081988) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 12416393365) (lf 8855419025868775440412) (lf 12416393365) (lf 12416393365)) (node (lf 16980091061) (lf 1157552657516003348) (lf 16980091061) (lf 16980091061)) (node (lf 999920078253801626) (lf 81372048687124) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326211)) (node (node (lf 1315079681179164676) (lf 8855364989270316662824) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 954875284611965122) (lf 1157552658723962918) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9445732885817342951584) (lf 909811795312066586) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359035)) (node (node (lf 11879686315) (lf 8043618184630142189620) (lf 11879686315) (lf 11879686315)) (node (lf 130306155323589) (lf 1157555961688080488) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091565) (lf 765703203903062054) (lf 139104396091565) (lf 139104396091565)) (lf 3424633)))) (node (node (node (node (lf 13020250246) (lf 878297595049787416) (lf 13020250246) (lf 13020250246)) (node (lf 61026049777679) (lf 9298059835337991585850) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967751) (lf 891795194289242126) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735759) (lf 8707809049979369701414) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 6198817663272125448220) (lf 1220629) (lf 1220629)) (node (lf 8120639543) (lf 9372063014101892137072) (lf 8120639543) (lf 8120639543)) (node (lf 14564384967) (lf 693635714663006228) (lf 14564384967) (lf 14564384967)) (node (lf 8523833403) (lf 909835984165224518) (lf 8523833403) (lf 8523833403))) (node (node (lf 981886983952621706) (lf 8043591150937750011934) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819226783) (lf 141297311498262) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 7748524306153106620438) (lf 14832738461) (lf 14832738461)) (lf 3408153)) (node (node (lf 819750800968704134) (lf 9150503889449974857772) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 48933166964805) (lf 93469293887530) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 7305676355290286866468) (lf 16040911047) (lf 16040911047)) (lf 3424585))) (node (node (node (lf 11342651537) (lf 1144021519950659638) (lf 11342651537) (lf 11342651537)) (node (lf 3288703017) (lf 9298276008120105762874) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 909818389160312846) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991999184976) (lf 8781532978078582079530) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 47830836387863) (lf 8043537106642709839900) (lf 47830836387863) (lf 47830836387863)) (node (lf 67624059232283) (lf 93469293232142) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901657) (lf 7305676346494193844244) (lf 8120901657) (lf 8120901657)) (node (lf 69827243663423) (lf 945866980610162762) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 52228882915351) (lf 9371864810638310735902) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564833) (lf 141297579884570) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 82471560314902) (lf 17114587351) (lf 17114587351)) (lf 3195173)) (node (node (lf 12416524453) (lf 8043618181331607306286) (lf 12416524453) (lf 12416524453)) (node (lf 8560262142083443769540) (lf 1157536168196784198) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803241) (lf 8707755005684329529380) (lf 136905372803241) (lf 136905372803241)) (lf 3424599))) (node (node (node (lf 11611021451) (lf 8043483056850111528976) (lf 11611021451) (lf 11611021451)) (node (lf 12550856885) (lf 9371873843126332932172) (lf 12550856885) (lf 12550856885)) (node (lf 1522266157846528083) (lf 107760327360526) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8121131061) (lf 945849388021465130) (lf 8121131061) (lf 8121131061))) (node (node (lf 963870386419859607) (lf 7896044218846057807900) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107771) (lf 10805526542) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694811) (lf 909808496777183252) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105597) (lf 127551537053800) (lf 2105597) (lf 2105597))) (node (node (lf 270365) (lf 9150368779262130241576) (lf 270365) (lf 270365)) (node (lf 1728707) (lf 141298250973220) (lf 1728707) (lf 1728707)) (node (lf 1827025) (lf 7305793443383040573466) (lf 1827025) (lf 1827025)) (lf 3195179)) (node (node (lf 129205167022219) (lf 8855401021365870575662) (lf 129205167022219) (lf 129205167022219)) (node (lf 1679437) (lf 111061479882826) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1044925281691566116) (lf 1941613) (lf 1941613)) (lf 3285391))) (node (node (node (lf 43433863553039) (lf 9372062961325334003728) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716973625493) (lf 9371927887421373104206) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785941) (lf 127551536955406) (lf 121510330785941) (lf 121510330785941)) (node (lf 139653413519542) (lf 909834885056249924) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 50029859676187) (lf 9372026939125384740892) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 141297177231380) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 8560027923010472411158) (lf 6241869901) (lf 6241869901)) (lf 3482023)) (node (node (lf 125906229469349) (lf 9298140890235679752232) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 141298385190950) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 8781695098869074690074) (lf 1925351) (lf 1925351)) (lf 3440961)) (node (node (lf 12684992683) (lf 9298113875234985246772) (lf 12684992683) (lf 12684992683)) (node (lf 14832738501) (lf 1157555961956515948) (lf 14832738501) (lf 14832738501)) (node (lf 139104127393965) (lf 7748515307749944885286) (lf 139104127393965) (lf 139104127393965)) (lf 3539321)))) (node (node (node (node (lf 1237127) (lf 981891931620196380) (lf 1237127) (lf 1237127)) (node (lf 131403384971431) (lf 8043708259921224646714) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125297862) (lf 84670180179982) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 8707908129171172032550) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801155093) (lf 6862900449926877265948) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639513) (lf 141302814277665) (lf 8120639513) (lf 8120639513)) (node (lf 118211661586583) (lf 8781388850795878055956) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732084829) (lf 945864781184254022) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10478020867438799962132) (lf 7379535385880762466334) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 516157) (lf 1157516374034399258) (lf 516157) (lf 516157)) (node (lf 8523604059) (lf 7748542320551616135190) (lf 8523604059) (lf 8523604059)) (lf 3522841)) (node (node (lf 1035927981531652230) (lf 9150512896649229615148) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455614661) (lf 909834887673495620) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 8707628904894762926116) (lf 15503777959) (lf 15503777959)) (lf 3162443))) (node (node (node (lf 92369178460294) (lf 963886881576763476) (lf 92369178460294) (lf 92369178460294)) (node (lf 7583703081) (lf 9298077857433082495048) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 882798990016725006) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279994892218925104) (lf 7748524317148222898218) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1252047977422454807) (lf 6715398554930970476572) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 67623924883483) (lf 108862456250382) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384921) (lf 7453367392674450538516) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186097745982) (lf 1062960570519355466) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 34636696838159) (lf 8043744273325080887326) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548449) (lf 765702107411333156) (lf 1548449) (lf 1548449)) (node (lf 17114587295) (lf 738675009069023258) (lf 17114587295) (lf 17114587295)) (lf 3162407)) (node (node (lf 15637881001) (lf 7600959373956556062766) (lf 15637881001) (lf 15637881001)) (node (lf 181425459003467) (lf 1157554859894734918) (lf 181425459003467) (lf 181425459003467)) (node (lf 9150666052579048063144) (lf 7748542328248197529636) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408225))) (node (node (node (lf 13758734475) (lf 7600842263873569800208) (lf 13758734475) (lf 13758734475)) (node (lf 1523894) (lf 9298140910026889052236) (lf 1523894) (lf 1523894)) (node (lf 119861130453186) (lf 1071965570347876366) (lf 119861130453186) (lf 119861130453186)) (node (lf 68727597867061) (lf 1044928579823796266) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 48929945346069) (lf 9297996768450533867548) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107757) (lf 747686058761961492) (lf 8389107757) (lf 8389107757)) (node (lf 121510733373595) (lf 945837293393559572) (lf 121510733373595) (lf 121510733373595)) (lf 3187075)) (node (node (lf 1319069) (lf 9297996775047603634216) (lf 1319069) (lf 1319069)) (node (lf 46734412128261) (lf 765703206922960934) (lf 46734412128261) (lf 46734412128261)) (node (lf 1810641) (lf 882790197145141274) (lf 1810641) (lf 1810641)) (lf 3326251)) (node (node (lf 1053944579064422538) (lf 9298140893534214635566) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12249124504285802504260) (lf 1157552661676752978) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 68726792233005) (lf 1071946879455838244) (lf 68726792233005) (lf 68726792233005)) (lf 3441009))) (node (node (node (lf 1216014783430656015) (lf 8043483061248158040088) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1396149973103861782) (lf 9298276019115222040654) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 990910679573217476) (lf 130850071887886) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 113643749955257345633878072) (lf 8707908145663846449220) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1270064574955225115) (lf 8043537107742221467678) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8523341883) (lf 1157516373765963798) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 7748380190965030502422) (lf 6241820701) (lf 6241820701)) (lf 3211535)) (node (node (lf 125356406538405) (lf 9372062974519473537064) (lf 125356406538405) (lf 125356406538405)) (node (lf 179226167328839) (lf 1157532867782803498) (lf 179226167328839) (lf 179226167328839)) (node (lf 15906709733) (lf 1062934182642941978) (lf 15906709733) (lf 15906709733)) (lf 3547567)) (node (node (lf 130304007577765) (lf 9372062981116543303732) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 141303082860652) (lf 1695823) (lf 1695823)) (node (lf 9298240007368015970476) (lf 882796794617561126) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3391869)))) (node (node (node (node (lf 13355901063) (lf 954870334661230632) (lf 13355901063) (lf 13355901063)) (node (lf 1071953480082866342) (lf 8043735281518988918842) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1071978771065200838) (lf 882795691481792526) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 8855513644349823500462) (lf 1062940779310055462) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136348821) (lf 7822131141761518780444) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622839) (lf 17247977505) (lf 16711622839) (lf 16711622839)) (node (lf 14430036119) (lf 7231871355800711905300) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672658419772) (lf 1044943973389238342) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361557) (lf 7896044219945569435678) (lf 10537361557) (lf 10537361557)) (node (lf 499769) (lf 909815645750247450) (lf 499769) (lf 499769)) (node (lf 8523604047) (lf 8560235088593331830806) (lf 8523604047) (lf 8523604047)) (lf 3293467)) (node (node (lf 10920940896786848227366) (lf 9298239971626505338924) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14027399367) (lf 1157554859760517188) (lf 14027399367) (lf 14027399367)) (node (lf 62129453998121) (lf 7305793448880598712356) (lf 62129453998121) (lf 62129453998121)) (lf 3293515))) (node (node (node (lf 109962438312080) (lf 1135026965952036954) (lf 109962438312080) (lf 109962438312080)) (node (lf 11879702673) (lf 9371873840927309676616) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 1062942977795899406) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107210014928) (lf 891806192492920874) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 100615582834823) (lf 9371729701549977747484) (lf 100615582834823) (lf 100615582834823)) (node (lf 12685107355) (lf 115459526115342) (lf 12685107355) (lf 12685107355)) (node (lf 14564270233) (lf 882786898610257940) (lf 14564270233) (lf 14564270233)) (node (lf 17114587327) (lf 1044950570056351826) (lf 17114587327) (lf 17114587327))) (node (node (lf 105014032031895) (lf 9371927861033094037534) (lf 105014032031895) (lf 105014032031895)) (node (lf 2105529) (lf 1157533966891794468) (lf 2105529) (lf 2105529)) (node (lf 761937) (lf 747682208323780634) (lf 761937) (lf 761937)) (lf 3309863)) (node (node (lf 1342104577880981547) (lf 9371846805035894243374) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 113813212455051) (lf 108862456676422) (lf 113813212455051) (lf 113813212455051)) (node (lf 9150666052578913616040) (lf 909817292870205476) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3514795))) (node (node (node (lf 13758734493) (lf 9371765723749927010320) (lf 13758734493) (lf 13758734493)) (node (lf 11363716799950966136868) (lf 9372026965513663807564) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 64327135158293) (lf 1044946171204288526) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114800311) (lf 1071950177588068394) (lf 17114800311) (lf 17114800311))) (node (node (lf 10330573028833030774804) (lf 9371864809538799108124) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12685107357) (lf 1157532866306408468) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 1062930883705405460) (lf 120410684874907) (lf 120410684874907)) (lf 3260675)) (node (node (lf 29140078370853) (lf 9371846801737359360040) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463857246212) (lf 909818394999078950) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 2105561) (lf 8560181047596826542106) (lf 2105561) (lf 2105561)) (lf 3506477)) (node (node (lf 11068316686594672508964) (lf 9372026949020989390894) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 130305886871749) (lf 141301337981010) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 7453250308979743342630) (lf 139104127639725) (lf 139104127639725)) (lf 3539313))) (node (node (node (lf 1225023081257508878) (lf 8043492068447412797464) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 12819292311) (lf 9372026969911710318676) (lf 12819292311) (lf 12819292311)) (node (lf 990909030104334484) (lf 7305586274501646270484) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058409375531192) (lf 1062957271984472132) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 102815008776331) (lf 8043555122140730982430) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341871) (lf 909815645481811990) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 765694408212693014) (lf 14832853205) (lf 14832853205)) (lf 3375377)) (node (node (lf 1324087980348211239) (lf 9297942734051098345516) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 118211393151111) (lf 1157536166317735978) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906676901) (lf 6272640672762163413028) (lf 15906676901) (lf 15906676901)) (lf 3293509)) (node (node (lf 15906218149) (lf 9371864823832450269238) (lf 15906218149) (lf 15906218149)) (node (lf 61029271330891) (lf 17247977588) (lf 61029271330891) (lf 61029271330891)) (node (lf 69826572574799) (lf 8781541983078813581350) (lf 69826572574799) (lf 69826572574799)) (lf 3506557))))) (node (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 25841409253391) (lf 9372062982216054931510) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197523471) (lf 81371645247502) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648379043718479918) (lf 909818391979180070) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1712273) (lf 9372026936926361485336) (lf 1712273) (lf 1712273)) (node (lf 12819292311) (lf 9298276025712291807322) (lf 12819292311) (lf 12819292311)) (node (lf 12617996333166656897046) (lf 7305604288900155785236) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 8389615675) (lf 7748542346939895201862) (lf 8389615675) (lf 8389615675))) (node (node (lf 981871590655615114) (lf 8855220868584682405918) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325179) (lf 88520753315862) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 882787998121885718) (lf 16980353237) (lf 16980353237)) (lf 3522833)) (node (node (lf 96218610196615) (lf 7600977387255553949740) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466157489704943750) (lf 1071950180607967274) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 747687705881919524) (lf 15638257863) (lf 15638257863)) (lf 3260743))) (node (node (node (lf 11342651527) (lf 963877534318641198) (lf 11342651527) (lf 11342651527)) (node (lf 3288719401) (lf 9371927876426256826426) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 90167738400782) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946281) (lf 7305793452179133595690) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 116560313417877) (lf 9297870667660967264284) (lf 116560313417877) (lf 116560313417877)) (node (lf 16711622825) (lf 141298250317838) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 747678909788897300) (lf 5973385241) (lf 5973385241)) (node (lf 140754468700348) (lf 108859839381574) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1302559) (lf 9371783745845017919518) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 1157554856941944858) (lf 1564861) (lf 1564861)) (node (lf 17114587355) (lf 1062931983217033238) (lf 17114587355) (lf 17114587355)) (lf 3359007)) (node (node (lf 15637749927) (lf 9371765740242601426990) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 107762945048644) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899593) (lf 882795695105933348) (lf 136904835899593) (lf 136904835899593)) (lf 3277139))) (node (node (node (lf 13624369291) (lf 7600743184681767469072) (lf 13624369291) (lf 13624369291)) (node (lf 11879653521) (lf 8855365009061525962828) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 945863679390810126) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 909820591002435626) (lf 958547) (lf 958547))) (node (node (lf 118209782210711) (lf 7379535384781250838556) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124085) (lf 141303216979982) (lf 4094124085) (lf 4094124085)) (node (lf 67626341195803) (lf 891794098267668500) (lf 67626341195803) (lf 67626341195803)) (node (lf 1056889) (lf 1071972168223277138) (lf 1056889) (lf 1056889))) (node (node (lf 999903581619609750) (lf 7600842277067709333544) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1614019) (lf 1071946882073083940) (lf 1614019) (lf 1614019)) (node (lf 106390194915959185433296928) (lf 8781415875692177211418) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506473)) (node (node (lf 129205167038635) (lf 9150512897748741242926) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 1157554860163170378) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 945846089889234980) (lf 16040943787) (lf 16040943787)) (lf 3309933))) (node (node (node (lf 112161730035856) (lf 8855364976076177129488) (lf 112161730035856) (lf 112161730035856)) (node (lf 12685058213) (lf 8855401038958056620110) (lf 12685058213) (lf 12685058213)) (node (lf 119311307530437) (lf 115456908869646) (lf 119311307530437) (lf 119311307530437)) (node (lf 139654621610166) (lf 891820486546735172) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 7969822190145161576596) (lf 9150566931048665137180) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12684992669) (lf 1157554856539291668) (lf 12684992669) (lf 12684992669)) (node (lf 990912328639266970) (lf 6051225692985136201750) (lf 990912328639266970) (lf 990912328639266970)) (lf 3350935)) (node (node (lf 1315079681447600132) (lf 9150512894450206359592) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1026932878649893058) (lf 1157554857747251238) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892581) (lf 8781596019677272358938) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 130304007577771) (lf 7527172400960118521908) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027432133) (lf 141302814376040) (lf 14027432133) (lf 14027432133)) (node (lf 132507057627309) (lf 765703204305715238) (lf 132507057627309) (lf 132507057627309)) (lf 3449251)))) (node (node (node (node (lf 2483200005) (lf 954870333587488792) (lf 2483200005) (lf 2483200005)) (node (lf 97318524510375) (lf 8043699252721969889338) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532717255) (lf 82471559544846) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735727) (lf 8781596026274342125606) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 15944596496389) (lf 6346391615862070296604) (lf 15944596496389) (lf 15944596496389)) (node (lf 8120639541) (lf 9372081028500401651824) (lf 8120639541) (lf 8120639541)) (node (lf 14967038163) (lf 6125057704176870785044) (lf 14967038163) (lf 14967038163)) (node (lf 69827243499579) (lf 909835984567877702) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1286173) (lf 6863008537417445982238) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 738678859909857306) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 8781541974282720559126) (lf 16980353181) (lf 16980353181)) (lf 3424537)) (node (node (lf 1035927981531660455) (lf 9298077842039919706156) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259987013) (lf 141298653675562) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 7453250307880231714852) (lf 16040911015) (lf 16040911015)) (lf 3457353))) (node (node (node (lf 13490135185) (lf 954870335869190202) (lf 13490135185) (lf 13490135185)) (node (lf 3288702993) (lf 9372062984415078187066) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 945847186716147726) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991999184944) (lf 882798993238163498) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 47832447000599) (lf 6862963500321660567580) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576050203) (lf 141298653020174) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 765693308298412052) (lf 14564384981) (lf 14564384981)) (node (lf 14093889002893577404510) (lf 8781695125257353756746) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 34636696870927) (lf 8043708244528061857822) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105535) (lf 88521021800474) (lf 2105535) (lf 2105535)) (node (lf 14967038111) (lf 6125057707475405668378) (lf 14967038111) (lf 14967038111)) (lf 3227941)) (node (node (lf 128105521160357) (lf 8855274920576303972398) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 945864784204152902) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 8781541981979301953572) (lf 132506789159081) (lf 132506789159081)) (lf 3539287))) (node (node (node (lf 13758505099) (lf 6862900443329807499280) (lf 13758505099) (lf 13758505099)) (node (lf 12483739828) (lf 8855392030659290234956) (lf 12483739828) (lf 12483739828)) (node (lf 120410953392339) (lf 945864778902454286) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389566549) (lf 945849388424118314) (lf 8389566549) (lf 8389566549))) (node (node (lf 963870386017198214) (lf 8043618171436002656284) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094074909) (lf 17247977486) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 8560235087493820203028) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105593) (lf 129750560309356) (lf 2105593) (lf 2105593))) (node (node (lf 270361) (lf 9371765736944066543656) (lf 270361) (lf 270361)) (node (lf 1613893) (lf 90170759004196) (lf 1613893) (lf 1613893)) (node (lf 2105567) (lf 7453367395972985421850) (lf 2105567) (lf 2105567)) (lf 3244331)) (node (node (lf 837765199746654346) (lf 9150548926545760272430) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 59928820162635) (lf 141300801110090) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930637) (lf 1062939679798427684) (lf 68727060930637) (lf 68727060930637)) (lf 3309935))) (node (node (node (lf 43433863667727) (lf 9372080975723843518480) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996881045) (lf 9150666037728258162766) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 129750157590542) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306077753) (lf 8707809066472044118084) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 50031738724379) (lf 9372062967922403770396) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 88520619147284) (lf 4228341815) (lf 4228341815)) (node (lf 8389369947) (lf 738672810045767702) (lf 8389369947) (lf 8389369947)) (lf 3514795)) (node (node (lf 125906229502117) (lf 9371927866530652176424) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468220762757857351) (lf 91270270631974) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892547) (lf 1044919783730774042) (lf 1892547) (lf 1892547)) (lf 3473729)) (node (node (lf 130304812884139) (lf 9150666023434607001652) (lf 130304812884139) (lf 130304812884139)) (node (lf 15906480325) (lf 129753177555052) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007368016167116) (lf 8707745999584586399782) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3187075)))) (node (node (node (node (lf 1368199) (lf 878297595452440606) (lf 1368199) (lf 1368199)) (node (lf 131404458746027) (lf 8855364999165921312826) (lf 131404458746027) (lf 131404458746027)) (node (lf 999913480378728646) (lf 84670582833166) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 140203773255855) (lf 1044926380800540710) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 99516339658901) (lf 7379409283991684235292) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639157) (lf 141303082745889) (lf 12416639157) (lf 12416639157)) (node (lf 14430134423) (lf 738671710534139924) (lf 14430134423) (lf 14430134423)) (node (lf 68727732084797) (lf 945864781586907206) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85837127663781805736280084) (lf 7527109338470707314718) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516153) (lf 765700457674129434) (lf 516153) (lf 516153)) (node (lf 6376087583) (lf 8707773012386257649686) (lf 6376087583) (lf 6376087583)) (lf 3195163)) (node (node (lf 1384489) (lf 9298086849239174463532) (lf 1384489) (lf 1384489)) (node (lf 119310502125765) (lf 1157536168062566468) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 8781415881189735350308) (lf 1908841) (lf 1908841)) (lf 3195211))) (node (node (node (lf 109961364504710) (lf 981901280086278228) (lf 109961364504710) (lf 109961364504710)) (node (lf 7583703057) (lf 9371864833728054919240) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 909820588183601166) (lf 14027448465) (lf 14027448465)) (node (lf 132507192107241) (lf 8560181056392919564330) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1252047979033116695) (lf 6862972507520915324956) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 11584834534455803985946) (lf 141300532297742) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14564368585) (lf 7748515297854340235284) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002892771967038) (lf 1071967769774112842) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 52228882882575) (lf 8855419026968287068190) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105533) (lf 882795697723179044) (lf 2105533) (lf 2105533)) (node (lf 778333) (lf 738675009471676442) (lf 778333) (lf 778333)) (lf 3211559)) (node (node (lf 8560118009301034123428) (lf 7896107279136445759534) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 181425459019851) (lf 1071965573770756166) (lf 181425459019851) (lf 181425459019851)) (node (lf 8855486620552901755048) (lf 8560199067492894195748) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440993))) (node (node (node (lf 11611119761) (lf 7895990169053459496976) (lf 11611119761) (lf 11611119761)) (node (lf 1482805) (lf 9371927886321861476428) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 108859436351502) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 1044928580226449450) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10330428900450345598996) (lf 9371783744745506291740) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8389107741) (lf 1157516373631746068) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066955) (lf 945837293796212756) (lf 122610245066955) (lf 122610245066955)) (lf 3195139)) (node (node (lf 1319065) (lf 9371783751342576058408) (lf 1319065) (lf 1319065)) (node (lf 1459212463857270853) (lf 1157518573862993958) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105565) (lf 882790197547794458) (lf 2105565) (lf 2105565)) (lf 3375405)) (node (node (lf 1417261) (lf 9371927869829187059758) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 1157554860700041298) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639371844329504812) (lf 90168141709348) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3457393))) (node (node (node (lf 1216014783430770703) (lf 6420178589958019465240) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639143) (lf 9372062995410194464846) (lf 12416639143) (lf 12416639143)) (node (lf 8117540287063797563540) (lf 8188231694) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712016089) (lf 8781695121958818873412) (lf 16712016089) (lf 16712016089))) (node (node (lf 1270064576834289691) (lf 9150341752166807830558) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228309039) (lf 765700457405693974) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 747680009300525078) (lf 8389369933) (lf 8389369933)) (lf 3244303)) (node (node (lf 125356406571173) (lf 9372080988917983051816) (lf 125356406571173) (lf 125356406571173)) (node (lf 118211393167559) (lf 891806195512819754) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241477) (lf 1071941381495046170) (lf 15638241477) (lf 15638241477)) (lf 3178821)) (node (node (lf 15906250925) (lf 9372080995515052818484) (lf 15906250925) (lf 15906250925)) (node (lf 61028331806795) (lf 141303217029230) (lf 61028331806795) (lf 61028331806795)) (node (lf 9298226494919463764140) (lf 7453376409769309945894) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3416479)))) (node (node (node (node (lf 13356032135) (lf 954870334929666092) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176731410602) (lf 8043744288718243676218) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 1071978770998051014) (lf 891802890870751246) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9372026984762365821102) (lf 1062940779712708646) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 98966516727957) (lf 7895918118056491204636) (lf 98966516727957) (lf 98966516727957)) (node (lf 12416622761) (lf 88520618311694) (lf 12416622761) (lf 12416622761)) (node (lf 8191327264458147414166) (lf 7305658332095684329492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658288700) (lf 8781713137456840015942) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14832345243) (lf 8043618172535514284062) (lf 14832345243) (lf 14832345243)) (node (lf 499761) (lf 1157536165243994138) (lf 499761) (lf 499761)) (node (lf 6375989279) (lf 945838392905187350) (lf 6375989279) (lf 6375989279)) (lf 3391773)) (node (node (lf 10920940896786848227364) (lf 9372026947921477763116) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 15638012103) (lf 1071964474259128388) (lf 15638012103) (lf 15638012103)) (node (lf 66527500509225) (lf 7453367401470543560740) (lf 66527500509225) (lf 66527500509225)) (lf 3342667))) (node (node (node (lf 1269899) (lf 1135039060579942512) (lf 1269899) (lf 1269899)) (node (lf 16174686383) (lf 9298239987019668127816) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 1071950177184858126) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107209818288) (lf 891806192895574058) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118207768879239) (lf 6862999529118679597084) (lf 118207768879239) (lf 118207768879239)) (node (lf 12819325099) (lf 141301337702414) (lf 12819325099) (lf 12819325099)) (node (lf 16711884953) (lf 882786899012911124) (lf 16711884953) (lf 16711884953)) (node (lf 1153061708313116862) (lf 1044950570459005010) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 855771900802187414) (lf 9372026940224896368670) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1450145) (lf 909817295487451172) (lf 1450145) (lf 1450145)) (node (lf 729169) (lf 747682208726433818) (lf 729169) (lf 729169)) (lf 3326247)) (node (node (lf 163830319906859) (lf 9371864819434403758126) (lf 163830319906859) (lf 163830319906859)) (node (lf 129207314800843) (lf 141300532723782) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 8560235096289913225252) (lf 16040960235) (lf 16040960235)) (lf 3539297))) (node (node (node (lf 94568470151306) (lf 8043618164838932889616) (lf 94568470151306) (lf 94568470151306)) (node (lf 11363716799950966136852) (lf 9298276018015710412876) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 51132995510293) (lf 111058459639822) (lf 51132995510293) (lf 51132995510293)) (node (lf 16711868599) (lf 1071950177990721578) (lf 16711868599) (lf 16711868599))) (node (node (lf 10268893333) (lf 8043708243428550230044) (lf 10268893333) (lf 10268893333)) (node (lf 16980091067) (lf 909815645347594260) (lf 16980091067) (lf 16980091067)) (node (lf 999920078253867210) (lf 1062930884108058644) (lf 999920078253867210) (lf 999920078253867210)) (lf 3285391)) (node (node (lf 24741763391493) (lf 8855355982071061905448) (lf 24741763391493) (lf 24741763391493)) (node (lf 117111747322053) (lf 1157536166049300518) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777825) (lf 891797396399898650) (lf 1777825) (lf 1777825)) (lf 3522861)) (node (node (lf 11068532865974057410602) (lf 9372062977818008420398) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 13758980293) (lf 115459526443090) (lf 13758980293) (lf 13758980293)) (node (lf 130307900154029) (lf 7748398214159633039398) (lf 130307900154029) (lf 130307900154029)) (lf 3252619))) (node (node (node (lf 10035389090458612408334) (lf 7600842268271616311320) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1564855) (lf 9372081013107238862932) (lf 1564855) (lf 1564855)) (node (lf 990910679573102740) (lf 675621315750838292) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8523849851) (lf 1062957272387125316) (lf 8523849851) (lf 8523849851))) (node (node (lf 120407194820747) (lf 6862972508620426952734) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341855) (lf 945844442500841494) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 7305793441184017317910) (lf 14832853197) (lf 14832853197)) (lf 3408145)) (node (node (lf 161631296618535) (lf 9371729710346070769708) (lf 161631296618535) (lf 161631296618535)) (node (lf 8486466157489772093634) (lf 945849391041364010) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15369543845) (lf 7231871364596804927524) (lf 15369543845) (lf 15369543845)) (lf 3342661)) (node (node (lf 15906349229) (lf 9371873831031705026614) (lf 15906349229) (lf 15906349229)) (node (lf 52232104534031) (lf 738671705165299726) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826572574767) (lf 891803993469665318) (lf 69826572574767) (lf 69826572574767)) (lf 3539325))))) (node (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 9372080996614564446262) (lf 61026049810471) (lf 61026049810471)) (node (lf 61029271330831) (lf 81372047900686) (lf 61029271330831) (lf 61029271330831)) (node (lf 1648386740299874350) (lf 909818392381833254) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14027202705) (lf 9372062965723380514840) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 9372063002007264231514) (lf 1515577) (lf 1515577)) (node (lf 14564384979) (lf 8781343814799604269076) (lf 14564384979) (lf 14564384979)) (node (lf 68727731871803) (lf 8560199086184591867974) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 981886983952629915) (lf 9297942726354516951070) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292335) (lf 141297311449110) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 882787998524538902) (lf 14832803997) (lf 14832803997)) (lf 3211543)) (node (node (lf 127004935774343) (lf 8043699245025388494892) (lf 127004935774343) (lf 127004935774343)) (node (lf 1646665) (lf 1157555957527330858) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 747687706284572708) (lf 15638257831) (lf 15638257831)) (lf 3293511))) (node (node (node (lf 13490135175) (lf 981891932828155950) (lf 13490135175) (lf 13490135175)) (node (lf 3288719377) (lf 9298239979323086733370) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 90168141053966) (lf 5436448785) (lf 5436448785)) (node (lf 62129856913457) (lf 7748515309948968140842) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 9371657643955939688476) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 91270269943822) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 747678910191550484) (lf 8120901705) (lf 8120901705)) (node (lf 1153060608667254972) (lf 8781596046065551425610) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 17044242358287) (lf 8043681222930297585694) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 1157555956453589018) (lf 1564857) (lf 1564857)) (node (lf 14967070879) (lf 1062931983619686422) (lf 14967070879) (lf 14967070879)) (lf 3490079)) (node (node (lf 11879653541) (lf 7527109347266800336942) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 141300398506052) (lf 15638012101) (lf 15638012101)) (node (lf 128108474212521) (lf 7748524313849688014884) (lf 128108474212521) (lf 128108474212521)) (lf 3391829))) (node (node (node (lf 13624500363) (lf 5829873768000938803216) (lf 13624500363) (lf 13624500363)) (node (lf 16174686377) (lf 9150512914241415659596) (lf 16174686377) (lf 16174686377)) (node (lf 5839167571) (lf 1071964470836232206) (lf 5839167571) (lf 5839167571)) (node (lf 1007699) (lf 909820591405088810) (lf 1007699) (lf 1007699))) (node (node (lf 819742003801809030) (lf 7527109337371195686940) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4094124077) (lf 10805477390) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694859) (lf 8560199058696801173524) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056881) (lf 115456909148242) (lf 1056881) (lf 1056881))) (node (node (lf 1318945) (lf 7895990182247599030312) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 1157555957124677668) (lf 1630403) (lf 1630403)) (node (lf 1827037) (lf 765696606833295386) (lf 1827037) (lf 1827037)) (lf 3522857)) (node (node (lf 102816082649227) (lf 9298086850338686091310) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634058123378647646346) (lf 1071967772794011722) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15772246187) (lf 8781695104366632828964) (lf 15772246187) (lf 15772246187)) (lf 3211631))) (node (node (node (lf 25840603766799) (lf 9371873810140984098832) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058197) (lf 9371909873022863589454) (lf 12685058197) (lf 12685058197)) (node (lf 119311307530389) (lf 1071984262045827086) (lf 119311307530389) (lf 119311307530389)) (node (lf 139654621479094) (lf 7748542345840383574084) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 1269787) (lf 9298140883638609985564) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 1071945231933227028) (lf 16980091053) (lf 16980091053)) (node (lf 999919527894007962) (lf 6125057705276382412822) (lf 999919527894007962) (lf 999919527894007962)) (lf 3416479)) (node (node (lf 99517413531813) (lf 9298086847040151207976) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276696404162) (lf 1071947981584711718) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925349) (lf 945840591928442906) (lf 1925349) (lf 1925349)) (lf 3375425)) (node (node (lf 11611234469) (lf 9371864822732938641460) (lf 11611234469) (lf 11611234469)) (node (lf 15906513101) (lf 127554154348648) (lf 15906513101) (lf 15906513101)) (node (lf 139104127590573) (lf 7305793449980110340134) (lf 139104127590573) (lf 139104127590573)) (lf 3473785)))) (node (node (node (node (lf 4630683653) (lf 878288799225069596) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221931) (lf 9298077849736501100602) (lf 131403519221931) (lf 131403519221931)) (node (lf 131406606491851) (lf 738675003700232206) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507191861423) (lf 945847188998209574) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 29139004497941) (lf 6420178592157042720796) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825541145) (lf 9372081032898448162936) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631447) (lf 6272631656766815633428) (lf 122609976631447) (lf 122609976631447)) (node (lf 8255135803) (lf 8560235114981610897478) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537051025429) (lf 8043600158137004769310) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325151) (lf 1157515274522755098) (lf 17114325151) (lf 17114325151)) (node (lf 6376087639) (lf 891795197376643094) (lf 6376087639) (lf 6376087639)) (lf 3473689)) (node (node (lf 1035923583082487942) (lf 9371864818334892130348) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12101532535098593321030) (lf 891820489163980868) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1892551) (lf 7748398213060121411620) (lf 1892551) (lf 1892551)) (lf 3490121))) (node (node (node (lf 13490266257) (lf 954875284275494988) (lf 13490266257) (lf 13490266257)) (node (lf 7583703085) (lf 8855355999663247949896) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 91267250044942) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279995991998988336) (lf 882798993640816682) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 47832447049751) (lf 8043555121041219354652) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624193450027) (lf 107762944606222) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564384969) (lf 765693308701065236) (lf 14564384969) (lf 14564384969)) (node (lf 14093889002893577404478) (lf 1044946172009840714) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 52228882915343) (lf 8855364983772758523934) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548473) (lf 141297579933722) (lf 1548473) (lf 1548473)) (node (lf 17114587343) (lf 7231862351899992031258) (lf 17114587343) (lf 17114587343)) (lf 3309861)) (node (node (lf 15637749925) (lf 9297996778346138517550) (lf 15637749925) (lf 15637749925)) (node (lf 50033081294923) (lf 1157540566243360838) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835670185) (lf 891802893958037540) (lf 136904835670185) (lf 136904835670185)) (lf 3318163))) (node (node (node (lf 11611119755) (lf 7600770206279531741200) (lf 11611119755) (lf 11611119755)) (node (lf 1491124) (lf 9371900864724097204300) (lf 1491124) (lf 1491124)) (node (lf 117661972979906) (lf 1044943972181000206) (lf 117661972979906) (lf 117661972979906)) (node (lf 8389566517) (lf 8707908131370195288106) (lf 8389566517) (lf 8389566517))) (node (node (lf 963870386419851398) (lf 8855274910680699322396) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107765) (lf 725162013311025172) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439179) (lf 8707809040083765051412) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105585) (lf 130850071937134) (lf 2105585) (lf 2105585))) (node (node (lf 270353) (lf 7600896320263237877800) (lf 270353) (lf 270353)) (node (lf 46734412161093) (lf 90168611520548) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826977) (lf 7748515301152875118618) (lf 1826977) (lf 1826977)) (lf 3260715)) (node (node (lf 1053937981860438154) (lf 9371909855430677545006) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 59928551710789) (lf 111061479931978) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930605) (lf 1062939680201080868) (lf 68727060930605) (lf 68727060930605)) (lf 3342703))) (node (node (node (lf 1215997190170869775) (lf 5829873772398985314328) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 846777897163456660) (lf 9298239990318203011150) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311307415701) (lf 129750560243726) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872528070710125068344) (lf 945863681672626244) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 50031738740763) (lf 9372080982320913285148) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 141297177280532) (lf 4228341807) (lf 4228341807)) (node (lf 6241869853) (lf 738672810448420886) (lf 6241869853) (lf 6241869853)) (lf 3547567)) (node (node (lf 98967590600869) (lf 9298239969427482083368) (lf 98967590600869) (lf 98967590600869)) (node (lf 179225630408775) (lf 141298385240102) (lf 179225630408775) (lf 179225630408775)) (node (lf 1925315) (lf 1044919784133427226) (lf 1925315) (lf 1925315)) (lf 3506497)) (node (node (lf 15906218155) (lf 9298239976024551850036) (lf 15906218155) (lf 15906218155)) (node (lf 15906611405) (lf 141303082811500) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167084) (lf 8781532975879558823974) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3219847)))) (node (node (node (node (lf 1630343) (lf 878304192522305566) (lf 1630343) (lf 1630343)) (node (lf 855780697969082534) (lf 9150512904345811009594) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1071971074416656582) (lf 747687700647411726) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9372026984762366017742) (lf 1044926381203193894) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117108525703317) (lf 7526983236581629083676) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639145) (lf 17247928353) (lf 12416639145) (lf 12416639145)) (node (lf 14967038151) (lf 738671710936793108) (lf 14967038151) (lf 14967038151)) (node (lf 68727732019293) (lf 8781695123058330501190) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10478164998020239958042) (lf 7600896314765679738910) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516145) (lf 1157532866709061658) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 909809595886157846) (lf 8523604055) (lf 8523604055)) (lf 3244315)) (node (node (lf 57727112241189) (lf 9371873825534146887724) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 1157540566109143108) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 765702104391434276) (lf 66528037642313) (lf 66528037642313)) (lf 3244363))) (node (node (node (lf 109962438246534) (lf 1117009268907638868) (lf 109962438246534) (lf 109962438246534)) (node (lf 11879702701) (lf 8855365006862502707272) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 945849385739436046) (lf 14027432137) (lf 14027432137)) (node (lf 132507192074449) (lf 8707755008982864412714) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 87421443301511) (lf 7600842270470639566876) (lf 87421443301511) (lf 87421443301511)) (node (lf 11585104751533025091626) (lf 111061479538702) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16711885013) (lf 8560172037099036901396) (lf 16711885013) (lf 16711885013)) (node (lf 17114718431) (lf 1071967770176766026) (lf 17114718431) (lf 17114718431))) (node (node (lf 52231030431767) (lf 9150566932148176764958) (lf 52231030431767) (lf 52231030431767)) (node (lf 1515697) (lf 1157532867380150308) (lf 1515697) (lf 1515697)) (node (lf 778329) (lf 7453232287984164061210) (lf 778329) (lf 778329)) (lf 3227943)) (node (node (lf 1400875) (lf 8855337970971087274030) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 1157555959406379078) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150634525732254580904) (lf 8707773020082839044132) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3473761))) (node (node (node (lf 13758603409) (lf 8043564121643404345360) (lf 13758603409) (lf 13758603409)) (node (lf 33538661720085) (lf 9150666036628746534988) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135158341) (lf 108859839004686) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329169461) (lf 1062942978333311018) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84628054252200188107210772) (lf 8043681221830785957916) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107381) (lf 765700457271476244) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 1044916485195890708) (lf 122610245066907) (lf 122610245066907)) (lf 3219847)) (node (node (lf 1319057) (lf 7527172394363048755240) (lf 1319057) (lf 1319057)) (node (lf 1459208065542299652) (lf 1157532867514368038) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1810593) (lf 7453376403172240179226) (lf 1810593) (lf 1810593)) (lf 3391789)) (node (node (lf 59926672416811) (lf 9150666020136072118318) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027432139) (lf 1071972170840522834) (lf 14027432139) (lf 14027432139)) (node (lf 1639378441399271468) (lf 7231889380094826070054) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3482023))) (node (node (node (lf 1187857) (lf 6862900447727854010392) (lf 1187857) (lf 1187857)) (node (lf 12416639127) (lf 9372081009808703979598) (lf 12416639127) (lf 12416639127)) (node (lf 990910679573217428) (lf 6051207677487115059220) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712016057) (lf 1044942873474957380) (lf 16712016057) (lf 16712016057))) (node (node (lf 102814874558603) (lf 9297915704756752678942) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228309023) (lf 882794047717539862) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 747680009703178262) (lf 6241755165) (lf 6241755165)) (lf 3293455)) (node (node (lf 1368103) (lf 7600842279266732589100) (lf 1368103) (lf 1368103)) (node (lf 113812943986823) (lf 1157533967294447658) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638241445) (lf 1071941381897699354) (lf 15638241445) (lf 15638241445)) (lf 3195205)) (node (node (lf 12684992677) (lf 8043618185729653817398) (lf 12684992677) (lf 12684992677)) (node (lf 61028197556295) (lf 130852689231982) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007367613317292) (lf 7748524314949199642662) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3441021)))) (node (node (node (node (lf 10268844167) (lf 878301994572759086) (lf 10268844167) (lf 10268844167)) (node (lf 1071961176731410598) (lf 8855419042361449857082) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465229) (lf 909817289648668686) (lf 5436465229) (lf 5436465229)) (node (lf 9372026984762097385646) (lf 1071947978564812838) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 116558702772373) (lf 8043492070646436053020) (lf 116558702772373) (lf 116558702772373)) (node (lf 12416622745) (lf 88521021014030) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 7748380189865518874644) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672121417788) (lf 1062958371496099910) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12684861589) (lf 8855274911780210950174) (lf 12684861589) (lf 12684861589)) (node (lf 466993) (lf 945844442769276954) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 945838393307840534) (lf 8523603999) (lf 8523603999)) (lf 3440925)) (node (node (lf 11342766245) (lf 9372062976718496792620) (lf 11342766245) (lf 11342766245)) (node (lf 128107132035269) (lf 1157555959272161348) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621357445551554600) (lf 7748515306650433257508) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3391821))) (node (node (node (lf 1400971) (lf 1144046259834699888) (lf 1400971) (lf 1400971)) (node (lf 11879686313) (lf 9372026963314640552008) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 93466273333262) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464106941382832) (lf 7748542331546732412970) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 118209782161559) (lf 6863008536317934354460) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325083) (lf 141302814277646) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 7453376399873705295892) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 1062964968565866578) (lf 2105473) (lf 2105473))) (node (node (lf 999887088878043286) (lf 9372062969021915398174) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 2105521) (lf 1157536165915082788) (lf 2105521) (lf 2105521)) (node (lf 1056857) (lf 7305676349792728727578) (lf 1056857) (lf 1056857)) (lf 3408169)) (node (node (lf 163831125213227) (lf 7896134300734210031662) (lf 163831125213227) (lf 163831125213227)) (node (lf 120410416439435) (lf 945866983227408458) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726091) (lf 8707809048879858073636) (lf 15906726091) (lf 15906726091)) (lf 3178857))) (node (node (node (lf 112160656195722) (lf 9371846788543219826704) (lf 112160656195722) (lf 112160656195722)) (node (lf 93091568025198314593222676) (lf 9372062994310682837068) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327672045589) (lf 111058862293006) (lf 64327672045589) (lf 64327672045589)) (node (lf 17114521783) (lf 93466676592682) (lf 17114521783) (lf 17114521783))) (node (node (lf 12416393367) (lf 8043735265026314502172) (lf 12416393367) (lf 12416393367)) (node (lf 12685058221) (lf 945844442366623764) (lf 12685058221) (lf 12685058221)) (node (lf 8191345281055680184474) (lf 1071938082960162836) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293443)) (node (node (lf 1315079681447624741) (lf 9298077839840896450600) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 125907840344261) (lf 945847192018108454) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105553) (lf 891797396802551834) (lf 2105553) (lf 2105553)) (lf 3391797)) (node (node (lf 11068532865974057410596) (lf 9372080992216517935150) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14832738507) (lf 141301338030162) (lf 14832738507) (lf 14832738507)) (node (lf 132507057823917) (lf 8560054953404329705510) (lf 132507057823917) (lf 132507057823917)) (lf 3375481))) (node (node (node (lf 10035389090458612408334) (lf 9371765728147973521432) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12282290327) (lf 9372026971011221946454) (lf 12282290327) (lf 12282290327)) (node (lf 1761367) (lf 675621316153491476) (lf 1761367) (lf 1761367)) (node (lf 69827377979483) (lf 1071964471239229508) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120409073901723) (lf 7600842271570151194654) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 1157552657650221078) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 7453367393773962166294) (lf 16980353243) (lf 16980353243)) (lf 3440913)) (node (node (lf 161631833489447) (lf 9371765739143089799212) (lf 161631833489447) (lf 161631833489447)) (node (lf 7896134315035445444742) (lf 1157552658992398378) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1062977070777794724) (lf 7453232293481722200100) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3162439)) (node (node (lf 8707709976289488486564) (lf 9371900852629469298742) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 61028197556239) (lf 882786895388639246) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856700463) (lf 891803993872318502) (lf 62129856700463) (lf 62129856700463)) (lf 3359103))))) (node (node (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 61026049810447) (lf 8043681238323460374586) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967755) (lf 738672804676943886) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192058031) (lf 8560235097389424853030) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14027202705) (lf 9372080980121890029592) (lf 14027202705) (lf 14027202705)) (node (lf 3825655833) (lf 9298276037806919712880) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 693635714260353044) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523833435) (lf 8781560015069509140550) (lf 8523833435) (lf 8523833435))) (node (node (lf 981886983818403978) (lf 9371729702649489375262) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819292319) (lf 88520753365014) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 7453376400973216923670) (lf 16980353229) (lf 16980353229)) (lf 3277079)) (node (node (lf 100617059360903) (lf 8855355984270085161004) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 141298653626410) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958119) (lf 7231889378995314442276) (lf 1958119) (lf 1958119)) (lf 3342663))) (node (node (node (lf 13490266247) (lf 954870335600754742) (lf 13490266247) (lf 13490266247)) (node (lf 7583703087) (lf 9372026955618059157562) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 882796790993436686) (lf 7583965257) (lf 7583965257)) (node (lf 62129722695729) (lf 8560172049193664806954) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 30238650343447) (lf 6862945485923151052828) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 141298384551950) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 7231889370199221420052) (lf 5973286937) (lf 5973286937)) (node (lf 2089087) (lf 945866980207509578) (lf 2089087) (lf 2089087))) (node (node (lf 34636696870935) (lf 8043699237328807100446) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564849) (lf 88521021751322) (lf 1564849) (lf 1564849)) (node (lf 14967038159) (lf 1071939182874443798) (lf 14967038159) (lf 14967038159)) (lf 3178789)) (node (node (lf 128104984289445) (lf 7600896323561772761134) (lf 128104984289445) (lf 128104984289445)) (node (lf 15638077641) (lf 909835987185123398) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803273) (lf 8560181053094384680996) (lf 136905372803273) (lf 136905372803273)) (lf 3424597))) (node (node (node (lf 10537279627) (lf 6862891436130552741904) (lf 10537279627) (lf 10537279627)) (node (lf 16174686353) (lf 9298086866831360507980) (lf 16174686353) (lf 16174686353)) (node (lf 6107619411) (lf 107759924707342) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 8781596028473365381162) (lf 8389599349) (lf 8389599349))) (node (node (lf 963857191877664902) (lf 7600896313666168111132) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094124061) (lf 17247928334) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 909808496374530068) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105599) (lf 1062977063193772136) (lf 2105599) (lf 2105599))) (node (node (lf 270367) (lf 8855220874082240544808) (lf 270367) (lf 270367)) (node (lf 1663171) (lf 90170758955044) (lf 1663171) (lf 1663171)) (node (lf 1827033) (lf 765696607235948570) (lf 1827033) (lf 1827033)) (lf 3162411)) (node (node (lf 129205167055019) (lf 9371873826633658515502) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 1157555959674814538) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458493610) (lf 1044925281288912932) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3244399))) (node (node (node (lf 43432789811215) (lf 9372026932528314974224) (lf 43432789811215) (lf 43432789811215)) (node (lf 12148056213) (lf 8855419053356566134862) (lf 12148056213) (lf 12148056213)) (node (lf 121510330785989) (lf 127551134302222) (lf 121510330785989) (lf 121510330785989)) (node (lf 136354878636214) (lf 909834884653596740) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 32437673631771) (lf 9371927859933582409756) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091037) (lf 1157555956050935828) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 7231862349700968775702) (lf 1810525) (lf 1810525)) (lf 3449251)) (node (node (lf 125905692598437) (lf 9371873823335123632168) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276964839618) (lf 1157555957258895398) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876163) (lf 945840592331096090) (lf 1876163) (lf 1876163)) (lf 3408193)) (node (node (lf 130303739125925) (lf 9298086853637220974644) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 141302814425192) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 7453367402570055188518) (lf 130307497500845) (lf 130307497500845)) (lf 3506553)))) (node (node (node (node (lf 4630814725) (lf 954870333855924252) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221927) (lf 9371864826031473524794) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491847) (lf 1071941381091704846) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773485263) (lf 945847189400862758) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46731190542357) (lf 6641539521041959993372) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639529) (lf 10805583886) (lf 8120639529) (lf 8120639529)) (node (lf 14430134471) (lf 7305649324896429572116) (lf 14430134471) (lf 14430134471)) (node (lf 68727732084845) (lf 8707809067571555745862) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129237069845) (lf 9371765731446508404766) (lf 51129237069845) (lf 51129237069845)) (node (lf 9371806279240076607646) (lf 747686059164614682) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087631) (lf 891795197779296278) (lf 6376087631) (lf 6376087631)) (lf 3490073)) (node (node (lf 1035927981128999046) (lf 8855364991469339918380) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12101532535098593321028) (lf 1157533969039278148) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1892519) (lf 8560054952304818077732) (lf 1892519) (lf 1892519)) (lf 3539273))) (node (node (node (lf 13490266265) (lf 1144026468625399884) (lf 13490266265) (lf 13490266265)) (node (lf 3288670225) (lf 9150503904843137646664) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 91267652698126) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991730552880) (lf 7453376411968333201450) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1252030385236410391) (lf 9297933718055750565916) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 67624193450011) (lf 141300398063630) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885015) (lf 7305793440084505690132) (lf 16711885015) (lf 16711885015)) (node (lf 14093889002893577273406) (lf 1044946172412493898) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 52231030431771) (lf 9371873817837565493278) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548465) (lf 1157516374705487908) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 8560027925209495666714) (lf 14966972575) (lf 14966972575)) (lf 3326245)) (node (node (lf 15637815465) (lf 9371783754641110941742) (lf 15637815465) (lf 15637815465)) (node (lf 181424653697099) (lf 1157552660871446598) (lf 181424653697099) (lf 181424653697099)) (node (lf 9150666052579048063176) (lf 891802894360690724) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375457))) (node (node (node (lf 13758603403) (lf 8043492064049366286352) (lf 13758603403) (lf 13758603403)) (node (lf 1523892) (lf 8855419052257054507084) (lf 1523892) (lf 1523892)) (node (lf 119860996235458) (lf 1062958370958917646) (lf 119860996235458) (lf 119860996235458)) (node (lf 68727597867093) (lf 8781695107665167712298) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1253401) (lf 9150422815860589019164) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 725164212334313492) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439131) (lf 8781596016378737475604) (lf 121510733439131) (lf 121510733439131)) (lf 3162371)) (node (node (lf 1319071) (lf 8043618178033072422952) (lf 1319071) (lf 1319071)) (node (lf 42336097181701) (lf 141298251022372) (lf 42336097181701) (lf 42336097181701)) (node (lf 1810649) (lf 8707745992987516633114) (lf 1810649) (lf 1810649)) (lf 3309867)) (node (node (lf 1053944578930204810) (lf 8855419035764380090414) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12249124504285802504266) (lf 141300801159242) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129722466349) (lf 1071946879053185060) (lf 62129722466349) (lf 62129722466349)) (lf 3408241))) (node (node (node (lf 1216014782356914191) (lf 6862891440528599253016) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1499191) (lf 9372026966613175435342) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 130849669234702) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070709319761976) (lf 945863682075279428) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1270046982769180699) (lf 6862945487022662680606) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228341791) (lf 738678859641421846) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 7231871356900223533078) (lf 8389369941) (lf 8389369941)) (lf 3383707)) (node (node (lf 125355869667493) (lf 9372026945722454507560) (lf 125355869667493) (lf 125355869667493)) (node (lf 179226167279687) (lf 882798996258062378) (lf 179226167279687) (lf 179226167279687)) (node (lf 128658297356482) (lf 1062934182240288794) (lf 128658297356482) (lf 128658297356482)) (lf 3522881)) (node (node (lf 11879686309) (lf 9372026952319524274228) (lf 11879686309) (lf 11879686309)) (node (lf 8707854109071898132676) (lf 129753177604204) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855504637150434525356) (lf 882796794214907942) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375485)))) (node (node (node (node (lf 11208417415) (lf 981891931754414110) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959783715651750) (lf 9371873833230728282170) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065200842) (lf 765702099425329166) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 9372026984762366017710) (lf 8781713119864653971494) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136316053) (lf 7600770212876601507868) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639129) (lf 10805583988) (lf 12416639129) (lf 12416639129)) (node (lf 14967038103) (lf 6272640663966070390804) (lf 14967038103) (lf 14967038103)) (node (lf 68727329366077) (lf 1044943972986585158) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10478164998020239958036) (lf 7822257243650597011486) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1056831) (lf 1157533966220705818) (lf 1056831) (lf 1056831)) (node (lf 6376054815) (lf 909809596288811030) (lf 6376054815) (lf 6376054815)) (lf 3277083)) (node (node (lf 10920724719606218145828) (lf 9150666019036560490540) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 13490512069) (lf 1157552660737228868) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642281) (lf 765702104794087460) (lf 66528037642281) (lf 66528037642281)) (lf 3260747))) (node (node (node (lf 109962438312070) (lf 981902379597906006) (lf 109962438312070) (lf 109962438312070)) (node (lf 11879702697) (lf 9150512912042392404040) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 1044928579017981966) (lf 16174948557) (lf 16174948557)) (node (lf 132507057856721) (lf 8781541985277836836906) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 100615985504407) (lf 8043564128240474112028) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107371) (lf 141300800765966) (lf 12685107371) (lf 12685107371)) (node (lf 14564368537) (lf 8781532965983954173972) (lf 14564368537) (lf 14564368537)) (node (lf 17114718399) (lf 111058862637130) (lf 17114718399) (lf 17114718399))) (node (node (lf 86441664369572614550765582) (lf 9298140884738121613342) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 891802896977936420) (lf 1515681) (lf 1515681)) (node (lf 778321) (lf 7748380193164053757978) (lf 778321) (lf 778321)) (lf 3260711)) (node (node (lf 32438747504683) (lf 9150485876150976970798) (lf 32438747504683) (lf 32438747504683)) (node (lf 129206509478091) (lf 141300532674630) (lf 129206509478091) (lf 129206509478091)) (node (lf 9150666052579047833768) (lf 909817292467552292) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490145))) (node (node (node (lf 13758734481) (lf 8855220860888101011472) (lf 13758734481) (lf 13758734481)) (node (lf 64324987297813) (lf 9298239989218691383372) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 945866977925742606) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114800343) (lf 1062942978735964202) (lf 17114800343) (lf 17114800343))) (node (node (lf 10330573028833030774806) (lf 8043699236229295472668) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685107373) (lf 1157518572655034388) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 1044916485598543892) (lf 122610245001371) (lf 122610245001371)) (lf 3227907)) (node (node (lf 1351717) (lf 7600959370658021179432) (lf 1351717) (lf 1351717)) (node (lf 1459212463588810756) (lf 1157533967026012198) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1777873) (lf 7748524308352129875994) (lf 1777873) (lf 1777873)) (lf 3457325)) (node (node (lf 59926403964965) (lf 9298239972726016966702) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793849541) (lf 1157555960211685458) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057873069) (lf 7305676356389798494246) (lf 132507057873069) (lf 132507057873069)) (lf 3506545))) (node (node (node (lf 1225005489071464462) (lf 7600770210677578252312) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 1515703) (lf 9298239993616737894484) (lf 1515703) (lf 1515703)) (node (lf 972894631594852500) (lf 7231799298206673846292) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16711884985) (lf 1044942873877610564) (lf 16711884985) (lf 16711884985))) (node (node (lf 120409073885339) (lf 6862963501421172195358) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 1157533965952270358) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 8560054944608236683286) (lf 8389369885) (lf 8389369885)) (lf 3326223)) (node (node (lf 30239724216359) (lf 8855220876281263800364) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007083520135) (lf 909820594022334506) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676933) (lf 84670583570458) (lf 15906676933) (lf 15906676933)) (lf 3227973)) (node (node (lf 130304812884133) (lf 9371846809433940754486) (lf 130304812884133) (lf 130304812884133)) (node (lf 43435743043599) (lf 141303217078382) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 8707755006783841157158) (lf 1957999) (lf 1957999)) (lf 3473789)))) (node (node (node (node (lf 11342585991) (lf 927848737299611694) (lf 11342585991) (lf 11342585991)) (node (lf 1071961176664260774) (lf 9150566947541339553850) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583965263) (lf 945846087204503566) (lf 7583965263) (lf 7583965263)) (node (lf 9372022478413690945710) (lf 1071947978967466022) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954862087519273109) (lf 8855148809891132719132) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622837) (lf 141297579147278) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 8707610881700160389140) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792886373586534460) (lf 1062958371898753094) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14832345237) (lf 9150422816960100646942) (lf 14832345237) (lf 14832345237)) (node (lf 1056817) (lf 1157540563290570778) (lf 1056817) (lf 1056817)) (node (lf 14967070935) (lf 1044917584707518486) (lf 14967070935) (lf 14967070935)) (lf 3473693)) (node (node (lf 128104447402149) (lf 9372080991117006307372) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027399365) (lf 107762944999492) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404873) (lf 8781532974780047196196) (lf 132506789404873) (lf 132506789404873)) (lf 3457357))) (node (node (node (lf 1663115) (lf 1144050657881211000) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 9372062992111659581512) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 93466675986446) (lf 16174948497) (lf 16174948497)) (node (lf 9445818463007429755056) (lf 8560199070791429079082) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 100615985488007) (lf 8043600157037493141532) (lf 100615985488007) (lf 100615985488007)) (node (lf 12550758555) (lf 141303082745870) (lf 12550758555) (lf 12550758555)) (node (lf 67626206978075) (lf 7748524305053594992660) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056895) (lf 1062964968968519762) (lf 1056895) (lf 1056895))) (node (node (lf 8191210140627843104918) (lf 9372080983420424912926) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105505) (lf 1157552658589745188) (lf 2105505) (lf 2105505)) (node (lf 1056849) (lf 7748398207562563272730) (lf 1056849) (lf 1056849)) (lf 3424553)) (node (node (lf 163831125229611) (lf 8043708253324154880046) (lf 163831125229611) (lf 163831125229611)) (node (lf 8634058124478226456770) (lf 1157540566511796298) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906726059) (lf 8781596025174830497828) (lf 15906726059) (lf 15906726059)) (lf 3211625))) (node (node (node (lf 112161729937546) (lf 9371864802941729341456) (lf 112161729937546) (lf 112161729937546)) (node (lf 12416622757) (lf 9372081008709192351820) (lf 12416622757) (lf 12416622757)) (node (lf 64327135043605) (lf 1071972167417741326) (lf 64327135043605) (lf 64327135043605)) (node (lf 15503909047) (lf 7453376426261984362564) (lf 15503909047) (lf 15503909047))) (node (node (lf 14563877015) (lf 8043744272225569259548) (lf 14563877015) (lf 14563877015)) (node (lf 12685058205) (lf 1157540562887917588) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253867162) (lf 1071938083362816020) (lf 999920078253867162) (lf 999920078253867162)) (lf 3318163)) (node (node (lf 1315075283132653572) (lf 9371864816135868874792) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 125908377247941) (lf 1157540564095877158) (lf 125908377247941) (lf 125908377247941)) (node (lf 1712289) (lf 909811794909413402) (lf 1712289) (lf 1712289)) (lf 3359031)) (node (node (lf 97318390292645) (lf 9371765743541136310324) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906480331) (lf 1157554862176436328) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091597) (lf 8707628905994274553894) (lf 139104396091597) (lf 139104396091597)) (lf 3408249))) (node (node (node (lf 1225023082331373585) (lf 8043618169236979400728) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 1499303) (lf 9298239996915272777818) (lf 1499303) (lf 1499303)) (node (lf 52232641470535) (lf 6272586620770541846548) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827377979451) (lf 1071964471641882692) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120409073868939) (lf 7895990176750040891422) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325103) (lf 1062938032812687382) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 7748515298953851863062) (lf 14832853149) (lf 14832853149)) (lf 3457297)) (node (node (lf 161631833538599) (lf 8043618180232095678508) (lf 161631833538599) (lf 161631833538599)) (node (lf 8486430125394151096454) (lf 1062942981353209898) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 7748380198661611896868) (lf 16040927463) (lf 16040927463)) (lf 3211591)) (node (node (lf 1433647) (lf 9371927874227233570870) (lf 1433647) (lf 1433647)) (node (lf 61029271330887) (lf 945837291111350286) (lf 61029271330887) (lf 61029271330887)) (node (lf 69826438094895) (lf 7748542329347709157414) (lf 69826438094895) (lf 69826438094895)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p30816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x252c14787a5204e1b3450082310b9214ec31887d10dce1cfc0cd50298fc21b9c3e886310856015c42c47a58c9e1284277867108c21e943ef5027a02a1b34364861d0bd60f242f681d3202e1b1c3658a03140a27f48138ae108d62f8c5cb86512047003c8118358a04f1b2c36690258b0216c2811c77b0e5e058a810cf5f02f94076396901b8f5a1de280ac6c70d96280c80a89f7094a1b34364861d0bda405c502882906720ccc80d89df02ca09b42b78089203a193c4fe8097013221f446086c90d8e281416984f70d96280c148901f8296036438486e50e36045a80ec58117c5406e36386cb140627dc25286cd0d9218742f585ed202e172450286bd0ca20b3414586710fbe1b943f8869f09ee406602c88c0a02b1b1c414861d2029405e36386cd14021b2c501859513ee165c4a585930c3a172441486bd067a0ce4199832b04a2093480a85630af206cc136802d004e00bc0c8808910b2002443e814d046610ac0e282910952036438586e70fa218b42fb821aa02b1b3436485ed0bd6009c809c05100111c4637687108c3b1b1c365861ca02303ac3428b2ca01f09b4126461d8ad2198a30dc61d0ad2186a806c2bf04a1402e2ac833f0672004407150098382092a803c041001140165c08be9040a2d8a801cbbb07ea2fda800c6cd0d9216ec2f547a380021e8c3e486d89fff161c30a4f518b120e0a39dc73b1ea20dba7fec33d0656006c10a4ffb97ee3fe63208bf29deb095c77a4ff78d9a1b242df85ea81f30c0407c8140915f16a433c47698ed20b2416288ae8ed322ac16888d085131274361828905e60c843378fc70ed10e0e1a2838295a72b4c08b4fcf8a961b1c7e74ff58656152c0a040f581ea00227f9c04d00113fc614e824c9fdf00ec02f4fed8a863fb435746b38a861acc7f6c7fd0f5d3ec63658fb09fd70a7414b824c9fd301a403388729fcf08dc01d8fcd001204047e0c2ff1f813f9625984749fc7080c0bd8ee51ec50e4e1a1842f0a423f841c98561076a12cc1b3463f8d9a18fa7f0c4f909f60d9a7efc3b508253f7643b806510f53f6e3b383209fb30c141284fd78c46180a3a8c7511ea20db21c9c42f072615821b2c34306c93f563578b35966a0c827e9c307060209421c9c39308253f461a2837500113f3e20984190b82185a7e6c03b00b53f2e37687ba9f9319bc7e3c6e70fc12b4e2a1871b0fe61ec2088cad302213f163f987549f870a6c14a824c9f8307040c182149f7f17042b747a58fe61e923dbc6eb0f6e150a7dec4cb0db53eee2a384129f730d6c23d47a18f721e8259ac7650ffb1ffc3fe47058fda1c12599cb3516660d027dbc57306c93ed62c8856e9f67098c0b94fb18b5a19e27d7c2d7049d2d3e5a58b4f06813eb61ad84709f5715e42bd83ee8277053c09d4fa987ee0db2569c72106421bac3b64ad195a22b4c1a04fa796a22d4c1a0474d8e2e1f243a64ad784ce026a56acad515ae0d02792c3af1e4a06f27d2c27f03213e8e0a7830102751bc637887ed0f253e860398f9f9f221e027cecee30f253e6e2c4856e9f0b0b4c7c24f998b863e5e2c3856e9f2b01cc7c9c7351f231f6c3794f8f8b820d1c2c3857b0add3e361a385c5078d3e2e1b686d58efe1b543c983ae9f131ffc3b04f7d86923df21bdc34506f53e1e1378f708d671afc3594f858d8213dc19081170ece3e0e3f9871a9f030c843e987d50ed53dfe0fc81729efb11ac22746db81e61c5c36d879707653dee3f987ce9ef300f40f2805a9eef1d1c3e0c7eb0f813dd679283b09ee7080c78e874903753dc615382509edf161c33347378e6e1c1e3e487069edb1b3436486c714ea17ec5364f1b840a3c6a7b5c33d065617042e282169e973d2c1b64f698f5a1e127b3cf2b07653d967ae81be8daf1b5c0004f63840606fa7b0c1611ebf3cbc39847159e521c52371c6e30ea13d763a78f5b80021b7636f86dc9eb30ecc7abcf25037d3d56371873a9ea71cec1b88f518dc61e1a389c12501e601cc3898f4f8fda1bc27a6c6cd0d9616bc2d8838503260db40bd8f4b8f0a1eb439c47958fb61e527a4c00f02c51cbe371872e9e8f190c5f64f398d9a1b2479c4f45868e0f6c1b34f43807e0f6c0304f4182c63cbc3a34f3d8d9a1b2479e4ef980023be40b14f3f8022002279ec1e70bd93cee10281ba9e730f642f54f3788fa198279ac20902fd3cce1c5836c9e6302445744f2f8fd61c9a796c3b11e5700043ca8f298fb61b5a793c00f02bd3bfe3238a6c92f31b343648eff12f13c963a78f238f5a1e62790ca571e3f191c52a4f1d8daa1ccc0bd4f1b84122aaa78ccb49032a2f8a78bc6d50e663c0678082509e2b0fd4789c3b31e230dc4787cef30f253c361d883591e171e44784c7eb0ee53c1e00683589e0b1b2c363848f0cc13c0e13782509e0309bc0bf4eff8d9a1b242e785d113ad25e64bc85cb12ed3bf60b08efb80023be639387eb0d9d3bde1e683589deb002c0b14ef38fda1dfa3a5c7db0e953bc65928bc7098e2f5a773cee7037d268636586c91342270c32889c49ddf1984776c28109353bae5df864317953ba61fb8ac29dcf05fc772c7491dc71fb43994ee187ea0dc276fc6cd0d8e084430b4edd840a06fa76dc20502fd3b665be820517c13b5e13f8ed58b1e198a769c427046216643174ed1867a0ce40c081b29d9f15742ac83730751) (ReplayFast.packedGroup 6 0x2f8a2fac6c90d9a16dc0f685c90d8e296435e855d0a960cf419585930ae217ac80085bd0bea2364029885f029a08cc21586310fae1bac380807b0436105c4dd8069149117d636386c914be1af42a9854b06660cac0a484f705a61a7c3fc86eb0e42045407282c109c2283c0758a528be31ba43e945b98d8e1b2452f85530a960ccc19582c109c2283c3428a528b6f17d42b285f0893b0cf4199803d03f90fe636686cb0b6200bc2d742278d9a1b2c5f18b49035a04d62dc85630b6d044e36386cd14020fe44fb84270d96280c2ca86c9140a089c4be85cd0d7a08b431887d30dd21ed43b587d10dce1c2c3e786e50eaa1c6c0898bed0ca2277c168849d10fa0a440a5890f094a0ce419981dd02ae09b4044809901aa04d446042278d8e18ac4fc81130d8e1b3450086c9140a172c3658a0307f227dc2ca8bdf09e6127443e8291121e129421386bd067a0cac3ce86310c52089c11885f71346252c0d1821c8f3b052c2ac85530f9e1f4437286e70f3a1c2c1e880d910b30d2c30e462b8d8e1b2c501849d10fa0a440a583f913ee12943668a01084e016402b88c110b208cc31586fb0dfa1bfc37286e70dd21c6c385876b0f6a04d406b48298dda1d1224ec90f0d8e1b2c5019037207220a404b809513be2304145849c90531b1c3668a010d922814089903917da172c4fc90371052402c8095039a06e243c1fc86c70d96280c3648a05105215642a98339066619444ef809708f609b42bd89fd00a20d8a81bc90f0d8e1b3450086cb14060fe44fb859502261b2450285590aa60ce4199897d0b9a2f7c5f6865113be025c23d826d0ae640be0d6816e893b1b1c3668a010d96280c1fc89f70b2a12943648a050d7a409c24e85cb10b2015c4fc49fda0160022487c6c70d9a28043658a0307f227dc2ca86c9140a20a44fe864f121e40667db8be2921f1b243638a050d96280c4fe864f0d9a28041fc89f70b2a044c414855d0aa640644fc83ef007e2fb42e6897d00ae016442c88c1121e0a3c148894b10fa008c00450198b960d345cc50178c9e2fb24fdc6e50f3a0f4224ec6c90d8e281416984f70d9a28042158233029a1b2c50186bd067e1272487c6c90d8e281416984f70d9a28042158233029a1b2c50186bd067e193c250849d8ce21f7c3f086e50dce1c6c37e87b3022a01ec2a180e5025a3fd448743f98d8e1b3450086cb140612742cb894b0b261b2450286bd203200bc016887d10b2052c254842b202e27e427985cb00fe1bec37f87010dca1ba4375879d0f6a1f5c1e883cf0a8618b41a583f913f63b3c33250178d8e1b3450086cb140612742cb894b005a2164017887d004e40bc80c9016a053010c00450178d8e1b34500842b0d96280c254814b105201fc37d86fd0dfe1b9437386e90e361c2c3b587b501ae04d446089ff809e002209ac0a50d921b1c50286bd0a960cfc19584f705a6150c08a8321026a039409f890e893b1b1c3668a010d92281424e85cd0b9625f44fc90372052405c02b805910b223040a6823309ee0b4c31586fb0dca1c6c4ff8116a06f1b1c365902f140540a636386cb140627f425086c9140a193c35e86710fc21b9c37e86cd140212742e589f90b9a25f480c862b80ae21642a0c14d0a81127608986c70d96280c3668a010d92281435e8bdf0736406431587d10dce1f84817849d13fa193c2508670893b1b1c3658a03022640bc5ef839b074a1b3450090190c561f44373873f17322ec41c2845320521274254887d005e252c0cd800f06de40d61ab90339e121df2817c28f0522252c017887ca053044c5ef839b0d8e1b3450090190c561f4437387e10d96280c35e866e8c571b1c3668a010d7a15742a586310c56107c2fb841913f540661188233129600b442c501782261b1c3668a010d9228141ad89f90b960e945ef49ff8ab2154c30ec08908f51506215807e82271b1c36581130ac6198a089c61d0d8e1b2c50186cd0d9215642a985eb0a82044c25084a513fa3eb44fb41138a821b34364861d0bd6405c2e486c70d96280c50286bd0ab2154c2a59019011240a4327865113fa277c238809701320f6443e88c1029613dc169902f0dca1c6c3f881130d3a039426e89ff099240c62658bbea05f1b1c3658a0305221af43ef866ea053406404485c90d8e1b2450286bd205223040a484f705a61a7c3fc86eb0e42045a814d0190d9a1b2430e85eb0bda405c2e486c70d96280c50086bd205219c43f086e70fa2015c42c902d846610ac318502b859a1a7a814c291051621f404989dea033150436686c90c3a17ac2f686c72052406480b85c90d8e1b2c50186cd14021b2450286bd09ee0b4c34f90270fe20c7414782910dca252c43e87cf0c6200bc21389f6a0531b1c3658a030d9228142ac85530c9e11d44fe502785a613dc338869f202b1f7c7dcc7f30fe1150636686c90c3a17ac2f690170b921b1c3658a0314021af480a894b051e08c48138541205219c22a0c54101121b34364861d0bd61b1c3658a030ab2154c25084a513fa3ee44fb50278d921b1c3658a030c8e28122a0c6c70d96280c80a894b051e110c3649017140a1af43d2902720561b1c3668a0104621b2c501828f202e172435e819b0e7e1d0437386e90fa21c343188541084e10ac06c89f710b200ac43e502b8d7a1b243638a050d96280c80b8443202a)) (q (ReplayFast.packedGroup 6 0x3fdc2b4856d0b7a10443f8864f14e60fe423f8b8f173a0fd45c943f98d9a1b2c2d885af07f2009c7f9809c8fe315742a584110d8e15645db8ba117e62e1c5e5834d07ea28e41d486ed16d208147a647cf8222114c36686cb0d8e15742ac833d065620f4544864f0e4e2e841a68a3d075215c437690011fee2da45f98b87042e08144ec47278aee0d9a1a8c6c90d8e1b2c5468a7b0942108c5f686bd0aba15645cc834d08aa0d445208bd30752164c39385a512e608c414786310f4f3f243e847278d921b1c5f686cb151a29ec32989f310822ec436682671682113423e836f0efa1b4439381610326409223fc6cb0d8e15742ac834b069a0ea451f4461845a0b4434f87f10fea1b9437387b10f9e1e9c2a1862d08c20ffc23f836a905f1b2c363858d0cc51e9601d8ff4893b1274004475d81b6032a12dc0490011096636686c90d8e096412d8a8a8b73166c4b742ad8b2e256212dc5cf133d096636686c70b9617444cd411184b20ab436386cd14b21b2452f85b90b9a263424e882f0d9629740048111051e277c4af41118d9a1b1c52c86c914be16e42e6898d11b2014c42f842b046605343d28119011204442c986cb14ba1af42a5833f06561d7452684a10c9e096c3388b2913ca1f843f380930dce1bac44086fd0e1e035403d80a5024a04fc49448d984b20ab436386cd14b21b2452f85b90b9a263424e882f00120444365805d0fbf007c01081348f4b1e9412c82ad0d8e1b3452c86c914be16e42e6898d093a20bc3658a5d0ab2154c19c833304da27f423a89e5110229343288f308f4b096415686c70d9a29643648a5f0b7217344c6849d06660cf40fe81110b2620bc3658a5d0d7a154c19f833900121e942b9836708d6402c136888113ca093c2548291057e096c090808d11b11e9612c82ad0d8e1b3452c86c914be16e42e6898d093a20bc00481110d9629742ac85530fbe257c09a828f0f4a293423d875d13ef008402e475d811204442c986cb0d8e29743648a5f0d7a1d723efc259055a1b1c3668a590d92297c2dc85cd131a127441780090222164c3658a5d0d7a15642a989df0f4a293423d8089003e01743aec095013222044f284a904b71944166825b0ce21d743f987de8f4b096415686c70d9a29643648a5f0b7217344c6849d105e002422181110b261b2c52e86bd06720ccc3d28089201609b4440809113c9277e36586c714ba0a4401188808b730ab412c85b893770e941b148c186b21c8680e81608ddb1b343658585034616c22dcc72117d90976376870282231b1c12c82ad04ba1274417800900221b1c3648a5f06660ab419e825904ba07f408886cb14ba1b3452c85b912be165c24e882f0012230459082bf141e0b244fe888109520a3c0da86bd0a960cfc195814312521c84177867105663e243ee48c18d961b1c52e86cd14b216e44af85970a960cfc19588c08223096436586c714ba1b3452c85b912be165c156825d093a20bc2a5833f0656002408888c181ca0044460411184b20ab412e849d0d8e20bc199833d001202243658a5d0d9a29642dc895f0b2e2a44118828f03fa1b2452f86bd0a960cfc1958b2102320afc46c8a0f02020b4c08882eb022602fc0a148c195fa04fc55e812512511e760928abc8b73096419e825d067206cc00982ad04b21274363882f0011097615686c70d9629743648a5f0d9a29644c685cd17be16542cb8a3312be00b436686c714b2217c21582ad0d92297c4c685cd15260b4411682590d7a017c390807f007a00fc01d86fb0b721b943f8869884b30ab436386cb14ba1b2452f86cd14b209644af859704ba26340b785cd0aea2f7a12ec6cb0d8e29743648a5f0c8e09740b581e50d961b1c52e86cd14b209644af859717c623042d8857f0f39097636586c714ba1b3452c825912be165c3648a5f13ca05c4328857517c509660ab86c70d9629743648a5f0d9a296435e825d146612942138595137626340b289e50ca20b34145867104b21f7a4ddc22d0b9a0b440ee86311ef61d5212ec1570d8e1b2452f86cd14b200b442f814d046610ac03f86fb0dca1d5412e89e502ca26342e682d103b90976363802f110200b442f86cb14ba1b2452f86510d8e154c19f833304ba022404688d9024200ec4dd42598dca1d7412c49bb8d8e20bc4d1c0270011097636586c714ba12a414586c914be0b343668a59085608cc0a681570d7a152c19f832b04ba1d7437286fb0e121d9c03d80d5064202940988143125125f625480d89297170c76f490f8fca19c2460c5750d9a1b2c2c2819f0b6121f63238be28f3b2fcc5c386c7067a0cac10b8b69040a26ea2fac355203a057a156c6c90d9a16dc2e486c7105e1b2c52e8a5f14b21af42a9833f066607e40f687210bea1e744f282cd05162e1c5f18a950b2a165c519895f005a00bc013885f110208cc21584a900fe1bec37e86ff0dca1b9c37487f10e161dac34f869901b20c8427b8089055a236409080f5141d1e7636486cd0b6e07e439085f50d8e20bc3658a5d14be296419f833906662f8c54a826d0b2a165c0448a3312be009c016802f0012217c440803b009a08cc1488ff516522b1c46c8f85025624a2390c6cb0d8e29743648a5f06720ccc328864f13ca293413680890132025c46c8881029213dc169811709520a4406c862b8e361fcc38446298b2e) (ReplayFast.packedGroup 6 0x152c19f83330656004400a8039028624ec36f807f0dfa1b9c38587e101ae02a40538a7d022619bc336849b0b26193c32883a914f227bc1ad844b0492017408481208dbf1b1c366807911061b2c2ae85590aa6152c19c8333084a10840888a6f082610641ed83a90afe16c42ba809184da11ec4f7809114f10eb636386cd10ce000c3658a8900f2220c14884a902961af42ae85590a961b941d68425084210a40888a6f147a3f4406c870f0dd6104c3f383db0dbe0ea2372c6c70d961b34544807911060a44254814b0d7a0cf419c832b044a08bc11589d912de266c0c180d90e1e1bac10a87e703ca06cc36fc5930cdd0eb636386cd10ce1b2c544807911060b3614884a90451056636386cb0d9a2a2403c8883052212a43648a8b0112056418d82d305a223a44cd805900a6044443384250451056604486c70d961b34544807911060a4425486c91516056429c84f709e623a4088805900aa266c433822b0453052c06c807f04431c2c3f186fc82b3004404486c70d961b345448079110612a40a586bd0aba15642a9854b067e0cac0a1893b02b208a438d80a914fa0054209849b14de088436f844b08d62a041f78111075a0b345e18ab715a6096403388e900a6219a36fc0790d921b1c3668a8b0d962a2453c809d0c9e04645948125158d088604486c70d961b34544807911060a44254814b0d922a2c35e85c904421b7c53c42298d8e1b342a5801106560cfc0a1893b00f2220c1148a7d01521c6a114c54b0ab21b1c36680791106005424d80890d962a2414884a902961b24545883d0d7a08a422786df81b21b7c38486510dc91c6e04486c70d961b34544807911060a44254814b0d922a2c58280d50c9e19443848a790dcb27bc37280990e360fe447442298d8e1b342a5832b067e050c49d86c915161b2c54485590936112c26c8a790c9e2ca456381251609056636386cd0a960cac19f814312761b2454586cb151215742ac85130a36145c5408a6f14fa0de424d84130896136453c864f165204b456340b98aea16ba03cc6c70d9601e405c86cd0d8e20f40048229007600fc0ac88e90e4e1b2436386cd15161b2c544864f0ca229e404b89ee845301e436686c7107a002401d803f02b223a411487268ebf081c5b3473d8ffe1d7a393c6c70d9a0cfc7fa893b0aa6152c59480e909c22a02114c6c70d9a1b24545883d0d962a242ac85530a96193c53c84750452138422842298d8e1b3419f8ff5127615742a5844b09222a0420980e914de2a7c58d83f7162d02e605c80bb0cc9056636486c70d9a2a2c3658a890aa60cfc199803b009e013409081110b6e266c04a85d1202e29e203cc6cd0d8e1b24545883d0d962a242ac833f0672038c04480790012008c01288d9003a25bc09a82ad1276219c1478a9115fa2af41178131024a3e14590811911d101e619f83390ab2038c04486c90d8e1b3454586cb1512152c1958143127601e44748095009e013453c81110b6e266c32785d117d901e60a3803d0d921b1c3668a8b0d962a2435e833d065613dc16983f90e361b9439e876700f2266c393896f051e08a419082f705ea0bbc4ec8113144e08540ba8249032e05644f747278d8e1b340178029147a219c115872680f31b2436386cd151613dc0a383f90e361b9437d803f007a15742a5833d0656012402888670222109403f8079044a08bc03389d912de29bc10a8413030220ba393c42902921bec03f46df852219b406c87e70da31ee4387446188c216e41c58ed916c116e65ab8b75040a2ed2230cb71173a08145aa441d975e2f041fa8be087f30b4c08b42cd8d9a1b1c211841d14dd0a261a183eb0e4d08b6328902a844308b4250864f0fe20fe41e484530aba156411083a9152a2f8c5d08bb7055a0e2c1448b490af2099c051805902e50a2636386cd147a064c277845301121af400783550ee61de436886df0efa1cb40b0815f04a61184050842b00522172110c57107922e845db85810dda2da454a85930d9a1b2c2d785b1070a064c0d68b49001e0d543b987790da21b7c398877d0e5a05f40bd836f02c2057c11082cd05110ab636686c7055a16542dc42ad8d9a1b1c1568a3c8cab1b3436586c90ae216bc2b485ec845b0fe427784530d9a1b2c3638a8910be195444284a3013a1f3c1ef805900aa04644ce8869045a1b2c36386bd0aba152c19f8ff5082624f4539851b00ce23ae2a1807b12521ed2391c7230f5d1f3e1ef87ce9103150c38587e30f65195642f86cb0d8e20fc3f883f909de022432a88eb05a6220400486c70d961b3454480510096045c4ce88690e3e08b4215807f12531ba437f48818d8e1b2c46c893d0aba152c4408a7307be104a46cc54b067e0cac05a814291031b1c36586cd15120074012802310d228fc4b8813500ce166455e46558d961b1c41f809313e219544ff8bb71742009436686cb0d8e28fc1c58be3004604d242fc6cb0d8e05240a588eb110a024c54a865513e11fc61f583f88e471ffc39147cf8d8e1b2c3668a890aba152c20f841314e50fe622983f908ff0d0c39343f98f9e0444363855d0ab2152c19e833907f2159c2bc8571075211fc3278bb717422f8c1a6859712b206cc0098009007e2f2c563841307ee28e2325c045001111fe23f864b17410fe636486cd0b6e044422986cb0d8e15742a585eb2002))) (q (q (ReplayFast.packedGroup 6 0x24023804911da267c27a82cf203d14ee36486c71082117602580088847023c278901e80ab1b2436386cb151a01e42ac85530a7614e4215842310d6297c016802b00ae01544b98887133e23b414782cf203e023c417441f814a08c403c86c90d8e1af42ae85590a962af41d48baf0f9e1174317841f084629d452f83db082511760528be304621b2436386cb151a0ce419987d30fb21f543b8874508ba221c0178973051e066c0ab87a501b6194e570826d04ae27ca22ec7e50d921b1c3658a8d0d7a0a44254866e846301e436486c7046208cc4b9802d10d5029636486c70d962a3403c86bd1482109c252845d014a221c06d865317c62af45d78ae10f4e0e3c3c687b90fae1f3c3178ed3046625cc014886a8f9f1b24363855d0a9617dc201841914e91e9e36486c70ab2154c1a5845f0f4d194e22e86c70d92029444380db0d962a3452084a500f2109c36686bd06720ccc09a81a3035a00a4136886b13e608cc145870f0bee15fc31785af0fa615cc3ea8653121d1c3e2ae854b067a0cac3e746538d921b1c3658a8d0ab2154c19c833304da11ec4f9865314f5029636486c70d962a3435e82911482129422e80a50296035c32ac70f0f721f9c337445d8d921b1c520833f0a960cac0a1893f0fc2221c32a8be3157a117457e46558d8e1b243f0837510821b343658135034600cc32a800888bb04cc22e46558aba0cf436686c90d8e152c195804b009200fc01e8a5f0caa104c10a825913ba186c80247e18d921b1c2a5832b067e050c49f814700f22904213837510821b3436586bd0f4a04d40d181ad005221ac11980090fc201f438087b90fae1fc42e4902c8fe32a8c1ba86c90d8e2104004849d133e2afc0eb803d15551f8636486c70aba152c19e832b00ce019453a89dd0826011410a47a58d921b1c2a5832b067e050c49f83751082157455e8baf15fa0494590800900861fc21bac6c90d8e1b2c54680790d7a0cfc2ae854b06560dd452084270b2a129400a8011028624fc3d28be3157a2bf4099845d110e0074011886b12e608cc033828f14ea10642fb87f288bb051c36486c70d962a3425280790b2a109c35e85590aa60a4433787e10fca1f9c3f187d50f721ecc3c5870f0a860e3c06c845d069620be04487a788f629ea3d2c6c90d8e152c1958013002a01e43658a8d06ea29042ca84270d9a1af42ae833d0f4a04d443580230466221c3d3862f0bee1f3e20c821d0f9d1e9e36486c70d962a3414884a500f2165435e87a68fff08744ee47f19782104c1fb8a748f9f1b243638a7500f227742fe87f086eb1f3c1ba85f700f21b1c364802110d610ac11986cb151a1af4013802512e6221c2cb828f09521fce3d3862e8f9f1b1c36487cf14e91fc636486c714ea1b344ee861b00d22b0a3e7c7cf00f2107c36386c9004221ac119814d0d962a3435e833f0a960cac0088027028625cc49f859700ce18bc03e87d70fbf1ee438047cf8d921b1c03c833d065617dc2fe89dd002608721bac55d0a960dd420c47a58d9a1b2c3ef407b846610ac03d479d828604cc49f47798d8e1b244438841067e15642a9833302b20484476808f14f611cc24880090122031a3b9c6cb0d8e160433047678d921b1c048803b127e1e745904761868a0e5c1b14755872e00da3a0c5c50add1bbe37788e711a603b445246ef8dde248c0748a228e4f03b4596471b9f0218c2385c0790d961b1c515859712a51bbe07580e712711bae03c86c70c4617f45918bf11786132c53446e78d8e1b9c45c46e9856206f2373c6c90d8e27744e99011135d1b9616984f70d36405433644618aea0ffe2c0856e87f3124c1408664875b052c27b808d07f101e603c82d18d961b1c76b42b3832e076638681838faa1d020acc03b001104c63f1870a81230cfc3d240798d8e1b3403c883d00121b3436486c7067e0cf4195803d007604c410a8ff513b224ec03288670096012408885b704b22e040488b6282631b2436386cd1516154c2a58333065600f401d803f058213845658a270d0a2a02089c5730b5d024636686c7067a0cac101821513b101e636386cd012201e444186c70d961b34544829109521af42a5833f067a0cac00880130042007c0a182ad026a24ec57e8abd16c204c40928b210cde1f743778761022608545be820313b1044e36486c70d9a2a2c0da82bf144e0b24159409182b21b1c366807911061b2c2ac8553067a0ce4199832b10ce0eb40898013004e28f421481830b2606b40ec89d9043a15fc2d785730121076636386cd0d962a2403c8883052212a40a586bd044a0ffc03f41838d8e1b344338113004e28f4214854b06560cfc00881431276004c19e83390366076410a89d900ca060c5538f1b0b0e2b0a0c1c6cd0d8e004c19e832b10ce044c0138a3d08520ce40d981d9042a276400a855d1f9e1b7c0c1846083b3055c36386cd00f2220c0a586c9151606d40f2899b05a208ac0ec807f0eaa1fcc37d46df8d9a1b1c2ae8fcf0c350ffe7e486fc8307044c36386cd10ce1b2c5448079110612a40a586c915161af4537818313b2186c034822515862acc03d83ff07ea1bfc55b86e907b61ed408884f30a85060e36686c7067a0cac0c18215043a170c30a41138d8e1b34433896f045e01e444183ad02b2000c3658a89052212a40a586c915161af42ae85590aa6) (ReplayFast.packedGroup 6 0x1f4e7ba81be8f1b00ec54f8587075600f402485530a960ccc19582c109c22b2c3c682b1099628423e7c2a7097a1e9e7ba81bc8bff17fc2fe80788f4b2c942658bf68f3b2c941588bf68f1f01a4427806b10a901a6033806912011e3656183f50b1a2aca3c5c6cd0d8e24bc49685fb11f91de65c58641170d1d9e13380a28e8b294452785cd13091cee08886cd0d92290c048c5f91306173452340498e7615742a5833d065600fc5bc8aab0e2a2e1420b821b07fa1d145c080490c4616045be404981221b3436489c1125a29b403288630096012452185d1131d1d162b485630d9a1b241f585ea8e2b15a42ae854b0e291cee2b4855d0a9600fc39d87158e2a1624209473b955600fc5bc858116fa2dc436686c70aba15642a5833d06562e1420b821b07fa16345ba83a907161c8e4d88a390bf628d2379c12500e6000479486f28e2b1b34363833d0656186c30a858b04291c360a4808f051a0362381c603075e1c0679187ca8dff0384050465586920424228852b0285194e17386a48c5f10b47ef44f1886a13ec2b044a58d8a18ba24ec5030d45117600880cc88b70b4c34e44278ae626ea05ec0bd052e089a1c6c57706c50dd62568527085e1582166c5430e4604da145c5550a8a0c040a1425b829a13d408b425982920b3c08b40ef80021c540774231807e0f02113c4b101c504ce5f0820516c1044e39d817c814b09f412640558d921b1c3658a8d00f2029402a813302262af42ca83971481044e36686cb0b060e540894133814a1c3c02a8aaf158e1b2436385590aa6089c55d4055814a04cc1cd8054817300f4004405581721b2436386cb151a01e419e833900aa116c2cb825b12e5015609986c90d8e1b2c546807904b2165c4b980a5072e1b1c364802d10d6022411880550d960b34546425981121b2436382590516221a12cc6c90d8e1b2c54684a904b10a2e09980a50d921b1c19f854b065600ac06d886b02862bf449f806714ea1d9c7e842598d921b1c3658a8d05222a4435e865501b104ce05c80a506d21b2436386cb151a01e452084270b2a12941c6878b0faa1c3412c8a9108b60224099888705220362099c6c70d920a2c4f980b900f21b2c5468a410b2a096422d8a91084e12940528369071a1e243f187b30d7a0cfc2a5832b01b6025c049814315fa29ec476893f026613c42a1428b80f21b2436386cb151a29042ca82590172116c0448a91084e12940528369071a1e2c3ea870d06ea210414580d9110e036c22e445b97c62cfc36486c706720ccc32942598d961b3405285830b5e15c41ba86c90d8e21041bf80791482109c54684a506d216541c6878d0f721f5c3f380b906ea1b2436386cb151a210403c86bd0aba152c337831d0c6218bc004849d04b217dc52f83b9082d089e238845514f507662df86288173089c04481570d921b1c3658a8d00f202e4118845b005a00ac4b988870b2e0a3c248814b0952076406c445b817202941cb80550462089c04486c90d8e1b2c546807910d6116c2cb8973059b00bc16688868c5315e479e445b8d8e1b24435814d017202941cb80550462089c04481570d962a3403c86bd08b617dc31787d30fb21f543b8870d0e8a12444b9802f110e0a444be4491851e066a22dc0a501720e6c55e822706ea1b243638841067e152c19e832b08b606742c8818d0062086c06d814315fa24fc09290071641116e5f08abd0d921b1c19e832b09222d8205cc0a506d20dd436486c70d962a3403c86bd067a0cac52084270b2a12941c6878d0f721f5c05c8abd08b621ac01a8233033a18bc5b085f7092308243ff445b814a02e436486c714820dd442084910dfe116a248c0a506ea1b2436388410aba152c248800906fa0e0401f8589082d116e03c86c90d8e1b2c54685950ab2154c5cb847108b629ea248c0a5017201e436486c70d962a34520859506ea2104248845d80121d9c57e445b8d921b1c420834d08ba297a05cc6cd0d9602e2113c157014a0dd436486c70d962a34420807908b621ac3148a410b2a089c37f87a48173160c05c46ff8af611741b146298d921b1c3658a8d00f20e5c1cd802d0f4a18a44b9445b80f210ac119814d014a0da436486c70d962a3403f87030dfe1dc43ea87bb0f1e1c3422d8a410b2a12941c6445b814a0dd436486c70d962a3403c86bd067e15642a9854b06560e5c1cd847b14f6128438087a5158e2f8c5d0859708b625cc2a1802f110e1de4148879d01ad1e9636486c70ab2154c23d8a7b0e0211643d38b950e1f1634782470195d22b6422a858d1e0a2b7a29dc03f0011107e1ed803f00b902961ba86c90d8e1b2c546884100f20cfc2ae85590aa60ccc05285930b2a165c520897304620ea4017802d110e21ac14884a9085608a4044841f02b2048220fc0890d921b1c19c833311da023c0468a7b13e60d6c136816500c50d4619e833904b70b440d940a5814a08c420f83a500aa1b1c364825b10d605341a887b90e0201fa1a8c6c70d92096c43580a5083e0e9402a82310d962a3403c86bd0e861f5c31785f70e1e05d40d18973051e066212dc0a5083e0e941ba86c90d8e1b2c5468841005a00ac4b98887051e14ec3d2835104b6267a1a8c6c70d92297c03c86cd03a6173c2db8bed17320d443d38ae28f4b1b1c364853b14be1b2c54684a9108215642a9847b0112)) (q (ReplayFast.packedGroup 6 0x5944d0800917c6009c43543f9809215a42c3832b067a08740e6804f067216040f281b286ef24bc0328864809f163c2c6804f110a1f6c024856b0ad215742a5837708320fe44a687338a9615744a384190d8e0cf419582150ebe24b44e386c9138a16043bf8b608e2b251c3af885302fe1ccc3f687490e2a2eec2018bf68e2b2154199832b05821c543ce82b108062c5a42acb7508062e1238ac75f067a0cac10a86cd0d8e26ac4d785f9037e2e121fcc94706ee22143af833d065608541fc43778fb6013c442833d0656251c10a86cd0d8e15fc30d871516c22df44cf83f106ee240c23e89a51f0e21521bbcb7d11fe3c0c45c404f867a0cac4428947042a01242b5804f0b121d7c1bb404f8fb60cf41958885128e0854024856b0ad215742a5804f0b0e10643af89671285013e2c9833d065622144a382150b0e1d7c027437791d20ddc00448a5976a188c5d848858b1e0cac19e88a50b0e08722ccc6cd110a16642cd85971469166636686cb14d6166451b48a58b1a22923bfc947125a1b2c3638baf17c22f9c5e0867d07661e4c3f6877f0e660dc479a847d04de1992452c56912fa01240e882bf0b0e0fe62c0804f8a9615744a38419067e3fd43ed86cb0d8e013c4748be1121e2c843c5812507f22bf2027c54b0aba251c20c833f1fea01242b58559075222940048021009e250c47e8b21024a2bf2027c33f128e3fd42b485630d9a1b1c4968f39120a100c0278b1715ee04944834905867e3fd43648bf7164a2c045f98be9024a1a3c482497d928e15742a5897d0b0e10645b38853009215a40e889470ad60cfc15f8f3f1fea2c4457881250f1525f62c3894704123fea4b3c92d129b13641e34949801e0d623edc58d0fb5250e36686cb1286270c2cb89c0928301e4539859712cd24fe00a80088fb7163c3ed493b80260022487cbaf08062f82474c6cb121d221636686cb1109219e4a6859714291f6e2ac854b12821f6a429cb5708062d9a3edc9470b0e219c3af832b067a08742a5855d0832160436586c7067e199413782810286214c474817f0e661fb43a4893b12921f6c49f49498d9a1b2c36486c71382271c4e189c5134e19fc5dd8be70b2a256249dc9470b0e16042a5855d08320cfc19586c70d961994140814310a60a9c124893b13421f6c7b18b748fb7100c3ed493b9ec62e1a47fc33306560b02474c93b16ad214e36686cb0d8e26f44e489cd139623fc2fc806717c2214c4748595005a26ca433c54b0ab2219c4a0c8a50935219e4a385870a96157420c80490aa615a4195833d043a074415f84df1f1a24b436586c70cca219c1408249128226fc4d0897d17f125064a08bb504122d5a4a0c93b04121f6a496c98d13062ed2433c54b0aba106436586c70cca0a04496898d10cd24b619f8ff5164a3bc458081251261243e487892d129216544a049ad8d9a1b244e085cd13891d7e3af820304122e123afc75f16a526964a38baf16c2217c4cfcb7d04062d824cdc3711de61d22476c5690ac61b34364833d066623b40fe498d87fa100c5d449858d1e2eda4c1c3f7178d25f64be9031163d25f626484c5163525ae36586c700f22a142cb896a92f31b34364807914fe19fc50e4977977625ce3208bb692e31f1c3c0496392c60ab24b7c1ed0bd9258e4b1862312db19045f649638cf621724b0c64117c524fe49f8bba92bf0fc446c47238d9a1b1c39149599e9605fa4abcbdd0c862fe23edcbd709022c023e3c7db0f8d254e26583b2928f2b2c4a2c641158d243e36686cb121d220e0bf86dd80021b7439c48678d9a1b1c43389bc90bb1b3436586c910b90ab636586c700f20ab44418599147d24fe3228bac92772bc42408b5e91d31b3436588e8925b165c2cc89b690ab15a42b186cd0d922ebc1b8877f0fda1d240dc81d30bda2152487c9d5128e166c4da49038ad6136422848ed87be17aa474c9cb128a165c4e448e78bfe1b343638a130bf6285a46cc37111a700043bf87ed0da522e65f38b2105623b9a452c0490ad63cfa443c6c90d8e271c4e2867f0cfa3d62442c96112c616544ab48838d961b1c156897090d71b3436589c3138216544d8486794ca17ec53147998f321eb43a78863908206fa3e2c7ed0f89217e7a9817e90bb2a1c4b6859b1475215e345868500a921560e9856317be075c0b78b3e90831a243418054907b2fa41fa8bb0905f15ac2b183628fe719ec51047f18d920444506867d14151e361e68b1480931fc402480430dcf2f3c2fec6411795012601f8048809f17e442b8067120501364bb85f912e901262b185690d9a1b2402685ed066600f419582c1067a1e343f9821b0fe2012458d86e7178e2f3c5e182070bfa0ac44bc804f1349013601e804d007e1b9a026c03f066600f419582c1067a1fcc10d87f100922f1c02685fc8fff00fc27047f3807a00fc38a47f180761e3401e83ab0e2a1fcc0248727867a0cac10d83ab0aa6152c19982c109c21c9c3f889a71422081c3d247f18756154c2a584e1067e3fd41fe87a5123601ac4d447278756154c2a584e1067e3fd436486c70f3a081c1fe878b138e27144df867f0e4d1e363c687f10fe700f41d586e78aba152c38a84168bfb2c6c5e782b10aa6152c27086c90bfa163c5ad8205135219f44d645fd8d8e01e437385fd142d1e363c687f1807e2ada3f0c19d02dd) (ReplayFast.packedGroup 6 0x1247e747b982923e123d6c0491e991c5631487148ee3010c4a6470d89461c3222dc6c108b508b6361822c8b7318a42dc47638d9622ba358c23d1f8119c636186708cdf1b0c33741158292045208bc149022d1abe35f86ae8d5b1afc35846ab8d7e1aaa34cc6bf0d5901de0a680768cdb1b0c33646318d821a6203fc14d00fd052e362863081b3052c06c40d582960352069c14b01a5035e0a580d68d371b0434d469f8d821a7a34ec6c10d3918b6362862c8eb71dc43ad47258f721c92370c7630dc11c663d687188f3f1f543cf47578faa1d5a3d4c7e30f511e263f187888e2f1f2438b47b58fda1efa3d9c7eb0f79150e3dd85428f631ed42a147af8f66150a3b6c7b10a851dae3d7854286431db419046cf8ed60c82000c6cf00011b8637080008da71b4c000490f8d9a0124363861480fb053403e4137828e04da317c5210c5d1276364849c8ca71b24329422782a6089a1c6c343071908c61a3823080f7053403d49078d8a40b236fc0490dbd214e1a18fe081f3053c07c47a586863eda3c5c5ff1ed904860a8812086c70d0c1b143c3868e0f0a0a1c14f028504fe0a7813e8c7b1b3431e463b8d9a18ea31cc6cd0c710d861a1836086cf0d0c1b3444d869211321c0c34507010df61a2837c86ff0d141bf444f8692113a228c34908a10efe1a383be878f0d1c1e340e382a6038a1e0c34707810f161a383c48cf31b2c33c413d829e04f20a0c14f02811aee36386ba8d4b1b2435246a38d921a8a350c6c90d411e1601e890e884f0d0c21340bd82a602f23b9c0451f191dbe3148b748ebb00443ae473f8fc61cfa3b2c3210a863f2c3b746f58236041a375c7650641106e19087710edd105610482071bad087e20d85490829086610c8327043d18a64bb82d10c52012437583490f4a17142b785730ae215d402286cb0d8e198c1378773092611f437a855d0a960cf419c833306561064429821d07860f1c0e681d10896016412480a3128e1e145848b6d169e2e945658b2d0412003c20186f28f0b241c2a5833f0656050c3c583710f0a1eb439c89831289251e3648bf7168a2fa45ce8bf315ce1a3c22f825713d11e9616886cb00921b1c331826f0c521dcc23e86cd0f4a15942d785b1070a064c08989608f4b1bac024855d0dea152c20886cb0d8e198c13786290ee6124c23e833f067a0cac10e814312fa000c0e882bf0f4a22e41b8878b0f0a1eb439c894713073cd4578812516211e962a9854b09c21bac314877309260cfc19581430aba1bd42088bc715862c0459287a5125a0494495497d8dd625d61a480b892e715c44c28bb092c325845b64963879a2e3a314c62905a2258c5b6496780820afc0e849638c5225863208b689297012436586c70cc124be36586c700f229cc2ca8a38921f16fc0f681ce917324b445c48859e1e0eca36cc6d9000118a63148885177505760ca815c910b18a437a8bf7110a1dfc2018aca920b191c32689ea910b18a437a8bf704122b2a375c6cb0d8e012433086630ab2152c776462992e6258436586eb00921b1c331866108fa09bc2b28885120a18a41b8890788062512314c7850f5a1ce40be864103263c643148962920b1b2c36380490cc211f4331826f0aba15641c283a9022615ec3208f18920740d41b648ed801e0d5a45cc3f5156d1d061a387408dd71bd402486cd0d961b24363855d0ab2152c33186610502126c1a4856f0b7e171420886eb179e2fdc5f38bf12006188c5358a6d10cf191c5fc46eb8dd625ca42ac0790d9a1b2442a46eb8d960124363866304de0a04330847d0ab2152c24d83490ade1bac15f89030aba1bd42e284110b7e219c20e8bdf0efe23b47b648678d960124363866304de0a04330847d0ab2152c24d83490ade1bac15f89030b8a157437a841111721b2c36380490cc211f4331826f10cd240e2e2855d0dea152c2088bb517c2219c47fc92d1585219e36686cb06e21e143d6873902fa21040c9886714251bae2ae86f50a9601242ac86cb0d8e1984331828109360d242b785c5082216fc366855309c222143758baf162e2ea445284cb14ce25e42ff81c7139d1bae2a5855d082222e43bf86eb1eda2f7c476c68f17c522e61fa85fc8dd7154c2a584e10d9a1dfc7b686eb0bf619f453348858dea3fe242aca130cfe29b23edc64117b11bd602486c70d9a170c2ae86150a96104c37a87db10a7011419f832b09b20afc12882810ca91f6e37a80490d961b1c2ac854b057e3bbc128435387160d4a3bfc0490d961b1c33186610e6709bc23e885e8deb1b1c02486cd0b86185430b81ff07e2252c36586630cc209bc140847d0dea2a9c5ab8af116220dc40928fa08def1d8c37b46f590be2acc58b8af7024a0fe67ca817e830b1eb437a404f87161df478483528093013c024856b07f20614004471596ea2df41c58b7087f301242b5893f0b0e1f6c4a380490ad615a42ae854b08320fe4399892d129a23fc128826f0e291cce4a3858707f21d7c2a5855d08320cac19e821d0fb6013c024856b0ad21dfc4a68733134621aa3bfc9470b0e0fe43af854b0aba1064364832b067a08744e286c7138e15a42b186cd06660b044d3877f0cfe17b44ba89ad17e11dfe19983f90656251c2c3875f0582093c2a5855d0832013c3bf85930e660594476477f8b0e0cac19e821d009e01242b583390366)))) (q (q (q (ReplayFast.packedGroup 6 0x2636092807292f7064c793494380921b34363840b0c292506013833d06562bdc4a1840b1281250e57b83f1176e009c0ff82d10efe2da24a0c2d10439218e3a58862925f0cf4195801b0439009e013892f0e1e2f643228bf8925f21f4013492d85a23e9a43ec6410e2921ae0ca817c90cb08240bd4855802a0e02428c5bf03da00f40e647c98c862f423b6c3730cc11c9e1a2801502b11c56321870f17b91bee38789568ddb3ee43b646318bf2275a312c9a70d9a1b1c31289ae8c4f2e1c1038ac68c4b17e44d540ff8dba05f2013c0ff15c225ec0138571176a18945b38ac30c5224b431845b98c520cf419c8333065616e43138aab1f4e18c63af87ac8c4f17fc44387ad16d917fe1038205154d16e63b785b9110e2eea07fc5ff0d961b3402480270ae216c40c985af070a25ec2ae8ae10a96104431486c9035a0e943138f1b02f603fc39c876f171e2acc59c901b001e26341ab8887138a270c3278bf88c4f18942ae8ae10a9625ec20885ff0c520cf419c833306562d5c7d383f5154e081c4438b6c8c4b009c2b886ec8bff25ec3148b790bfe081c55b45ff92f6009c5d4857101fe1bb45ad40ff8f921eb2026c6cd0d8e0132013c97b0dce2b8407f8629170a1c541a1855d0a9625ec208802700062b0c0ac8726804f03fc2ff8ae117c215742a5897b082218a4561892d00261d7c4358027128517fe313871481ff03fc1bbc3fd07ea2aca100c19d137103fe31287150aba2b842a5897b082217fc1a186290092080407f89b90ebe2aaa07fcb8b0e460124363854b0656009c01680ff15561d7c1bb819104fa050a07fc78b0d9a0ccc19585fb0cfa215407f8a6684031894102855d15c2152c4bd84110f1617fc391871500921b2c3638201137204cc5b6867b1281080610382010aba2b842a5897b08221e2c1a586290b921b1c016887d0cf601e4432842b07d601f408886fb09e627ea312c7150aba2b842a5897b082217fc39183430c52172436686cb0d921b1c35e89c7138227144e1892f12861894013802d005e214443d814d05222a8c57889a705920bc420d87fb0c8e18c2578c34306660cac0ac82c095471b244e286c7138e0ccc195867f0cfa269c4df80ff858203fc004492f8aba2b842a5897b082218a455145ff92f61574570854b082218a41c285ff07ea24bc4358aa396fa221c5f3492f95c218a44978b7d05a204ca497c55d15c2152c4bd84110f1617fc1fa83850c5224bc33d887d9716081c56545ff870a1574570854b12f610445d785ff10d60b442dc45ff8d9a1b242ff887d0b2a01e44eb867b177521f62ff86cd0d961b1c4ea85f913b51c562ae8ae10a9625ec208855907522bc4391871517822ea41c58b928e2b2bc42ae8ae10a9625ec20886cb0d922a8c1fa8afd0e2a271443e89c295fb15642ae83a915c2152c4bd84110e2a21aa551c5590aba0ea4570854b12f610445788baf15fa2c0443547158ab215741d48ae10a9625ec2088af10e461c542a9820715fa2a8c1c58abc960b2eec5d2838b17cd2c061fe8ab295fb15642ae83a915c2152c4bd841115e21c8c38a820715651a06340868700a92bc65708ffa92f72bc457b404d932a01344bd49958bfe1b34363898f0bf6265257bc5bd007e0f7c1e149b9802606324dac8e90bfe1662391c6cd0d8e1c8c2ff89b50bf226e2578c54b0aba2b8420c4ae98c822eea573cef31e6e0daa571c5790add2b8602486cd0d8e16ec30b4adf84da093a56cc5bd07851aa6119842b05a613dc0a487f90fae1a7434f862d029619ac354832095a713e42704abb847618ea557c01b03212a8e5568aaf0ac12a7e469836c95270e142d94a9187ea0eba546cfb91fb529063e387950e960ff41038a4103752a2e1e6835915130ec422984bd089d2a067ae81bc94fb099c1274a7b88fa29e6229844c94eb15fc2b74a738c3e10c431f49d383a6274a537c34902b129a636c871701e1299616e82350681298e2c4837e94bf10dc31f4a5d88aa328a52cc0011e123bda529c2410c75293e59a86ac949b00344ef89b6949309a40b84a05940a1e6a520c3af0b9e180a51fc1bb0dc61f3251ec3a50f49261636b8a170f2a261251dc40913fd28e651c805c92fb0fdc4be836c94730b8c0fe4a378ae60e541b14a3593be0d62519c469089d26161c28984944f12f423e84509447002c64c4a1793be0d5250ac6230b39284e153894c941f040c0a8811b0ac128360c2874e940b1b8c0dd4a03872e0d92500c2910ec927fe1c8837e93fb081c0dd49f9885a0d8a4f9c3f506d51c96392832093e312f41d949ef840605fa4f4c3430ae615ba4f2c0db006d277e784800093b3080c0dd49cf8af6074c4e789d3832605ba4e7c3c90b9e0d8c1c2859c939b0fdc78883ae93971e6c1d749c98af605ca4dec3e906cd26ee1838142930b26141bf49b7879a115c78349b388fa0fc41c149b18dae00043a58f2f02c706f40b189a5854e22e24d1c03b0c4f0d0c00441d58c4e07542e949a18f6e20124cfc57b06cd26161f883ae93070fdc36a836e92fb0ebc4bbc38507920d8a4b0c6d31de60dba4a6c03b0232041a4a3c397002a00ca4a2c25302c522e6129824e915f0fdc1b847ed8c5a1fae2f887b08fc705245694727836a1c9a372c6c10dc91f5636090268f9317dc45c44238946108a3dfc34320311ef67f48fdc8f77) (ReplayFast.packedGroup 6 0x1f6a32ac1190145189632283b981ea255a1bccf2f1e9103d638780f50bee18942ae854b08310dae0c28072867f188c15640f58c4a03d41de8443067e0dac4d3856712750dae2b280490d9a1b1c2ae861706d61eea19fc565088618a44a1836a81eb159407a8187807e0f1207ac6df0aba18941da845107721f4c2b380490d9a1b2c363833f0a960cac0a18655020603d41bc86290f76198c0c389a68dbf15943ce86290e461b7a452ca0d00e51c8e02486cd0d8e0b444d386170e451b7e3ce86df07b6229236fc62913561b7a452c32b066618a416088a517ed242e48c890b015621d2474c67d12451e762b2894308860daa312c5650ace0ccc19587710c4a25a416046258aca218c31247238f3a23a2325c045039d18962b2890f0c4a1c8c474862911ce24bc32548e990822e2a391c625049e1c3c2b285670ee224f44aa8565121e1e740da8027067a0ccc1958013043617fc39188e903fa252c02648e98aea05a458288e905622c824a5c1b5004e252a4aac565121e1e740da80270aba156419e833306560ea42ba81fd043601344a5c99d05622c8c0eb8b0c927b159c29d4625927a18941958565121e0cf438786290435192e2b3864a927b1594487844317ee0dac45248e7808a0742452cb9d004e2fa43148b85114a2d140eb800f150122965ce802717d21b242ae85590aea2fcc1d489af0d1e2822312c8e70c49218e01f83db07851f4e249894a8e0707f402d45cf8c4617dc2ae85530756173c38183f50fa63eac2bd896312791f4e3b78629004e1b3436586c9067a0ccc0fe8b3903ae266432389968e0717dc1d5855d0a96104431187028f67009c32189c68c4f1b2c36489910c8e264a1b5c70f17ad016602c86cd0d8e18a41b58a2510c6189c2e787d31452186c0ff88a50c822e2c56583f706da1df43c087b30e9606ec4e7899c914b21a43208aca90d30fdc7c547d395d2189a2e7c55d0a961044313836b144a016431480270d9a0cf419588690b9e1dbc4528bb51566086c1fe896c8b9f1f4c77480270d961b2419e83330e06173c2e5899314e207f42cb896502ca19244f3493d804e1b3436586c9114a3c82434c02710d222945da8b010e071b34365870290d31f4c77480490d961b1c4aa47d38d9a1b2c31183f50e0724f4535462786d628943148059176e21a43e98bf30c460fd4313870290d315741b58629170e2edc51286cd0d92152c4c0841117e6188c1fa8a6d0ba221a451f8fd6930315742a584130c521b34363833d0656186c16882148fa718a45c38bb700921b2c36387d307e225561d78ae70f251f4e36686c70c3607fc5fc88410d021f4a431ca1500b228942ae8553004e0fbc2ac859307520dac314898310c619043c64863804e1b3436586c9067a0ccc5168a31145e255432885971302218c4f14983976e2e841e68983158d28960138bed004e19045f84a1580921b2c3638f3692ab1b343648a2d0b9a28c2434c02700920cf419981ff132a07f410085fe90c72aac4aa436b86d60fc45d4805910c6012436586c70cc211f41b748638c522de402486cd0d961b1c3c38f550cc609bc1688b5b02fe07fc102861b178d0dae3148b791752009c5e1805900921b2c3638863178e198423e836b0efa1e043d987c7142a3f5c0c981ff040a26e45ad48638c522de45d486df03fe0db45e788630f01016643480590df5276e0f2816e8ebf1d7c561499d804e0cf419c833306562fc45a781d7171525b610389c0927b1b343648efe90d3164c02c838500921b2c3638bcf160a2eec1b183c90cc211f44e68aca907f1c3c775483b8e1e3d1c5e9478d979e0f345d245fd802a0dfa02cc05900f219ec2fe46b18f1a2c6a2fec0590d9a1b242a9854b0d62136c2fe46b180b2164c1c2885d0d921b3441d802700921c3c314856f0b8e1ac44208a248d631b2c02486c70cc61c3c314833d06720ccc19582c105a209240d9817314de1ac436f45fd8d0229fa156c67b00f1016601385950bfa2b844b685950b9a1a3c2e583850d961b1c199832b10821a0433d8a2b055a20fc4ce8111150a0b0402c805701fa21a47f3893d158e01944ed4ae180921b2c3638629068a2b842e688410cf615bc51581c313392b8631480270c8a271e3878bd28bfb17f42ca8385138e2a0e013896c938f1b2c364802700921b1c2ae855315c2296c1f783650d022a0c4e3866095c30f241e68363156f19045d04aab82ca07f24b4c70f0c51009e0138968954f3d5c1d74a67832a05ea4b7c54b082d25061f5838c8f93095c0b045f5838a2f8a0ecc00f0be9009e36686c90b7e009c2b8896e804f009c5f180270c52071638787c8804f250401380490d961b1c2c989690c52076453381c5154e198c768870b0e292a9e4b481c51282299c0ec8593004e012436586c717f2198c768870a838b07144b44aa3868a24fa533c6290e1e154c2a584da945315742a58412940b0fc442f49fb85a2085a4e3c5530a96112c26d496985a225a24bcc26f04a609324b5c5bb0add254650283ae8e1725443854969934e009a385c70b10ae25aa0e2c629068a009c0e2893e92a31b3436586c912d2215c33e8a251452165c4a849698d9225e44e3859712d219fc4a749c78d961b24541867f143d270e2df856e935f2f841c58bb49283009c4a0862913570b444d3c33d065608524a0c87d1281)) (q (ReplayFast.packedGroup 6 0xf247d580a0809b1de42b286c700921b34016861507e2185c0ff804d012202864a883af0f322672048c04d0ef2159436380490d9a00b430a83f10c2e07fc0e280f5067a0ce4199832b03aa2d3c4ce80a1037602443a7874717f20a3c5968f231e5e0ecc77a84c715da3df45ee41d58d8e159402486cd005a18541f8861703fe1de408881c50ace009c0ea8573067e0564591433f8d8e159402486cd005a18541f8861703fe1de408881c501ea159c0ac86b083ab1b1c2b280490d9a00b430a83f10c2e07fc3bc8111004e01342be80910c822ca2088c4cb05623d62026c7790aca1b1c02486cd005a18541f8861703fe071407a80270af615d4147804d014204440ea8f59099613145918a6f17a50756013857517be0a9c3858169049d044607a80a1079a2ada050c0270f1a2fc2026c5650d8e0124366802d0c2a0fc430b81ff0bee009c36586bd12a20ebc08881d30f221e6c3e086e3037e0b1417880a117e22a645f38bf903aa013428886ad100e106c335859b14a90286153885701410a3e07a85670aa6152c0ac84e0838b159436686c7009200b430b861501ea15742a58ffd08250286364811114a219fc3f8409186660cf4013857b03fa159436686c7009200b430b861501ea15742ac85530a960cac01d8061042a104c08c8013072e29bc02ac47506c1013636686c90e8900be02082bf039d00b6048804d0ab201542d2855d0af600bc01683a902d2059c1ae85530666018c7f781210f3a0282048c055009a16941a84079879a076202ac04d01ea009c19e833300aa01e40b381fd107e18a203cc28f01ea009c02a8bc3178e013403c857502d22f2c5e0862308a901e607a805516f2009c07a805517862cf40eb8bc70d9a1b2c36480791782188c4cc899701ea191c5e54079804e03d402a8bc3167a075c02681930ae62e4c5e58f270e561d2c1f980f5178e15742a58411132a06e44208bce80ab01340c980f5004e15742a9833d066601e42b9857507de289414781fd01220154001801f00bd0246199833d004e07f436586c917e62d145ce8b85079a075c4c581c51311015603c857506660cf4013828f03fa28942ae80f50aa615cc1f7804909de0f3402a837f0aba03d44b7405582221b34364855d0a96104439d809100aa174419f44ef80f215d4199833d004e0a3c0fe8a250aba03d42b9854b06720cac5998ba116e2075c2778411171e0fd4313428f81ea01242ae854b0c52005420b837e838b003c328864f118101e6013828f0af601e40e28bde8b371b2c3648a5b0b9a262203cc04d051e05a42ae80f50aa63eac2bd80270d9a1b247fd859b17da2e8431183cd00f21b7c52b459b804e190422a862317e1115636686cb0d9219344f68649150d0a3e1a8804c82d7002c3e4404d851e166c0b58ffb0c46013422a85f5079a15cc277c87d174105ae0b584ef009a012436586c90d8e1a041ae876d148d0d7607a80270aba154c1ae83ee8d031b3436581351ff60a3c2cd86230bea01322cdc16b09de03d436686c90aba152c20b8a6c82d713bc026828f02d603d401386cd0d9615742a9859b07de11542be81350d02012436686cb0d8e15642a986610e1e0dcc2388a6b148629841e6864f17411a062e5855d01ea154c01383ef022219ec37d459b8b3601e434086df8cf62fe2340c28f009a1a3c38a464d8d9a1b2c482459b8ae601341478ffb0c4617d2277c59b0ae63fec22a83fd07e2013455e839709dd166e013816b0b3615f22e8c1d7130d173e00783548b37013436686cb073604d22cccfc70f5d13be024837f125e26d222ac0f5107e01321f9c6430e1e2efa19fc62916f20fd43b74055967a0fd459c404d82d60ccc19e80270c5207f407a855d0a9610441478ffb0656015459e8b7903ae27ec026405582d60ccc19e80270c5207f41478ffb0d9a1b241f983f520061dbc59c81d7067e01542fc8998867f03d41478ffb12e60cfc20e43f382d60ccc19e80270c5207f407a855d0a9610441478ffb0aa60fcc4ca878b133a1744347873b07de0d741af85990f7d0fce0b58333067a009c31481fd01ea15742a58411051e1b3436483f3133a2e2c4c9898f0b9625421f9c629067a0ce4199832b0d0221047ac876f0efe24b2147c02701ea3fec2ae854b067a0cac5e1828f0c52104441e8b8107e62fc44fd888687e7009c5c08207157d0a3e013883a82d7009c07a857b0aea05ac5f687b3004e2f7c5e1855d0ab2152c20883a9107a16620b5c55d01ea154c7d585750af63fec36686cb051e2f2c5e0862307e611542e886470c9a265c0b589ea88ab2f045e58b930d9a1b242ae85590aa621741d4870f177e11c422a8a7687e71b343658f1f0dbd0a3e2ba857b1ff60a3c0e2cbe3172e0f340e2855d01ea154c7d5857517c61b2c364854b08221074523864714890a3e2bd80f50d9a1b242a9854b0c460a3c1e68ba10b9e0fcc3878b95174a136c2628a7e87e70f342bd8ba101ea1a3c3c6428f8c4601e42ae80f50aa63eac2ba857b00921b3436586c70d7a156436f8a5512b60a3c2cd8a2d07521c8c54a87bb14961284277866d0cc21f9c7678a430a320fcc3db47bb8ab2154c3cec70f08e11c8e36686cb1e3d1b7e36686cb0d92295c4ae859714b518c601d811900c118961e48060855b173415643b980aa1b343648631138903d607a83b90c4a) (ReplayFast.packedGroup 6 0x197445849c18bee05540a7884f10ba0894499860b120126d62fb8155029e26d4073884f10ba10844998609125526d62fb815502a2212442e842111c2182446d46958aaa0cc4352814f02a226cc47286910d2a2faa4d9c0e709ee24da43cc14f02a2054c43c80e710e1166636182910952166433749af8bee05540a7814502a2054c48d885b1442232c43f8a1f0d8213dc14884a90cde1f943f385f110ba28743048a110a3610843db49ad8abe0cec2d4863e8e4b053c0a887250ddd1fce03e89290d9d1c962aa83310d4a26ac4d387f2826f029c1438725026d26ae0a781510d1619fc02449a7829e054433e802d805a24824cec15502a20cc419d81fd007a01724ccc27f04a11b561fa836506ce0e141e486d513e51c0e19d833102a20554381499789fe04822a5c4ff0a95265615c824e93270adc12749918a3e126a4c7c00f07a11286250864f0cd91cae2e2872a93170a7c33c498987b20f124c3cf510682298a335c3fd041219aa4c1c381085e0e0a4c0c125015d229645281be92e70f1421683c692df1a8c16d896d84c6093a42ac39710a925a615f864a92cb136422847bf849e0a4c12847b387b60f021dec5bf0af21eca1ddc3bb076a0ef43df407987ea01e4770455d885a0ddc228855d089d258e23187a492bb17041e3495b84f609424abc4ef0a420f124aac58113d1252e2af855507de250e0aa815100b924fe3228bb8927b05540a9892d006524be55c84d9153924b600a855b02aa157c0a983a9120a00e2491cb2b0c822c9a487cf5f02bd1a0e34185d4920b0cdc19d801303651156188831308aa045a47fc7fd0d5d23e63228aea86730cdc198900e811f023c046833891ef0a6c149818e8bfb0e6c2fe48c1849a222e16a8250910f15c453a487d87ee2362433c4031e652176119842b0949088614884a901ae088403e48578a62050a420c85704a23e8c1808141091a210242bc30701860504420c52508a120be1ed882e83ef12cc255838083e307dc0f882ac907f07bc0fa82ac907b163c2b7483b878a10cc3f8c52108310dae1b587ca8fb70c3429881408f3b07943ce47d38b8a0c1417e88e68f930b6c0e747bf8af6267c1e283630966148427c842f05a10d0628f83408f7707fc0e647b380061e760e781cd02de05cc3cc82d50f391eb62e2864b039a1e7617f823705591e660d4816e8f1b06a40b8478b83ca276c14d81728eff14ac0a04779887618f23b7c19d0ebd1db628082d0897709ac25d475f82de0b740b847458932032a39dc19f02dd1cae02283c28e470b540b947218fc206742b1818e8e2b10b420b470f8cc619a425786788e1714b435d46fb85b2016a378c591155d1b9e29086df8a4e1142366c1d105ae0732365c1a313711b2621f824710a218ea1a0c4ad06811b1e1fe83b28d7b0a6433c46b183a219340e640c3860e030c29581428d030ff4335c3b30de201ca325c5c50c95193611e82d70559192622f83568c570dcc209462782aa054c00986268c53053c0a882bf0201189e0ce80308bff05440a98ad68beb115c1ac45d182a2054c04e45b98bda17bc17085078a0e1a8a11dc4310c1a08ec31e45a58ad2158c2f985ed086e18f22cdc57708d60d9c1b2844d089e0e8c28f8340827b14ac09e4561802205622aec4ab0ab3149c1684553879a0eba07ec3010a4a03f409f454b85c60482278c49308990a8e1518fb0822b13dc7dc8f831f8a1a7408a82b103b513be1ec8ad88977047404d44558c56035207cc52b01f1107625d867887e70e842da43b9807a073417f81ce872715fc319861886ef13ec280844e86eb18cc2f7435d9e9e1c1403989b30165009e0138a6486a3009c5074341804e13c219fc02706e90cf6013839285a3009c2b042ad804e0d020f1c63d0c7208ec0dcc1e3039901661e483f10785012607a8936805b03a44684027804e1b2c02486c70cc609bc42086450c8201641a3802d05a215bc7b585c10b8a2a0c5ec8b8716d22fcc3878205176e05fc3bf873507e21d2c1dc82ad0371009e19e8be7004e2fc402c8347005a012436686cb0d920b442b78b6d1ed617042e28bf71716188c10289d710ce275219ec02d00921b3436586c70b6216bc0c983850df62eec16886610cc60cfc5b643398e420d5a199c3db084d0cae28e82fb1fd90a3e46b892701ce282a0e2c88b11f203ac47b4059838a1bec02c41d58f6224a403f41c580b21c3c32287da82670ac40df40798996221202cc07902ea18a4373802d0d9a1b1c2ae854b067a0cac20982150c36016409981c50b722e120e2c62902ea0cf41958215005a009c36686c9038a1eb44e089c5176217340ea41338dce0ddc47f40598c5201e40ba833d065608542ae854b082600b402c86e7004e2df45ef841d026626b4147407985a200b436680490d960d442d886290dce0cf419c8333065601e21a8c02d00b20b445b0428f97c2009c5ef8b7d067a0cac55e821b040e0a3a03ccfa7035a009c5b1802d0d9a012436585af070a16c40c98b2f03ae0e9403c8b54867f11f41378112851f1b3436489c503ab25442e589c0838b06d42ff875e81eb288407388e4809b0104084402d809a03d42ae86c70aca0124366802d0c2a152c41f84128143075c4d8404d809a00f431480918ace24fa026c5650d9a1b1c024802d0c2e07fc30a83f101ea15742a98779009a))) (q (q (ReplayFast.packedGroup 6 0x544198855509d61a94468412f82aa0544423842b04661b140a288ea81eb05540a8808d01d2211c18b814f062a0bec095812705ee0bd437788b3117a146432c88cd10de10ac110408d829e0544046891b025e287407a82fb05ee1bbc28c89a881eb054404688cb029e246c2af833b025e287431d869901ea0b4c27b85f702a621fc1518a1f09520a442a0815510b609c40a284a10dde14743568805100e1edc20d8421044a284430689a88943157c19d863b02aa216c0a7891b028a146430489a91422089428d84210ec904be0a9808d10fe0a8c50f854102a2232c0aa885b029e246c0a283310aaa0cac372407b825e10ac11987650642043c3ef86d100f6049406a412f846604ba195c23305220b4c195812f825e04b419087df00f50cae16984f7085608cc25482910eca150c095825d00f50a8e2a0808d02a621fc0a888cb02aa216c0a7891b04e2156c0a283310aaa12841468287129e27d44d68659143a1bbc21586a5054603d450384f7094e0caa2a0c08d029e246c0a883310aaa1b0437244a1811a22c43ee84a102aa216c2ad8337028a0c843ef853d140e19e42d38541143922c60a7891b02a20bec17a86ef0cb227d23eec151011a232c0a7891b0662155416986e58d4a03d229ec7df0b3112860aa885b045e08cc4a789ad143902361388155029e05140a888790942039c163884f011a14d429e849f094e12a44988925126a0ad432b86ef05d6165420d822f046623c434989328b2b156c0a7828d054623c2175c8070d5d0ad60a7815105d60bc448686590ddd02360a784a101ce055442782c710f209c419b814502a20cc415a88f1045e0a342ca86ef0dca24cc362842b0f560bac4868659126a165c114807f0112023437e89090e7e12440ab826c8f570a3411787a986421c963ef807e8dcb05540a7884f028a157c19d863b0c1214644958901084201a41768a8f0fe5165643c828d02aa053c073884f045e0b1c0a2855f06761afc178841b0642201c3ef807f0a6e10ac35689330bee18ea15ac14f0942039c0aa884f10f209c40a28151066215542ca82b506260a1c148890d126a26b4499842b0cb21bbc32d89310a2a1abc40287b70d4a26ca15ac4a101ce053c1388151056a0bac178890d0dde1a6449b814f0cb224d432386e48dd7153419486ba8d330cc42aa86a48a33157c19d860b0c750ad625080e70b2a05540a7884f04e205140a883310abe155419d82b5044a08cc48089330c761a4c2fb860d0c16249449586ef0852146435286ad1366268215ac4a101ce16540aa814f109e0b1c2ad814506421f7c2cc8925056a0a8c49a42b58942039c0a78155109e05142ca82c706421f7c2cc89250d2624cc3758f8908361fec19885550d4a128416380e704e2053c0a88331067626cc49b845b0d3619442e68909038a05940fe81b505691a4e2af833b0b5618fa2ccc42900fd16560a786c50d8624cc4d6893489430544198855509421a9447244a1829e054444e82ef10f20b242cc88e3052212a4360815102aa2124138814f028a157c25085930cde1f743f487fd083608ac1128233115a22dc4708a530c1617dc34c86ee894309c45f786c102a20554424855b029e05142af8555067618fc5f288e10c4608cc2ca85cb0836235414788070fd21a6425086ef11ba0d6c23882510cba11422ccc55b066e19e41388151029e227425fc15502a612fc2cc85ad006116660aa8153006512fe0088ac9024a2c1a241c0c9014e2c1a138c14f02a20cc42aa81530d4a1c9413886590cae0324241869310f212fc07380f511be166445f44bf829e054c064855506621a9449b890d126202ac25f4693829e054c064855506621a9448d8a21143627d42ccc0ad097f2bfc3478b028907153419486bb0aaa0cc4352814f028a054c25f84c909860aa418b802d0d82166407486951216246424f87af0f52120a2ccc14f02a2224445e88c9014e0a1c24f84830f561c4406b42a9829e05442cc42718e4a155419886a5029e054413882a90b3303b4075868511450aa62a683290d7605540a8886f0552166434a80e9108e10ac21088cd0c12231a2ccc31709520a442aa83310d4a00b436084c3097e05540a281510abe0cec2cc87b70b261f9c31f866d0d261d9439e80e9108e08cc466473d82aa053c425823312390aa62aa83310d4a00b418b854d06521aec2fb873d055121be0a78151123e03a4467402d829e0544016473d82aa054434a80e905ee211c459842b0c16233234ac155029e212c2158421123a182448a4317829e05440a9886f01d221d2154c31506260c5c26184bf029e05140a8855f067612a42cc87b70b261f9c3eb863f0cda1a3c316891d01d22332138c54d06521c9435d85f70aaa0cc43528155029e05142af833b02a609c431f87e50552246c42d8a2110fe287c50e86c105a60a44254823308561a5412e841b025601ea154c155029e051415482af10f2039c49a8937109e1cf449947e582aa05140a8815311962394471884910e2238415482af0e7b1b0414884a9046610ac20d86958fd21f64336868f0c5909c62a683290e4a1aec2aa83310d4a053c0a88593135e0aa4157869504e2145e47180e7126909c643c8155028a05443618291095219bc3ee87e50fd21cf42f8841b136a16644e080e70a36145c094884911b6237c13882250c26) (ReplayFast.packedGroup 6 0xb2e39287d684530cc42aa86a2821b1294046831906360b3c165810d05a625fc4f08a210bc228740aa885b0856054c43f808d0b92156c03f82290fbe12a43eb85170296164c4c54607846610ac38d45fb82a2055442488cb094a02341158233115a17842e645f988561fac48345cd829e054447080e7126516b62dd8f968a2f129428b8a1e809312940a781510091145e0a781510a2d16662bf89e88a8305540a7892b10c201944df45198b7618cc2bf86168a1b221c33c44bf8b76221a252c14f02a2041449142178abe0cec19486070c7a161410b44a3846618b2250c23308561fb2248c4a91401120e2de803f07be0f121dbc55f0aaa0d1c1a183ee84e30f244a141999e560eba046c151029e0414046892282cf05540a883c900c63de44ce412f87fa081c4a840f581ea1a1433f893881eb23a448d408d8ab60cdc0aa814f028a0544198855502a609c404680f501da03ac4368845025e227c36282330856059c1db85f703321bbc17886a50d5a228c40187fd09d617c43b584a50952164c33c88a0876f0edc0a8808d01ea03b40a780eb025e227c1388bef17ea188c2c08be4876f059c0a8808d01ea03b40aa814f01d62114097889f08561b14406815310da09c4198855f0aaa1a9445184eb03321bbc1788bef17ea172c2fc8623112a225c5f282f50946129c2548899112622841ad85a307de0edc2b742f5828a3fb20ccc151011a03d4076814f01d6155419886a5114613ac0b38155108a04bc44f842b04661b140a281d502a2053c0a9886d093e12a444d86571141059e0468151029e153419485110dde1aec0a8808d01ea03ac076814f066215540b382c90d4a228a0b3c0f5011a03b4075814f02a21444377850f112e184c44682ed02a621b4286889b0cae22841488155108a04bc44f842b04661b140a287a8825f023407a80eb01da053c0a8855f067618ec09785110a1e1bbc3048896825f023407a80ed01d6059c097814f02a2157c19d863f0d32228c16484eb0d82164c0aa815304e205143db85430f5e1fe43a187110f121a6c0cc8893071e0d2c17a88a1135a00e217ac14f02a60544436855b0aaa0a4432780d90c3a22620ccc167029e05442af833b0c7e1a64451859302aa21140a9886d066e0cc42418693114222241488651045e124444780d902ae02241364167829e054c0a8886d094e12a44498483114104be07a814f011a03b407581510abe0cec31d869911460b2436085f702aa21140a9886d04e2051429b84210852225c44982f50c1a120c377888d11420bc41128291149d03d6046827102aa053c0a281510662157c2aa833b062e03d4448884b025e0664437829102ce14dc2158421123a245431d82f50c1a1a942fb86ef11f600b417c822505a6293a0b3c08d062e066443784a9025e053c0a880f5112213b40aa884b04e205142af833b02ce1bbc28887b70a862014250863b0bee1ab418a82a28943023418b819910de12a40a2814f02a203d444884ed025e059c37785110f6e1f9c402829104e219bc25085f70d5512860a7815501ea212c046831702a222440cc886f095204bc276814502ce1bbc288891d0f6e09c419885550d4a053c0a886ef005a1aa43118bf482cf023418b819910de12a4148812f029e054407a889109da0514198855502ce1edc3f3866d0d4a191c01642a384ba01fa0b3c08d033221bc0a7815101ea205413883310aaa0cec260850f122a0bd448e82a30dd6183c30986110d4a2fbc5e68be5005a17344738597038a15bc477816703f90a8e07a814f011a143c48a82f50a9a0ca435d859301ea1cf40a7891d02aa212c2fb885d0fae1f7c15142f58abe0cec304863a833304bc0a780f5011a0544250819905ea143428889190cae1bba097c14f01ea0cc42aa86c1025d06660a780f502a2023418b855b066e127c25389191222195c377867909061cf40a7891d09420554425833b0652164c2d688ef051a01fc37e87df0e7e1f5c0cc84a502ea17dc2fd821d11f5120e2af833b090512860a781551096157c19d842b0852247448884838b4e18fa17ac08d029e054407a889109da055442581450abe0cec2a1825d05ea247431f89ad0b4e23bc488822f0b310bd60a780f502aa212c11982a3829e055403f884a825f1a9449040f58662155435282f502aa054404680e9108e0a8c466842b0466053c09786ef0d7e03d4289831704e2051401684eb17de2fd43118be5097e21bc14884a90eca1edc34b87e70ce10bd60aa8151011a03a442382a3119a10ac119814f025e1bbc35f80f50a260c5c138855b066e051419885550bee1ab440188050be212942c986a5005a13ac3db84a90cf221ba151c14f02a204bc37786bf01ea055404680e90a260c5c138855f0676054c31d863f0bee164c34c86ad005a2004402880709d62fbc7e382a310de26b4166c5a700710a8e0aa8151108e051414884a90ce21edc34b84210836231c112860d116504be0aa8151011a03a44238271025e233428c88b300ca2b22097c151011a03a418b8271029e054c09782a310de196432b848311790a8e0aa815101d2211c4598065085608cc3628513062e051425482a311d504be07a808d0a9a0ca435d815502a203a4423842b0d8a144c18b81450c26231c03382a3025e21bc32c8657117a2324053849f059904be254812e8547)) (q (ReplayFast.packedGroup 6 0x19602484a50ab60cdc0a7815101da1d8c4504049894a156c19b815502a201a4465884900ca08bc11988a90b9a01243b18516809302340348065094a05444658155109208cc2e6822b115a17742eb831d029e22740a98871102212a402480d7014e02a445f811711bd012603480650bf601240a88155109208ac456808d094a232c11985cd0bc6235c279842506360c7c0a7889d0b92051438481311f721ebc34e851b00f6236a033c125025a220406b40658452023c0a88069119612940a7889d05de055442480d50a66039c03386ef00ca01f447f86f880cb0544034814f113a05544248065116e129403386ef01aa039c29988cb00920b2436082ef02a621c4408808d0ab60cdc0a2833b06521abc403841b051a0a1c14888a9117e145c0c08679097e0872033c151029e01a444e81551092019c46d80f500ca22dc30986ea81eb01a40a8804901aa053c29988cb05921b04047889d05de054c43881551092051407a406782a201a402480d5029e14cc46582c90d82023c44e82ef02a621c40aa8849028a019c07ac137117e196428b82910fe5039e024814f02a201a444e815510921a4403d88db00ce2b1206ac15100d2232c02482c90d82023c0a7889d05de054c4388155109212940a280d50cfe1bbc03d88db00ce146c09b8491117e196428b407b8a9a0ca40a78151094a012403488cb0cfe1bbc35d85f7102202342ad833700f6183c28687e481ab054403488cb05921b040a7889d05de054c43884a5011a17240a2869d0fde1fec3fe841b050e0a4445f85170cb21bbc28e86ae811f054403488cb029e2274177815310e2055442484a5011a17242ad81450a7e14e4212842b08420a3c2e688db0bc6177c024876900f61a743fd841b051a0a1c14888a9117e145c2d486bc80f712942a6814f02a20ca433f80778dde182435d4069894a02342e48155029e01ec43c80e7109e023c07a806906260abc17682b50a2e12a406a80491366116c3fa87f70ff604c449480d90546035c04584210de601da06ac4a500f621e4073808f01ea01a415a85170952053c0a882f10dde0bb448082ab02aa213c163808d0b9215340a2855f01aa1734215810d038a17a449384f5022a1f5c3ef87a10f6e01f41e783fb075624ac3098416822b05540a7884f0856153419484a3021f17dc35d410d8856076c392875881ab05540a880d481eb05540a784a500f6039c04681510d8a1b042e6893701ab177c2f08062811f05540a784a500f6039c42782330b9a02340a8822b038a17742eb82251202205c3c282170add01a60a784a500f6039c1638879028a0544198855500d214d424f84a9094e24c428b89250cae1654377841b05d61a8c4d54069829e129403d80e710f202342e4815100d20a1c148890d0a2e19643778229009226cc4d5845b0fde1ff435785150cb624c2034c155029e129403d80e7109e0b1c43c81450d9e106c7ed83210eae1e7c2f887fb1f061b4429e80d50f5604340348765021e0362034c4a500f6039c0a788f1124a055442782c7011a17242af833b0a66045431685cd0b5618f404780490d3a03d4304860b00d224aa047c14f094a01ec07382c710f202342e481510bc2177c0e2892703ba09641e8898f011d04560a784a500f6039c2a681510abe0ca42fb8405125610641b989310a2a1aec377410d828a01ec1638fdb01aa05540a784a501ce1fcc42740d582aa053c252807b01ce213c163808d0b920544212842b051e17342ef85e3009204540e2407b82a621fc18c851709521b0c094810d02aa216c0a7891b094a051406a8a1d046610ac03d812b024e088206ac14f123612942a681510652035417d82f70dde26a412dc60b0d7503560a9887f0632145c25486c302520354086815510b602342e4814502a2157c19d832b0b2618f41d6841b04b61fec03185df009213dc34f43ad82a621fc18c851709521b0c06a810d02aa216c0a7891b094a02342e4814502a208ac112897f135208a42f1860b0092282c37784f70d3e109428e86ec86571b0c2e487d50ce228843f485e1083608ac4bf431982520354086815510b6054c252808d0b92156c19b814511622a5c33c85930c0e28743b182cc8253054c43f82910a2e0a344a7831d0ab60cdc19885550ec62874351831900910356198855501aa1a8c51041178cbe15ba06ac15510b603544bf822b02a621fc0a7891b094a13dc094851709520a4408b80890f72049c22a41178252145c3278a190ca2278408b815510b603544bf822b021a02342e4855b066e0cc42aa826d08f6055c1ad81dd140e14f43ac412982aa216c06a897f04560c6450e86c1021a054c43f84a50ab60cdc0a2867911621d8c2d3894f140e0a3429e8320822f055406a815100c50356086815510b6054c43f814f12361294046855b066e0cc411480490d8213dc12d831d045e08cc4a78a1d0ec6178c28b8a0b0ca212a421289e102ca09b404481170fc61c74094813101a9096e114804909ee055442d814f123602342e4854d0abe0c6450e85e31416109412d89290f3e01f41e7806500ce0eac4d48a110c1a105a12dc15510b602341148049063228742f18a0b021a054c43f833706621c7c12d83ad011227840fc826c86331b040aa885b02a621fc0a7891b094a02342e4855b066e0514195842b0a2e19e42c982d3920e) (ReplayFast.packedGroup 6 0x3b443684a902aa2114361808d0b9215340a2832900ee0c44176888d00f6019c451869d0ff21edc215825b113d019e04680650d861294024802d01d603b40a7815302a221b42548077062201a4377807b00ce1d6c155831502aa21142e4854d028a0ca40ed81c50bc2227c08784a080f7053c0a883310aaa13ac35188a280ef053c0a884a500d21bbc0328049005a03ac0a980ed10da12a40aa88450d8602342e4854d065201dc3ec807b038a0b1411580670a7213ac27488a3112a177c44f810f0c59019e3fd85c9029e05140a885430d3a019c451407b82a205540a78845028a01ec2a18425085622542f1889e80f7053c0a8807a80ef01942528049005a03ac0a7815302a203b4436829102aa2114361808d028a01f40e2807700f713ac27488a30bd2225203bc4a502a2053c024802d01da051403286c301d60554422815310da0a4403e81c50952203404685c9066e0cec03b88a300ce1ec42f885d90bc2179444f82330bf201ec3b2859311120b0c44781650ade163c0d9407d858a08ac20d407780ca1294024802d01d6053c0a9815101da21b414884a902aa2114361808d0b920514164869d08361fe4119822b0f6e227c0e284250bc62252034c065094a012401680eb029e054c0a880ed10da0a442548155108a1b0c04685c9028a1a2c28882f100d2228c27582c90d3a1fe43fd87b708361094215822b112a227c2f181c480d300b417880490a221a2c03284a501d6053c0a9815101da21b41488155108a1b0c046814500d213a444a85df0bd2227c0e28233058a3f52034c08d094a012401680eb01da019c17885110d1601940a7815302a221b425486c305e9019e0a88155029e2114212842b112a177c44f402d894a012403384eb045200b2033c15502a20124252806901d2211c03b88cd085608cc2898065062e0a4425486c3028a019a03bc1510092129403480e90a26019418b84a90d8602340a280e700ee229c03e85430f6e097438887f901a6023c45540d381ce054418b82910952172419b83310bc200b411688bb02ca09b404480d8811f05540a88847045601fa03ec049094a01a4074815100ee229c0aa884700ca0c5c14886c3011a053c21284210852231446388c30bc616ac455807d04561bbc17d80d5011d01de04684a5009203a4073815502a2211c2898065062e0a4425486c30a9a053c0a2832901a6109421088c5118e177c01680f50cfa01da07ac0e902a205544238145062e144c07380d3084a23142ef802d0bc61da411785c9011e1a7409387f50262035a073c15109d613a401685df1189034e117806780ce23aa047c15502a2211c2e481450a72109446285e30bbe1da4016841b0ff61a72034c065094a012418b8291095202342ad8155029e05442aa884b112213b403480f5084a10ac489891d0bc607141678423203e0fac30e891680d3053c03488ef00ca0124252808d0a9a0ca404786950d75023e18b814f02aa212c1178151112213b425486c30b920514198855505461fec2a184c301cd01ee2cb890680d3053c0aa884b094a02340a8855f067601a439e822b044a071447d85e31226109407a807b0c1618f2034c049029e054444884ed02aa212c03284a5062e0a4425486c3011a17240a280690dde1444047891101a6035407a842508561084489891d122a178c2ef823b038a00b447d82cf0d3a0be454640f5894a01240a781510dde0354288889109da019418b84a90d8602342e48145066215543db87f901cf116c351802c81ab0cc42aa86a3134d034e0a78155109605142c985ab01a5023e21481d480d301240a78151112213b40aa884b00ca129418b84a90d8602342e4814500d2023c2c9807b01a717e448e407b8a9a0ca403d408f829e055442581450abe0cec047891d0c7a1a540ea408f828a10ac0ea4069829e12940248065011a17242a683290a6e143c48a806900fa247435d814f02aa212c2fb82cb094501f62af833b0c1218f2034c14f0a6e17242a683290b2601a40a5891d00f718cc35d40698b260c5c14884a90fa23f1c33740658092129404685c90ab60cdc0aa814f00ca03a4075884b123e01a433c87630b26247439e807a80d30124252806501d2053c07588ef094a012403280eb029e03a40aa884b045e247c04685c90ab60cdc33c806900fe053c0aa884b066e156c33c80690b26054c43a822f051a155437e87df02621e243eb870d0296245c48e85a71222129c1c7885901b101a62158429123a169c48840658092129404685c90ab60cdc0aa815100d219e4032808f062e211c069807d085610a446685a7118501f60aa8151108e229c11780d500f9034e0aa8151108e229c117828d029e224419b855b0cf2164c2e481450662049409580e7119a1b1448386070fae1f64368882901a6066c044815704aa09b445d40e782aa054c16640d582aa054442388a7045e0cdc2ad86790b26054c3ef87d702960b34466408f866e156c02486790b2612940aa814f02a2054c0768889011e0b3444f408f829e0544252804901da0554422822f011a172403d4065894a012403483370ab619e42c9808d0b92019406a815502a2211c04788cc81ab0cdc2ad80490cf2164c252808d0b9205540a7815101da211444f808f846601ee21582d280d3053c0a8886f01da2282032c55b066e05440328763119d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17bc2f582e509390b0e2b482c307891bbe255831c8ddb0d941b38341089d1bae1b2836309561db2372c3db06c51b7671482091ba91b1610182071c151b0626480b08d7b191463946ad8aea3942023c4ab008d080600982008a6b145c29a442b8b1610aa074c57101d108be01e822e844316f411042cf8b820b3a157c583055d0a962c682a48d5700347ad469382320402039c073097a0a9c0918108841b0834156436b870a0daa348c03d0f3912960d68170869b1a441a644499fae25c41b6434d9de63b8c1b6869302f50aae24082ab08920d3425246a9824a082429b4437886e36442e28db4886f16fc2de8d8a848b10dc122863a8d4f16f42e0863a8bd3131c1fa85e88d4b1cb439c815e8d3f16043a0469d9eaa057a34dc4c91d151a6678e86d28d2f131c1d946958c6616ca349c19315251a46310860286bb04941ae40f3824a03ca119c2331df11a2e2638e048d0b190c721415f832a057a303c2050c0d19fe29486ba8cfb0494337c66f0db102c609280b10db119c670185c11c3919be38380b28cdb191470242018c4e080232cc6450c86338232bc2050376274c0bd465383ca05ca328c2b10c3908063b78201033a1f840c78171046a0c1447b82ac8c9f23dc013449f893e334a248c4911d8518fe72586411c9118b668e86411a3518a675486411d4d18767ae8edc8c2b190c679425d832a0972309c5630932199a2cec7b50b39184610480728c1b15241f743ed9eee174a1f2c3e507d9181e0eb81ba8bfb081c37945cf9caa15c472844c198d615c4633436b8792173a164c207037d097636e8864844b0b2479340d184120dac7eb40b18e2e03ca03fc12507ee0dc42f287810f0613047c8870700de01cc058822500fe034412e4515879a14522fdc3cd0bf3003422f8a348be30fdc7b345438cd21af4330413f860204fa12ec25d0a8517a644284768bcb0fdc78945e18c4601f2284c5090ae615dc76345df815a01ca2eec3f70de516a62d485790ae2371a2eccceb0aea347a2ebcd310aea35aa2e6cd230ae2347a2d8ce190ae2384a2d5ce550af236522d4cdcb0aea3b1a2d3cead0ae23ac22d1c6e107ee272a2d0c79b1521165e6e585771b4116566e085791d7913de00584f68abb35ac2b88d6e8ab33ae42b88ebc8a9f06544878a6689e713cc334453f848218fa29ec00b196514e6696800b190114de7d0836c8a6b32e40058da08a67100c10486f28a37003c0068c8a8a2f003c0068c928a2b0e2c0068a168a27190466945118806081c09288a48a1f3d6c3a789d88a1b075c4ec45099cf215c473a415f82be0b2453344f784ae3be2279c6a70c0909a60d4826902d913b63218d8283b300cc018838503260762275c3a306c1139674b85711d39138e3218db68987190c67544a78c863652252c48112c110a6214803089473a4c3208e9089430ac4540407d8c0601f4533449f8c823342248c6411d8111e613f866688ef12041b84449898e1e8c224447388ae0e2c0068357206612041b7445b832a319222acc230c86307a215c211032110a607184b9006910962558472884715142a7849a8843016c02f850902410fb61f682d0883b1484569441b82320272202c3cd13090fee2b282bb04a20c140e843f3856e0b740e743d1878e0f0c28f84fb09bd0f3e16e81fc808f000c25884ad013a011c01943bd871625821d6c1d71df10e4e0a8815500b50e3e255847a86e70f0c29084de86a30b7416a864a8643020c02f40f781ee0c8212dc3d504b50cae17e82ff0de10c8616c8120863f0b6c351431d878e25cc2ac43198a8a151c23d4317852e038a171c05d05c6017a189c44d0626114208fc3090285028e234811f01450c560a9815101350c4e27c847a85af0b5c03141fb890a0b420f9c1fb03e60ab2188c5630cce198c258852909350be62d1866685ef09fc12642f5840a299a178c09500710bbe1028c3485db13e428083c485d7074c31085b685a70e2c1b742cf807e101c1ea83c2859b07fc42842cb8ace3cfa164c1d30f750b0e2ae83c6856b0d648198370855f00541cd83808557131c79642a9857e093a152c49900320e02151c4790a9e11da148c1ff03a10a3e3398134850f15942b186150b42198a12dc3dd05a109662a384de84ab042c119c1d300c108be0f0820d039908b601d8350845301143d640e98afe03a202ac42d00a908861ec8956842f15cc1f941db8b7a26220eac3a112c507160f383bc833700fc3d941818b760e4a0b2c0130e41052e2ba873a809b0afc026414586921dc209bc0150ea903d62e280f480d315e4034404986060122098c4b5131504b62c185fc825715e47bf4129861a215a093c0410c51045e152841c822b1714473410f8af60d8a086c50b0ca503e61e483c281eb01141e240ed8a061a92075c3451f6903a631985b081cf23dc12640d585aa09b202ac5510aae10bc02a40d38806082442f408f89ca1514271408d8006036c3ae80f9018901f63e3873480f70a041264077846a0852034c1f902dd019e6268c6507ea3162032c237060a060410a40498a461aea016c54d029e0544194808d0b921294024802d01d603b403486ef00ce019429985370a1e225c11488a305921a743fb85f10d7605440aa814f108a17dc30484a3113d019e19885550d460aa2032c14f02a2129403486ef00ca012401680eb02a6) (ReplayFast.packedGroup 6 0xc5456683ad04ae1fdc57743ad8fc60c5456687f715de002c3f1815102aa3be40e9839300c600f41f58af3075a2bfa3fbc15102aa107c2bd81731ef202b23fac41f01591fce2ad85551f591dc60f387708fdf05540a983a500651a967ad86a48fdb11ac22647eb883e13823f4c3c9021d1f9e2e185988d2f0ff434b46e99542002c54d45f58bea1ba23f2cf5d02651f8e0a781530502089a3f0c7930f363b8c3efc6e30fbb27bc7c38f628fb30034370427184e23d8a3ebc00f02c11f562bb85f280a305540a8839300a201723e8c15102a611ac04e47cf87b20e323e1c3950f491ef602181008c4f068c056815502a23f32056c0eb0c4e02b23cec58f1f491e3e3c78bbc8317067c2c2818a8f1f190c5e440ad830202b23abc3c90f4d1ba61018b828bcf1ba45d385e717651ba61fb840317891a0e4ec82719dca27ba0c0c54d0aaa1e740c041bb83fe2812056c271156a1ba45ac820303a606ec1388ab50dd22d641018683174e0ca403b87491de63b8c4f7817b032605540a78153007200c41c2801106de2be405580ad10e509c613886e903a61d5c25e87a7054e068c0a7815102011d5e0a781510206068a374c6830a9a157c209832900ee0cdc0aa814f02a20cc419d815316ee3e9c5b98aa907ee1ba4426884300ba0f2443489cd075e0e1423e80a90f262bcc77180c904de05f40c980388dd3053c0a987bd07ee05540a8815300ba0f2443489cd075e0e143c98ee3006600e4008819315e602ac0be468383461a0c0e9855b0a9a05540a781510abe00ec02e822d02022aa43c78ab48d07074c2ad854d02aa053c0a8855f0d062d645a8803b00ba1f0c116468381d617fc34181d30eae03ac1a2815502a6163437489470076252a3e1c1010f1f0f243e7475782aa054c5c18ae50a1e00344a38b9a8dd316ec57146838b1a15342af85f7082e1a0c247801507051a0e2a6855509b606022fac33706620cec194820704123e9a2a0c155029e1e3c2a045e787ea0ff455845e38e961d5c0de40eb81d6176e4a1839b8076068e2a6855509c20602075c3b706760cc40fe83eb03a60f242ed85e70ab605542af81530736004c0198031034603ac1d4439b97222dbc1cd8005125a00545568b8d097e1f5a1cdc33702aa0cec0a9803300620e140d9839b171a21a4556458b8a9a053c0a8855509b6040a1dbc1d307920edc007815502a6285c00083851e5e25ec01c445788060dc21dbc05103ca2d1c3208b4a83b32cac3228b1c825f16042d9405183a60f241948051025e07e41db81d900ee060422b85ff0696252c26c844300120ca419882c1097a0cdc19d80110b162dfc56a8b1317122aa4579800d1eb602c43e186828b17162c0068f5b0e9e178c58786e916d5178e2f189d91591178e374850f125d162e19b814f06620cec1948a9b15a22bac5668acf04060ac409288fa88af0d2c2c585f508ae178c00688f888af0cdc198833b06522b5400684568beb2dec56e800d0be90606016855b0a9a053c198855f065206022fac5e316ba143c55c45e38dc21b5c3bd874b0bea0cdc198833b06522a6c4ec8ad088af0cdc198833b06522dec56a84571469162e2ad81510aaa054c238809c83b3189c0974181845a0b02097c12f07920cc419d81fd07be1f52097c34b03a60f242a6855f0aaa0eac1f781f903da176c2f385e3030203ac0ec8b31166e04bc550841307ee25440ff858b0c31076641e800503b106062aa855f06960eac1f785e30bce176c0f681f90792153419487d100ee060420983451f3506061a5855b0abe060430c8589075224f23e8c3ab03a61f44097cb31168604bc55047d18696074c2a6855f06521f440ec8015125a01dc20981810fb22ecc558812f16e51f6619b814f06620cec19481530fb22e0c7d38aa915e60ff410489cd10f602a447e47d98fae2b04552820507ea25423ebc3f7025e25441018b648fab074c59d8b77001e07640098b590a1e2ad20ecc15502a607623e8c15502a600440ec47bb88da11bc168474580321d12252c57509491ee618182c08f6f140423a47b584be09323d9c7a901c51ec613f888b05ed1ebe2c789b88f5b100c30247ab831e08dc0c847a9896212dc226473d896e1cf23d1ced50e221e86257898a8f3f15d481745038956140c168479d80761ffa170c2e10d451e267b786ba844f00440624095812a089a34dc7891aaa1a6c74147898f123a4c2658d568f13131c2628d5c8f070d1c81447718af205ba3b7c23700611db601e81e503951dae0d2816e8ed300fc79f4105849211442278099018604123b2c3490ac11d8e007875b87162a7a1f9c565007a0fcc4c9475984ee098412643ed87da06ea3abc2a7049d1d563218eb68e7f15cc1ce85b28e7b025c071420d84260832264c73d0e7e131c2648e688e7f39bc2658e648e7b354c6a684c51a951cee1c7844e8ddf122c228468b8d16383c69b84cb1bfd1a2e34584c9098a34d2345c68b1a750eee17686ee876b0ed41dd8ad3133d0ed627d83b509c11c9602285c503991c8612f871f84ee093238ec2810cd11c6e249828108b91c26384808e8e2309fc2c786688e1b308c67581251a61096627c825908e911663868de91bde116464c470d8e1a297464e470d88be115c706470989be13ec39546fd88fa179237cc101060e094221fc43f0c791bc62828120893b)) (q (ReplayFast.packedGroup 6 0x9a376c56d0ace073c0e681730f3208dc16a46eb86c60d94216833e8dd300444f246d5a0420582362c037006210f41d446c182061744083435788fa29e41ab46b19d9615e46e94355879a21a202cc36d00b20d5219bc4d9066e114234ac4cf14650cde2b284d900860cda348c4b1013918be290862f06c210bc209865f889a13340e0464f88a20cde19b844e815b000c2e083c506ee02b2326c76510821c6a313c24f0f7e009a2fac0b7028502fe05f89ba8bd7000c03045e786460cbc10d42e58d420b943e445db88ce113a1d0c3a10f4905060a085610251174618081428b37140421a815485af0b6416b458b9c6638d43118e368aff30ac3628dda8abf08241028c3e832306443d588f704a20b5616a82ff02a1076e277857703b606043e7455b87ea08147ac4555865e0c8c0e781cb0b8608722a6c57f0ae21a522a0c1d712a1102620481548a17182438545039ade075c6a244dd88d600b220fc52109f2118c0aa818113f11076292852b08a102ce0bf8737016510362e186ba818f036c06342e78a160b9c09043e5885a0e761ce8362878f149c1b1842d06810eee226841d08a10ed610188a4805b00b4226417b9ea605ea195c251049a0cac16a8150805b00b43764393805a193a106c02d04190d0601686ea867f00b43dd433d805a140a19bc02d07750c76016831c858700b41614331805a0ed2194c02d07c90c56016869084b700b412d41f3805a07ca168c02d130d0ab6016883e83e300b40f841c5805a0712114c02d068107ee016859a83b300b435841c7805a08a20e1c02d0c99009e0168026838300b419f4181805a0cf20aac02d05a1054601682ac824f19046ca40ad805a0f1c4b98451081a07ea04fc28104a100b604f815102aa107c016803b00b6049c05641678aee25aa0a7c3f7075d01460018032805b053c04f83430a9a0cc42af832902ce00b418a82a705823e64028856f0e82071c20b86c116562c7458c81811539014604f834302ce0ca4198802d062a0b047cc858f0b1a07641948331058215342aa84df029e01440e086d31de6070c5ae8bd50a662ae20e4c3f512a5070e028847709020fc4322877317ea3b845e641c1927e2eaa016c167013e0cdc0aa815106620ca43e881c1005a114416081c30cbe09347bc826c838700b404f83430ade070c0e483928677161c7df41a387b216f42f54167813e05540a8841f0a9a15542708167013e0cec001815502a2113c1af805c82cf15342aa84e1005a0a9c0d1809f0aee053c370879b09ba2c645958b1d02ce13141d8433b86520cc40e0802d06760b0226ec14f0d810cee04f834302aa054420f803d0726404c2ed433983fe220a0e0c09f0a9a05540a885550fd5054e01e893a829f053c01e81c1013e0d0c49d414f838209fc0a7809f02a2055420f85db07d61c0c001815306721f442e887f300650ce60a783388383053c19b833109ba2b7c2f38127013e05440aa841f0b1615342af815309ba251c209803d072615540e084e10a82053c04f815102aa107c19b833106760ca42ad800b16762c2c2658b4e8ab72b6c56784cb15d513762f3803d0726053c04f815102aa107c2ed854d0aaa054c3e8855b09ba00b40e1809d0fe625543de45e7829e027c0a88155083e176c1f587030006053c04f833702aa0cec0a980310fde06ca2c5c09f029e1ba43e887f88ab7027c3e8858a829f027c0a88155083e176c1e481531ef202b41c98003029e2ad44a3803315620e147c583f50c4e2b020a7c09f02a2055420f8f79015a0e4c0018fcd0ab6027c0aa81511ef2107c2a6855f06760ca4313841704361e740288337029e0cc419d832916b22c3c7d38b6507fa049410388fc8ab7027c2ad87d102aa05447bc841f015a0e4c7e6800300a215340a7855f06760ca40a98175042a189c20b85f50daa179c47e887b116a04940458ace8dab027c2c6848f072e0e022ffc3fd075d156e313809f02a2055420f8f790af602b47e6854d0aaa137401685ff0ab611d41b287ff070a0a9c2ed83c90daa20041b687810f2a0ebc3c74801813e05440aa841f0bb60f245b98ba717662ac41038aa68dab027c0a88155083e15ec2aa85ff0ab611d41b287ff00a2179c5588ab9156a2b0424086d48fff0e5c04f4627813e15ec1a185871f3215bc2e086268f7b05540a98039120a00ca04fc09f0ffe1ef21cdc5710b7a0d1c1ff409f8f7a027c01e839a8c3b187410286d3054e3c5a3ffc03f013d1fee1538f648bb7176c01e89428d831fe402886c1177a1fd45ed46c180a202c436084c717991fe6564864515711fde2658f2c8feb132c05847e3897a02c23decba30c822e7a355c2071ec90ede7a089d8875b04945344315805a15340a781510aaa137c3de84da830315342aa8443098a136c2a0409f8ff2250a028c7e316061f8c19b815502a20cc404f8051007a3de402e839304da0edc18a8af480a306043f1815502a201441c987f515e90c563e887fa81d715c44e1409f875a027c07583c90fc62bd40aa8151062a00fc0318acd0fee074c5778ef50d561cb2075c3c90fc62bd40aa815115f20f3457f8063025607b4075409f862a027c3f183ad15ea2b3400683590ef61f8c56683ad0fb22bd23fdc64315f5027e3f183ad15ea05440a9845308be027c56647f9876e0e4a3fbc15502a23de402843ad8fc6) (ReplayFast.packedGroup 6 0x55209fc41d027d17360ef88568417082c2d8c2b702a10e662b1801507320dfc2198034822f0a0408b45a98026217a0dcc7b108961c443dc81d90091021e0dc815080a3000c0288037010e06ca2d3c0450c9d16462c88786822f1d1408b86128abb065400785598b221f5c215c7870ff108460eb886b1dca06f20ecc27f03b23e64002842a83b308442b2827f0f5e10ac12682510536000c15d81d88a1309944ca44e5866e0cea260c40313360b221aec47d097a1792112cf9313190636320801a80b31b843cd83b3144e236200dc0590b4e130400d84e507ee16a4284800f1ece12f4260801b09ca01642d383f70b52142400788d908fa111c22885588037005411285b10b521424007856702b202442ae803d0b9e3d6c396801b03fe063436581931e4e06dc26080590b4e16a4284800f0eae17343fa8ec88037142426085a9001e159c0ac855d0da608942d8856300361d5c137835d0b99089626085a90a12003c048803d0ff6173a0b0cf5b1eca1cb415388b902c105de7978944819f003c7ad40af801e000600086d31e5e3b8c44d816080b31cbc2e788930e5e173c02280590122139202cc4c10aba1cbc2e7804511321dec3c385a90a12003c2b38565113a01641c28f3f0b9a02bc1f88773097a02c4153864a815f003c0008f2f015e089437940af8da63d3c36c870703260494379806f02ee01d405780cf0071227639785cf008a159c49d85b08e5f1cbc2d885a90a12003c26087fb84063d6c39c817f04de1fec128472f802614ea2c8cf550e5e164244dc97902f922662d48509112f003c3704757802e09f43ab48958c8a3b2a449c56500820fec1574883801e21b636b86e10f2a20563bd8a8a8f570f8c1b047578ac62052258c4b110d90b5614d82d4895b12b424d43758b7615c41ba469380761a4a34cc2030d3119be02d805d03a61d5a195c3fd040e3d62073c2bb0eb20542035c66f0dc21e1c1b8806b1105006e00d87ab01ce0caa448c6431b9d223e0ca8f72911b3af43208ebe911731843208c6287d30fa41b040f1811603c236ec6451a090976005825c8d3b1cbc34e46079df605aa2dac2f51dca181a279cf35041209bc27945af9bd219146f842458b6a09142d744898dba122461346dd8dba080c1038dec911313340aa462b8a4e18aa3ddc235047210823d1c7bb049d0d4e02a89fe861b0e2c1a98a7b06dd050618681408df309fc3d146eb872e1baa356c2bd0df10cc629083308a3b1ab46ca42fb8a3a0bea2fac3070be9031e00880c6834715dc0d1433b868e0cea443c5891475221615b896c8b3712cc2cd431f89fa0c7a365c5850d9508be2e1822e8a53199c2948662910308f451c453b868e14ea295c6690cc6108c422852b095e055243fc5c510c521ee6a986411aa121e63228c0490eb191466b4873843208e41dc821c90e3149c294861e8d2312ac3484489988a0814618443f89120552123c247087d21be17f80268c7b090431e486d89f6147c0aa48698b1a123c1bd41638f361b8c3c88f2f03ae058a430c281013e124c024862690bf0bdc13f858f0321189e1268451089a20a4334858102610abe02082bf12ce189c0e7401980320d14140809f0b1a0abc2b744ef8dc225843bd8356844315dc1ec84ef04420d9c1b1842f067d1cf62138a3d074a1e7c25281ad00ae00e414e873c90bb074c3cf485b99e6190467a485982a20ab442bc1a502d918561a4861519e1146e28d8a231af50e8615f864a842f0fa40aa8217096a0e823ebc77b0e5e1dd4771859182fa25e43eb418d803616440c6484f82323f32426cee51e75212e201886504121cd43e386028fd30e143f448498e921f14423c6870c091afe1a485ac8d671afc35946af860e054217dc2fb0d5d21162a485570935210e0e08362907f0f4c0aa464987161922401c80314f920f60ca86d49053094433386650b0e012240ac191049920463338663060619fa406c57309b9026e08c809a900f119c0aa48058af6200e13387bb8f7609322a5c05d0a96017a400c00b0dc1030e06181088fff131c2f847f987160d5c169452f8a5e047a3f9c7a904b51fbe01f83491e7d089e06d82268fd712b422647d39e8a0f6c01f87d18aca0f0a3e4c4d50ddd05360a6814700de3e7c1b84409881e1022375c01510aa1bac1bf47bd84ce29f4004824d0ace1eea3b8c24f049a0a9c13782708ddb04947de4311822e0c420e2c1c50ee21bb4004444988061122173c0630be63fbc17347b582a20ab4307c1a702dd083e13f820e88f311e474086451cd911e632086431cdd0c2e73186411cc1083e13989990616083c16a824c8617163c307830b04e61aec33f854708f2052c33c4761880617f2307c30b055a09ce13987b48a5b097c01343e58aae3eea1c1cf691e4625f2125c27504c2092a066c12308fa03320fbc3831306148427c81f702a90abe2c683830cd214b4181860f0d7506e62df81b8825b15cc1578a3d0ec204b425585010a4e0f940aa441f872a160c2b9848f06f61f0c20f84508f770bf40b98171052a070a3cec7b3096e0c5c7f8478f87d6109a10ac323065e08523b4c38b1f511d461a387688c930034324464b849e192c12846eb8a4e1baa39bc44f089a133424281548e1727f420187508e07120c57b852107be1f3c2bb805508fe12cc42981548c970a4c08a864b0fa6))) (q (q (ReplayFast.packedGroup 6 0x1ba60ca80008d93065434c41818ac620bc1ed88630302061a046c08d04a1181e00a853a8c0b126412e848e888f0fd4206c8d9088e3d9a12ec5030b1e103442185030b0e1b242b181950dd2137439986050c0e190412e8c108c0f002c3038d768dd321ec36488430a06161c45288050dd21cca402c58d0eed1b2636487758b02140a2c8c7df0b221e1c3ba47c5889a1f14227409181220f1a3f0c46b089a3df43e2c47d097a3c523d8c4bd1ef917b631985ec841713147b341d98f4216820d0c27f0f62076412885a1057619d40a8820b03421eba3baca271dc11d8e1fa80588a0716a42814707944e0eca36cc00b1eb5140e0b0840d9a76190469c421186da240c3c084530f2a27c42274161893205820c6c623109505864218503091e10340b083430d9206543808211031a1ccc7cc87070c820a9413b8759049a1b64644470786863e6415282770eb2093464386d984a6229a0c6c195031a188c3bb884b182619046084211832a063436c826f02fa1d8c39881d704223cbc4d2815c8db31c6c46084850db11c062bb838d005a119c231815509161bbc2a1c5230a851b266b686411ad516461fb85598fc20eca281c1611142123a21cc3e306c5107e51388ae881b12642064037874a00da206c1611086107c24788a50ae613740dc840d04de09dc3d985590a061f9c302800b0eee164412b86d5074a109c0c980390b661b2421c8aba8b2322946b9842707921642281c7630c0a002c4d881d70a0619046b846059912190464345598ae6059c302855900161d8c7ad87390e9e1f122d0c81104a1107e20f848e881b15cc26e824d04a223042064559990632143808c7e82c3058424cc6450e0d0be61538f0082c321ec0b0848e854b00f411783f307f6054200cc28109320a9417c801882c305842ac88428b231b842d04559801e2294436818d9ae219046b7416182c215642478349138607dc421800f0b9206322acc5e3091d0eee04f82811021058642183bb0eea123c00785c902c21afc0c6c777031a06542ac418d831a35b20b0c8a5100a16440b08732900b35b46a08d690a9a35623bac1f7091d0eee42183bb0ae21dd435f848e8eeb22943ba88a50ec61ddc38087339aea19046b94701840a1c041fa87490f260ecc0df84bd054e114439982508eef35743208d5a8eeb359c69f8d630a9a355a1ddc3450ae216b43b183bb091f359c3208d648777123c38d844d077609bc2298869070a23b43ba87771dc61d2c3e2c17f0fba081460747639a8e19046a24701840a0fd41a641b9892606e20b0c205032a003c0b04591832a34f46a1838b07ea16441b646e987ea1d8a17ac84d05e907de24781f6869b1f141a6468d8792109a302c3430aee270a0b3c34302cd0f1e00a8855072e0f1c1bf45e3869203aa2a6c20507ea1534344868d0c0a1c041d9454d87ea08142ad8849037d0dae2a6836b06e90e061e6814e86a700f479f416383ae0f3400781631512178a1a0c80514f9037e2c68397002a0d0201bc6e9006e037c32f434187020d4c24a8340881b25542c088ab0a52103208bc499022e0062456c403041205ea455c67504d921be121829503650c66226831908a11cde21c80388e37114422686270a462b4a0dcc451089a1cdc38d418b84fe06e412841898a4a031a0b2c19d0026059443781888297062c437814a9153201c1f187f8914f002c77e4635874e18d409a48a59abe19046b048a391820944206c663060610343dc48a1891e21520fbc44d08a200540fb431986322b4a44fc20908910f861c5835487470e8c1f047f98ff2201a444c00d0eb5210e69987ed8c8234c2225c2bf013d1096225842480cf019c3f68eab07ee3a523f6c40307fa3a123eacf5302f90bbe218861683230bbc723401784fe163c00b819101491cde20e8ad28b6f16f43ea423b8be608ec2db42db8e6e134c22740ed85b603b23e8c43b0f9d08ee2b8823a83831fb423581c106c10c7601f8467108611ac18e843d9112152c21e84330fa20d8a18ec46308ce114418e819b038215941b1484389b20cdc2288843033510461b08367085e104244ec5bd09391fae3f58209040e37623f5cc29040a30ca177c5f70afe082417744b389661faa23ac5450a8e11d244dc4cd0bb52266395818101e90efe233840b02aa0efc22844eb88c613aa203c5c107860f14203840a9113118c20543a9886a0ea201bc011006d201e255880685db070437241c38386192a0e3c15505da1cda0e1cfc3056e0aec0e181c690d73454689868f1a2d217e1f1810e90af119c1f4483f88ce26f240ac1d71ee51d361c8801514060d842b1842d13fd10fe24a843e87c30e7c0aa43d787ae20fa099c2b102661d340794317862e3fc407143bf8a3e149c1df438d87c20e7c1c640f1824a03c44c047f9873e0d8a295c79b102904a6094852a8feb12042f247df9eaa1f7a3ebc04309b20b0a3dbc6430c8a39723abc6451c591d163228c0a8e5f190c35e47078c8635da379c64318e51b9e28084708db3094412687b91316198a205c4d311110b4620582d1007e2572168c40b0db2005416846d9881617041c9c03f078501de1c980768c1f183c0a846cb8cea06c407445e386b2408c3bb82530bc5197e1b287b706c5184e15d81508167049410180b289bf224c26f44118aca1b9c20885cf0cbe113a2e7c2ed0966) (ReplayFast.packedGroup 6 0x1d446d883f505f20fa47b4836d069e1872066c4a7019a005c19540cd80221d446c580171afa0a0404f82a7019a3072122c245121d156e4488dbe88ab131c3fa4245824e115412288ef0b52156c22884bd0906241a2adc7c508c6119c23e8ee10f02122c0aa838d09da29041da8d8089db30542a68c2489070fd41d987931dc6156c7c38eda88ab120c48985a9065613b42618481076a1152039c74b0f2a01ca195c0110502027c153832b0ab603342628c248e070ed4612432b982a3614262832a890709142418db089c7100c10388a68907091427143bb9f223d3c3c0879312f906660cc8977153d088601f82210e0509162d4824506d20eac068880d03b7076c48942458b520da41d580d10ae6120c1a185810ade16f42c08573074a109c12286730cbd03562c083bb00f6027c33a80d489070da4208c03f08210c7e473825084b30afc3c2423b84761e12102c25900420d82043c20d010d034648b80d111de076c102423b95ee0f7c428848303da0c7c11d44eb89d6101a102c909040a241a386c03f0dff0b3c327839388160c3623282da840b081448988cd0b821bfc09387dd1ed2406c468838b061a0db41e483f107251bfe32585a7056e0aec468838b0e1a13bc00682cf045e3254205815108ca098437f470d91a2192c32084ef001a324c21bc22f01cd03ce21b80f3113110de69880f319d5081610285c1122610dc09387651a6630943ee82030c9a0614676870d13191d963208d3118460ac4101864d04e233ac137813304a21ec4473470d87e2218a21bc9130463169c26684d307460f6c18e8360824f049c6cb42058b8223c448940d181a2076e32186451ba5034647780d1120e076c21b8da71b5613642d38d89040a010c32785bd1b521bbc3b2844f08a212ac60d88c30fbe05543e683d51fae0fc4118443789b2114423e80430c9e169c3e984371b8a30841da8d8e886f233421b8d9f1b261c341694437876a305c6c384370716227a3e9c0430821076e6d28db11b7636fc60f84030412076c6ce838b10ce25643c3826f0fbe40346c641db983e100c104804303b636f47eb87cd07421f7c6c640d191de034448b441187b60c7420887d2922f36bc48ac6411b59034606889139b8619046e040d181a2241a328c5330ca2305a386cf690fb9034629d80030e1a076c48789090022244c6128d3319da373409280d0922724444898641184620bc698491391ae100c10486411b2a243469849118c8233aa386c70d1a5e3714610801108060824674890d105e363a386c70d121f37443208dce8fe7000c3f9470d80221c346968ce7183220bc2018209121a361a386c38b00221c346128d330d5233b2386c01111ae0e2c20182090a6e190438647f38c96169c073808103c2134c3f946a988061aa2486c64b0b4e0a9c25e871292170e2c27747f380721fcc02f49099b9219046e348618926218422849079b0a24163208d82920301d402e46c786d6382a039c6c707fa081c03982c88b4b07e403481a50b4923fe6c185791c3123f61e685fe91f715a415747db8fb604ec183866891f339a43208e6691ef0ac416446ab85621aaa478c4d90086193a476c8ed1c8923be6dc86411b6d23b63208e4291d731743208c5a8faf0cdc3eb874090bf0ddc0aa43918722217a474cc7d001633b2473c24d118209b419282c08cd70494265866a91cb32840068dec91bf0ac465d480591be2012471c8e3001e003463a48e399ce002c63b4805900a361a470c8e11832002c5fe48e1801e00345fd48df801e003464648dd899604ca46dc57b09b9236639c874f0cad1a663208d028a1f143c4e986988c230ff430848d78c82308a46acc490c82311a468cda10c82368a467ce7d0c8239fa04cc4d501310b9e12382e6919b308c3208c2491973d5441448998c8233b2423ce2b0c8238b2414c3fd0f361f3442386c68d03081c34047bb8b860aba0fbc58d03ed16163208de2871f23141c743bf88c60efa0d0c58503410d8e44c836281cf0adc073462b865e1eea19ec5450679123e24c848e8a6320a422841418a6205022f1c5810bc5109627c842483731d940dc45b787b216da2d3c5c50b4d10be217862a85ab08dc16a40f789fe03da10bc3e3042d23262658f668aab190461f42dd84da0b742aa42afa01a0abc182896681330afc154900d013226ec08048c784de403227ec86d1a490cf627e833d089d231601d88c38a8a046c26786c0917f0e0c3ee48bd801e002c658417b840a0fd40bd43e987d22a4245dc48110f922e64368c38916f010455148b595463a322c1c481139901ae240806a8033160c00c48b387061ce2112c3fd0412089443248b183fe1772455cd110a663a92108c3f50421221e00586e8859700f4165435d88d63df41ae844c8fc70a9c3f1440f87ee01621f4cf2305f10cfe0968e90808f1624443837f10aa103c0238155067e0fa2453c98d1f3e11da046c34301192286218841290e707840a846eb810210821a6c40304120d32222c44511d9037e06f858d0dd502be0ca80ae90d3323c0068d98909b124c22843b581a63e1c26040eb8b0203aa066c403098203341da40d188060342424c0570e65210e79f8d1a905f080c17c8403030a263212ac3c904a920160058ca685f31d3c39c820505f23b72046cf3f050202323eec74f0e721f72399c8730399)) (q (ReplayFast.packedGroup 6 0x7dc06f42d58b5235fa0b0c5291145045e01e873280cb161c03f82030a1a1d3c3a38f230f82019416a81170c8a3a3208bc2030756045c3228d19116a237401d816085ab1a3419f406580fe019475d812f8c863b22032c1d7075615cc1bd83a5084e28f41f183c90a0211b40aa854107620fb435a83f1097a188430d812f00ca1a6c4a682d504990dee2c38395146e1f0c280846d07c6102421f837a867f129c1d8868f098a0cfa03fc07f119905362bb814c86cf3cac2ff435f9e6a3e7434b42d982b225041f58119007627da166c2cd1f31097609e87da829b0f9c2378366820b16fc2bb803d07d61e140f6836700c217cc28282d90d4501fe0ed807f026503461a485c10b0e15bc06882db0aae0f4c20340d188c60d7c203407f813201fc2e083ab020a07dc2d480d080ff16a408284c309da02642e1843707ee0d247cc864d0f7609741ae82a504ee1c6c23e89cd0bca053427484cb169a373464a8ced079601fa276c0990aee1afa261c4c311de033409344c38b52241a21bc1f701a3166406843938dde1b02082c105026707dc48b410591a2026409985c1075607dc2d480d10b260414022864f097a0d242c385c10ade0cdc326864b054e0e4c0068437059a325221bc43709d90e4e1c98641098634ca1c9cceb0162175a082c133075616a40fb80d10b260d2404c85870b8215bc0828d970c821472099c133020a049c477809906923e643dd825d072611f438d827705490e4e4e685e5079a132c6e642cd8eb20a92099c349013216b42e481331b4619042cb41338b520d2404c84bf03ee04cc1d580d08267041404c83490b5a16a425f813303ee193444980d104ba0fdc1c98dc919da0e2c09282cd0a6d0e4e2ad86410f26371c7798768826717246cb86410b5504160fb8133013204146d7413383ee04cc6d781f7122a04ce2d486ab03ee1934068890704061f740998da31b723d6c006853b059e32541c980ac826719042c98db7067613942ec8d31026612f4056853a8d57241c066c3f701991aa662a864118a51a060058c028ca3345c3208d14826311340988530877f16f42bb83d908fe22743e883be882307dc208462f9c76190471c45ef801e02822edc081109d14be69284bf1a4101362e28967009a14bc3b9442b98aa191462543f98a4a050a0d1c1a30fa20fe2206c3f708190e363bd842a83c70e340f145d5824a33f2039cf9100e50d5e370877b00360e2c1ab896083c70fac01e81ed0b7e078c2f745b798d212fc636420b87ee082a1efce7f1cf639dc1ef8374830315a40c045918aca13722adc3f712a50e3e228838f089d15661a180b889af1a4c26b811e85db136419b89650bb60bb40cd453d801e002c657407980f2324228bc00b0ec5130603c8daa83330fd40cc44a783ae17521fcc5b70c7a068a0e4c6431d45062e007853c82a713ec26d41458de2113a03cc1db03ee17dc03c8916820b07dc48a40f3824a1a0200cc019022d030e02081f7028902ae1a480b9057e403415481050d26135405f4099921e01e6055818b075603cc0ed801702a6130404c825d0186072403c879308fa3b8c38d826f120a3cd446b40c387ea30946c28da3018633b204cc1530f8a010480682a901320b72078c34906a502ae07981db03161f841b483ab043e1f1400b84c10f3a16a416e884104ba02ac0e484cb00f21e4c3cb847d0e0a3b8c38b871b04de0fe4078866b11ad03c660a80f119150fe66038f3519c902ae1fa8c2511d2361409282090c2221dc1fc8f9101561e04770418b83b6005c1b4815301a21304477859303b6005c2e285a70c960abc25e82a7094e1a7c0c5890511ae100c104890d122113b63208516894f30946768d851a66100c104871282a70d240a9409981320412079c4a701e5076679581c881e723bc1b480f301a2164c0ed80170b4e192c26c84bd054e13040ec869f031619046c185d90a66308a0ecc4ed1a65068625a8660831719042eb40f38316005c0ec8d9b01e606843ad8db283b3076c00b85a70c9601242c781a104fe0bdc0ec871089db3094261c0b119d90b7602082bf05521efc16e418b894e0da42d480d10ae6005c2c0869f1afa062c60e44c190c2076a253c76303b5030e10486a90186263220fc4cb0be105162e28144873b0f8c1ce43c188d63df4317887e847716fc11d414589b205144b986df08310cae10488cb1e690be63848772848b224c806826f11663cd20c5c34d0da503ce1fa8403183903363ef85590f0e107a00bc90f002e049a061cf4f069e033200bc0c3002e16a407984ed0b222412079cd8505f2289c24140c391de0cac00b824501860d244668207031603cc1e084a708fa114425e81330fd9129e26082b10ca10f06699803f105e24ec6c240f399da338c25382b111ee11f43a784510e3212f4079418b8692010c26c893b08a211f41da84c11426146a061c0170656030c1e084c30806156c2fe865108fa1144226818b0c3a34aa328c3b50b5234aa2adc3c10d56338a261cc07181a19442d48c148187010c26c845108fa030c46644a7980e0ed42d48ce4878334cc612876119d9030e26082a7018609421acc35906e20f241f883c087d3136401f834902b2046408180c112c90cae43080178ab6244c00b84a7098612042d4864505f31c0c6c240cd8f262a4200bc245019a36346ce80171afe) (ReplayFast.packedGroup 6 0x19e15c80f702a202047e6400385d607dc1a480230e4206e43d9831900ce1214245857900d204ac0fc85ad065206b41318003028a09c40318569048e16e2033c0b300461c840dc87b305d607dc18c848500da01f403a800304c6019a03ac1b903ee0a5435482030eee0d84006807480fb0bac03680230632121423e80b30e4206e43d981b503ee0b4c0a3800d05d20ab40018263118201f40b6826f032605ec089838b18b1000e156885905ae05440b480810d8a000c210407d8b0e11f40ba832f04c6230410a87a304de19742b28a7300f90ba6011831908fa0b4c390827b052a09c41288563054e0ba2169c7df019a1e1c169808c85d3008c0a3800d1502074c0b7819311d605ee0bd83bd18c9051e6028641180501b617580230632122c24280b30e4206e43d98349036a07dc2ba84a5035a1e7c2c0846104c6074c15685c70d420ba413d85f70d6e094415382ff00da1aa43bb820300ea00341a04075998632f446e8c7880db06f43a387c10e923d3c779831908fa0dbc1b88385070e0e2401c85b300ea020c310815509ce0d3c10180cd080201b44528147024a1acc43589dc869f2a041a7800d0ba63002059c2eb06fe02ca1b6c4b3075102ce0da80230e4206e43d9831908fa0db446a877104c60b0447c8251019a09bc059436d837206d40fb817504f60a547b88489037e1d2446a8ef31e9e3f8c0c9836c86ff0bac011872103721ecc0fb81ad0f3e074c156827b06323dc423e81bd0e923bcc7a788d504060db61b68e631cbe33ec46e8d4886db080c1b78385007201d4066806d0baa22921b1c5750f46097c3da436183ee1b8430e879b0ef63a1c5458e9a867b0cf44b743418a1e1aa20a2c9970289068621281a108f509c618c832504f60a54242827086431cec22842f5857a256a138c6790b4102ce0fb82710eee0ac40598d0e82f306e40bc42eb86920474170c57b0f46098c12f82d7005a0b6613d8131091622a216bc151055a1daa14ac58704f61adc38741f19986076e3208cc082f3343c3208d0c823b1e7c213873d0022404a051ce8b0c823a22027c2bd04a100a60088782804729f4133824d05fa008c2e681f10b61008e0ed8a7d04ce093417e826f100615d42bc85650ac60a9c0158175038a028c160832f097607d408e821502da1d9c0c980230052114c29d82d707920fbc52f8549085a138430c845108fa013c24481790e6a1d2c0df8846809f093413781f7009e18bc033c7710d51013e3ea804f00cd06263208e98818f1d4406340fb807e0f5419040c786923cfc4268493031203ec0634189909a13c4249818915a509a61a48f96848b16f44784237869211820edc1db0453099c11241cb83be05bc11b81ca844b194c0f283f30aca05b41dc824d052a21620f8c1e504d1079e2a3851f0a85076e133824d049e09bc153809504e21cbc133824d049e09bc04a82a704e2222a0e2c267049a093c17e850901363fac42c41bb83f206ec09541c18562132c3d341bb8b7618cc2dc4187890222b2027c04f05a505760f381c4813b0ab40b740918af60fd446c8f691e460db43f48a90808f07c4307402b808e236c023846b089e11340c3802b0a3e11ac1b087ab10ae12c420d84e0805701fc02384dd0aee02440c3846b089a11f42b98563089e147c25e859103ee0e141cf842f04520e8c26784ff0146027412982650056018c0e981fd0a7e0c9c11a82c10c320944137815d0d0623ac0dd8c4f189a16d462841bb88d6113423e84dd0ae6044c3f0845a82bb23b40dd819502ba044c394858b0b3906ee61b85e51c65061e0238181913616441ed81c110c50246023846b089e113428f84dd112607dc1e084e109fe13ec04e8361004a25d2046cead0c823aba023c341008e023402283430302024416685c507b621fc0c383630a4210642a884de811b02340a6c1a30c510236046814d03b6011c0dd84910c5a222c10483fd044a0914320866b1d2222dc247424585b23a4a112c3fd041209142478225131a06541dd857300a10b6609680df00a215dc2f08ebe837719143218d291d9a31cc10483fd05b23a8c24085e90376034a16cc12d01be04bc2bb85e1074906ee463848e834719143aa412f8c8a04ba046c08d008d05360238343059902361a1835280fb161c7ff81bb0c2d011e1a0809506fe011c0a6857700fa0f643e7847f113a07240d18779065e1a8a03ec37f008e076c0a683eb072a02340288629111612441fe82030ee20bd403e82e105d502361ca804712820b641cc84990c8a190c0468ecd18e6138c69443998c8a190c1cb8ea2872b0724023437f8f1e011a0e4c577068616b2023c341008e02520d9c68f094d011e0ed8047036622340ed81c9008f0ccc04a804703b606cc44681db008e07261d281b3872a01440ca88151115019632281c8808f025421383c90ae6164c023808d12aa171c0d9888b0c521f7c3c3879b12fa019474741b38c8a190c6948ea31d6e160c63940478c0e011a04ac7b70c7d014675c86411d75011e0968175003200541cb8aa3008e163406f875910aa0dfc24a84170e2a01443a68083073202540d9823d00c5011e1cb8015008d0e963218894872b075c32186451d92223c639437b8c36171a01bc57b035a00da16cc34305b1078e3c781e2826304c4126431d87b60c7219fc09909810cf62a8833c81bf)))) (q (q (q (ReplayFast.packedGroup 6 0x3c1a380a10c3a06940e48224830b406c7b4804309b21144227847d08a60d62034c15b02d201a40c241cb819a0464318805d010207ba0c2c00f0ff623aa0b1ccc901c31904663406982b605a40348162819b0a5413080e1013501a60c2800f00d2003c066855d039217dc10884830f8a153410f8385097a11942348c690dde05541948637010611020e4c3490b9206943208c6f00361afa0c2c00f0396003c05087fb030a07920b1c15b02d2058c0ddc00f00d31fec034888a82c703340b1800f069217243b186e1071a06943208c6f06ae16b20b1c00f02c607941d28a4d0cb1058e0668163030b31b432081f482d3000c03f415b84420c2c0e4822111aa056c23c85bd000601fc4788169073606120b4c5bd11e221ec32681ab119e20bc34c8168830b1f740c286d91969061600186c9032a002c29c88df1fc5056e23c800300fe06140ad81bb0fbe1f3428687491dc6233c2c08403076a11f4279415b8b26080c001807f0bee1704478887b04e20b040e981d702b61f941ef42c18b8223c40da80030d0609bc18f81ab807e07020c2c7dd030a080c001807f058206ac7388e730c9a075c20183b51a02177c34141ab832a06ac40a86411cf10b062e088f104e2065473b86411ce909c640a8fe31cf60ac46a74221839209c4160800300fe1f74161822100560b62161c00300fe1dc4129802b06660b0a16cc6d905a7336c3228ccc8587075c40a83b7032a002c43a8cca85830b042e0841085831dc401581b5000623c418f826f05261a0c13681d305be3d0a138c2c1048f091c13842c1882209e61ed803f09d507260e4827911f10a5628481190d5a05440f985da84f3235418580cd08f1097e43c8bfe83930724354802b000601fc3ee825f0db2330a12fc6410db233020e4c1c9000601fc12f82710fba1b64015865919a509c63798c6284bf000c03f8645048e1f7436c802b093d091e32082438c8a31820faceb1019a31aa0e4c1f5000601fc30e80a11eb61f7412181c918e21904637424398da08963208c6a83eb00ac001807f001607d43208c05019a33220faccc7019a300a0f7c1fd079e3eba0f2c0a11119072e05083a48383170437f41bb9cf2190473d41ab9cee39fc0c68e7a834b16dc638419b87ee1e1c3cd8707115d05a63a88d0480531364014838e823b0d2408e412b8d0a38f2011c00d14b1000e001802300e9037e4428725022a077c309407583ca00f444280750aca224c1fd81cd044a18ac0b44075807a22140f2878b13b601d4210824302a20aec7ec876c80830afc80687bf0d5d00de15f8041020d000e001809501be008c32c80df006e003403440df806e000c011849f001a3d6c3ee888a806f00dc3038037000611e400180230af63d147c786e508ea3f942a888530832066a01bc03703dd02463ab8e2480d3190c32287fb18e500de03480370006053406f809100461962048c00d02ae190c52686451eb61ac476588d902563b340dd824680d3000c011849f006e01a4001814d01be005400683450006163420286d70da61d2c771888d0af2195c0e54069800600dc0a680030046127c00181a51cda3a4476281ab012206b43cf806903a60ab475e83cd03820bd46b241ab80063b142a68ec11d72055c28a85951d7a091c09541a58006037c22f800d034a06b4034864114b23afa0d2c00d000619047498ebb13be192206fc00308f102462ba825f035605c201bc57b0006008c01b8391002a0f1c1cb8a030b12197c23a84ab082e0df201bc03700ca000c01b857b01be128a01bc1ef034a000c0a68645012215ec00186431d9a07d401b824700f5069600181a5029907d62bd873d048e27243c681f5052a2162123c26304be0a5416b41a58006069444541ef800602520e5c5ad092106962bd88be82f705ec668864519c105ee32185128183040c20e80c10ba105b60f386ee82d3097c0a841618c82315208dc6411cd1044e2e18a7481ef190465d40678ff61aa2001c0030076019c2bd802d107e1e8c231826304be0b5c7e982bd021213541d1843902a901d601d8893057e22143c5900d0eda072c182815080cf008c0338003800615ec3d1825f04c600b416b884100ea09e422e848d115101d6001857b0f46098c12f82d7005a1cf416c4003804605d4001803f00ea089432581e50e4a0d4412f82bb041a02ce315821c80eb01d4001c023000608940f2803d04c610840a2831901060184242848b10bd000e01180030256098c03481a9034a05440d68579069216b418c8271067a1692001c00303ee008c18c847d108e02cc7178ca91c7217ec71a40b380da0034476887d117101b665686411955000e01180030a7600fc03680b309b20cdc19087a307ba046c12f85eb0d5a0ab2059c003036a01d6011807480fb0bfc16b4075807e1c8403a8251049e09ec13182ad0dd6054203ac72100ea01b401f80b300fa0ab437d82c080fb00fc191807d028a0b6c1ea805c81671c8403a806d007e14ec041801f05b601f415682c104c605b203ec27b060604c43878425058501d6252826306c605143cf81ef035a15d41a4806d007e14ec2c0846104f6058433983130916096c02e808300421a9c2d9406d8af60c74016400380460bac0018067869215844628321007607dc39087b305ea0ab43cf8067049e098c16b815102d2020402f836d0071) (ReplayFast.packedGroup 6 0x33464e419f8392376a0bec27702a105ae05e816a82e302f42b682af02d70d2404a41659bd237d41c58e0682c3325c6eb8dd508e6377206cc28d203e036418d82b2814b09cc13e80a502ca0942096c53b0232195404d84b708e215142a884d1045a02d436040dd81ba16a408280bd0aaa04b40b085e30c8231b20b0c1f702c204b40b5857302fa1a7c0b885a9020a0d2c001807f0c8207b428b8c5c82fb16a408280bd0aa905c60fb85a9020a02f40b880af187505c6096816b0fce1904638416b8b520414320800300fe07dc05e812d088630fc624800f10da023405c8c5c825b16a4082800300fe04b40ca81b118d104b60b8826f0b520414001807f025a0d2c0be87311e5e03740b5864103d905c60cf812d0b520414015864d0262121418b848b049a1e840b885630b4106c632080dc833f16a4082819983ee02bc001807f00ca03d20b8c24d025a16a4082802b000623041368fc3005a201c23383a30e6e1fe2096c12d02bb16a4082412d91aa0374001807f03ee1904354855d18d103760ae8c6701ba04b403f85a9185a00ac601800b02ba319c2b9806718e605c4629819918de02f461e864501ed05c60fb824282bb057409685a900fe30b40ca802b0d020002033c12d18b605742d48c2d0d7a31840fb807f00ce30f407a841081bb000c06e8c2c825b05c40968c5282e3091c623815d0b5230b403f836900ce30f42ae8c670bc631ac0b88c5b01ea02e62d384d3099a070c1d085c5008a178c1a480b9003e084c0e3825b074e1fcc2a54171910601fa0aec0030b5230b206ec19f01b9052e006886c820b30bc3208c2c81d3163c10040dd84e609fc17b87af04a2083c0a586f8819704d46fa4087853a0a840b8408382ba01fc0418e990d4a003c0828e628107020c1968571010e06c4074829f053240240f840c5864a004406240838106073a062c27501ba032c3bf80c483d70d2425f41cf839e07440f5820c810f021c0e840f98c9e102c07c867704ee14c2109c1c309661ea401c40c9890e09d4064421183aa0f5c213420591e23574101c0450c961f8c327405580aa0682043c51906061b2c04341f586920ffa0f8c5ed0a0e0dd20f7c03d154507b6602802b1891079663e802b1a0907263228de28383003c03f4083856e0aec04340219bfe37d47048de91c0e0f84615401f81060204010801f02aa18ec14741a385b60c34234818b02a906861e287f10785062e20586ee82c70dcc1e2405f9102017a0adc7e10a2e328a09ac6431bf503d62e187bb0b0e000c046844301a20cec02283fb01ea0a9413b824d047615f414f829b0cce198c29483d10a1604d416584ac81eb011422187bb005615641ed80f5040a152a013c22f007a170c3ac80e7039e07441278213004d03460d1808d8b86161c068808d067601140ad82cf054a09dc126829f0cce14a407c806882b70cec02283470b861eec2c382cf054a0b3413b824d053e199c294847d01f2062c4af83d081f312140e3408d814603440a68349059a053447c855d011a170c134800f0f760c642458485007a0fcc152814504ee19d47e1824d04a618d40aa83770465034601587e701f201140688051110e05ea07cc7e7005602344438162815f01940b480bd0c5e02bc4768095059e00fc2e085870006139432781c105b60c7c26684d30816068440284530b9e09bc25a88470aba056c01f8e510b8203e4000415b807e17043208e53195a095c36a80f9832604d430480f9146902be476803f01a20252036c0bd11d901960368169015e056c03281bb8b0e0eac00187bb0a06110c23c800f0ffe091a0adc16900da03dc03485c301ee00f405787bb069209a416683f3054a051413b824d04a607c400586e10d4a0c2c77c852b03a6006c31285f881ef02bc01e85c3000603dc37086a500021e6c3bd815b032606ec23c81c9111a07b41b541c98702091a0ddc03d0b861eec1d5834904d2016416682a507e20c6413b867508fa0934143896104a60e1477c813503a6182c0e640f7845e00f42e187bb0756003c00580f7011e062c26482cd01ce1e147378e6d05ca39ac347883881ef0d2416680f70a69056e2e185f700a209a402c857d07ee0722057c15b088601a42e18955015e00040ca812e82b7170c4aa802b007a056c0f8800b0d4a06260c48e9682b70d0c7cc82a504ee161c126829f0cce11f429485c312aa1eec12983f3007a00ac05786a51df2258402881d3070a0514242885700c204fe1f18154815f002c1a18f99054a09dc2c3824d053e199c23e829b04a2059c2e1803d05ca255401583ab00061eec281817b06a604fc0578cd718fa30146708195024a23d432388f2815f132c32085e50d0101b603680af02d202f40ad8095108e003c4368e570c8239520adc5710d7e0252036c0bd0b0e02bc0b48427005601b41e486e100021e6c0c983b1042e12f4377809480db002c03640af817a05a40dd809502b638cc0578e2282b7056c7138c37001e103a0ddc0bd02d200ac03681b5032a04da0dac00b0001056e2ae8846826f394c3208e50817b05a405e800f00ce1fec096c1f7048d02f6033815b036a16340968015068a056400181750056215418f80bd128e21bc09b415b83ee11e2034c0650945019e034815b02d2003c03340cf807e136408c83e9072501a60ad806902d206ec06787dd0aba)) (q (ReplayFast.packedGroup 6 0x3872026c07d009a328c00580450b8a23c4327864b00ee34e425e82a719e602c4082407d80de383203bc8610c960adc15d85c5008a193c47882cf045e102c0a888410f520322026c34706a633cc2e281050452360c03b8d39057e259c26b804c80ef388403b807b8c8a383203bc5c5040606040078dee805f01142e2802f0e4a0ee4059406f8c8a388202dcde100a7060444d83bf1c42386401f83db05da34e415880531502074c0eb80611b06048416f89c880a70f6c0c08ca30016360c18e899e806b001c2b040339c061904702403184ce2162011c0070011008608383f90201001e2b583470ada159c1a28343000a0d242d4802102ae000c18a8007064a0a140d4808714921e643c6803103a6014c02b82a308b20a4c14f8077020a203c4108827101620b440c8835029213d417982230d8612a40cb80d90e86060c04586d10d9e035c1638a810139001e047800700fa3f62003c021000e00143de8021000616a4082808f0066216c1a28347004600d403786b7043e016a037c105068a15b41a3856b00de087c177841280df0d142b683470ad6187c02dc065103d00d61a48345000e0d1c2a386b901c6202401a806f060e204c05488231322016c412406f86920d142b58129061d00d618082fd1026029c40e4023868e0d141a183490b52008400185670ada0c54019885b020a0274047856b040e008c17e83030cc619a4257849b10e201940c9806f00f6239445d40238042000c1a485a9068600d422c834706860d242d480210006159c2b683150066216c047882b012207e404f8de91bfe32740118e08813f04141a3834506860d2404e82070ada15ac04f8de50912120435b861f0c2e20c41f285270862108c0aa409f868a0d1c04f8df31bee293464d409f820a0d241a183450ada0d1c2b584811062211421183ef105a027c70086b70c3e21c4209409f881a0f340068c9e813b376c6eb8dd91baa325c00688ba8123000c1a485a906860d143cf881b036e05846ed408f8ace00841568fb305ad016e084868a8067159c2b68021062a000c2d48345068e0414019821f043201940c9881f0c8a378c1038e1e806700841a48567000e0d1c2b5808f0122027415682d700b606b40b982df0066079c0a9806081230d142b683470ad60a0c35b86690c3e185c43888a080b700842b382ad0e460b5a019c08f0042000c1a485a90ace001c1a38033055a0b5c0b9826b05be016a019c56d0ad60a0c35b8669061e187c09c8032811f027c03ec5670ada008418a85a9042a01f202dc05b020e1a2a019c005068a001c1a38497085e104c2a88433085a00cc02e82e301b6048203dc4151bf101be3f58e0080cb01946f983fd1bf1019620183f71c01016e1a4834308b20a8c419403586920d0c15140218b52008401a806f018a016c1a3856b0a0601ec13d834506920d1c34d808f04de04ec40b809106920d141a38c091a12341c1af80651a1502461a48345024a10aa03dc07f04de01ec048800f0672001c2b681d10d9a073417e887281271ffc3a2409180fe0d1c2b5850306920d0c04886dd19fd02461a48343068e1324047856b0122310c092825d102d02461a48343068e13240478481106e04f440b812518823c540dd8c4480f702f41a4834301220d1405e8349001e3d6c39c80af02fe01ec0c8405b818a00d4010816b04a223041268005000e15b415d815101020784210805b039a024c3b740c5806a008438f829f0526098418f825100fe0d141a3856b10220194068406f8042031404f8035017a0d1c2b580210a060d241a2806f019638c471e8e4b09960a0446087b90e3a11f42f28c3481970084037803500f702f43db406f800a001c2b682bb056e054404081e10842073406d876e806b0d1c01085a900fe041403d866d068e15ac0108503006a01fc2d4810500de01ec1538343068a131c0658de507ee17c428d86db02460a0411340cb80f616a41a2800f0ffe04d2037c105054e0d241a18345000e0d1c30a8125019637a46fa8dff001e0fdc37080ef0da61e6c0858f4f075e01bc1e4890081970d1c1a28343054e185433684c708aa02c40078de4806b00841a485a9006a0b54082807b869216a41a18de9001e0d1c6ff83451bea0d242d483470d1617c201ac0350b52027c30a83470ad60084281807b08aa041203dc3470ad6008428182510b5235f404f85a906860d1c6f3800f068a37cc1378615090219f4082402182e216a40108347069219b46ff4021869216a42b682af02e2041403f8343068a00846f48dd51bca0fdc03d8deb03ae032c1d9879b0dc606f4153809f0fea33ba065c4c51be101ee1a485a902e204141a18345004237946f48007019a146c1058df080430d242d48171068a00840654035868a0d242d480ca804305c42d4810500fe003c206802104a60d242d48171020a0fdc03f800f0ada0abc1a18345000e376c03d8e09019a00d40b28459120500d61a485a90ada0abc0b8810500fe00841298ddb000e00d20c9c349068a0d1c10f857f103d01ee2a981d700e70de43c84035801e1b8477e86d7136202843bd819300e6074c3638e0880430d242d48171020a0fdc03f800f0ada0abc0028343000e0934127899505fa103403d827702a2020401081af006a00c421484b90caa1b9c0e54021868e0d242d48343068a001c70380211112) (ReplayFast.packedGroup 6 0x33401085090039008600285a9004200cc05e812a8043008405e8094804316a40e2803b00421a4c153807f025a00641298025006a075c2c2402580b606f43a38f2f1e9219046f84021807604b429d826104ca008420d80250c620f742388547017e014c027815080a714ec0128021083618c41ee84710a8e02fc25a81190d220c9c3c48664804b008420d8265038a07f40128087047e08f4292859b007100860e282650a76046401d80b500a607f4012832701fa008201ac6431c1100964a682b9038a07f404383c903a6007415385a900fe0094129801900b606f43a38f2f0f823d246f581b31be100960e2807f0b521954229819f037a1d3c80d89490b5d007600285a9038a046401d802b00660f6c0304005800a009404d811900761424356824d052e0542002c0250caa026c03983ab0b52071408c803b000a29bc055846b049e01f4153801d020612f4066866f00ee377a002c03b0046009412782a70756010404383c9013601cc2d481190076001400e8fcd03a608d4120819f0cde3c9425e83f1020601cc2d4810507560104012824f054e1c9c1e481410c3601947928094804b046401d826104ca1ab40a8808700f6025c04083ab010a00ec08c8103129a0924012803500760464081894d0d820a2c066860c804b00ec4d180b5004a0d943d28aa3062102161d58081008201ec03985a9023200ec25e81530a4a1a4c153808513460074337819e810b0eac04081530a9213ec01d808a810301ec04b826504c2094c03985a9038a046401d8a6f01561ea4226844f0d2a1ab405d84bd09aa05440aa8143010e014c1f18693079201fc0e982a707621e9c3c883791ba901ee1328261023200ec20d807b08ca1ab40a8808701020ca420e84d50205020613282610076046403d86ad02a2021c20d846908d60eac1f78085086a029a03dc41b04ca09841d581c5023200ec02080a1000e056403d82bd039603340a8809101020d6c053cfcd047a00e2050c04104ca09840e281190076140431880870d5a07cc0fe409184ca098408c803b08e21ab42ab815107de021a030c061010e07f2045c0cd07dd01ce03980bd0756010404a4087823200ec02e823f0c6101f6126809b049e071401d80b70516072c066860d0be901ee08c803b129a1a4c29284db09f213ec20d801d00b9010608c82bf006e1a4c29284db09f213ec32a863104ca07840204073805602f405588470156071401d807b083619542278253097a072c029807f0792074c03983b080f729bc08c803b08a601ec22880c1129901ee0e2807f001e00ec05584bd1e1a0f240e5407788d6114c0fb8dd71af237540078105019e00cc77b8f0b070101be320801880b7190c6ed40538076213c00e80228087190c00cc07d0013016c6f78009001a328c0218d830032200a004c06f1c2638840298d390086360c0048de110ba1282037c1f71bf6016c4858dee803307dc6fd805b1bde010c6c185751c2623fc2b280191c3a242c0068ca3020a0f84386803280a7014c00c80330ce223c2029c0431b0604140fb8dfb00b637bc03783e11c2615d40a5805280df010c00c8e1d1c3223fc35f405b801201f402d803303ee37ec0218d830af604141fb802d00de1e043ca83b3029e12f41e4845109161fe2037c07d0086360c2bd81f71bf6002402d8033020a04740168463107e006470e8fa9070a043c2c3816d027d010e00c8e1d0b0e010c03b8dfb02ce37bc0078007097e384c370838b09de25843bd84451c19010e0378e0d1c3201dc6fd80091bc217bc0508def0016016c651803308d63df422684bd0dfa041200cc0431bf6023c70680091bc2022c0438033098e006403d8cf2810f010c3038dfa8087023c706808b0086360c048800f010e00cc3ff8104810f041404880431b06003c04580091bc21d840434091811e383404580091bc20244019875119e6138c08240919bde010c0488d82813b103c082408f83ee37ec0048de10116010c6c1808f1bde003c04e8cf3013f1d84082409d8fde1d8c019408f83ee37ec0218d830012016c0ad8032811734e401d80431b06022c6f7800f011e00cc04e8e0d088e2a8c6fd409d811e00cc0218d83011637bc00781f70ec637ea047c08b1a7201bc70680cf0051022e0458dfb0086360c0478033012301bc0ad8e0c811f002402d807c81171c9c69c40878ea233ca03dc0f30209014e4018ca2808704140048de1040e38840378e0d03ee37ec201807b0066014c6f780431eca0b24006874919463d3c06780c71a72263467940438012378415382b11a7229f402184d90dea0c8203dc1f71bf600246f0820700f637bc2bd83830e9e1f2c0df86890f5901ee0048de103ee37ec2018207022234e43b1800d038a328a026c00706a500260048d39112601d40268def00fa137416e404d9c4201ec03a8d83001e002469c88fb11260134019834913861eec70c8e1d079a0d9c082400980ee37ec03a8d83001237bc007804d00663884265804d006617c4082407783ee01f2004c0771c1a00f41a1804d00660d4c6798009002a041422a8dfa80ef00f41a1804d006601d46c181f71bf638841a9810519e60fdc2ad88c90f26002c3768f4f19460a9c4c68591052101d61148074809b01f40fb8dfb046237bc2e2804d1b0608dc709838b04763864442872101be07fc10681050892))) (q (q (ReplayFast.packedGroup 6 0x18e037800300fe07dc22180291cc6103c7344035807a05d40ab80350c0a1b847ad86d30e5a1ce47a7803b0b861f9c0af805583ee3abc0cd8e988077049437081f70076066c3088ea080773a2c2998eb48053022401c80291d52181c05e803b1c9500a603b8039001607dc0148e8b0ea2343c03285c5040900a6014803900aa345c02680bd1c89015601c875103ee022405e803b19f100a60fb80770072002c0ab80bd0052391404681751d6a14cc01a8604805301dc01c800b017a07dc1a58089007602bc72d85330052351a01dc08d005d00e603b83ab0016055c01c860500762a8c0318055081e019605e8e3a80ab002c20786e104b20152031c00700163a4c370806307ee02f475f88891c9603ac75d403980161f643c38077017a00e4725803d00ca013455188511a3a22c47494039801602f40fb80391c7622bc51385f080ef03746314065807a1f643bd806500ee26dc5518e9280ef2a8c74f406580161f640318ebf009a0aac04940638ef61e6c4db838118c500e600580390fb2015402bc40f01b901563bd879b008f2a2c74f40398692039401e800b011201bc0ba85c90b7e21443c281ff05fe013431586a5043a020c2fb81a50bba14ba017c60700de00e40238003067e019c7518257001605d477c81d3005d011e033806f00060cfc00580390b8a190432582af054e1aa403487770b4e218425e80b11a1900e61d080550072169c269864b056e05140378067000602640058369008a171402380570426071a02bc64b056e155c1ea83130e56018c23e83f103a607841b8806502ee1df2023c0450b8a01bc0ba811700ae20ec395403986d201142e2806f02ea01dc0d0804700de171402280770c960adc03380030132002c1b481a100f2151c03d824d04da00e403983a880f7192c15b82bb00de09bc13b815103c20ce4392403980de000c136829b053a00e203cc41905f101de2a883d502c501561b48411008a17141ed805510fd01ce2c082770cea1682033c17b00470164670805919ba01640fb8cc100ce0164663806f000601e4011800f00b201cc2df886d19b101ce1fa806f000601e4011800f00ce0abc464860480cf01640fb8cc100b201cc66e806f000601e42d384d90046003c1d58c8701aa31ec299806680e701640088cd4804701640118cb880b3008c03781f70022000c03c864119ae337c6618cbb0bc603540078cdb18fa21b466487d71912014e29980dc804701ec0088073028e01bc0fb8011009a109c1998023079203840ed85730bfe1e4c2c0834c804708240fb800319ae330c63e857303aa0e741998403107e055466487c9077626343ba401180de000c03c8077001e00440fb802319be330c6028cbb0806082402c85e119b5008e03b806f000601e4007819500a6238465b886504123d5441486410045014e03b801100de016432081f7000601e40ca8cdd0d0233040c68cd8804701bc001807900ee0044340820903ee003c026802300a6238c45e84030186243464040238822331a008c1ef04be01bc0018079004600440ca807d19be334c661818718f901f6037800300f2065403b800f0c8a333c65f8cb31096016431182d2804700f4011407780de000c03c819501fe01dc03dccdf0c82337203bc17b00de000c03c897900ea082406e4075832a3d84533407399ae190466a404980920c0c33f845080df16a4027406d83c203ec20585a680cb192c15d817d04990036320800c809f01bc006c04f004237c402d8d850886003202dc0211be2013c0fb8dfd008600cc007809c8043013c0fb8dfd008600cc0108104808700fc5518dfd0ea233d4082806500b637c402182791c1d016e032853b009e0d2c01f8443015a06ac26c805b097a329428d8d3b003236141d685f904aa13da032c0650f0e01b46f8804f0886016c44b8d8480db010c2088e0e80cb041470f84030ea233d401f845708ee11f4707845109b211340328df103020f6c21e4065820a387c3a88cf5080611dc707845708fa114426c8d3b10ce019470a800f0bfa02e46f140659b0a010c02d400d9c1e07dc6fe8065001a3294082805b0066200c2ba85791c2a0f8470d406583ee37f41a480651bc60414370879b071a38542c085750226178c3a08e1f1c3623f4019406583ee37f4370838d1c2a15d40d6879f0ebe074c54082a704a2018613d836280b7383c0fb8dfd00ea19346f18cf500b6387c0308a7d000a0a9c69d85110209018602d8e1f0c9a33d403a8de3069632940068061005234ea030c1f7013e37f202dc1f71bfa06ac19d8ca50aea00344858e1480a304bc02840598aee078a029c53d10d1012e0018032808f012c42440418b520b72010c047194a0fdc010805900160b846c2402183aa15cc41f839d02aa00640238ca50756122c3e4871b04f6010413b8d8500421e8a023c35d008d010600583f70dc21e1c3cd88af0766289c020404f8086383a023c0190083190c3208e0e806f25041f58577051215a424e843b0b3e18f41734035800a0b72016cdfd0c8237ea012c003005609b2010c1d512aa16042bd8263005a05440238467034e05bc120852d03be1cfc0aa818b0dde148c26a833106f5007601980bd1c5d00162d48005003a02ac010806d00650086067801d8232007415f803700821a4c2928969022a07840f4811f0612092c0a8401d8076) (ReplayFast.packedGroup 6 0x1a4002c06f033216a400d8005001a171c00389550036001400685c7000e0d24230804f017a211c00480bd00320014476400d806202f400b80090022000c04c800d11820934003800500e600940098e2c802f002405e80110006026400688c1049a001c002864100e600947158013801e234c006825100920024313847d08ae0372008c005005900360048011003a00fc037827b00261aec00385810036005c00280bd04de037429d802d0412034c201895908fa0e1422684510cc21334339800d003e096c02f82f100b90076002806f017a23b403780bd002e001442380090022006604c800f00ad005e00d8005000e15cc0fa85c70422004e26986ee8023001c2ba87a304c60182006c65b0ce60c4a004c5a9001a0042003c007002602f42d4808f0c82004c05e80210011001e00980bd000e07dc2d48df8802707dc00380050c5d00262d48009000e00360fb80bd1bf2023c0fb86411bf90026003801b03ee00142c58e351c6e38cc71180dd0b52086471d8dd7082a000c03f81c114ce178403a854f0e6a0ff412981d30f8e007412780fb0c020b6c31c867b01da275a003c5a90012001c00640098032001e05e8005000e005c1758005000e005c0098005000616a46ea40078072004c2d48005004600247158195036a001a011c0050076008c320805a804719040028c3f0abe00d420185e08027006c002803d0026008c72785a91bba000c04c800f1ca621b471f803f043230dc10484030ea233dc2998d41006e0614227845107261f2c229847d021a180c3d682b50b961a1c4e8403180820062009c0310066000c00c80a5002500ce04c85a90aba0062018c03d0062026402185a90aba0104019404387160d542ae815c806300f42d4804280270014009819d01d2158c4dc818f060a179c10d8239066a00c4214404380060e2c0828355009601063208042807b006c002803d02ae000c02085a91c2e377c06e838b10ce100c38582070f0214dc7c8874b0f8e01c416487ad04560b1434481dd0ea61ff417d4041807a000c00d8040807b006c002803d1c9a02f4020c5a91c2100f604c800f121500ee3208e5a806f001471f84d91a8100d600d80051cad006e00d8023817a01ba00dc06f0036000c0118005006a211c2ae8126806b006c2c9857703f61afc01b87008037001400d813701ba000c011800503d6005c137878f073600d4714800f007500d601180051e6a3d540cd8034807700142078e408037006c3c78039800a04da00dc0050036211c0f580030046001400b800f006a037420780228037008c00185c9000a363c7298e270c82003c098801b08fa124c35f8cf71c9e0374299887d1a82091471f4035873623b2016ce5b0c823962011c02303ee001405e862e804716a40fb802c802300140fb862e800f00140158caa800b037401d8035000a01bc00883ab000e00f4011802b0372340a003c011000e00e4014403d800e01bc014801103ee110c07b403b80de001c014855d001e00d4002801110da03c469185e31a3d00e6400819a806b00441d581b90c8200d4008844300de001c002802903ee079400580f70ec6349a01ac01100de001c0028029001e157432080f11a42178c27e4007800a00441d581f702f1001601c8007006a001400881f70076398c3b18e7e807700e40038035000a00440fb86411cc21d8c73e4039800e00d40378029002207dc22180f70615001e0088007000a015a003c007006a0014037802900220eac0fb886d008206240238038800f03740038011075600140378029000607dc1a48041031202ac302886d007a00ec023c6410bc63a72020c6e900dd00d601a864100de00ac002802900220eac00181f700021b840ca80dd0082066c3028e970d1a1fda01ac00500de00a400883ab006a0372003c00500ae0042002c06f005200440fb8443001600140158067000e190407b8cc0800f019c0378029002207dc22180f7198500160238029001601bc00881f70886001407b8066800b011c014806f00220eac00181f70886001407b8605000e00a4007801100de190473e866b01b9011e014800f03ee0c2a014c16900dd004600885c5008a193c269802904d20b3c07c82a4805300443258029005d009e2998d28802301bc001807f00aa011c08d801100ca0154023806f004e000c0fb802b01ba01043028053001614cc32080631d69014e0368058802301bc0fb8443032a014c015800100160234008406d998a1f9c65840658372194202ac34b00a7011c3208006808f01bc0018047000a0102023c06f004e000c0fb860500a6331c0158e67001e011a029c06f00061814005806f004e07dc023c06303723acc0298d14804f009c0fb80a2804f009c023802f03ee018a023c64b0053039c0d1855700d9009e03780030265001e037800300fe01340148027001e001c0328c04800f01bc001807f001e01340fb80050c0a001c6058d0f081e345a003c06f000601fc01e800701ba00ee007806f03ee1b84369879b0ef63d3c01d85c30d4a015425f80630336011a031c0f500dd009e03781f71976398c6248d051cd200146a9812503361bdc30880271cfd00a6037800300fe110c005802900c6312201cc00300fe07dc2218e631d1600e4661406580de000c03f803d03ee018c0118cc3199232ec2e1886d0336336c34e85e319ad)) (q (ReplayFast.packedGroup 4 0x1562000c005001a11e4004800100de000c03f801300de00ac008802e80030014037802b000e05ec002824700de000c03f80050016168c1e48001084e0654028400f88f20036004806f00060704014800d03de001a006c00f0019004e002814c801b00141b4806f000600340098605002e3aa463180f7000a01bc7618533009a347200bc00d00de000c0098605002e006400d841f000a22aa00dc00500de003400180130c0a005c00c864105023a9c2ad83f709961e6c78987d908fa1d74033401980de0da407a800d00de0da407b4017800a0da40378c5703b203dc62f4013800a0034037889311f61eec15782a9201a16fc129826f107a004c12380050c82403413787bb00de3a9c002864106563b02009c0051d52318c75d8ec31d7e0d343c98380801b001403780030c8a003430287bb201a09bc123806f00d6004c223844b1a4d004e2258d16801b1914321800d0ffe3ada007c06f000601fc00780050026005c003806f000601fc02285c507560d1c3228641048e0abc6b280f51d8214cc4214013808a0d1c79f8019000a17141578017000e01bc123848f002634742998ec2803301bc001801100fd005e0228aa28027190c022834700de000c03f80111d9a2a8c79f8027000d00461d5806f05a203d2006c005048d00260028094800f) (ReplayFast.packedGroup 0 0x3780bd000a003c0048001002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30816 : (runProg 6 (evenMask 217) (s30816,get4 s30816 0) p30816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h68 h70 h71 h73 h89 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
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
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s30816 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3883,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1152,Z5704,Z1152,Z1152⟩,⟨Z1995,(R Z7048 u71 71),Z1995,Z1995⟩,⟨(R (R Z2809 u51 51) u53 53),Z7608,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u70 (R u68 Z391 68) 70),Z5028,(R u70 (R u68 Z391 68) 70),(R u70 (R u68 Z391 68) 70)⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5865,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2204,Z7192,Z2204,Z2204⟩,⟨(R u57 Z3111 57),(R (R Z7767 u122 122) u125 125),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z665 u73 73),Z5230,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1601 96),Z6280,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),Z7356,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3397⟩,⟨⟨Z967,Z5464,Z967,Z967⟩,⟨Z1815,Z6476,Z1815,Z1815⟩,⟨(R u123 (R u113 Z2603 113) 123),Z7496,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4396,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1203 32),Z5745,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2039 48),(R Z7089 u71 71),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2840,(R (R Z7631 u122 122) u125 125),Z2840,Z2840⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5070,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1456 96),(R Z6114 u71 71),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),Z7223,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3206 u122 122) u125 125),(R Z7793 u125 125),(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨Z720,Z5266,Z720,Z720⟩,⟨(R u32 Z1642 32),Z6328,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2429 112),(R Z7387 u125 125),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3456⟩,⟨⟨Z1022,Z5513,Z1022,Z1022⟩,⟨Z1858,(R Z6560 u122 122),Z1858,Z1858⟩,⟨Z2665,(R Z7528 u122 122),Z2665,Z2665⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4732,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1242 96),Z5788,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2079,(R Z7129 u71 71),Z2079,Z2079⟩,⟨(R u57 (R u49 Z2898 49) 57),Z7663,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z556,Z5137,Z556,Z556⟩,⟨(R Z1516 u125 125),(R Z6154 u71 71),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2310,(R Z7262 u122 122),Z2310,Z2310⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7827 u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z774 u71 71),Z5330,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u96 Z1658 96),Z6384,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2469 48),Z7428,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3512⟩,⟨⟨Z1070,Z5562,Z1070,Z1070⟩,⟨Z1919,Z6608,Z1919,Z1919⟩,⟨(R u113 Z2719 113),(R Z7549 u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z4878,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u89 Z1336 89),Z5819,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2159,(R (R Z7155 u71 71) u122 122),Z2159,Z2159⟩,⟨(R u123 (R Z3046 u121 121) 123),(R Z7738 u122 122),(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨(R u68 Z605 68),Z5183,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1558 96),Z6212,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2345 u125 125),(R (R Z7291 u122 122) u125 125),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3327⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5393,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1760 u66 66),Z6428,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2487 112),(R Z7467 u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3589⟩,⟨⟨(R u70 Z1124 70),Z5603,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1962,Z6660,Z1962,Z1962⟩,⟨Z2775,(R Z7575 u122 122),Z2775,Z2775⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z4068,(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨Z1167,Z5715,Z1167,Z1167⟩,⟨Z2009,(R Z7059 u71 71),Z2009,Z2009⟩,⟨Z2821,Z7613,Z2821,Z2821⟩⟩,⟨⟨Z459,Z5057,Z459,Z459⟩,⟨(R u32 Z1420 32),Z5870,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u123 Z2223 123),(R Z7201 u125 125),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u57 Z3118 57),(R Z7773 u122 122),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z670 u73 73),Z5242,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1606 96),(R Z6292 u125 125),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),Z7363,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3433⟩,⟨⟨(R Z983 u81 81),Z5478,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1820,(R Z6490 u125 125),Z1820,Z1820⟩,⟨(R u113 Z2613 113),Z7503,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4512,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1212 32),Z5750,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),(R Z7099 u71 71),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2861,Z7648,Z2861,Z2861⟩⟩,⟨⟨Z519,Z5083,Z519,Z519⟩,⟨Z1476,(R Z6122 u71 71),Z1476,Z1476⟩,⟨(R u48 Z2261 48),Z7229,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3226,(R Z7802 u125 125),Z3226,Z3226⟩⟩,⟨⟨Z737,Z5284,Z737,Z737⟩,⟨(R u96 Z1646 96),(R Z6340 u122 122),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2433 112),(R (R Z7396 u122 122) u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3489⟩,⟨⟨(R u68 Z1029 68),Z5537,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1865,Z6572,Z1865,Z1865⟩,⟨Z2672,Z7534,Z2672,Z2672⟩,Z3719⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4763,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u89 Z1281 89),Z5795,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7136 u71 71) u125 125),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u57 Z2950 57),(R Z7670 u122 122),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z561 u73 73),Z5142,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1523 32),(R (R Z6166 u71 71) u125 125),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2314,(R Z7271 u125 125),Z2314,Z2314⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7841 u122 122) u125 125),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5337,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6392 u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2474 112),Z7444,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3519⟩,⟨⟨Z1088,Z5573,Z1088,Z1088⟩,⟨Z1924,(R Z6618 u122 122),Z1924,Z1924⟩,⟨Z2734,(R Z7556 u125 125),Z2734,Z2734⟩,Z3823⟩⟩,⟨⟨⟨Z310,Z4902,Z310,Z310⟩,⟨Z1347,Z5831,Z1347,Z1347⟩,⟨Z2169,(R (R Z7162 u71 71) u125 125),Z2169,Z2169⟩,⟨(R u123 (R Z3051 u121 121) 123),(R Z7747 u125 125),(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨Z622,Z5189,Z622,Z622⟩,⟨Z1572,(R Z6224 u122 122),Z1572,Z1572⟩,⟨(R u48 Z2350 48),Z7314,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3335⟩,⟨⟨Z924,Z5410,Z924,Z924⟩,⟨Z1765,(R Z6440 u122 122),Z1765,Z1765⟩,⟨(R u113 Z2511 113),Z7475,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3616⟩,⟨⟨(R u70 Z1129 70),Z5636,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u70 Z1968 70),Z6676,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2780,Z7590,Z2780,Z2780⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4172,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1187,Z5727,Z1187,Z1187⟩,⟨Z2024,(R (R Z7079 u71 71) u122 122),Z2024,Z2024⟩,⟨Z2830,Z7618,Z2830,Z2830⟩⟩,⟨⟨Z475,Z5062,Z475,Z475⟩,⟨(R u32 Z1432 32),Z5930,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2230,Z7211,Z2230,Z2230⟩,⟨Z3164,(R Z7779 u122 122),Z3164,Z3164⟩⟩,⟨⟨(R Z692 u6 6),Z5258,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u32 Z1627 32),Z6300,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2404 48),Z7370,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3439⟩,⟨⟨(R Z988 u81 81),Z5485,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1845,Z6538,Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z7507,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z4652,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R u32 Z1219 32),Z5759,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),(R Z7108 u71 71),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2866,Z7653,Z2866,Z2866⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5103,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1486,(R Z6134 u71 71),Z1486,Z1486⟩,⟨(R u112 Z2275 112),Z7249,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3235,(R Z7809 u122 122),Z3235,Z3235⟩⟩,⟨⟨Z741,Z5298,Z741,Z741⟩,⟨(R u96 Z1650 96),Z6354,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2437 112),(R Z7408 u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3498⟩,⟨⟨(R u68 Z1035 68),Z5543,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6584,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2676,Z7539,Z2676,Z2676⟩,Z3759⟩⟩,⟨⟨⟨(R u70 Z283 70),Z4818,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5809,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7141 u71 71),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2959,(R Z7675 u122 122),Z2959,Z2959⟩⟩,⟨⟨Z569,Z5146,Z569,Z569⟩,⟨(R u32 Z1534 32),Z6182,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2330,(R Z7275 u122 122),Z2330,Z2330⟩,Z3318⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5371,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1730,Z6402,Z1730,Z1730⟩,⟨(R u112 Z2478 112),(R Z7450 u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3525⟩,⟨⟨(R Z1094 u81 81),Z5579,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1950 u6 6),Z6632,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2754,(R Z7563 u125 125),Z2754,Z2754⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4916,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1383 u25 25) u59 59),Z5835,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R Z2183 u122 122),(R (R Z7169 u71 71) u125 125),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3078,Z7754,Z3078,Z3078⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5203,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),Z6244,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),Z7325,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3384⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5416,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6456,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2549 113),(R Z7482 u125 125),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3620⟩,⟨⟨Z1134,Z5651,Z1134,Z1134⟩,⟨Z1977,(R Z6688 u125 125),Z1977,Z1977⟩,⟨Z2784,(R Z7596 u125 125),Z2784,Z2784⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4288,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1197 u71 71),Z5733,(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨(R Z2028 u71 71),(R Z7085 u71 71),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2836,(R Z7624 u122 122),Z2836,Z2836⟩⟩,⟨⟨Z504,Z5066,Z504,Z504⟩,⟨(R u96 Z1446 96),(R Z5950 u125 125),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u123 Z2235 123),Z7217,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3180,(R Z7786 u125 125),Z3180,Z3180⟩⟩,⟨⟨(R u70 Z702 70),Z5262,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u32 Z1632 32),Z6318,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2409 48),Z7377,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3447⟩,⟨⟨(R Z1014 u4 4),Z5504,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u68 Z1851 68),Z6552,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2647,Z7522,Z2647,Z2647⟩,Z3668⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z4704,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u96 Z1235 96),Z5767,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),(R Z7113 u71 71),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2887,(R Z7657 u122 122),Z2887,Z2887⟩⟩,⟨⟨Z546,Z5114,Z546,Z546⟩,⟨(R u89 Z1498 89),(R Z6142 u71 71),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2286 112),(R Z7254 u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u123 Z3256 123),(R Z7820 u122 122),(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨Z762,Z5306,Z762,Z762⟩,⟨(R u96 Z1654 96),Z6368,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2462 48),(R Z7420 u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3505⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5550,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1901,(R Z6598 u125 125),Z1901,Z1901⟩,⟨Z2680,(R Z7545 u125 125),Z2680,Z2680⟩,Z3763⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4848,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R Z1329 u25 25),Z5813,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2146,(R Z7146 u71 71),Z2146,Z2146⟩,⟨(R u123 Z3032 123),(R Z7682 u122 122),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R Z591 u4 4),Z5164,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1548 96),Z6196,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2339,(R Z7284 u122 122),Z2339,Z2339⟩,Z3323⟩,⟨⟨Z894,Z5381,Z894,Z894⟩,⟨(R (R Z1737 u33 33) u50 50),Z6418,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),Z7455,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3533⟩,⟨⟨(R Z1116 u6 6),Z5583,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1956,(R Z6644 u122 122),Z1956,Z1956⟩,⟨Z2769,Z7570,Z2769,Z2769⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u6 6),Z4932,(R (R Z375 u4 4) u6 6),(R (R Z375 u4 4) u6 6)⟩,⟨(R u89 Z1398 89),Z5849,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2187 u122 122),Z7179,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3104 u122 122),(R Z7760 u122 122),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z658,Z5217,Z658,Z658⟩,⟨(R u32 Z1581 32),Z6262,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),(R Z7342 u125 125),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3392⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5429,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1809,Z6464,Z1809,Z1809⟩,⟨(R u113 Z2555 113),Z7489,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3639⟩,⟨⟨(R u70 Z1140 70),Z5679,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1991,(R (R Z6708 u122 122) u125 125),Z1991,Z1991⟩,⟨Z2795,Z7601,Z2795,Z2795⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1160,Z5706,Z1160,Z1160⟩,⟨Z1996,(R (R Z7050 u71 71) u122 122),Z1996,Z1996⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7609 u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u70 (R u68 Z392 68) 70),Z5053,(R u70 (R u68 Z392 68) 70),(R u70 (R u68 Z392 68) 70)⟩,⟨(R u123 Z1405 123),Z5866,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R Z2212 u59 59),Z7193,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u57 Z3112 57),Z7769,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z666 u73 73),Z5231,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1602 96),(R Z6282 u122 122),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),(R Z7359 u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3399⟩,⟨⟨Z968,Z5473,Z968,Z968⟩,⟨Z1817,Z6478,Z1817,Z1817⟩,⟨(R u113 Z2604 113),(R Z7498 u122 122),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4400,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u32 Z1206 32),Z5746,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),(R (R Z7092 u71 71) u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2841,Z7643,Z2841,Z2841⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5071,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1457 96),(R Z6116 u71 71),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),(R Z7224 u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3207 u122 122) u125 125),(R (R Z7795 u122 122) u125 125),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨Z724,Z5267,Z724,Z724⟩,⟨(R u96 Z1643 96),Z6332,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2430 112),(R Z7389 u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3460⟩,⟨⟨(R u68 Z1025 68),Z5531,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u68 Z1859 68),(R Z6566 u125 125),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2668,(R Z7530 u125 125),Z2668,Z2668⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4743,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1244 96),Z5792,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,(R Z7130 u71 71),Z2083,Z2083⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z7664 u122 122),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z557,Z5138,Z557,Z557⟩,⟨(R u32 Z1520 32),(R Z6156 u71 71),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2311,(R Z7264 u125 125),Z2311,Z2311⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7829 u125 125),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z775 u71 71),Z5332,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6386,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2471 48),Z7430,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3514⟩,⟨⟨Z1077,Z5563,Z1077,Z1077⟩,⟨Z1920,Z6612,Z1920,Z1920⟩,⟨(R u113 Z2720 113),(R Z7551 u125 125),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z4879,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u89 Z1338 89),Z5824,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2164,(R (R Z7157 u71 71) u125 125),Z2164,Z2164⟩,⟨(R u123 (R Z3047 u121 121) 123),(R Z7740 u125 125),(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨Z614,Z5184,Z614,Z614⟩,⟨(R u96 Z1559 96),Z6216,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2346 u125 125),Z7293,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3328⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5394,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1761 u66 66),Z6432,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2506 113),Z7470,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3613⟩,⟨⟨Z1125,Z5608,Z1125,Z1125⟩,⟨(R u70 Z1963 70),(R Z6664 u122 122),(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2776,(R Z7577 u125 125),Z2776,Z2776⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4096,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1175,Z5720,Z1175,Z1175⟩,⟨Z2015,(R (R Z7067 u71 71) u125 125),Z2015,Z2015⟩,⟨Z2822,Z7614,Z2822,Z2822⟩⟩,⟨⟨Z470,Z5058,Z470,Z470⟩,⟨(R u32 Z1426 32),Z5871,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u123 Z2227 123),Z7202,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3121,(R Z7775 u125 125),Z3121,Z3121⟩⟩,⟨⟨Z671,Z5247,Z671,Z671⟩,⟨(R u96 Z1607 96),Z6294,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),Z7366,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3434⟩,⟨⟨(R Z984 u81 81),Z5479,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1821,(R Z6492 u125 125),Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z7504,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4528,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1215 32),Z5751,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),(R Z7100 u71 71),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2862,(R Z7649 u122 122),Z2862,Z2862⟩⟩,⟨⟨Z522,Z5091,Z522,Z522⟩,⟨Z1480,(R Z6124 u71 71),Z1480,Z1480⟩,⟨(R u112 Z2269 112),(R Z7235 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3232 u59 59),Z7804,(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨Z738,Z5287,Z738,Z738⟩,⟨(R u96 Z1647 96),(R Z6346 u125 125),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2434 112),Z7398,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3491⟩,⟨⟨Z1030,Z5538,Z1030,Z1030⟩,⟨Z1871,Z6574,Z1871,Z1871⟩,⟨Z2673,Z7535,Z2673,Z2673⟩,Z3724⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4773,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5798,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2110,(R Z7138 u71 71),Z2110,Z2110⟩,⟨(R u57 Z2952 57),(R Z7672 u125 125),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z562 u73 73),Z5143,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1531 32),(R (R Z6168 u71 71) u125 125),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,Z7272,Z2315,Z2315⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7847 u122 122) u125 125),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5362,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1712,(R Z6398 u125 125),Z1712,Z1712⟩,⟨(R u112 Z2475 112),Z7445,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3521⟩,⟨⟨(R Z1089 u81 81),Z5574,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1927,(R Z6620 u122 122),Z1927,Z1927⟩,⟨Z2748,(R Z7558 u122 122),Z2748,Z2748⟩,Z3824⟩⟩,⟨⟨⟨Z320,Z4903,Z320,Z320⟩,⟨Z1350,Z5832,Z1350,Z1350⟩,⟨Z2171,(R (R Z7164 u71 71) u122 122),Z2171,Z2171⟩,⟨Z3067,Z7749,Z3067,Z3067⟩⟩,⟨⟨Z628,Z5191,Z628,Z628⟩,⟨(R u32 Z1573 32),(R Z6230 u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2351 48),(R Z7317 u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3337⟩,⟨⟨Z927,Z5411,Z927,Z927⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6446 u125 125),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2513 113),(R Z7476 u122 122),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3617⟩,⟨⟨Z1130,Z5647,Z1130,Z1130⟩,⟨(R u70 Z1969 70),(R Z6678 u122 122),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2781,Z7592,Z2781,Z2781⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4200,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1189,Z5728,Z1189,Z1189⟩,⟨(R Z2025 u71 71),(R (R Z7081 u71 71) u125 125),(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨Z2833,(R Z7620 u122 122),Z2833,Z2833⟩⟩,⟨⟨Z497,Z5063,Z497,Z497⟩,⟨(R u96 Z1440 96),Z5934,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u123 Z2231 123),(R Z7212 u122 122),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3165,(R Z7781 u125 125),Z3165,Z3165⟩⟩,⟨⟨Z694,Z5259,Z694,Z694⟩,⟨(R u32 Z1628 32),Z6302,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2405 48),Z7372,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3443⟩,⟨⟨Z989,Z5486,Z989,Z989⟩,⟨Z1846,Z6540,Z1846,Z1846⟩,⟨Z2628,Z7508,Z2628,Z2628⟩,Z3663⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z4656,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨(R u32 Z1221 32),Z5760,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),(R Z7110 u71 71),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2867,Z7654,Z2867,Z2867⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5104,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1487 u25 25),(R Z6136 u71 71),(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨(R u112 Z2279 112),Z7250,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3236 u59 59),(R Z7812 u122 122),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z742,Z5303,Z742,Z742⟩,⟨(R u96 Z1651 96),Z6362,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2456 48),(R Z7410 u125 125),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3500⟩,⟨⟨Z1037,Z5545,Z1037,Z1037⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6586,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2677,Z7540,Z2677,Z2677⟩,Z3760⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4820,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1307,Z5810,Z1307,Z1307⟩,⟨Z2136,(R (R Z7142 u71 71) u122 122),Z2136,Z2136⟩,⟨Z2962,(R Z7677 u125 125),Z2962,Z2962⟩⟩,⟨⟨(R Z586 u4 4),Z5147,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u32 Z1535 32),Z6184,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2332,(R Z7277 u125 125),Z2332,Z2332⟩,Z3319⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5372,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6404,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R Z7452 u125 125),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3527⟩,⟨⟨Z1095,Z5580,Z1095,Z1095⟩,⟨Z1951,Z6636,Z1951,Z1951⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7565 u122 122) u125 125),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4923,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1388 89),Z5836,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2184,(R (R (R Z7171 u71 71) u122 122) u125 125),Z2184,Z2184⟩,⟨(R u123 Z3086 123),Z7755,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5205,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),Z6246,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2362 48),(R Z7329 u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3385⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5417,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1796,Z6458,Z1796,Z1796⟩,⟨(R u113 Z2551 113),(R Z7483 u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩,⟨⟨(R u70 Z1137 70),Z5652,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1980,(R Z6692 u122 122),Z1980,Z1980⟩,⟨Z2785,Z7597,Z2785,Z2785⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4344,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1198 u71 71),Z5738,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R Z2029 u71 71),(R Z7086 u71 71),(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨Z2837,(R Z7626 u125 125),Z2837,Z2837⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5067,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1450 96),(R Z6102 u71 71),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2237,Z7218,Z2237,Z2237⟩,⟨Z3181,Z7787,Z3181,Z3181⟩⟩,⟨⟨(R u70 Z706 70),Z5263,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u32 Z1633 32),Z6320,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2410 48),(R Z7380 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3452⟩,⟨⟨(R Z1015 u4 4),Z5505,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u68 Z1854 68),Z6554,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2648,Z7523,Z2648,Z2648⟩,Z3670⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4716,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u96 Z1236 96),Z5784,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),(R Z7114 u71 71),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2890,(R Z7659 u125 125),Z2890,Z2890⟩⟩,⟨⟨Z547,Z5116,Z547,Z547⟩,⟨(R u89 Z1503 89),(R Z6144 u71 71),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2287 112),(R Z7256 u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3261 u125 125),(R Z7822 u125 125),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z771 u71 71),Z5309,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u96 Z1655 96),Z6370,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2465 48),(R Z7422 u125 125),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3506⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5558,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1911,(R Z6600 u125 125),Z1911,Z1911⟩,⟨(R u113 Z2708 113),Z7546,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z4854,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R Z1330 u25 25),Z5814,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2154,(R (R Z7149 u71 71) u122 122),Z2154,Z2154⟩,⟨(R u123 Z3035 123),(R Z7684 u125 125),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R u68 Z593 68),Z5167,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u96 Z1549 96),Z6202,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2342 u125 125),(R Z7286 u125 125),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3324⟩,⟨⟨Z895,Z5386,Z895,Z895⟩,⟨Z1749,Z6420,Z1749,Z1749⟩,⟨(R u112 Z2483 112),(R Z7458 u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3534⟩,⟨⟨(R Z1119 u6 6),Z5585,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u70 Z1957 70),(R Z6650 u125 125),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2770,Z7571,Z2770,Z2770⟩,Z3854⟩⟩,⟨⟨⟨(R Z377 u6 6),Z4971,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5852,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R Z2188 u122 122),(R Z7185 u122 122),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3106 57),(R Z7762 u125 125),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z659,Z5224,Z659,Z659⟩,⟨(R u32 Z1582 32),Z6266,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),Z7353,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3393⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5430,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1812,Z6466,Z1812,Z1812⟩,⟨(R u113 Z2558 113),Z7491,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3641⟩,⟨⟨(R u70 Z1141 70),Z5686,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1992,(R Z7039 u71 71),Z1992,Z1992⟩,⟨Z2796,(R Z7602 u122 122),Z2796,Z2796⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,Z5707,Z1161,Z1161⟩,⟨Z1997,(R (R Z7052 u71 71) u125 125),Z1997,Z1997⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7611 u125 125),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u70 Z395 70),Z5055,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1413,Z5867,Z1413,Z1413⟩,⟨(R u123 Z2218 123),Z7198,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z3115,Z7770,Z3115,Z3115⟩⟩,⟨⟨(R Z667 u73 73),Z5233,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1603 96),(R Z6284 u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),(R Z7361 u125 125),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3424⟩,⟨⟨Z972,Z5476,Z972,Z972⟩,⟨Z1818,Z6480,Z1818,Z1818⟩,⟨(R u113 Z2605 113),(R Z7500 u125 125),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4404,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u32 Z1209 32),Z5748,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),(R (R Z7094 u71 71) u125 125),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2847,Z7645,Z2847,Z2847⟩⟩,⟨⟨Z512,Z5072,Z512,Z512⟩,⟨(R u96 Z1458 96),(R Z6118 u71 71),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),(R Z7226 u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3208 u125 125),Z7799,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z735,Z5272,Z735,Z735⟩,⟨(R u96 Z1644 96),Z6336,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2431 112),(R Z7391 u125 125),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3465⟩,⟨⟨(R u68 Z1027 68),Z5533,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u68 Z1860 68),(R Z6568 u125 125),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2670,Z7532,Z2670,Z2670⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4751,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1245 96),Z5793,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u57 Z2086 57),(R Z7133 u71 71),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7666 u125 125),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R Z559 u73 73),Z5139,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1521 32),(R (R Z6158 u71 71) u122 122),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2312,Z7266,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7831 u122 122) u125 125),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z777,Z5334,Z777,Z777⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6388,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2472 112),(R Z7431 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3515⟩,⟨⟨Z1082,Z5564,Z1082,Z1082⟩,⟨Z1922,Z6614,Z1922,Z1922⟩,⟨(R u113 Z2726 113),Z7553,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3820⟩⟩,⟨⟨⟨Z308,Z4882,Z308,Z308⟩,⟨(R u89 Z1339 89),Z5827,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2166,(R Z7159 u71 71),Z2166,Z2166⟩,⟨(R u123 (R Z3048 u121 121) 123),Z7741,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z618,Z5185,Z618,Z618⟩,⟨(R u96 Z1560 96),Z6218,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2347 u125 125),Z7307,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3331⟩,⟨⟨Z920,Z5395,Z920,Z920⟩,⟨(R Z1762 u66 66),Z6434,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u113 Z2507 113),(R Z7471 u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3614⟩,⟨⟨(R u70 Z1127 70),Z5624,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u70 Z1966 70),(R Z6670 u125 125),(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2778,Z7588,Z2778,Z2778⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4124,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1178,Z5723,Z1178,Z1178⟩,⟨Z2017,(R Z7068 u71 71),Z2017,Z2017⟩,⟨Z2823,(R Z7615 u122 122),Z2823,Z2823⟩⟩,⟨⟨Z471,Z5059,Z471,Z471⟩,⟨(R u32 Z1430 32),Z5872,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2228,Z7203,Z2228,Z2228⟩,⟨(R u57 Z3124 57),Z7776,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z677,Z5253,Z677,Z677⟩,⟨(R u96 Z1608 96),Z6296,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2402 48),(R Z7367 u122 122),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3436⟩,⟨⟨(R Z985 u81 81),Z5480,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1843 u4 4),Z6534,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u123 (R u113 Z2615 113) 123),Z7505,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,Z3658⟩⟩,⟨⟨⟨(R u68 Z186 68),Z4596,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1216 32),Z5757,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),(R (R Z7104 u71 71) u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2864,(R Z7651 u125 125),Z2864,Z2864⟩⟩,⟨⟨Z531,Z5097,Z531,Z531⟩,⟨Z1481,(R Z6130 u71 71),Z1481,Z1481⟩,⟨(R u112 Z2273 112),(R Z7237 u125 125),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3233 u59 59),(R Z7805 u122 122),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z739,Z5288,Z739,Z739⟩,⟨(R u96 Z1648 96),(R Z6348 u125 125),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2435 112),Z7401,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3495⟩,⟨⟨(R u68 Z1031 68),Z5540,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1873,Z6576,Z1873,Z1873⟩,⟨Z2674,(R Z7536 u122 122),Z2674,Z2674⟩,Z3756⟩⟩,⟨⟨⟨(R u70 Z281 70),Z4776,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5801,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7139 u71 71),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u57 Z2953 57),Z7673,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z564 u73 73),Z5144,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1532 32),Z6170,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2326,Z7273,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7850 u122 122) u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5365,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1723,(R Z6399 u125 125),Z1723,Z1723⟩,⟨(R u112 Z2476 112),Z7446,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3522⟩,⟨⟨(R Z1091 u81 81),Z5576,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1930,(R Z6626 u125 125),Z1930,Z1930⟩,⟨Z2749,(R Z7560 u125 125),Z2749,Z2749⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4904,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1359 u122 122),Z5833,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2177,(R (R Z7166 u71 71) u125 125),Z2177,Z2177⟩,⟨(R Z3075 u59 59),(R Z7751 u122 122),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z634,Z5192,Z634,Z634⟩,⟨(R u32 Z1574 32),(R Z6232 u125 125),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2352 48),(R Z7319 u125 125),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3339⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5413,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6448 u125 125),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2516 113),(R Z7478 u125 125),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3618⟩,⟨⟨(R u70 Z1131 70),Z5648,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1970 70),(R Z6680 u122 122),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2782,Z7593,Z2782,Z2782⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4212,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1195 u71 71),Z5729,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨(R Z2026 u71 71),(R Z7082 u71 71),(R Z2026 u71 71),(R Z2026 u71 71)⟩,⟨Z2834,(R Z7622 u125 125),Z2834,Z2834⟩⟩,⟨⟨Z498,Z5064,Z498,Z498⟩,⟨(R u96 Z1444 96),(R Z5942 u122 122),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u123 Z2232 123),(R Z7214 u125 125),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3166,Z7783,Z3166,Z3166⟩⟩,⟨⟨(R Z695 u6 6),Z5260,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1629 32),Z6312,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),(R Z7374 u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3445⟩,⟨⟨Z993,Z5487,Z993,Z993⟩,⟨Z1847,Z6544,Z1847,Z1847⟩,⟨Z2645,(R Z7509 u122 122),Z2645,Z2645⟩,Z3665⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z4664,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨(R u96 Z1229 96),Z5764,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),(R Z7111 u71 71),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2872,Z7655,Z2872,Z2872⟩⟩,⟨⟨Z543,Z5107,Z543,Z543⟩,⟨(R Z1488 u25 25),(R Z6138 u71 71),(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2280 112),Z7251,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u123 Z3254 123),(R Z7814 u125 125),(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨Z743,Z5304,Z743,Z743⟩,⟨(R u96 Z1652 96),Z6364,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2457 48),Z7415,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3501⟩,⟨⟨Z1042,Z5547,Z1042,Z1042⟩,⟨Z1899,Z6588,Z1899,Z1899⟩,⟨Z2678,Z7541,Z2678,Z2678⟩,Z3761⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4821,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1324,Z5811,Z1324,Z1324⟩,⟨Z2144,(R (R Z7144 u71 71) u125 125),Z2144,Z2144⟩,⟨Z2965,(R Z7679 u122 122),Z2965,Z2965⟩⟩,⟨⟨Z588,Z5152,Z588,Z588⟩,⟨(R u96 Z1546 96),Z6186,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2334,(R Z7280 u122 122),Z2334,Z2334⟩,Z3320⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5373,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6412,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2480 112),Z7453,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3528⟩,⟨⟨Z1099,Z5581,Z1099,Z1099⟩,⟨(R u70 Z1954 70),Z6638,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7568,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3830⟩⟩,⟨⟨⟨Z353,Z4926,Z353,Z353⟩,⟨(R u89 Z1389 89),Z5837,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R Z2185 u122 122),Z7174,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u123 Z3087 123),(R Z7756 u122 122),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z652,Z5206,Z652,Z652⟩,⟨(R u32 Z1578 32),Z6254,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),(R Z7331 u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3388⟩,⟨⟨Z936,Z5423,Z936,Z936⟩,⟨Z1798,Z6460,Z1798,Z1798⟩,⟨(R u113 Z2552 113),(R Z7485 u125 125),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩,⟨⟨(R u70 Z1138 70),Z5658,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1989,(R Z6698 u125 125),Z1989,Z1989⟩,⟨Z2786,Z7598,Z2786,Z2786⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u68 Z172 68),Z4376,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1199 u71 71),Z5743,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u48 Z2032 48),(R Z7087 u71 71),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2838,(R Z7627 u122 122),Z2838,Z2838⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5068,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1451 96),(R Z6110 u71 71),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z7220,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3182,(R Z7788 u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u70 Z714 70),Z5264,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u32 Z1636 32),Z6322,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),(R Z7382 u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3454⟩,⟨⟨(R u68 Z1018 68),Z5507,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1856,Z6556,Z1856,Z1856⟩,⟨(R (R Z2651 u50 50) u51 51),Z7524,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3672⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4720,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u96 Z1238 96),Z5785,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),(R (R Z7115 u71 71) u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2891,Z7660,Z2891,Z2891⟩⟩,⟨⟨Z548,Z5127,Z548,Z548⟩,⟨(R u89 Z1504 89),(R Z6148 u71 71),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2295,Z7257,Z2295,Z2295⟩,⟨Z3264,(R Z7824 u122 122),Z3264,Z3264⟩⟩,⟨⟨(R Z772 u71 71),Z5311,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u96 Z1656 96),Z6372,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2466 48),Z7425,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3509⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5560,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1912,Z6602,Z1912,Z1912⟩,⟨(R u113 Z2713 113),Z7547,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z4867,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1333,Z5815,Z1333,Z1333⟩,⟨Z2155,(R (R Z7151 u71 71) u125 125),Z2155,Z2155⟩,⟨(R u123 Z3044 123),(R (R Z7686 u122 122) u125 125),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R u68 Z599 68),Z5173,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u96 Z1556 96),Z6206,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2343,(R Z7287 u122 122),Z2343,Z2343⟩,Z3325⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5388,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1750,Z6422,Z1750,Z1750⟩,⟨(R u112 Z2484 112),(R Z7460 u125 125),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3564⟩,⟨⟨(R Z1121 u6 6),Z5586,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u70 Z1959 70),(R Z6652 u125 125),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2773,Z7572,Z2773,Z2773⟩,Z3858⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5001,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u89 Z1400 89),Z5859,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2189,(R Z7187 u125 125),Z2189,Z2189⟩,⟨Z3108,(R Z7763 u122 122),Z3108,Z3108⟩⟩,⟨⟨Z660,Z5227,Z660,Z660⟩,⟨(R u96 Z1599 96),Z6272,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),Z7354,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3394⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5453,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1813,Z6472,Z1813,Z1813⟩,⟨(R Z2574 u122 122),Z7493,(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3642⟩,⟨⟨Z1143,Z5692,Z1143,Z1143⟩,⟨Z1993,(R Z7043 u71 71),Z1993,Z1993⟩,⟨Z2797,(R Z7604 u125 125),Z2797,Z2797⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1164,Z5712,Z1164,Z1164⟩,⟨Z2006,(R Z7054 u71 71),Z2006,Z2006⟩,⟨Z2820,Z7612,Z2820,Z2820⟩⟩,⟨⟨(R u68 Z398 68),Z5056,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u32 Z1419 32),Z5869,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2219,(R Z7199 u122 122),Z2219,Z2219⟩,⟨(R u57 Z3117 57),Z7772,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z669 u73 73),Z5234,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1604 96),(R Z6290 u125 125),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),Z7362,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3427⟩,⟨⟨Z979,Z5477,Z979,Z979⟩,⟨Z1819,(R Z6484 u122 122),Z1819,Z1819⟩,⟨(R u123 (R u113 Z2612 113) 123),Z7502,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4488,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u32 Z1210 32),Z5749,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),(R Z7097 u71 71),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2853,Z7646,Z2853,Z2853⟩⟩,⟨⟨Z518,Z5077,Z518,Z518⟩,⟨Z1466,(R Z6120 u71 71),Z1466,Z1466⟩,⟨(R u48 Z2260 48),Z7228,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3211,(R Z7800 u122 122),Z3211,Z3211⟩⟩,⟨⟨Z736,Z5280,Z736,Z736⟩,⟨(R u96 Z1645 96),(R Z6338 u122 122),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2432 112),(R Z7394 u125 125),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3488⟩,⟨⟨Z1028,Z5534,Z1028,Z1028⟩,⟨(R u68 Z1863 68),Z6570,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2671,Z7533,Z2671,Z2671⟩,Z3710⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4757,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u96 Z1247 96),Z5794,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u57 Z2095 57),(R (R Z7134 u71 71) u122 122),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),Z7669,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z560 u73 73),Z5140,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1522 32),(R (R Z6160 u71 71) u122 122),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2313,(R Z7269 u122 122),Z2313,Z2313⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7834 u122 122),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5336,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6390 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2473 112),(R Z7433 u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3517⟩,⟨⟨Z1083,Z5565,Z1083,Z1083⟩,⟨Z1923,Z6616,Z1923,Z1923⟩,⟨(R Z2731 u125 125),(R Z7554 u122 122),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3821⟩⟩,⟨⟨⟨Z309,Z4900,Z309,Z309⟩,⟨(R u89 Z1341 89),Z5828,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2167,(R (R Z7160 u71 71) u122 122),Z2167,Z2167⟩,⟨(R u123 (R Z3049 u121 121) 123),(R Z7745 u122 122),(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z621,Z5186,Z621,Z621⟩,⟨(R u96 Z1561 96),Z6220,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2348,Z7310,Z2348,Z2348⟩,Z3333⟩,⟨⟨Z922,Z5396,Z922,Z922⟩,⟨(R Z1763 u66 66),Z6436,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u113 Z2509 113),(R Z7473 u125 125),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3615⟩,⟨⟨Z1128,Z5630,Z1128,Z1128⟩,⟨Z1967,(R Z6672 u125 125),Z1967,Z1967⟩,⟨Z2779,Z7589,Z2779,Z2779⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4164,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1181,Z5724,Z1181,Z1181⟩,⟨Z2020,(R Z7078 u71 71),Z2020,Z2020⟩,⟨Z2827,(R Z7617 u125 125),Z2827,Z2827⟩⟩,⟨⟨Z472,Z5060,Z472,Z472⟩,⟨(R u32 Z1431 32),(R Z5883 u71 71),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u123 Z2229 123),Z7206,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3163,Z7777,Z3163,Z3163⟩⟩,⟨⟨Z678,Z5257,Z678,Z678⟩,⟨Z1624,Z6298,Z1624,Z1624⟩,⟨(R u48 Z2403 48),(R Z7369 u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3437⟩,⟨⟨(R Z986 u81 81),Z5484,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1844 u4 4),Z6536,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u123 (R u113 Z2616 113) 123),Z7506,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,Z3660⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4620,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1218 32),Z5758,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),(R (R Z7106 u71 71) u125 125),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2865,Z7652,Z2865,Z2865⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5100,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1482,(R Z6132 u71 71),Z1482,Z1482⟩,⟨(R u112 Z2274 112),Z7248,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3234 u59 59),(R Z7807 u125 125),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z740,Z5291,Z740,Z740⟩,⟨(R u96 Z1649 96),Z6352,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),Z7405,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3496⟩,⟨⟨(R u68 Z1034 68),Z5541,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6580,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2675,(R Z7538 u125 125),Z2675,Z2675⟩,Z3758⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4779,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5807,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7140 u71 71),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2958,Z7674,Z2958,Z2958⟩⟩,⟨⟨Z565,Z5145,Z565,Z565⟩,⟨(R u32 Z1533 32),Z6174,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2328,Z7274,Z2328,Z2328⟩,Z3317⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5368,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1725,(R Z6400 u125 125),Z1725,Z1725⟩,⟨(R u112 Z2477 112),Z7448,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3524⟩,⟨⟨(R Z1093 u81 81),Z5577,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1948 u6 6),(R Z6628 u125 125),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2750,(R Z7561 u122 122),Z2750,Z2750⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4910,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1360,Z5834,Z1360,Z1360⟩,⟨Z2180,(R (R Z7167 u71 71) u122 122),Z2180,Z2180⟩,⟨(R Z3077 u59 59),(R Z7753 u125 125),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5197,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z6238,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2360 48),Z7322,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3341⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5414,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6454,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7480 u122 122),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3619⟩,⟨⟨(R u70 Z1133 70),Z5649,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1971,(R Z6686 u125 125),Z1971,Z1971⟩,⟨Z2783,(R Z7594 u122 122),Z2783,Z2783⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4236,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1196,Z5731,Z1196,Z1196⟩,⟨(R Z2027 u71 71),(R Z7083 u71 71),(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2835,Z7623,Z2835,Z2835⟩⟩,⟨⟨Z501,Z5065,Z501,Z501⟩,⟨(R u96 Z1445 96),(R Z5943 u122 122),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u123 Z2234 123),Z7215,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3176,(R Z7784 u122 122),Z3176,Z3176⟩⟩,⟨⟨(R Z697 u6 6),Z5261,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u32 Z1631 32),Z6316,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2408 48),(R Z7376 u125 125),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3446⟩,⟨⟨(R Z1010 u4 4),Z5503,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u68 Z1848 68),Z6548,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2646,(R Z7511 u125 125),Z2646,Z2646⟩,Z3666⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4676,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u96 Z1232 96),Z5765,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),(R Z7112 u71 71),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2878,Z7656,Z2878,Z2878⟩⟩,⟨⟨Z544,Z5110,Z544,Z544⟩,⟨(R u89 Z1497 89),(R Z6140 u71 71),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2281 112),Z7253,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u123 Z3255 123),(R (R Z7816 u122 122) u125 125),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z749,Z5305,Z749,Z749⟩,⟨(R u96 Z1653 96),Z6366,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2458 48),Z7416,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3503⟩,⟨⟨Z1044,Z5548,Z1044,Z1044⟩,⟨Z1900,(R Z6592 u122 122),Z1900,Z1900⟩,⟨Z2679,(R Z7543 u122 122),Z2679,Z2679⟩,Z3762⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4822,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1327,Z5812,Z1327,Z1327⟩,⟨Z2145,(R Z7145 u71 71),Z2145,Z2145⟩,⟨(R u123 Z3031 123),(R Z7681 u125 125),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R Z590 u4 4),Z5160,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1547 96),Z6188,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2336,(R Z7282 u125 125),Z2336,Z2336⟩,Z3321⟩,⟨⟨Z883,Z5374,Z883,Z883⟩,⟨(R (R Z1736 u33 33) u50 50),Z6416,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),Z7454,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3531⟩,⟨⟨Z1102,Z5582,Z1102,Z1102⟩,⟨Z1955,Z6640,Z1955,Z1955⟩,⟨Z2764,Z7569,Z2764,Z2764⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u6 6),Z4929,(R (R Z374 u4 4) u6 6),(R (R Z374 u4 4) u6 6)⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5848,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R Z2186 u122 122),Z7178,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u123 Z3088 123),(R Z7758 u125 125),(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨Z654,Z5211,Z654,Z654⟩,⟨(R u32 Z1580 32),Z6260,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),Z7337,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3390⟩,⟨⟨Z941,Z5427,Z941,Z941⟩,⟨Z1801,Z6462,Z1801,Z1801⟩,⟨(R u113 Z2554 113),(R (R Z7487 u122 122) u125 125),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3635⟩,⟨⟨Z1139,Z5671,Z1139,Z1139⟩,⟨Z1990,(R Z6700 u125 125),Z1990,Z1990⟩,⟨Z2787,Z7600,Z2787,Z2787⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u68 Z173 68),Z4392,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1200 u71 71),Z5744,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u48 Z2038 48),(R Z7088 u71 71),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2839,(R Z7629 u125 125),Z2839,Z2839⟩⟩,⟨⟨(R Z508 u73 73),Z5069,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1452 96),(R Z6112 u71 71),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),Z7222,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3184,(R Z7790 u125 125),Z3184,Z3184⟩⟩,⟨⟨(R u70 Z715 70),Z5265,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u32 Z1640 32),Z6324,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2428 112),(R Z7385 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3455⟩,⟨⟨Z1019,Z5508,Z1019,Z1019⟩,⟨(R u68 Z1857 68),(R Z6558 u122 122),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2660,Z7527,Z2660,Z2660⟩,Z3675⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4728,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u96 Z1241 96),Z5787,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),(R (R Z7117 u71 71) u125 125),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2892,Z7661,Z2892,Z2892⟩⟩,⟨⟨Z555,Z5133,Z555,Z555⟩,⟨(R u89 Z1509 89),(R Z6152 u71 71),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2305,Z7258,Z2305,Z2305⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7826 u125 125),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z773,Z5312,Z773,Z773⟩,⟨(R u96 Z1657 96),Z6380,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2468 48),Z7427,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3510⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5561,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1918,Z6604,Z1918,Z1918⟩,⟨(R u113 Z2714 113),Z7548,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4875,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u89 Z1335 89),Z5816,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2156,(R Z7154 u71 71),Z2156,Z2156⟩,⟨(R u123 Z3045 123),Z7733,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨(R u68 Z600 68),Z5178,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u96 Z1557 96),Z6208,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2344 u125 125),(R Z7289 u125 125),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3326⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5389,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1755,Z6424,Z1755,Z1755⟩,⟨(R u112 Z2485 112),(R Z7465 u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3572⟩,⟨⟨Z1122,Z5597,Z1122,Z1122⟩,⟨(R u70 Z1960 70),Z6656,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2774,Z7573,Z2774,Z2774⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),Z5007,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5864,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2200,Z7190,Z2200,Z2200⟩,⟨Z3109,(R Z7765 u125 125),Z3109,Z3109⟩⟩,⟨⟨Z664,Z5229,Z664,Z664⟩,⟨(R u96 Z1600 96),Z6274,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),Z7355,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3395⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5459,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1814,Z6474,Z1814,Z1814⟩,⟨(R u113 Z2602 113),Z7494,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3644⟩,⟨⟨Z1148,Z5701,Z1148,Z1148⟩,⟨Z1994,(R Z7046 u71 71),Z1994,Z1994⟩,⟨Z2807,Z7605,Z2807,Z2807⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30816 ok30816)
