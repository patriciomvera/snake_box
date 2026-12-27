import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s37305 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 1098956382189453326) (lf 57349)) (node (lf 828759099802157192) (lf 8043618169236979400728) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 981897982156300426) (lf 9150485880549023481910) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129856946281) (lf 1107994370789785670) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 24740957921293) (lf 927831144039825438) (lf 891802890870767652) (lf 24740957921293)) (node (lf 16174686377) (lf 9298140883638609985564) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 9298140915524447191126) (lf 14027399313) (lf 14027399313)) (node (lf 1702428837122097210) (lf 639585917232857096) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 7674638256168252850316) (lf 1080963977066709046) (lf 1098987168514752550) (lf 7674638256168252850316)) (node (lf 16711622837) (lf 8855364983772758523934) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 76973061971980) (lf 8120901705) (lf 8120901705)) (node (lf 3244303) (lf 8781596009781667708936) (lf 3244303) (lf 3244303))) (node (node (lf 6241361933) (lf 6862972500923845558288) (lf 909835983359918150) (lf 6241361933)) (node (lf 2105535) (lf 8855364991469339918380) (lf 2105535) (lf 2105535)) (node (lf 2105567) (lf 90170758414372) (lf 2105567) (lf 2105567)) (node (lf 3424585) (lf 1098955282677825548) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1105927) (lf 819744752043212816) (lf 7453223277486374420500) (lf 1105927)) (node (lf 7315234829) (lf 6715326497336932417564) (lf 7315234829) (lf 7315234829)) (node (lf 52232104534087) (lf 9298077849736501100602) (lf 52232104534087) (lf 52232104534087)) (node (lf 66528305913909) (lf 141301337915474) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 774704907479523466) (lf 954855490918711336) (lf 1107975676205875236) (lf 774704907479523466)) (node (lf 64324987297813) (lf 6420241643651337650206) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089988771796639890) (lf 10805583910) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 68727329366109) (lf 9002677715489687502856) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182981059645553156100) (lf 1117002669690388552) (lf 130849266532390) (lf 10182981059645553156100)) (node (lf 16778756283) (lf 9150359772062875484200) (lf 16778756283) (lf 16778756283)) (node (lf 6376087635) (lf 88520215904270) (lf 6376087635) (lf 6376087635)) (node (lf 3473689) (lf 639588120148426764) (lf 3473689) (lf 3473689))) (node (node (lf 104464343359630) (lf 1080943083862753296) (lf 1126008766681940038) (lf 104464343359630)) (node (lf 1736908) (lf 7379535394676855488558) (lf 1736908) (lf 1736908)) (node (lf 958569) (lf 10804936742) (lf 958569) (lf 958569)) (node (lf 3227987) (lf 7305649321597894688782) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13745036271623) (lf 819744752580083736) (lf 1125981278890672148) (lf 13745036271623)) (node (lf 7449468967) (lf 774704906270769180) (lf 7449468967) (lf 7449468967)) (node (lf 113813078204559) (lf 1080966173606936634) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826975031351) (lf 141303619682412) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 113809185431691) (lf 981879287706239020) (lf 9224281854147646013476) (lf 113809185431691)) (node (lf 3825655847) (lf 6862999530218191224862) (lf 3825655847) (lf 3825655847)) (node (lf 14564368533) (lf 88519813251080) (lf 14564368533) (lf 14564368533)) (node (lf 2105473) (lf 945830694041731080) (lf 2105473) (lf 2105473))) (node (node (lf 2080579591) (lf 1135024764781297750) (lf 1071965570347876402) (lf 2080579591)) (node (lf 16980091067) (lf 7379535391378320605224) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 1157559254183215118) (lf 8389369947) (lf 8389369947)) (node (lf 3457321) (lf 738667308058443788) (lf 3457321) (lf 3457321))) (node (node (lf 29140078370853) (lf 7600770210677578252312) (lf 1107996566927278154) (lf 29140078370853)) (node (lf 1035941177416278150) (lf 8855364992568851546158) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129453998121) (lf 135247849373729) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244399) (lf 1107963581577871374) (lf 3244399) (lf 3244399)))) (node (node (node (lf 92919001391241) (lf 810737553593761820) (lf 909808495837659156) (lf 92919001391241)) (node (lf 3288719377) (lf 9150422815860589019164) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 981896877409255500) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445145505848) (lf 5460866824533992112136) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7600842271574581174406) (lf 819754099167117364) (lf 9076870031144286797860) (lf 7600842271574581174406)) (node (lf 1515577) (lf 8043618172535514284062) (lf 1515577) (lf 1515577)) (node (lf 135804653068499) (lf 1157503178955145228) (lf 135804653068499) (lf 135804653068499)) (node (lf 3318163) (lf 7453376393276635529224) (lf 3318163) (lf 3318163))) (node (node (lf 972865490711117960) (lf 6346391609265000529936) (lf 7248609330) (lf 972865490711117960)) (node (lf 8523341855) (lf 6862999537914772619308) (lf 8523341855) (lf 8523341855)) (node (lf 14967070935) (lf 1157536164841340948) (lf 14967070935) (lf 14967070935)) (node (lf 3326259) (lf 1107962482066243596) (lf 3326259) (lf 3326259))) (node (node (lf 30239321546759) (lf 9297915701458217795608) (lf 134148204101736) (lf 30239321546759)) (node (lf 1663051) (lf 7896026217641687826484) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 141303619682354) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424633) (lf 9076689875064563744782) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1098956382189486094) (lf 1335431)) (node (lf 101166882300040) (lf 8043744270026546003992) (lf 101166882300040) (lf 101166882300040)) (node (lf 1679437) (lf 9150512902146787754038) (lf 1679437) (lf 1679437)) (node (lf 140753663541456) (lf 111061479784522) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 42334217805837) (lf 1080953531370700830) (lf 90167201546276) (lf 42334217805837)) (node (lf 168228903354419) (lf 6346436652957855711262) (lf 168228903354419) (lf 168228903354419)) (node (lf 50033618231379) (lf 9298276023513268551766) (lf 50033618231379) (lf 50033618231379)) (node (lf 139105067163835) (lf 8781289765007005958152) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 14094074003) (lf 900822190994817082) (lf 111057654333478) (lf 14094074003)) (node (lf 9150418326558640242840) (lf 8855401012569777553438) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384969) (lf 1157555955514064908) (lf 14564384969) (lf 14564384969)) (node (lf 3440913) (lf 74774039298056) (lf 3440913) (lf 3440913))) (node (node (lf 87971467526284) (lf 783705508455759888) (lf 9076707920249398837318) (lf 87971467526284)) (node (lf 2105533) (lf 9298140892434703007788) (lf 2105533) (lf 2105533)) (node (lf 1777825) (lf 90167201529889) (lf 1777825) (lf 1777825)) (node (lf 3195211) (lf 6051198666989325418510) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4764803079) (lf 927831143100301328) (lf 8781388850795878055956) (lf 4764803079)) (node (lf 103915460010125) (lf 7600770212876601507868) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197523471) (lf 9298086856935755857978) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104933028021) (lf 1108000967859552338) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 918828892453732493) (lf 1116985077504344104) (lf 891802893152731172) (lf 918828892453732493)) (node (lf 134702591025317) (lf 7895981169550786134046) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158293) (lf 141304022384673) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792886373586534460) (lf 738665109035188232) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 99516339626131) (lf 963882481382768716) (lf 130849266565158) (lf 99516339626131)) (node (lf 4094124077) (lf 7379481348182792060968) (lf 4094124077) (lf 4094124077)) (node (lf 8255135819) (lf 909815644944941070) (lf 8255135819) (lf 8255135819)) (node (lf 3277083) (lf 666609713215078412) (lf 3277083) (lf 3277083))) (node (node (lf 999903581619609742) (lf 6715317487938654404632) (lf 945866979402203210) (lf 999903581619609742)) (node (lf 1468220762757857351) (lf 8855274920576303972398) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 958501) (lf 111061479538726) (lf 958501) (lf 958501)) (node (lf 3391829) (lf 738668411462385678) (lf 3391829) (lf 3391829)))) (node (node (node (lf 22541666164741) (lf 927831143637172248) (lf 81370840186900) (lf 22541666164741)) (node (lf 61026049777679) (lf 8855220867485170778140) (lf 61026049777679) (lf 61026049777679)) (node (lf 131406606491847) (lf 918844283602698312) (lf 131406606491847) (lf 131406606491847)) (node (lf 135805995245751) (lf 141304022384748) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 113810124972175) (lf 94568939765804) (lf 9076743930354720194596) (lf 113810124972175)) (node (lf 3691405351) (lf 8043591150937750011934) (lf 3691405351) (lf 3691405351)) (node (lf 5973401683) (lf 88519813693448) (lf 5973401683) (lf 5973401683)) (node (lf 1056881) (lf 1098953083654029320) (lf 1056881) (lf 1056881))) (node (node (lf 3691241479) (lf 131952335110256) (lf 945866977925742642) (lf 3691241479)) (node (lf 12684992669) (lf 900812292907139112) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 738671705165406228) (lf 6241820701) (lf 6241820701)) (node (lf 3260715) (lf 738667311682322444) (lf 3260715) (lf 3260715))) (node (node (lf 3557105701) (lf 8855148807692109463576) (lf 9076897073632771997770) (lf 3557105701)) (node (lf 57729259986953) (lf 8855401021365870575662) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250187) (lf 141304022384678) (lf 16846250187) (lf 16846250187)) (node (lf 3375473) (lf 945833992576712718) (lf 3375473) (lf 3375473)))) (node (node (node (lf 756688309946753158) (lf 927831143905607708) (lf 945837292588253204) (lf 756688309946753158)) (node (lf 7583703085) (lf 8855355975473992138780) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 1117004866230616140) (lf 5436448785) (lf 5436448785)) (node (lf 136905775325369) (lf 7305541231908302716936) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 26939175854089) (lf 954862087988478004) (lf 9224480012531250675748) (lf 26939175854089)) (node (lf 3825639465) (lf 837756400565698590) (lf 3825639465) (lf 3825639465)) (node (lf 999917878962176198) (lf 738667307118895116) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3449251) (lf 8781541966586139164680) (lf 3449251) (lf 3449251))) (node (node (lf 3959676957) (lf 7379409277394614468624) (lf 137447141605426) (lf 3959676957)) (node (lf 12819292335) (lf 7527109346167288709164) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 141297177133076) (lf 14967038111) (lf 14967038111)) (node (lf 3375425) (lf 945832893065084940) (lf 3375425) (lf 3375425))) (node (node (lf 1324087979945549830) (lf 7895990173451506008088) (lf 1108016358136594536) (lf 1324087979945549830)) (node (lf 181424653697099) (lf 1080962875072053300) (lf 181424653697099) (lf 181424653697099)) (node (lf 1648386740367253550) (lf 141304022384690) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3539321) (lf 909805197302775822) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 89070240874630) (lf 3539327) (lf 9076870019049658892302) (lf 89070240874630)) (node (lf 163831125229612) (lf 9150666008041444212760) (lf 163831125229612) (lf 163831125229612)) (node (lf 12249052440094493458444) (lf 963870384271835190) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846332147) (lf 1071967772794011722) (lf 16846332147) (lf 16846332147))) (node (node (lf 112709673787531) (lf 774711505823563816) (lf 1125990074983694372) (lf 112709673787531)) (node (lf 31339638579237) (lf 6862945487022662680606) (lf 31339638579237) (lf 31339638579237)) (node (lf 185823505580115) (lf 1080983765792981082) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135045111048913082) (lf 666607514191822856) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 46731190542357) (lf 963872585778118714) (lf 1126010965704917030) (lf 46731190542357)) (node (lf 483379) (lf 9298140884738121613342) (lf 483379) (lf 483379)) (node (lf 16711885013) (lf 1157560353560641548) (lf 16711885013) (lf 16711885013)) (node (lf 3178773) (lf 1125974681821446152) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 819734305474789392) (lf 9224317901636362715206) (lf 1302559)) (node (lf 1450145) (lf 9298276000423524368428) (lf 1450145) (lf 1450145)) (node (lf 1925351) (lf 1157555957124677668) (lf 1925351) (lf 1925351)) (node (lf 3342667) (lf 7453151216593801478158) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 1134996725959720976) (lf 81367216209940) (lf 319495)) (node (lf 103365905588364) (lf 8855148809891132719132) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858300615) (lf 9150548933142830039098) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135043461982863540) (lf 130852689133672) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 43432789811215) (lf 810742501865848876) (lf 9076689887159191650340) (lf 43432789811215)) (node (lf 846777897163456660) (lf 6862972508620426952734) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12544308438262711230484) (lf 725157614459142152) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140754468946108) (lf 738665112659066888) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 117108525703317) (lf 1080977171206242382) (lf 1099009158747635750) (lf 117108525703317)) (node (lf 4094074909) (lf 9150368779262130241576) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 88520216346638) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440925) (lf 7748299120674179547148) (lf 3440925) (lf 3440925))) (node (node (lf 270361) (lf 6198817661073102192664) (lf 9076743951245441122378) (lf 270361)) (node (lf 118211393167559) (lf 7896107279136445759534) (lf 118211393167559) (lf 118211393167559)) (node (lf 135255904018630) (lf 10805379110) (lf 135255904018630) (lf 135255904018630)) (node (lf 3375457) (lf 9224110705267177717774) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40134926016521) (lf 1080953530968047640) (lf 1107966880112853012) (lf 40134926016521)) (node (lf 130854635831471) (lf 8855247889082935050268) (lf 130854635831471) (lf 130854635831471)) (node (lf 8781650092566125297862) (lf 1117002667207360584) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117028513516011702) (lf 1126030759531855982) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 113811198697611) (lf 900815593925050414) (lf 1098968476817358884) (lf 113811198697611)) (node (lf 7986470967) (lf 8043600158137004769310) (lf 7986470967) (lf 7986470967)) (node (lf 5839151175) (lf 1157555955245629448) (lf 5839151175) (lf 5839151175)) (node (lf 3162371) (lf 909801896485994504) (lf 3162371) (lf 3162371))) (node (node (lf 1252047977422454790) (lf 6715299469142098378768) (lf 1098989367538040882) (lf 1252047977422454790)) (node (lf 4228341815) (lf 1116985075021316136) (lf 4228341815) (lf 4228341815)) (node (lf 1826911) (lf 88520618459156) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 9076536751577721241612) (lf 3440941) (lf 3440941))) (node (node (lf 3020201989) (lf 6346436649659320827928) (lf 1098993765584797778) (lf 3020201989)) (node (lf 14027399367) (lf 9298140893534214635566) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930637) (lf 115459526115378) (lf 68727060930637) (lf 68727060930637)) (node (lf 3482023) (lf 1098956382189010958) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900812294652559497) (lf 89620667678748) (lf 1107966880113295380) (lf 900812294652559497)) (node (lf 11879702701) (lf 8855364982673246896156) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 9150666037728258162766) (lf 14027448525) (lf 14027448525)) (node (lf 1153058410315055288) (lf 630578721870413832) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 82209907429036952849072136) (lf 98966986276916) (lf 7248166950) (lf 82209907429036952849072136)) (node (lf 8120639529) (lf 8043681222930297585694) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568553951430) (lf 141296639721484) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3547567) (lf 909801898499457032) (lf 3547567) (lf 3547567))) (node (node (lf 155035032076316) (lf 8043492064049366286352) (lf 137447141638194) (lf 155035032076316)) (node (lf 516153) (lf 9297996777246626889772) (lf 516153) (lf 516153)) (node (lf 778321) (lf 1098966829697499156) (lf 778321) (lf 778321)) (node (lf 3506497) (lf 1107962482066341900) (lf 3506497) (lf 3506497))) (node (node (lf 22542605918217) (lf 6863008534118911098904) (lf 1126035154961088616) (lf 22542605918217)) (node (lf 129206509478091) (lf 7896044233139708969014) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411798191) (lf 108862456528966) (lf 131407411798191) (lf 131407411798191)) (node (lf 3277179) (lf 9224281842053018107918) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 1409392645) (lf 756694357259911184) (lf 9224480000436622770190) (lf 1409392645)) (node (lf 1417261) (lf 6198817663272125448220) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 1116992771602710582) (lf 13758980237) (lf 13758980237)) (node (lf 16846315731) (lf 1107996569813041226) (lf 16846315731) (lf 16846315731))) (node (node (lf 95118293082253) (lf 837761900606865448) (lf 90166933209124) (lf 95118293082253)) (node (lf 64325524299827) (lf 7822176178857304195102) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410819158163) (lf 1117024657439916144) (lf 120410819158163) (lf 120410819158163)) (node (lf 1130536563082215610) (lf 7748299118475156291592) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 29139004465157) (lf 1135009371618508858) (lf 1098993765584617510) (lf 29139004465157)) (node (lf 12752224443) (lf 9298275992726942973982) (lf 12752224443) (lf 12752224443)) (node (lf 16711884953) (lf 738668412871671822) (lf 16711884953) (lf 16711884953)) (node (lf 3293463) (lf 6051171644292049518604) (lf 3293463) (lf 3293463))) (node (node (lf 6375596047) (lf 918813497277120528) (lf 1107994367903989830) (lf 6375596047)) (node (lf 14295867593) (lf 7896026214343152943150) (lf 14295867593) (lf 14295867593)) (node (lf 1925283) (lf 1107975679092113444) (lf 1925283) (lf 1925283)) (node (lf 3359055) (lf 9002677718788222386190) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355786375) (lf 756694357796782104) (lf 81371108524052) (lf 13355786375)) (node (lf 3288719399) (lf 8043537106642709839900) (lf 3288719399) (lf 3288719399)) (node (lf 114912858267791) (lf 9150566947541339553850) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023543) (lf 141303753916520) (lf 2023543) (lf 2023543))) (node (node (lf 9961593097067841052678) (lf 918828892922937388) (lf 909817291930681380) (lf 9961593097067841052678)) (node (lf 1098981675319459988) (lf 8855220868584682405918) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16443416787) (lf 738678858701897736) (lf 16443416787) (lf 16443416787)) (node (lf 115457138711704186634747966) (lf 9076536749378697986056) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 954848893111279762) (lf 116559172321364) (lf 909835981346619442) (lf 954848893111279762)) (node (lf 8389107741) (lf 7896026211044618059816) (lf 8389107741) (lf 8389107741)) (node (lf 137453853434058) (lf 1071934784021995534) (lf 137453853434058) (lf 137453853434058)) (node (lf 3227943) (lf 9002677717688710758412) (lf 3227943) (lf 3227943))) (node (node (lf 1319065) (lf 6715326495137909162008) (lf 1107996566927245386) (lf 1319065)) (node (lf 118210990497927) (lf 8855355985369596788782) (lf 118210990497927) (lf 118210990497927)) (node (lf 8121032777) (lf 130849265991713) (lf 8121032777) (lf 8121032777)) (node (lf 3490145) (lf 78072305205262) (lf 3490145) (lf 3490145)))) (node (node (node (lf 110510650499207) (lf 734173611149213724) (lf 9002902902068126203924) (lf 110510650499207)) (node (lf 130854635823246) (lf 7527109337371195686940) (lf 130854635823246) (lf 130854635823246)) (node (lf 8781650092566125265038) (lf 9298086866831360507980) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2039929) (lf 1157562559563251828) (lf 2039929) (lf 2039929))) (node (node (lf 6420178585566483398790) (lf 981880387217866798) (lf 1098968476817391652) (lf 6420178585566483398790)) (node (lf 135252682408119) (lf 7379535385880762466334) (lf 135252682408119) (lf 135252682408119)) (node (lf 119311441748167) (lf 1157560353292206088) (lf 119311441748167) (lf 119311441748167)) (node (lf 3252619) (lf 1071931485487251464) (lf 3252619) (lf 3252619))) (node (node (lf 1677893641) (lf 6862891436130552741904) (lf 115455969345586) (lf 1677893641)) (node (lf 4228309023) (lf 8043564137036567134252) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 141297176690708) (lf 8523604055) (lf 8523604055)) (node (lf 3195187) (lf 76972793577484) (lf 3195187) (lf 3195187))) (node (node (lf 94569275629730) (lf 7379454317788934766616) (lf 1108000964973789266) (lf 94569275629730)) (node (lf 119310502125705) (lf 1080959576537169966) (lf 119310502125705) (lf 119310502125705)) (node (lf 8389500973) (lf 130852689133618) (lf 8389500973) (lf 8389500973)) (node (lf 3252619) (lf 7748524301755060109326) (lf 3252619) (lf 3252619)))) (node (node (node (lf 111060205011083) (lf 810737553727979550) (lf 9076870022348193775636) (lf 111060205011083)) (node (lf 11879686313) (lf 9298122869240100470812) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 1135020364251758670) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979451) (lf 9224002615577585745928) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 114908697059469) (lf 927841589735833654) (lf 945864778902454310) (lf 114908697059469)) (node (lf 12416639129) (lf 8855355976573503766558) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 945844441829752844) (lf 5973401625) (lf 5973401625)) (node (lf 3178765) (lf 9076707886164538376200) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 7600815242275805528080) (lf 1108019656671526962) (lf 1286173)) (node (lf 1564861) (lf 8043699245025388494892) (lf 1564861) (lf 1564861)) (node (lf 729121) (lf 1125988427461771284) (lf 729121) (lf 729121)) (node (lf 3227975) (lf 945832894541742092) (lf 3227975) (lf 3227975))) (node (node (lf 57727649128457) (lf 8855256894083166552088) (lf 9224480053213180903534) (lf 57727649128457)) (node (lf 129206375243915) (lf 9297996782744185028662) (lf 129206375243915) (lf 129206375243915)) (node (lf 8855513644349823500462) (lf 1071965573770756166) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391869) (lf 9076743918260092289038) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 17314136068) (lf 3539325) (lf 1107963581578412046) (lf 17314136068)) (node (lf 101166882300068) (lf 918817895323631640) (lf 101166882300068) (lf 101166882300068)) (node (lf 1053955576194228362) (lf 900819989488533558) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 111225898279995991998988336) (lf 1157562556476244038) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 42333143965709) (lf 954852741804097566) (lf 909817289648685092) (lf 42333143965709)) (node (lf 16174686353) (lf 981870489130188828) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 981902374967394390) (lf 16174948497) (lf 16174948497)) (node (lf 1702429936633724986) (lf 7305550239107557474312) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 7674638256168252850312) (lf 1116992774085738550) (lf 1107994367903711270) (lf 7674638256168252850312)) (node (lf 12416524441) (lf 927828393113272350) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 88520082161676) (lf 5973286937) (lf 5973286937)) (node (lf 3293455) (lf 9002956938666584981512) (lf 3293455) (lf 3293455))) (node (node (lf 51131384569877) (lf 7600842263873569800208) (lf 909835983628353606) (lf 51131384569877)) (node (lf 1548473) (lf 927836089694666796) (lf 1548473) (lf 1548473)) (node (lf 1826977) (lf 90168610930724) (lf 1826977) (lf 1826977)) (node (lf 3457353) (lf 1107962482066784268) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1006706695) (lf 837759150552727568) (lf 7748371182666264117268) (lf 1006706695)) (node (lf 59926403915789) (lf 6862900449926877265948) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556295) (lf 918836587021303866) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727329169461) (lf 1071972170840522834) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 918820095555379338) (lf 963862690173468712) (lf 1125990074983792676) (lf 918820095555379338)) (node (lf 93089501971846011145191444) (lf 6862963501421172195358) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1089990970819895442) (lf 17247862817) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 114852675792889672658419772) (lf 9076464691784659927048) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86321931657363) (lf 1135017068199903304) (lf 134148204068902) (lf 86321931657363)) (node (lf 16778772667) (lf 9297933724652820332584) (lf 16778772667) (lf 16778772667)) (node (lf 67626072694859) (lf 141296774037518) (lf 67626072694859) (lf 67626072694859)) (node (lf 3490073) (lf 8781289767206029213708) (lf 3490073) (lf 3490073))) (node (node (lf 122056529404046) (lf 9298275985030361579536) (lf 9076870049835984470086) (lf 122056529404046)) (node (lf 1630279) (lf 7527109347266800336942) (lf 1630279) (lf 1630279)) (node (lf 860197) (lf 17247387686) (lf 860197) (lf 860197)) (node (lf 3277139) (lf 7453223274187839537166) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13745036271621) (lf 837759151089598488) (lf 891794094777843732) (lf 13745036271621)) (node (lf 4228243471) (lf 6862972507520915324956) (lf 4228243471) (lf 4228243471)) (node (lf 131406606491851) (lf 9298276008120105762874) (lf 131406606491851) (lf 131406606491851)) (node (lf 1684412239320891446) (lf 135250735710316) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 96216999387271) (lf 1080958479508570156) (lf 945846088681275428) (lf 96216999387271)) (node (lf 7986421815) (lf 7379508364282998194206) (lf 7986421815) (lf 7986421815)) (node (lf 16443416725) (lf 891801246032773128) (lf 16443416725) (lf 16443416725)) (node (lf 1056895) (lf 74773770321928) (lf 1056895) (lf 1056895))) (node (node (lf 3691241497) (lf 117658683949142) (lf 1098987168514752562) (lf 3691241497)) (node (lf 12685058221) (lf 8043618178033072422952) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 1107974028549603342) (lf 6241869853) (lf 6241869853)) (node (lf 3522857) (lf 7305649320498383061004) (lf 3522857) (lf 3522857))) (node (node (lf 24741763391493) (lf 7822131139562495524888) (lf 1126010965705195594) (lf 24741763391493)) (node (lf 1035945575462789254) (lf 9150512897748741242926) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500509225) (lf 135250735710246) (lf 66527500509225) (lf 66527500509225)) (node (lf 3285391) (lf 1125977980355788814) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187435657) (lf 819744752848519196) (lf 8781559987581718446100) (lf 110511187435657)) (node (lf 7583703087) (lf 9297996768450533867548) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 9150666036628746534988) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955257345633878072) (lf 6051162634893771505672) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7600842271574514024582) (lf 837768497676632116) (lf 9224443983734231646244) (lf 7600842271574514024582)) (node (lf 3825655861) (lf 8855274911780210950174) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 725160913262510092) (lf 135804116164807) (lf 135804116164807)) (node (lf 3326211) (lf 7748524298456525225992) (lf 3326211) (lf 3326211))) (node (node (lf 972878685320454292) (lf 6420178585559972954128) (lf 130849266532402) (lf 972878685320454292)) (node (lf 12819325111) (lf 8855256905078282829868) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 945844442366623764) (lf 14967070927) (lf 14967070927)) (node (lf 3391797) (lf 1125976880844161036) (lf 3391797) (lf 3391797))) (node (node (lf 10846928735012546469894) (lf 8855211858086892765208) (lf 135247849947240) (lf 10846928735012546469894)) (node (lf 50033081294923) (lf 819754096684089396) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574767) (lf 135247849472033) (lf 69826572574767) (lf 69826572574767)) (node (lf 3449251) (lf 9224263827654508593166) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1107963581578444814) (lf 1204363)) (node (lf 828759099802157192) (lf 8855401009271242670104) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 59928820162635) (lf 954863185017077814) (lf 59928820162635) (lf 59928820162635)) (node (lf 1153054011731607728) (lf 141300801011786) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 9887797121270329483268) (lf 1116982328389730334) (lf 1071946878649942052) (lf 9887797121270329483268)) (node (lf 168229171789875) (lf 6420223629252828135454) (lf 168229171789875) (lf 168229171789875)) (node (lf 1522266157846528083) (lf 1135024762298269782) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139105067032763) (lf 9002650693891923230728) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1220629) (lf 918836589504331834) (lf 111057922768934) (lf 1220629)) (node (lf 1531963) (lf 963857190132301854) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 1098966829160628236) (lf 16711885015) (lf 16711885015)) (node (lf 3457297) (lf 1071931485487693832) (lf 3457297) (lf 3457297))) (node (node (lf 103364831715476) (lf 6863008529720864587792) (lf 9224281872839343685702) (lf 103364831715476)) (node (lf 1515697) (lf 981879285223211052) (lf 1515697) (lf 1515697)) (node (lf 2105553) (lf 90170758889508) (lf 2105553) (lf 2105553)) (node (lf 3244363) (lf 666610812726706190) (lf 3244363) (lf 3244363)))) (node (node (node (lf 122887) (lf 963859940119330832) (lf 9002749779680795328532) (lf 122887)) (node (lf 846773498580074636) (lf 7822131141761518780444) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100948774286038799349235726) (lf 927843786276061242) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905641074869) (lf 1157560358258262098) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1171471) (lf 1134999476013858856) (lf 891802893421166628) (lf 1171471)) (node (lf 103915996881045) (lf 8043555122140730982430) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544200349672429731860) (lf 725156514947497992) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 139105067245757) (lf 7305649318299359805448) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 117108525670547) (lf 112161125810252) (lf 134148204101670) (lf 117108525670547)) (node (lf 4094124061) (lf 7600842277067709333544) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 1157536164438687758) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 666609714020384780) (lf 3293467) (lf 3293467))) (node (node (lf 1318945) (lf 6862891440528599253016) (lf 945866979670638666) (lf 1318945)) (node (lf 1468216364308684806) (lf 9150422825756193669166) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16577847527) (lf 141300800765990) (lf 16577847527) (lf 16577847527)) (node (lf 3424597) (lf 8781388847497343172622) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40133852209157) (lf 954852741401444376) (lf 81371108622356) (lf 40133852209157)) (node (lf 91277957943850287122137102) (lf 783712105525526556) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439662223) (lf 8855401035659521736776) (lf 122609439662223) (lf 122609439662223)) (node (lf 135805189939383) (lf 1157559260625666158) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 113811198713999) (lf 810743601377476654) (lf 9224317882944665042980) (lf 113811198713999)) (node (lf 65424633258023) (lf 6863008537417445982238) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401671) (lf 141296371826696) (lf 5973401671) (lf 5973401671)) (node (lf 2105597) (lf 1107960283042988040) (lf 2105597) (lf 2105597))) (node (node (lf 5838725127) (lf 136350381621368) (lf 111057654333490) (lf 5838725127)) (node (lf 16980091053) (lf 918826691416653864) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 738678859507204116) (lf 8389369933) (lf 8389369933)) (node (lf 3309867) (lf 738667311950757900) (lf 3309867) (lf 3309867))) (node (node (lf 2751766533) (lf 9150296712871999160344) (lf 9224480033421971603530) (lf 2751766533)) (node (lf 12101460473106039095304) (lf 9150548926545760272430) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 8389533805) (lf 108862456250418) (lf 8389533805) (lf 8389533805)) (node (lf 3408241) (lf 78072305303566) (lf 3408241) (lf 3408241)))) (node (node (node (lf 900803498022609030) (lf 954852741669879836) (lf 9224317874148572020756) (lf 900803498022609030)) (node (lf 3288670225) (lf 9298077833243826683932) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 1135019264740130892) (lf 7583965257) (lf 7583965257)) (node (lf 136905641107641) (lf 7453115184498247565320) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 44531361898505) (lf 963869287243235380) (lf 108856349179942) (lf 44531361898505)) (node (lf 3825639449) (lf 7527172388865490616350) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568621101266) (lf 738678858970333196) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3482023) (lf 9002902895471056437256) (lf 3482023) (lf 3482023))) (node (node (lf 6107160605) (lf 7526983229984559317008) (lf 130849266565170) (lf 6107160605)) (node (lf 12819292319) (lf 7600896322462261133356) (lf 12819292319) (lf 12819292319)) (node (lf 14966972575) (lf 88520619032596) (lf 14966972575) (lf 14966972575)) (node (lf 3408193) (lf 76972793675788) (lf 3408193) (lf 3408193))) (node (node (lf 1324087980348203014) (lf 8043564126041450856472) (lf 1126030756914511976) (lf 1324087980348203014)) (node (lf 181425459003467) (lf 1135006070600597556) (lf 181425459003467) (lf 181425459003467)) (node (lf 1648379043718479918) (lf 909835987185123398) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3187075) (lf 8781559984283183562766) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 872488965) (lf 734170311808974864) (lf 9224443971639603740686) (lf 872488965)) (node (lf 19998818348) (lf 1080947481909264408) (lf 19998818348) (lf 19998818348)) (node (lf 12249124504285802504204) (lf 9150666024534118629430) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16443662547) (lf 1157555959674814538) (lf 16443662547) (lf 16443662547))) (node (node (lf 95118293049483) (lf 783718705078321192) (lf 891802890870865956) (lf 95118293049483)) (node (lf 64325255864371) (lf 7379454321087469649950) (lf 64325255864371) (lf 64325255864371)) (node (lf 185823505596499) (lf 9298276025712291807322) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135045111048782010) (lf 666607514997129224) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 29138736029701) (lf 981886984287633466) (lf 115455700910118) (lf 29138736029701)) (node (lf 8254873651) (lf 981871588641816606) (lf 8254873651) (lf 8254873651)) (node (lf 14564368537) (lf 1157562552583929868) (lf 14564368537) (lf 14564368537)) (node (lf 3277077) (lf 9003083039456151584776) (lf 3277077) (lf 3277077))) (node (node (lf 253967) (lf 7527109330774125920272) (lf 108858899759174) (lf 253967)) (node (lf 2105521) (lf 1135001672554086444) (lf 2105521) (lf 2105521)) (node (lf 1990887) (lf 1098968479837356068) (lf 1990887) (lf 1990887)) (node (lf 3391821) (lf 666610817155891214) (lf 3391821) (lf 3391821)))) (node (node (node (lf 581639) (lf 89619862372368) (lf 891794094777745428) (lf 581639)) (node (lf 103365704188044) (lf 9150296715071022415900) (lf 103365704188044) (lf 103365704188044)) (node (lf 131405666967755) (lf 9298122885732774887482) (lf 131405666967755) (lf 131405666967755)) (node (lf 1117027414004367540) (lf 141303216980072) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 43433863553039) (lf 819749701120606252) (lf 9224263839749136498724) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 7379481342685233922078) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564368595) (lf 1157503178686709768) (lf 14564368595) (lf 14564368595)) (node (lf 140754468896956) (lf 738665112927502344) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 117110136316053) (lf 1117005968225271886) (lf 1108016358136594470) (lf 117110136316053)) (node (lf 8389107765) (lf 783718702595293224) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967331868874) (lf 141296774479886) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3473693) (lf 666609717644263436) (lf 3473693) (lf 3473693))) (node (node (lf 270353) (lf 6346391613663047041048) (lf 111057923014730) (lf 270353)) (node (lf 127007486189767) (lf 8855337970971087274030) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121098345) (lf 17247830054) (lf 8121098345) (lf 8121098345)) (node (lf 3408225) (lf 78068681326606) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40134926082057) (lf 1116982327987077144) (lf 7453376399873705295892) (lf 40134926082057)) (node (lf 130853696299150) (lf 6863008536317934354460) (lf 130853696299150) (lf 130853696299150)) (node (lf 8191291231262545068174) (lf 1135017065716875336) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150697582724241866934) (lf 1157562559160598638) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 113810124955783) (lf 918829992434565166) (lf 1107975676206317604) (lf 113810124955783)) (node (lf 7986405415) (lf 8855256897381701435422) (lf 7986405415) (lf 7986405415)) (node (lf 7986667603) (lf 1098966828892192776) (lf 7986667603) (lf 7986667603)) (node (lf 3195139) (lf 945830694041829384) (lf 3195139) (lf 3195139))) (node (node (lf 1252047979033067526) (lf 7895891089861657165840) (lf 1107996566926999602) (lf 1252047979033067526)) (node (lf 4228341807) (lf 1134999473530830888) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 141297176592404) (lf 6376087639) (lf 6376087639)) (node (lf 3457325) (lf 9224110704167666089996) (lf 3457325) (lf 3457325))) (node (node (lf 3557072901) (lf 6420223625954293252120) (lf 1108000964973756498) (lf 3557072901)) (node (lf 14564270279) (lf 981880384734838830) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930605) (lf 10805379122) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506545) (lf 1107963581577969678) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9597722763) (lf 756694358199435294) (lf 1125981278891212820) (lf 9597722763)) (node (lf 11879702697) (lf 927827293601644572) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 9298239990318203011150) (lf 14027448521) (lf 14027448521)) (node (lf 1153058410180837560) (lf 8781280757807751200776) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 82209907429036952849055752) (lf 837769597188259894) (lf 130849266090022) (lf 82209907429036952849055752)) (node (lf 8120639513) (lf 9150485867354883948574) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 88520081686540) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 909801898767892488) (lf 3383707) (lf 3383707))) (node (node (lf 155037179559964) (lf 6346436645261274316816) (lf 1099009158747635762) (lf 155037179559964)) (node (lf 516145) (lf 837764097147093036) (lf 516145) (lf 516145)) (node (lf 761945) (lf 1157559254585868308) (lf 761945) (lf 761945)) (node (lf 3522881) (lf 1125976880844259340) (lf 3522881) (lf 3522881))) (node (node (lf 57727112241189) (lf 7379517368183718068248) (lf 1108016358136594540) (lf 57727112241189)) (node (lf 113813212455051) (lf 8043618185729653817398) (lf 113813212455051) (lf 113813212455051)) (node (lf 131407143362735) (lf 141300532576326) (lf 131407143362735) (lf 131407143362735)) (node (lf 3309947) (lf 945833994053369870) (lf 3309947) (lf 3309947))))) (node (node (node (node (lf 2483134469) (lf 774708755769425936) (lf 738671705299648532) (lf 2483134469)) (node (lf 3288703013) (lf 6346391615862070296604) (lf 3288703013) (lf 3288703013)) (node (lf 14027432077) (lf 1135007170112225334) (lf 14027432077) (lf 14027432077)) (node (lf 2007157) (lf 1157560357721391178) (lf 2007157) (lf 2007157))) (node (node (lf 112710479126669) (lf 900812295390167080) (lf 90167201644580) (lf 112710479126669)) (node (lf 29140480991253) (lf 8043537107742221467678) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410953375891) (lf 1135039055949430896) (lf 120410953375891) (lf 120410953375891)) (node (lf 2072701) (lf 666607518621007880) (lf 2072701) (lf 2072701))) (node (node (lf 46731190509573) (lf 102265521160250) (lf 1108000964973576230) (lf 46731190509573)) (node (lf 137451705696443) (lf 1134993975972691998) (lf 137451705696443) (lf 137451705696443)) (node (lf 1794139) (lf 1157515273717448718) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 639588115450806284) (lf 3326231) (lf 3326231))) (node (node (lf 4228112399) (lf 8855364976076177129488) (lf 1126008766681907270) (lf 4228112399)) (node (lf 14228750536) (lf 8855256906177794457646) (lf 14228750536) (lf 14228750536)) (node (lf 1990819) (lf 1157560355171254308) (lf 1990819) (lf 1990819)) (node (lf 3457359) (lf 9076464695083194810382) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355835527) (lf 774708756306296856) (lf 1071938082556919828) (lf 13355835527)) (node (lf 3288719375) (lf 6862963500321660567580) (lf 3288719375) (lf 3288719375)) (node (lf 131405666967695) (lf 9298140900131284402234) (lf 131405666967695) (lf 131405666967695)) (node (lf 69827109511255) (lf 137449758998632) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9961593105863934074886) (lf 927836092177694764) (lf 8781559996377811468324) (lf 9961593105863934074886)) (node (lf 9002857885867424645268) (lf 9297942726354516951070) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916693) (lf 1157515273314795528) (lf 14295916693) (lf 14295916693)) (node (lf 115457138711704186634616894) (lf 9224110701968642834440) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 954862087250813074) (lf 981902377450422358) (lf 945864778902454322) (lf 954862087250813074)) (node (lf 12685107381) (lf 8855256902879259574312) (lf 12685107381) (lf 12685107381)) (node (lf 137453652033738) (lf 1071945231530573838) (lf 137453652033738) (lf 137453652033738)) (node (lf 3260711) (lf 9076464693983683182604) (lf 3260711) (lf 3260711))) (node (node (lf 1319057) (lf 6862900447727854010392) (lf 1126010965705162826) (lf 1319057)) (node (lf 118211393151111) (lf 9298077843139431333934) (lf 118211393151111) (lf 118211393151111)) (node (lf 8121032745) (lf 130852689133606) (lf 8121032745) (lf 8121032745)) (node (lf 3514795) (lf 78072573640718) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001325703) (lf 756694358065217564) (lf 9224263830953043476500) (lf 92919001325703)) (node (lf 1450033) (lf 7822257242551085383708) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 954875279644983372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528440393833) (lf 1126035157578367094) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7600770206283894702214) (lf 1080959579020197934) (lf 1107975676206350372) (lf 7600770206283894702214)) (node (lf 16510288055) (lf 7527109338470707314718) (lf 16510288055) (lf 16510288055)) (node (lf 135804250415315) (lf 1125988426656464904) (lf 135804250415315) (lf 135804250415315)) (node (lf 3260675) (lf 1098953083654127624) (lf 3260675) (lf 3260675))) (node (node (lf 5972893705) (lf 7600761199080276983824) (lf 1071972167417741362) (lf 5972893705)) (node (lf 8523341879) (lf 8855220876281263800364) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 891801246838079508) (lf 6376054815) (lf 6376054815)) (node (lf 3227955) (lf 76973062012940) (lf 3227955) (lf 3227955))) (node (node (lf 98967322140834) (lf 7600815246673852039192) (lf 9003083080138081812562) (lf 98967322140834)) (node (lf 14027399305) (lf 9298276001523035996206) (lf 14027399305) (lf 14027399305)) (node (lf 7315497005) (lf 141303216980018) (lf 7315497005) (lf 7315497005)) (node (lf 3277175) (lf 891790798524825614) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1155085) (lf 819744752982736926) (lf 9224470996535902896148) (lf 1155085)) (node (lf 11879686289) (lf 963856090620674076) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 1080980467258097748) (lf 16174948557) (lf 16174948557)) (node (lf 68727731871803) (lf 5460875831733246869512) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 114908697059465) (lf 954863187500105782) (lf 108858631045158) (lf 114908697059465)) (node (lf 16711622839) (lf 9298077834343338311710) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 1157540562351046668) (lf 5973385289) (lf 5973385289)) (node (lf 3244301) (lf 9224281838754483224584) (lf 3244301) (lf 3244301))) (node (node (lf 1946329101) (lf 6862963493724590800912) (lf 1126034055449444402) (lf 1946329101)) (node (lf 1564857) (lf 8855355984270085161004) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 1157562553120800788) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260743) (lf 8781596011980690964492) (lf 3260743) (lf 3260743))) (node (node (lf 89464347826477860678565896) (lf 9150404799263056248856) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 129207314800843) (lf 837769594705231926) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080995317913600174) (lf 1157555959406379078) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3416479) (lf 9224317870850037137422) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 1138823) (lf 3359103) (lf 1125977980356329486) (lf 1138823)) (node (lf 96768365985928) (lf 7896134288639582126104) (lf 96768365985928) (lf 96768365985928)) (node (lf 1053962173263995018) (lf 918834387998048310) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 111225898279995991730552880) (lf 945866983227408458) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 42334217707533) (lf 963859941058854942) (lf 945846087204519972) (lf 42334217707533)) (node (lf 32439284441139) (lf 1080949680932519964) (lf 32439284441139) (lf 32439284441139)) (node (lf 8855378520966094717072) (lf 9150666042126304673878) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139105067229371) (lf 7453124191697502322696) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 7674638256168252833928) (lf 1135007172595253302) (lf 1126008766681628710) (lf 7674638256168252833928)) (node (lf 16711622825) (lf 8043735266125826129950) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 141296640294924) (lf 8120901657) (lf 8120901657)) (node (lf 3375377) (lf 9076743914961557405704) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736230924) (lf 7895990169053459496976) (lf 8781560015069509140550) (lf 85837127663781805736230924)) (node (lf 1548465) (lf 8855401020266358947884) (lf 1548465) (lf 1548465)) (node (lf 1777873) (lf 90170758856740) (lf 1777873) (lf 1777873)) (node (lf 3490121) (lf 1071933684510982156) (lf 3490121) (lf 3490121)))) (node (node (node (lf 73735) (lf 900809545336029200) (lf 738671709728833556) (lf 73735)) (node (lf 90673421238059478307602444) (lf 7379409283991684235292) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 43435743043599) (lf 8043708259921224646714) (lf 43435743043599) (lf 43435743043599)) (node (lf 134706483601589) (lf 1157555960211685458) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 918828891648401546) (lf 981877088682983464) (lf 7453376408669798318116) (lf 918828891648401546)) (node (lf 93091568025198314593222676) (lf 7379472335485979164702) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1089990970954113170) (lf 141303619682337) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 114852675792889672658288700) (lf 9224038644374604775432) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99516071190675) (lf 109962102554696) (lf 135247849914406) (lf 99516071190675)) (node (lf 1548349) (lf 774711503340535848) (lf 1548349) (lf 1548349)) (node (lf 6107586635) (lf 891801246435426318) (lf 6107586635) (lf 6107586635)) (node (lf 3195163) (lf 9002650696090946486284) (lf 3195163) (lf 3195163))) (node (node (lf 122058542678175) (lf 1134986279391297552) (lf 9224471024023693590598) (lf 122058542678175)) (node (lf 47834058006599) (lf 7600896323561772761134) (lf 47834058006599) (lf 47834058006599)) (node (lf 958573) (lf 108862456250406) (lf 958573) (lf 958573)) (node (lf 3293523) (lf 7748371179367729233934) (lf 3293523) (lf 3293523)))) (node (node (node (lf 22541129293829) (lf 900809545872900120) (lf 909808493555761172) (lf 22541129293829)) (node (lf 7449600047) (lf 7600842270470639566876) (lf 7449600047) (lf 7449600047)) (node (lf 122609439694991) (lf 1116994970625966138) (lf 122609439694991) (lf 122609439694991)) (node (lf 1684415537855774774) (lf 141303753916524) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 113809185431687) (lf 1116987276527599660) (lf 945846088949710884) (lf 113809185431687)) (node (lf 34638307680295) (lf 7600869293167915466782) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098997070630109332) (lf 909815644542287880) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1056893) (lf 74774038757384) (lf 1056893) (lf 1056893))) (node (node (lf 5838725145) (lf 119857707204698) (lf 1107994367903711282) (lf 5838725145)) (node (lf 12685058205) (lf 9150485872852442087464) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 1157560353694859278) (lf 6241820749) (lf 6241820749)) (node (lf 3195179) (lf 7453223273088327909388) (lf 3195179) (lf 3195179))) (node (node (lf 3020234789) (lf 7895918115857467949080) (lf 9003083075740035301450) (lf 3020234789)) (node (lf 1035945575865442438) (lf 9298086850338686091310) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846282987) (lf 141303753916454) (lf 16846282987) (lf 16846282987)) (node (lf 3309935) (lf 891790796242960398) (lf 3309935) (lf 3309935)))) (node (node (node (lf 110512261177481) (lf 837759151358033948) (lf 9002920916466635718676) (lf 110512261177481)) (node (lf 3288703017) (lf 837755301054070812) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 1080976069211586636) (lf 5436448841) (lf 5436448841)) (node (lf 136905775554777) (lf 630578717172793352) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1187857) (lf 900818892459933748) (lf 9076897052742051069988) (lf 1187857)) (node (lf 3825655849) (lf 9150422816960100646942) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068487) (lf 666609719321985036) (lf 135804653068487) (lf 135804653068487)) (node (lf 3350935) (lf 891787499989942280) (lf 3350935) (lf 3350935))) (node (node (lf 972878685320454280) (lf 6715326490739862650896) (lf 134148204068914) (lf 972878685320454280)) (node (lf 12819325103) (lf 9150404810258172526636) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 1157540562887917588) (lf 14967070879) (lf 14967070879)) (node (lf 3424565) (lf 891789696731332620) (lf 3424565) (lf 3424565))) (node (node (lf 1324087980348211239) (lf 6862972505321892069400) (lf 137447141638248) (lf 1324087980348211239)) (node (lf 1486237360290627659) (lf 8043618184630142189620) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 62129856700463) (lf 135250735710258) (lf 62129856700463) (lf 62129856700463)) (node (lf 3473785) (lf 7748542316153569624078) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335435) (lf 3473791) (lf 1125977980356362254) (lf 1335435)) (node (lf 3959808045) (lf 963853891597418520) (lf 3959808045) (lf 3959808045)) (node (lf 59929625469003) (lf 8855401025763917086774) (lf 59929625469003) (lf 59929625469003)) (node (lf 140753663295664) (lf 111061479817290) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 9887797121271134789636) (lf 1134996726899245086) (lf 1098968476816818212) (lf 9887797121271134789636)) (node (lf 168229171806259) (lf 6641584558137745408030) (lf 168229171806259) (lf 168229171806259)) (node (lf 1522266157846528083) (lf 9150666044325327929434) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 138004481663163) (lf 9076437670186895654920) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 15944596496389) (lf 927843788759089210) (lf 1071967769371164710) (lf 15944596496389)) (node (lf 4094124083) (lf 8855419026968287068190) (lf 4094124083) (lf 4094124083)) (node (lf 14564384921) (lf 1157559254048997388) (lf 14564384921) (lf 14564384921)) (node (lf 3490065) (lf 1098953083654569992) (lf 3490065) (lf 3490065))) (node (node (lf 103364831715468) (lf 7379517363785671557136) (lf 945864780378947654) (lf 103364831715468)) (node (lf 1515681) (lf 9150666019036560490540) (lf 1515681) (lf 1515681)) (node (lf 1712289) (lf 141298250907684) (lf 1712289) (lf 1712289)) (node (lf 3260747) (lf 666610813532012558) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2617368583) (lf 1080953530431176720) (lf 9076536755975767752724) (lf 2617368583)) (node (lf 103365905588388) (lf 7895918118056491204636) (lf 103365905588388) (lf 103365905588388)) (node (lf 100949364644900102929465358) (lf 8043735281518988918842) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664330421) (lf 1157562557281550418) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 25839664226311) (lf 92369916510248) (lf 8781541981979301953572) (lf 25839664226311)) (node (lf 134702859460773) (lf 774706005782396958) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632852) (lf 630578723279699976) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153060609606975676) (lf 7453223270889304653832) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 117110136283283) (lf 963883580894396494) (lf 135247849947174) (lf 117110136283283)) (node (lf 8389107771) (lf 7895990182247599030312) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 945844441963970574) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326235) (lf 7305577262904345001996) (lf 3326235) (lf 3326235))) (node (node (lf 270367) (lf 7895909108658213191704) (lf 8781596046065551425610) (lf 270367)) (node (lf 1468220762355195910) (lf 9297996778346138517550) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16040911047) (lf 115459526115366) (lf 16040911047) (lf 16040911047)) (node (lf 3539285) (lf 9002749776382260445198) (lf 3539285) (lf 3539285)))) (node (node (node (lf 22541666230281) (lf 963859940656201752) (lf 1071938082557018132) (lf 22541666230281)) (node (lf 131404458745999) (lf 6862999529118679597084) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532684431) (lf 9150548940839411433544) (lf 131405532684431) (lf 131405532684431)) (node (lf 1117028513516142806) (lf 1108016361022341230) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 96217938911371) (lf 819750800632234030) (lf 90167202086948) (lf 96217938911371)) (node (lf 7986405427) (lf 7600878300367170224158) (lf 7986405427) (lf 7986405427)) (node (lf 6376054867) (lf 141296371859464) (lf 6376054867) (lf 6376054867)) (node (lf 2105593) (lf 1125974681820905480) (lf 2105593) (lf 2105593))) (node (node (lf 5838921759) (lf 138549404876924) (lf 111057922768946) (lf 5838921759)) (node (lf 16980091037) (lf 8855401018067335692328) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 738671711406555156) (lf 6241755165) (lf 6241755165)) (node (lf 3326251) (lf 8781388846397831544844) (lf 3326251) (lf 3326251))) (node (node (lf 29140078338053) (lf 9297870665461944008728) (lf 115455969525842) (lf 29140078338053)) (node (lf 99135754527527676485877768) (lf 963865986225324078) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7584194637) (lf 111061479538738) (lf 7584194637) (lf 7584194637)) (node (lf 3441009) (lf 78072573739022) (lf 3441009) (lf 3441009)))) (node (node (node (lf 900812294115631238) (lf 963859940924637212) (lf 81371109064724) (lf 900812294115631238)) (node (lf 7583703081) (lf 918820094346887196) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 9150548944137946316878) (lf 5436416017) (lf 5436416017)) (node (lf 1153058410315284696) (lf 7748263089678137262088) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 82208726765350394861289480) (lf 1080962877555081268) (lf 115454224252966) (lf 82208726765350394861289480)) (node (lf 8120639541) (lf 7822320294045380313118) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270019068102) (lf 1157515273583230988) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3514795) (lf 9076689871766028861448) (lf 3514795) (lf 3514795))) (node (node (lf 6107389981) (lf 7600770206279531741200) (lf 134148204101682) (lf 6107389981)) (node (lf 12819226783) (lf 8043618180232095678508) (lf 12819226783) (lf 12819226783)) (node (lf 1004422578034032798) (lf 141297177165844) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3440961) (lf 76973062111244) (lf 3440961) (lf 3440961))) (node (node (lf 1384489) (lf 6715425574329711493144) (lf 1108019656671527016) (lf 1384489)) (node (lf 181425459019851) (lf 7379535399074901999670) (lf 181425459019851) (lf 181425459019851)) (node (lf 1648386740299874350) (lf 1157536168196784198) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3219847) (lf 9002920913168100835342) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1409359877) (lf 734172510832263184) (lf 9076897040647423164430) (lf 1409359877)) (node (lf 19998916652) (lf 9298275989428408090648) (lf 19998916652) (lf 19998916652)) (node (lf 14027432139) (lf 1080963974583681078) (lf 14027432139) (lf 14027432139)) (node (lf 16846348531) (lf 1098989370558283850) (lf 16846348531) (lf 16846348531))) (node (node (lf 112710479093899) (lf 810740302842593320) (lf 909817289648783396) (lf 112710479093899)) (node (lf 33538661834789) (lf 7527028273677414498334) (lf 33538661834789) (lf 33538661834789)) (node (lf 120410953392339) (lf 1135026961321525338) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135045110511911098) (lf 7305577260705321746440) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 46730922074117) (lf 1080966176089964602) (lf 115455969345574) (lf 46730922074117)) (node (lf 8254873651) (lf 9150666011339979096094) (lf 8254873651) (lf 8254873651)) (node (lf 16711885001) (lf 725160913396727822) (lf 16711885001) (lf 16711885001)) (node (lf 3211543) (lf 9076870015751124008968) (lf 3211543) (lf 3211543))) (node (node (lf 516127) (lf 8043618164838932889616) (lf 1071965570348154950) (lf 516127)) (node (lf 2105505) (lf 6863008546213539004462) (lf 2105505) (lf 2105505)) (node (lf 1892515) (lf 1157559255659610148) (lf 1892515) (lf 1892515)) (node (lf 3457357) (lf 666610817424326670) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4765048839) (lf 734172511369134104) (lf 945837291111497748) (lf 4765048839)) (node (lf 846773498580074636) (lf 9297870667660967264284) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858300559) (lf 963872583295090746) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135041812513849524) (lf 141303619682408) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 25840603750407) (lf 837764099630121004) (lf 7748542328248197529636) (lf 25840603750407)) (node (lf 1098981675520925844) (lf 7600842271570151194654) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704738771155) (lf 725160912994074632) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827243729007) (lf 8781388844198808289288) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 117110136348821) (lf 113260637438030) (lf 1126030756914511910) (lf 117110136348821)) (node (lf 4094009373) (lf 6863008542915004121128) (lf 4094009373) (lf 4094009373)) (node (lf 122060489244874) (lf 88520216379406) (lf 122060489244874) (lf 122060489244874)) (node (lf 3490077) (lf 666609717912698892) (lf 3490077) (lf 3490077))) (node (node (lf 1319071) (lf 6420178589958019465240) (lf 1071967769371410506) (lf 1319071)) (node (lf 113812943986823) (lf 9150485876150976970798) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584161865) (lf 10805411878) (lf 7584161865) (lf 7584161865)) (node (lf 3440993) (lf 909805195020779534) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760605869319544422404) (lf 1134996726496591896) (lf 7748524305053594992660) (lf 79791760605869319544422404)) (node (lf 1071961176731410574) (lf 7896026204447548293148) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8781587041621250719886) (lf 8043708269816829296716) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1117028512710705334) (lf 1108019659557224564) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 113811198697607) (lf 927837191689322542) (lf 1125990074984235044) (lf 113811198697607)) (node (lf 12752191671) (lf 9150404802561591132190) (lf 12752191671) (lf 12752191671)) (node (lf 7986733143) (lf 1157559253780561928) (lf 7986733143) (lf 7986733143)) (node (lf 3219847) (lf 74773770420232) (lf 3219847) (lf 3219847))) (node (node (lf 1252047979033116678) (lf 5829873768000938803216) (lf 1126010965704917042) (lf 1252047979033116678)) (node (lf 4228341791) (lf 6862972516317008347180) (lf 4228341791) (lf 4228341791)) (node (lf 8523604059) (lf 88520618557460) (lf 8523604059) (lf 8523604059)) (node (lf 3506477) (lf 76969169698828) (lf 3506477) (lf 3506477))) (node (node (lf 99517413531813) (lf 6715371531134182948888) (lf 1071972167417954386) (lf 99517413531813)) (node (lf 13490512009) (lf 9150666020136072118318) (lf 13490512009) (lf 13490512009)) (node (lf 62129722466349) (lf 17247830066) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539313) (lf 1125977980355887118) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13624254603) (lf 774708756708950046) (lf 1098959680724369428) (lf 13624254603)) (node (lf 11879702673) (lf 8043735265026314502172) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 1080977168723214414) (lf 16174948559) (lf 16174948559)) (node (lf 2056315) (lf 9002641686692668473352) (lf 2056315) (lf 2056315))) (node (node (lf 79724190736521) (lf 900819991971561526) (lf 135247849472038) (lf 79724190736521)) (node (lf 12416639157) (lf 9298059819944828796958) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 76974471397388) (lf 5973401685) (lf 5973401685)) (node (lf 3178761) (lf 8781559980984648679432) (lf 3178761) (lf 3178761))) (node (node (lf 155037179789340) (lf 6420223621556246741008) (lf 1108016358136594482) (lf 155037179789340)) (node (lf 466993) (lf 9150485875051465343020) (lf 466993) (lf 466993)) (node (lf 1056861) (lf 1107974028952256532) (lf 1056861) (lf 1056861)) (node (lf 3547567) (lf 891789699013197836) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241161) (lf 7600878297068635340824) (lf 1126034055449444460) (lf 57727112241161)) (node (lf 129207314784459) (lf 8855274924974350483510) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080995317913796814) (lf 108862456561734) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3342715) (lf 945833994321805326) (lf 3342715) (lf 3342715))))) (node (node (node (node (lf 2483200005) (lf 783715955024183312) (lf 738671706104954900) (lf 2483200005)) (node (lf 3020201997) (lf 6420178592157042720796) (lf 3020201997) (lf 3020201997)) (node (lf 114362968260748) (lf 8043699252721969889338) (lf 114362968260748) (lf 114362968260748)) (node (lf 68727597867093) (lf 1157562556744679498) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112711552868493) (lf 918826693899681832) (lf 1071946878650040356) (lf 112711552868493)) (node (lf 64324987412517) (lf 9150341752166807830558) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970954121427) (lf 1135043453995942008) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 68727732084845) (lf 666607518889443336) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 46732801187861) (lf 927851485340483656) (lf 1126015363751493670) (lf 46732801187861)) (node (lf 137451705696443) (lf 6420241649148895789096) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869899) (lf 88520215805966) (lf 6241869899) (lf 6241869899)) (node (lf 3408153) (lf 639588116256112652) (lf 3408153) (lf 3408153))) (node (node (lf 6375596047) (lf 8043744265628499492880) (lf 1071965570348187718) (lf 6375596047)) (node (lf 1671368) (lf 9150404811357684154414) (lf 1671368) (lf 1671368)) (node (lf 133056612319394) (lf 1125990077601628196) (lf 133056612319394) (lf 133056612319394)) (node (lf 3539279) (lf 738668406764765198) (lf 3539279) (lf 3539279)))) (node (node (node (lf 108861181722759) (lf 783715955561054232) (lf 1098959680723795988) (lf 108861181722759)) (node (lf 4228243495) (lf 7527046286976412385308) (lf 4228243495) (lf 4228243495)) (node (lf 122609439695047) (lf 981886981804605498) (lf 122609439695047) (lf 122609439695047)) (node (lf 69827109511223) (lf 141304022384744) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 9961593105864873598982) (lf 954857689941966892) (lf 9002920925262728740900) (lf 9961593105864873598982)) (node (lf 1499191) (lf 783713205037154334) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 88519813152776) (lf 134704470319253) (lf 134704470319253)) (node (lf 115457138711704186097745982) (lf 74770146443272) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 954862087519248530) (lf 1080981569252753494) (lf 108858631045170) (lf 954862087519248530)) (node (lf 12685107373) (lf 9150404808059149271080) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 1157555955648282638) (lf 6241869909) (lf 6241869909)) (node (lf 3309863) (lf 9224038646573628030988) (lf 3309863) (lf 3309863))) (node (node (lf 1351843) (lf 7379409281792660979736) (lf 1071967769371443274) (lf 1351843)) (node (lf 1035945575865450695) (lf 7896134300734210031662) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 66528037642313) (lf 141303216980006) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539297) (lf 1071934784022036494) (lf 3539297) (lf 3539297)))) (node (node (node (lf 110511187370119) (lf 774708756574732316) (lf 7748542319452104507412) (lf 110511187370119)) (node (lf 3288719405) (lf 8043618171436002656284) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 8855419052257054507084) (lf 1712209) (lf 1712209)) (node (lf 113643749955258445950943288) (lf 1157562559697469558) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7600842263877932630150) (lf 1116988376039227438) (lf 1125990074984267812) (lf 7600842263877932630150)) (node (lf 135252682408119) (lf 7822257243650597011486) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804250415303) (lf 1157562552315494408) (lf 135804250415303) (lf 135804250415303)) (node (lf 3285391) (lf 1107960283043086344) (lf 3285391) (lf 3285391))) (node (node (lf 84628054252200188107194376) (lf 8043483056850111528976) (lf 1108000964973576242) (lf 84628054252200188107194376)) (node (lf 4228243487) (lf 9297942734051098345516) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 1157533965818052628) (lf 8523604047) (lf 8523604047)) (node (lf 3277107) (lf 1071933684510408716) (lf 3277107) (lf 3277107))) (node (node (lf 98967590576290) (lf 7822176175558769311768) (lf 9076870056433054236754) (lf 98967590576290)) (node (lf 14564270217) (lf 1116988373556199470) (lf 14564270217) (lf 14564270217)) (node (lf 68726792233005) (lf 134151224066098) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309943) (lf 891790798793261070) (lf 3309943) (lf 3309943)))) (node (node (node (lf 15944059559941) (lf 837759151492251678) (lf 9224480003735157653524) (lf 15944059559941)) (node (lf 16174686381) (lf 8855419025868775440412) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 1135023662786642004) (lf 14027432081) (lf 14027432081)) (node (lf 69827243499579) (lf 6051171642093026263048) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 114908697043081) (lf 963870386754863158) (lf 108858899480614) (lf 114908697043081)) (node (lf 12416622761) (lf 918821193858514974) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 88520082128908) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 945830695518486536) (lf 3293453) (lf 3293453))) (node (node (lf 4093878293) (lf 774698309201002512) (lf 1126035154961088562) (lf 4093878293)) (node (lf 1564849) (lf 9150503889449974857772) (lf 1564849) (lf 1564849)) (node (lf 1827033) (lf 90170758316068) (lf 1827033) (lf 1827033)) (node (lf 3293511) (lf 76973062553612) (lf 3293511) (lf 3293511))) (node (node (lf 97318121808009) (lf 819738703521300504) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410416439435) (lf 7896107283534492270646) (lf 120410416439435) (lf 120410416439435)) (node (lf 1080995317645164718) (lf 1098987171535028294) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3441021) (lf 78072574181390) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 1204359) (lf 3383707) (lf 1071934784022609934) (lf 1204359)) (node (lf 101166412497032) (lf 8043708241229526974488) (lf 101166412497032) (lf 101166412497032)) (node (lf 1053962173398212746) (lf 7896134305132256542774) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 111225898279994892218925104) (lf 1157540566511796298) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 42333143932933) (lf 981874339568369694) (lf 90166933110820) (lf 42333143932933)) (node (lf 1378133375436881971) (lf 1134992876461064220) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1728595) (lf 1080981566769725526) (lf 1728595) (lf 1728595)) (node (lf 139105067163867) (lf 639585920856735752) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 14161191059) (lf 100066497904694) (lf 945866977925742630) (lf 14161191059)) (node (lf 16711622809) (lf 8043744273325080887326) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 1071945231396356108) (lf 14564384981) (lf 14564384981)) (node (lf 3408145) (lf 9224317867551502254088) (lf 3408145) (lf 3408145))) (node (node (lf 103914386137229) (lf 8855220860888101011472) (lf 9002920943954426413126) (lf 103914386137229)) (node (lf 1548449) (lf 8855419034664868462636) (lf 1548449) (lf 1548449)) (node (lf 2105561) (lf 141298250874916) (lf 2105561) (lf 2105561)) (node (lf 3539273) (lf 1107962482066817036) (lf 3539273) (lf 3539273)))) (node (node (node (lf 2617319431) (lf 918823943845543952) (lf 738671709997269012) (lf 2617319431)) (node (lf 97318390243469) (lf 7526983236581629083676) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197556239) (lf 8855364999165921312826) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104933028053) (lf 1157559258746617938) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 918828892453707914) (lf 1080956280485314600) (lf 7748524313849688014884) (lf 918828892453707914)) (node (lf 101716973625493) (lf 7527046288075924013086) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 141303753916449) (lf 1744981) (lf 1744981)) (node (lf 114852675792889672121417788) (lf 738665108229881864) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 117108257235091) (lf 927853684363739212) (lf 137447141605414) (lf 117108257235091)) (node (lf 4094124085) (lf 6862972514117985091624) (lf 4094124085) (lf 4094124085)) (node (lf 8255135827) (lf 1157533965415399438) (lf 8255135827) (lf 8255135827)) (node (lf 3244315) (lf 6051198665889813790732) (lf 3244315) (lf 3244315))) (node (node (lf 999903581619609742) (lf 5829873772398985314328) (lf 9224480031222948347974) (lf 999903581619609742)) (node (lf 47834057990151) (lf 8043618181331607306286) (lf 47834057990151) (lf 47834057990151)) (node (lf 892965) (lf 141300532297766) (lf 892965) (lf 892965)) (node (lf 3342675) (lf 738668411193950222) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40133315338245) (lf 918823944382414872) (lf 945837291111596052) (lf 40133315338245)) (node (lf 7449468943) (lf 8043564128240474112028) (lf 7449468943) (lf 7449468943)) (node (lf 131405532717199) (lf 1135009369135480890) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905775308983) (lf 137449758998636) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 96217938927759) (lf 1135001675037114412) (lf 8781596025174830497828) (lf 96217938927759)) (node (lf 4228309043) (lf 7896017198347805163550) (lf 4228309043) (lf 4228309043)) (node (lf 1761367) (lf 945844441561317384) (lf 1761367) (lf 1761367)) (node (lf 1056889) (lf 1071931485487153160) (lf 1056889) (lf 1056889))) (node (node (lf 5838921753) (lf 1117024659922944112) (lf 1126008766681628722) (lf 5838921753)) (node (lf 16980091061) (lf 9298059825442386935848) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 1157562552718147598) (lf 8389369941) (lf 8389369941)) (node (lf 3244331) (lf 7748371178268217606156) (lf 3244331) (lf 3244331))) (node (node (lf 29139809902597) (lf 8043492068447412797464) (lf 9076870052035007725642) (lf 29139809902597)) (node (lf 1646665) (lf 927837189206294574) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 137449758998566) (lf 16040943819) (lf 16040943819)) (node (lf 3342703) (lf 909805195020877838) (lf 3342703) (lf 3342703)))) (node (node (node (lf 110512261243017) (lf 918823944650850332) (lf 9076707892761608142868) (lf 110512261243017)) (node (lf 3288702993) (lf 8043699236229295472668) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 9298276018015710412876) (lf 7583965261) (lf 7583965261)) (node (lf 136905775554745) (lf 630578717978099720) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9346855575561) (lf 927840490224205876) (lf 9224471005331995918372) (lf 9346855575561)) (node (lf 3825655833) (lf 9297996769550045495326) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 1157506477490077708) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3416479) (lf 891787500258377736) (lf 3416479) (lf 3416479))) (node (node (lf 7969822190145161560200) (lf 6862900443329807499280) (lf 135247849914418) (lf 7969822190145161560200)) (node (lf 12819325087) (lf 819749698637578284) (lf 12819325087) (lf 12819325087)) (node (lf 14967038159) (lf 88520618999828) (lf 14967038159) (lf 14967038159)) (node (lf 3350935) (lf 909804095509250060) (lf 3350935) (lf 3350935))) (node (node (lf 1324083581899038726) (lf 7600842268271616311320) (lf 1099009158747635816) (lf 1324083581899038726)) (node (lf 1486237360290627659) (lf 918833288486420532) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 69826438094895) (lf 141303753916466) (lf 69826438094895) (lf 69826438094895)) (node (lf 3506553) (lf 909805197034340366) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 9003083042754686468110) (lf 1335443)) (node (lf 163831125229612) (lf 9150566928849641881624) (lf 163831125229612) (lf 163831125229612)) (node (lf 59928551710733) (lf 9150548930943806783542) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 141300801044554) (lf 16577896691) (lf 16577896691))) (node (node (lf 95117487743115) (lf 89620801896478) (lf 1107975676205776932) (lf 95117487743115)) (node (lf 1482805) (lf 6715371534432717832222) (lf 1482805) (lf 1482805)) (node (lf 185823237144659) (lf 9298239996915272777818) (lf 185823237144659) (lf 185823237144659)) (node (lf 1135045111048913114) (lf 6051198663690790535176) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 29139004497941) (lf 954865386523361338) (lf 1107996566926999590) (lf 29139004497941)) (node (lf 499771) (lf 9150566932148176764958) (lf 499771) (lf 499771)) (node (lf 14564368585) (lf 1107974028415385612) (lf 14564368585) (lf 14564368585)) (node (lf 3522833) (lf 1107960283043528712) (lf 3522833) (lf 3522833))) (node (node (lf 846764701413179532) (lf 7896026197850478526480) (lf 9076743949046417866822) (lf 846764701413179532)) (node (lf 2105529) (lf 1080958477025542188) (lf 2105529) (lf 2105529)) (node (lf 1153043564894748832) (lf 1071946882073083940) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3293515) (lf 7305577264003856629774) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4764852231) (lf 1116982327450206224) (lf 9224110708565712601108) (lf 4764852231)) (node (lf 96768634421388) (lf 8043492070646436053020) (lf 96768634421388) (lf 96768634421388)) (node (lf 100949364644900102929432590) (lf 8043744288718243676218) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135043461982863572) (lf 17247862888) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 25840603766799) (lf 783720904101576748) (lf 9002902910864219226148) (lf 25840603766799)) (node (lf 134702322458773) (lf 6715398556030482104350) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509879316) (lf 1157502079175065608) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153060609606975676) (lf 7748371176069194350600) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 99516339658901) (lf 981897979403911246) (lf 137447141638182) (lf 99516339658901)) (node (lf 4094074925) (lf 8855220874082240544808) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356811) (lf 1157540562485264398) (lf 138003676356811) (lf 138003676356811)) (node (lf 3391773) (lf 7453151215494289850380) (lf 3391773) (lf 3391773))) (node (node (lf 270365) (lf 8043483061248158040088) (lf 9002956974950468698186) (lf 270365)) (node (lf 1468220762757849094) (lf 837765196658720814) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16577781959) (lf 141301337702438) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 9076536752677232869390) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852274697) (lf 981874339165716504) (lf 1098959680723894292) (lf 40133852274697)) (node (lf 104465417232526) (lf 8043591149838238384156) (lf 104465417232526) (lf 104465417232526)) (node (lf 131406606491791) (lf 1080973870188331080) (lf 131406606491791) (lf 131406606491791)) (node (lf 1117028513516142774) (lf 1157560360137310318) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 113810124955787) (lf 837765199141748782) (lf 1071946878650482724) (lf 113810124955787)) (node (lf 4228309031) (lf 7896026205547059920926) (lf 4228309031) (lf 4228309031)) (node (lf 65426781003847) (lf 1071945231127920648) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105585) (lf 891787497708077064) (lf 2105585) (lf 2105585))) (node (node (lf 1252030385236410374) (lf 5829855753602429288464) (lf 1071967769371164722) (lf 1252030385236410374)) (node (lf 1564735) (lf 1080956278002286632) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1157515274120101908) (lf 8389369885) (lf 8389369885)) (node (lf 3391789) (lf 9002749775282748817420) (lf 3391789) (lf 3391789))) (node (node (lf 3557138469) (lf 711652312464211992) (lf 1071972167417921618) (lf 3557138469)) (node (lf 12101532535098593320968) (lf 8855419035764380090414) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7584194605) (lf 141300800766002) (lf 7584194605) (lf 7584194605)) (node (lf 3457393) (lf 1071934784022134798) (lf 3457393) (lf 3457393)))) (node (node (node (lf 900812294652502150) (lf 981874339434151964) (lf 1071938082557460500) (lf 900812294652502150)) (node (lf 7583703057) (lf 8043708243428550230044) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 963883578411368526) (lf 7583965201) (lf 7583965201)) (node (lf 9445854497302812229816) (lf 630578721601978376) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 82209907429036952849072140) (lf 1135006073083625524) (lf 6979731494) (lf 82209907429036952849072140)) (node (lf 3825541145) (lf 7896107270340352737310) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568621101254) (lf 88520081588236) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3522821) (lf 7748542312855034740744) (lf 3522821) (lf 3522821))) (node (node (lf 6107389983) (lf 7895918111459421437968) (lf 135247849947186) (lf 6107389983)) (node (lf 860289795624386718) (lf 8855274919476792344620) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 778329) (lf 1071945231933227028) (lf 778329) (lf 778329)) (node (lf 3473729) (lf 1071933684510507020) (lf 3473729) (lf 3473729))) (node (node (lf 26940786663461) (lf 7896017195049270280216) (lf 1126034055449444456) (lf 26940786663461)) (node (lf 120410416455883) (lf 7822257256844736544822) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507191861423) (lf 945864784204152902) (lf 132507191861423) (lf 132507191861423)) (node (lf 3244411) (lf 9076707889463073259534) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 2483101701) (lf 734173610343907344) (lf 9224470993237368012814) (lf 2483101701)) (node (lf 19998916654) (lf 1134990677437808664) (lf 19998916654) (lf 19998916654)) (node (lf 114912724082829) (lf 9298276005921082507318) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880275) (lf 1157559258209747018) (lf 16577880275) (lf 16577880275))) (node (node (lf 112711552835723) (lf 819747502097350696) (lf 945846087204618276) (lf 112711552835723)) (node (lf 33538661834773) (lf 7600815249972386922526) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211795902611) (lf 9298276037806919712880) (lf 118211795902611) (lf 118211795902611)) (node (lf 9298289549712696230074) (lf 7453151213295266594824) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 46732801155093) (lf 1116994973108994106) (lf 1071972167417741350) (lf 46732801155093)) (node (lf 1007675) (lf 1080950780444147742) (lf 1007675) (lf 1007675)) (node (lf 14564270233) (lf 1157506477624295438) (lf 14564270233) (lf 14564270233)) (node (lf 3277079) (lf 5460875833932270125068) (lf 3277079) (lf 3277079))) (node (node (lf 778271) (lf 8043699229632225706000) (lf 1098987168515031110) (lf 778271)) (node (lf 9445588753034933305504) (lf 7600878309163263246382) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1990891) (lf 1107975676205760545) (lf 1990891) (lf 1990891)) (node (lf 3490125) (lf 8781316789903305113614) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9597689991) (lf 734173610880778264) (lf 81370840088596) (lf 9597689991)) (node (lf 1433647) (lf 711654511487467548) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 8855419042361449857082) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135043461982617780) (lf 135250735710312) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 43433863667727) (lf 900814494413422636) (lf 909817291662245924) (lf 43433863667727)) (node (lf 1098979476296204436) (lf 7895990176750040891422) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311307530389) (lf 1157506477221642248) (lf 119311307530389) (lf 119311307530389)) (node (lf 115457138711704186634747998) (lf 9002749773083725561864) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 810733705035423890) (lf 963886879429279828) (lf 1108019656671526950) (lf 810733705035423890)) (node (lf 8389107757) (lf 7379517376979811090472) (lf 8389107757) (lf 8389107757)) (node (lf 137453853434066) (lf 141296774512654) (lf 137453853434066) (lf 137453853434066)) (node (lf 3211559) (lf 8781316788803793485836) (lf 3211559) (lf 3211559))) (node (node (lf 1319069) (lf 6641539518842936737816) (lf 1098989367538286666) (lf 1319069)) (node (lf 127008023060679) (lf 900815591442022446) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161833) (lf 17247862822) (lf 7584161833) (lf 7584161833)) (node (lf 3473761) (lf 945833992576614414) (lf 3473761) (lf 3473761)))) (node (node (node (lf 84122371432583) (lf 89620399243288) (lf 891794097059708948) (lf 84122371432583)) (node (lf 1071961176731410574) (lf 819740902544556060) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8781650092566125297806) (lf 8855365009061525962828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1112522164304265398) (lf 1157560360539963508) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 113811198828687) (lf 963865988708352046) (lf 1071946878650515492) (lf 113811198828687)) (node (lf 135252682408119) (lf 819742002056183838) (lf 135252682408119) (lf 135252682408119)) (node (lf 7986667591) (lf 1107974028146950152) (lf 7986667591) (lf 7986667591)) (node (lf 3227907) (lf 74774038855688) (lf 3227907) (lf 3227907))) (node (node (lf 1253401) (lf 6420169578360718196752) (lf 115455700910130) (lf 1253401)) (node (lf 8523341883) (lf 7600842279266732589100) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 81372517908500) (lf 6376087583) (lf 6376087583)) (node (lf 3522863) (lf 891789696731234316) (lf 3522863) (lf 3522863))) (node (node (lf 810742502202319010) (lf 6862945483724127797272) (lf 1098993765584830546) (lf 810742502202319010)) (node (lf 114912455614601) (lf 9298239972726016966702) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389501005) (lf 17247862834) (lf 8389501005) (lf 8389501005)) (node (lf 3211639) (lf 7453376396575170412558) (lf 3211639) (lf 3211639)))) (node (node (node (lf 13624270987) (lf 783715955963707422) (lf 1125981278891245588) (lf 13624270987)) (node (lf 16174686383) (lf 8043744272225569259548) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 1117005965742243918) (lf 14027448465) (lf 14027448465)) (node (lf 69827377979483) (lf 9076428662987640897544) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 97316511015053) (lf 918834390481076278) (lf 137447141163046) (lf 97316511015053)) (node (lf 12416639145) (lf 8043699237328807100446) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 891801246301208588) (lf 8120901719) (lf 8120901719)) (node (lf 3211529) (lf 9002920909869565952008) (lf 3211529) (lf 3211529))) (node (node (lf 155037179789342) (lf 6715371526736136437776) (lf 1126030756914511922) (lf 155037179789342)) (node (lf 96718788214909369626001440) (lf 7600977387255553949740) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056857) (lf 1157560354097512468) (lf 1056857) (lf 1056857)) (node (lf 3211591) (lf 891789699281633292) (lf 3211591) (lf 3211591))) (node (node (lf 57727112224777) (lf 7896026202248525037592) (lf 9076897093423981297774) (lf 57727112224777)) (node (lf 120410282221707) (lf 9150422830154240180278) (lf 120410282221707) (lf 120410282221707)) (node (lf 1080995317913796782) (lf 141300532609094) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3375485) (lf 8781596013080202592270) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 9592469058911473827845) (lf 810737552788455440) (lf 7305649324896429572116) (lf 9592469058911473827845)) (node (lf 7315234853) (lf 6641539521041959993372) (lf 7315234853) (lf 7315234853)) (node (lf 1695823) (lf 8855355991966666555450) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 141301337882706) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112711552966797) (lf 927833893154439208) (lf 1098968476816916516) (lf 112711552966797)) (node (lf 64324987412501) (lf 9297915704756752678942) (lf 64324987412501) (lf 64324987412501)) (node (lf 981902380739747986) (lf 88520619204628) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 68727731888189) (lf 8781316786604770230280) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 46732801122309) (lf 1080973872671359048) (lf 7248609318) (lf 46732801122309)) (node (lf 137451705696443) (lf 8855211866882985787432) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626341195859) (lf 141296773939214) (lf 67626341195859) (lf 67626341195859)) (node (lf 3424537) (lf 639588119879991308) (lf 3424537) (lf 3424537))) (node (node (lf 6375858207) (lf 9150666003643397701648) (lf 1098987168515063878) (lf 6375858207)) (node (lf 1736904) (lf 819750798149206062) (lf 1736904) (lf 1736904)) (node (lf 893033) (lf 1157562554194542628) (lf 893033) (lf 893033)) (node (lf 3195219) (lf 738668407570071566) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1122313) (lf 810737553325326360) (lf 1107966880112754708) (lf 1122313)) (node (lf 3154436111) (lf 8043555121041219354652) (lf 3154436111) (lf 3154436111)) (node (lf 131405532717255) (lf 9298239979323086733370) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528440148023) (lf 141303216980076) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 96216999387275) (lf 963864889196724268) (lf 9076707901557701165092) (lf 96216999387275)) (node (lf 31339772796967) (lf 6715425577628246376478) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443449557) (lf 141296371286024) (lf 16443449557) (lf 16443449557)) (node (lf 115457138711701987074490430) (lf 891787497707978760) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 954862087519273109) (lf 1117010366271782998) (lf 108858899480626) (lf 954862087519273109)) (node (lf 12685107357) (lf 819747499614322728) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 1098966829294845966) (lf 6241869901) (lf 6241869901)) (node (lf 3326247) (lf 738667307253137420) (lf 3326247) (lf 3326247))) (node (node (lf 1351717) (lf 7526983234382605828120) (lf 1098989367538319434) (lf 1351717)) (node (lf 963883583378350214) (lf 8043708253324154880046) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 66528037642281) (lf 141303619682342) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211631) (lf 1098956382188912654) (lf 3211631) (lf 3211631)))) (node (node (node (lf 110512261111943) (lf 783715955829489692) (lf 909808495569223700) (lf 110512261111943)) (node (lf 3288719401) (lf 8855274910680699322396) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 9298140910026889052236) (lf 5436465229) (lf 5436465229)) (node (lf 113643749955258445950812216) (lf 5239505895649074839560) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7600842271574581174410) (lf 95668451393582) (lf 9003083054849314373668) (lf 7600842271574581174410)) (node (lf 16510337207) (lf 7896044219945569435678) (lf 16510337207) (lf 16510337207)) (node (lf 122609976631495) (lf 725157614727577612) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293443) (lf 1125974681821003784) (lf 3293443) (lf 3293443))) (node (node (lf 828750302635262088) (lf 702640715162943504) (lf 1126015363751493682) (lf 828750302635262088)) (node (lf 8523341871) (lf 783720901618548780) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 909815645347594260) (lf 8523603999) (lf 8523603999)) (node (lf 3309875) (lf 1098955282677284876) (lf 3309875) (lf 3309875))) (node (node (lf 30239724216359) (lf 8043537104443686584344) (lf 130849266565224) (lf 30239724216359)) (node (lf 972891882211819656) (lf 1135002772065714222) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1957999) (lf 134149076582450) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 8781541969884674048014) (lf 3408249) (lf 3408249)))) (node (node (node (lf 42332338626565) (lf 900809546275553310) (lf 90163309232164) (lf 42332338626565)) (node (lf 11879653521) (lf 9150566931048665137180) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 9150566962934502342742) (lf 16174948553) (lf 16174948553)) (node (lf 1702429936701104186) (lf 639585916427550728) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 7674566190327676371080) (lf 981884785264377910) (lf 1071965570347876390) (lf 7674566190327676371080)) (node (lf 12416622745) (lf 7896134291938117009438) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 141296640262156) (lf 5973385241) (lf 5973385241)) (node (lf 3211535) (lf 945830695786921992) (lf 3211535) (lf 3211535))) (node (node (lf 4093878285) (lf 6715398548333900709904) (lf 7748542346939895201862) (lf 4093878285)) (node (lf 1564833) (lf 918828890439909420) (lf 1564833) (lf 1564833)) (node (lf 1827025) (lf 141298250334244) (lf 1827025) (lf 1827025)) (node (lf 3342663) (lf 1071933684510949388) (lf 3342663) (lf 3342663))) (node (node (lf 101716168319113) (lf 7600896311467144855576) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053962173398221003) (lf 8855337975369133785142) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1076488969238724782) (lf 1157559257941311558) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3473789) (lf 1071934784022577166) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p37305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1140218047032608a45a0832b044e06cc00a801325f60abc0ea930907021acc4f086c50a9e061439a86ed10021a9c2d286a493c3278497c8b46a6134c1c0d083971362161c97b5307836a06e44d85305a29a16948a84b41a60a2d041bd838d054e068409b830315214c1618c92f506f64bec0ea8a9325f226c2981c36306312d0697d81d513ae4be45a052fb826e4bec09e4ab395664be44da5301a1ce169486e506b800241f483584d302a2124c94ad2950e294bfe3e18748a5fb42f42d290b8a5f7144c97b523987d248e410a52f98372145c0b252f78372059297ac1b506ce06823f9c69d0fe54bce94a8736a5e31e2c3d047f382ee1a0439587af0fe54bbe9738778a5db16b42ce52eb817a4ba639c92e78fb21c02972c5c9080d133626684c90af54b8e2d5859ca5c31ddc36a878907d14b7e2d586569aaf041c6ab52dd8b5a433a96dc6c30aba1afa96cc6c30d7d4b5e362854f06ee06143b5923f8ff61cba6abc4bb094533d60bb87290dba1e341f647ef8fb21fba2bad23907d50b3e03a84190145078e0f18045047e0004160cd830425078e0228043032608fc0f182cf05820b240bc80e903660054009801704320cd42ba81850e5e1ccc37386eb0ed61d4c1bb822519ea16940728015002e02840068d569bbf4b1c6c1d23f0e89355e6c18ddf1aae4b4e15781dc8aeb064c0218001008a08fc0f182c905820b3c19a8017002a004c0d980e9043205e407285750a8615341bb876b0dce1d3c11281e70e6e1b543c483eb0b4a167c9698f6aa5ab16bc32952d38142002c03a9095208a454415784c302794b463b187650dce1ba43b5873106ee15d40c241e38002078c0a792cf8e761c5e3e18716a59b1b3c3658c790bc631ca965c581072a0e040d2529d8a4e4a72964c7af0ef94b1e11f8216a58b0064961d2870006491439352c1802200dc10452a18d9e1b3495052bf8efe085c372c6e50e994af63a592bb80064ae637086dea56f0fb491c8216a55348bc1d552a78dca1cfa944c73f075e4986372877ea423484494486150b56498237fc7ed0dfd4a2690885c50d9e1b2c94492a70bea17ec2c985ad046e1a4418592a9006a496c16592b39c8a4aae2cf8e38a4b7496c0f552a7870248442e286cb07124a9c18c8694a54f107c9448381071e0b5c908851b254e14c421f83ef255200d49558e2b25664ad636a8777255d4ace3cf84912563129c1d052ab806a171436786cb05964aac36a8759051a0c2c34885930bee08dc0f5873d0dc21df4957c3ab255b0f1c1ce52ab806a1cdc3bb81e9075e0eac26792a51c3d4aa66fb859f1be54a9e1c092110b8a1b2c2c083890a6a186493752a58d9e1b342e085c318254a2690885c525114a8e94b83aea54317042e18c84a53f135c1d7529d899e4a6e1d7929989264a5e3bb92958fda1e7a3c5c7d90f154a4e165828ca523069456b528f8cb638ca944d2650c224a22946c41907414a269448de0a51705ec00c808ca51316946eb47118fd61c42943c17b02e94a16164828ca5070b2c267926ca503187c30e927f851649ac248527d8f5e1e9293dc7c30f45484690892778c2249dc72092798b3e38d293bc5a10b4a38ba93ac03503d149ce1208212a4e30f541e05211a42249963659264a4df0c64348526d89260a34935c7a50f5e1d7a934c4c70c99499e016824903d549969138690a4c71fb43ac52618d9a0e3c1c082d50c9d497e24c8010824305ec00c8120a4bb07a492dc7370daa1d6414652598b3e34ca92bc1eb24ab480c3ac5253805a00d46935251806207a2926c1072499493e14e828a8df31fac37c524d897604f2925c7c30eb949261f5924780061e2c922c7d90dad016602c8102a48703d401b924180e6037291fd20303cd48f63208bdca47718fc63b522b80e648aa916c5a11c812d7636786cb245a2d7291cc74b246f1ebc3c7522b8076004290ec0f507bd484636585970b92489c349922b0b0214d428d8381072609442cb8591242238fc120923707da1e3c370874b243a0c446eb52378d9e0e3c1c084231bee488c72282dd05a62e6c2f08b9ea46b108c919c3ed24630ebc917d2150f11484691585810a6a0e041c982510b2e1b3436592110b4a48a472552238d9a138c326522180e603d406e52118b0214d428d85970b221b343658241245e1b5439b87770f7e488c3279221246248a49085231806a108c0f585ed0bd60ebc30086411c714886366864f0b0214d4365923109324882918c5810a6a1b34327851b0d9648c424a92218c5e1b3c91085a51c6a378430082d306222fd2918c241245e1b5439b84a1246200840f584b905a64882918d22f0daa1efc36583c3078a107c1f685eb0f1e1b843a58213245a174c1cc8bbaa447090491786d50e6e0af4911522f8e8a1e2410983eb245b1b3c36585d50bba2f5a915c5810a6a165c70786cd0d96169470b9229897218ba5aecb5d0ba22d6a913c38107120c62912c2d3244700c40f552219c8a169472b520da41a392a908d2111bfd487e03980370021364610f8d90a43b480471f521b80e6004290cc59f0b4e361a90bc74b042d48563f68776a4271f643a352118b4a37da907c221081e2de2906c5a51c7d482e2ea85dd191d48261209201240f07ac902c74524071fb439b52018482085a8ffc3ad078e0e7a8fec03503d547ee1c9838f0405) (ReplayFast.packedGroup 6 0x26ea0ebc1e30326011c021804501d606cc05580150026005c01f8625095e0dec1c1838b071e4c6439881d7136226f417e89b7066205e49978f2883af003c1c5838305fe0c0c34281d71e7d1cc60bc873113620bf409b8f288e630e3c1c6838b070605e417f8303060e21cc5498a9d151a145c0b0813d0d0a075c2618f4f0c3e1acc54f468583b608aa257c62503c6064c0238043008a03a407581b3002a004c00b803f13ae1a141bc837d07024c6c83589b1137a4c444d99333066a4cec99a89c3074215240c287310e661ba437587ab0ea6089499c861b095e4cf62438108a66b0de499a82b4a6770cd409689c30a92061439986eb0ea6089410582af07424ce623c86b30c1a272499bc5d313994cbe09f932b8732130c4df854d030a1ccc375879508261acc4e685d113924c7e23f860ca63700fc00b8013002a06cc07580e9008a010c02381e30c4a275c342838106f205e40c98a07106e26f499789b326560cd498f8ce5056a186c99a89c30a924c6a99ac9b3073218b44df89cd0bba3cd298fc179106e4cac09c931f13660abc19a8399137e15340c287330dd61d4c11285dd26414cbe01f804313ae005c0098015036603ac02280470c4a078c342931186fa0de41184685832602ac342906b13624c44996838526660cec4dd8311265e3caa999c20b2663003c0ee5311a0d626f40bc9329136e0cc4988933106962734362854f030a1cd437688010d4a186c311861f1386272c2878672a6634ca498889b704f20e5c2c48ce3027e130c3598d0b0ce6273430f89caa62326dc36586cd19ce27344e5813f0c3e130c686506b837241aa342c1790d0a20dc4d8931126563ca4997d32d06760aac99789baa65b4cb46a9532f86223d02996c3111ea94cae09b81dd1e4d4ca613c834303aa4c8e6768ceb072d4c4698481371e560c444f0530984f20d0c4f2c1d504551a160bc92f713ca13cc28985170a3214345528aef15da2bcc19a85490d8e061439787310dce1ba43d987ab099a12aa312c193008e010c02280e9036602ac00a8013002e00fc312868526114b4619892d0a61303940bc800b014602840d980ab13ae4c241bf906b136226f41c0837926220424243932703aa4c8c4db532786fa4c961bc822ca6470cc41cc89c30a92061439886e90f5612bc30d862326431acc4e6531186fa05e4988506b82be4bdc83581250a2e0cc45614d9d9b3a367c1cb531d83724bdc2c38396a61305e44f0832b20d626c44de930904f24c46988931383aa082a988c399027d41ae0dc815f25ee049409385170a322b0c5768af305da15243108b41830a0a9439887658fc61d924f5c6150b3927960dc8b4102bd275e05581b513ca0682312c1930086011407481b30156005400980170c4a1a16170837b07064c6418c89df06564bec4d882fd05ee26dc96889b88c4b275c2cd81e302f2064c0238043008a03a40d980e5015600540098017007e4c441bc8a0713ca26c44de86250d0a27ac0ee82b5262e183c308861302da41aa342c379203a0ac418889b70d0a26ea4f5c1d5136e1a1498989ba8d0b0cc41bc834f06420d8c34289b9139a0b8c96b49e593ca05b44f5531182f24c6450389b1137a1894984930b203a40bc30a82d9205a0b344dc530993c209e4988822906224072312c139026e1894983839901514c1e0ea83430565281e97b89ff8a2627fa4ebc1790326010c02280e9036602ac00a8013002e275c503837b07064c6418c89df25f626c417e82f7026e26dc4dc828520394bee19582e105fe0c0c17c8a8d151e4b46142835125a20a8a503c9d703c6005400b901b13ae05e40c980470086011407280ab007e4bec05480a100ea281c1bc932102f24bdc28993070279281e0bc931926124c640bc92f70a26145c09e8a0702da354c19d8ad8a5f702ac97d837906fa0dfc98e9321827204dc98fc4c305654c7697b857d0a2e068c1058a92a5f74c645a089b104f2082a5a0c1b925ee161c2898517027a2a4c1a18279072d278698c8d53067a27824ebc1e302f2064c0238043008a02ac00a8013007e275c97d837b07064c6418c89df16824c4a97dc17901ca028403a80a9037a064c0d980ab25f64c3c985837906fa0e0498b832b02da27ac4de81dd056a186c23c83990c1a270c4e485490d924c6e0c287310e6a1ba437687ab100212c435284fd139a18a44e5531786fa4c3c0c989e5041226c2985d31326154c3e0dc815ea6174c640de930b070e057c4dd833b03b94bee0bc819301564bec98b816d261e27ac9848a0782664bdc28684a10afa145c29a8af093d70dfc05581a306da15f42b2856b25ee27ac0598a06a61f4c3c98cc1b503414c5e97d82ab032602ac6a989e5261f4bec983930982720e644de530782664be697b89ff8a2e0e7a4f2c37f0156068c1b3836d0afa15ac97b89ff016627926a9c3191aa606844f0c9bb25f22b624ebc1e30326010c02280ab002a08a44f089d706f60e3418c81a12626277e54883031375275e4f082270452064c0218045015600fc98781d5260e4c240af89b103460d9c2b289d702da277a987c1bd261e076a98ac5910d314c4e1889030a6230c446aa8d59072d4c3e113930d807e0822985c3191aa606840af89ba9aa706d40dc89ba968f35446a9839693c305e44f08b41837a0a9c09b830303b527860bc803f0156)) (q (ReplayFast.packedGroup 6 0x154c2bd4ac382561db2094c12903090b462c082d095670e042c081a6954b141c1cf4a9f8af61aec54ec8050f612a6609a818a952b1d8c1524a91867e274a547c7150a692a361c5837b049d286605980b11369281e308859c93c309c411849df8eee0eb24edc50f0989275e11f8dde895f11cc2b184af0b1e0fbc28783a0939b340c2d28d0a93971b3c98f49c38b02160c1cb49bf9ad616946b8460d8d9e18324dccd4f1a960e5a4d9c3ef08a526c64e080af13cd201e2be83de8f731dac1bb47258c0217aa257c473095e163a38ac49f0942186429c46d587de107232ac80706ed19460de8200834706d40d144af87a6114a1a8c3b500210b4622984590b8e17da121c6510b2619520f1c2c9207d075e30a864c83430c4c146415f8de21ef20a8d2630e2904ae37487e0825315ec39787fb0f6503ae3fd874e81d3011c021804501d203ac0d980ab0326075c094837b07060e3498c81a1134e062c0d980eb01d2011402180470326075c09480ab06f64c640d089b1060a272c0008017002a0bf44db82f713721b1c0f181710e4a1b5438a815109ee0e3c1c182e10256057c30d861f2641078e1a881e2825706cc07580e9008a010c023819303ae04a4055837b263206844d8830513960bf44db89bd134e0e341c182e1002a00fc000832f064e26cc0b887970e4a26fc0c686d501261c540a884f70256270c3108545048504ae41b838b06f602ac287812b0022093c25789b483430e341c182e1002a005c01f800105fe0c0c17c830714322a4c5478a8d153a145c0b081311532188427e815f065e0c9c54481710f2e1c9454a86d50a8a1c54121815082bf1b1c15287630dce1dac3ef837705a2197a094c193008600fc00b8015036603ac0748045008e075c0af81a1136204a41be82088f2f06dc04f818c8eab1fec3d447518dda1ee42bd44af8166270423983b507bd04a60c98043007e005c00a81b301d603a4022804703ae057c0d089a7036e12bc1a2812903151abe19b87548253064c021803f002e004c00a81b301d603a4022804703ae057c0d089a7095e0d140db89bd136220dc0558129026a270c3cb89b30ea20e5c140827313922acc05989c1139a1abc4df89d703191abe2a285d50d5d275e239809500220ed41ef84190afa114a01ec3b50079273601f8043008e01144d889a7068a005c00981350f2e26cc1948d528ea31b2c36686cf139a272c4e48547066e187427e85d3096208943d587e30ea11e5e994809f074112be01f8017002a06cc07580e9008a010c023819303ae057c0d089b1106e269c257879713a706dc0c544af8326010c01f8017002a06cc07580e9008a011c0eb815f034226c441b89a7095e1e5e1c2834903ba082a3aac54b0bba1abe11284130eaa1eec3cb44af836603a4021819303ae00fc00b801501d60114023815f034226dc25789a7036e26f44d880e5072e09e414082731366272455980b31382274c0c681b70d5d274e364832f000215442b389cf138a0d7c2f189d3029e1c5436a8725041a05c24e9c2e30c820ddc96c88078ed2201640388048d5f11cc4db858f09e6142428a850f138a272c09d89c305da002c08386210486029429e89c70c4b0fbc29a44af802a005c00086c10d961b344e789cd13960ccc30f82ed054a1d8c373876b06ee0d5c1ad8171029e1c94155c7ed0e29068601f8017002a06cc07580e9008a010c023819303ae057c05581b50342068c1b6856b0556274c05989da85570df498642a3a196149486041e3864e0b8c142837705560a8a0afc0ab0372057c97b84f30afa161c28985170a3214340d18a9315de2bb45798a250d8e04bc561862105da078c12185450a8e2bac57a834d072e06341a7809f154a0cbc152837705571d8c3fd876a84871b1c25887a90dce1ecc3ef857b09aa197a0f1c27904e62a94559832f054a1d8c373876b04860dda0ebc1930086011407481b301560054009801703ae19d40f182e106f60e0c98c82ab13620bf417b89b713724b4418e89de85570e0c1bd830325f60c7454841e383ae19d40f18193008e010c02280e901d606cc05580150026005c01f89d7140e26c431282ab1e4e12bc18b832113751a1628a8670895f20dc257906b03b912be19e84ae855726f400a8013002e00fc155837d04161a141c0837d06f219d40bc81d513664cec35781388d0b19d40bc86af027d0aae0098017007e1a14996833b055626ec18a8f408d0b05e40098017007e04dc09f8107094e1a147a08f47062a149c248875382ee1cc63d087278fb21c9a342d331062e2782312c03f0086064c0238013002a03ac02281d7140e078c31280e50366064c4eb8a07136226f43428317262d1a161c0837d06f21a14398820a8d5f0e041be837909864cac357833913991cc60bc81d5014226cc0058335265604e2342c1790d09189601f804313ae011c4de8045136219d40bc80e50156005400b86250ea62a7c8358730953f2a7c835c33b095d2a7e33a817920d604e49468107153d41ae0bc83990976028c03a8a9f863e14ec4dd816d138d1d4e4de89b102f2075405480a100164c2c1cc81388c4b010c02389bd008a26c433a80e5002a005c01f86250d0a1cc41c2820a8e63352c6a7839704f20a044d989c9204e1ac499b4685826e04fc00583990145189641b867503ba08a418f84af862e) (q (ReplayFast.packedGroup 6 0x316c15d810b026a04cc5368a03035e153c19c81850a0a0bcc0ae89918e5e1fec38e47cd8dd61f3a3e5c6750d9631ac2c0838907020c7c29c8c230cf631823c1c393071208b23c0c1790432174c04080a91a091d06331819f879e1f943e8878283330e4c1c792c0813f1b3c36686cb0d82306c60a8c190e82300c23585010b7a027c5b382690ba6181c3e686e90f020f3c0cf807b033227f43a08c030b160e541c9803f009e04144c8419f8d9e30543a08c0308d61b3460c85bd0d96306c04f8b670ba61b0413486070f9e1bac3db876f0f961b9c3a78af31c82187c5f18337033227f417981b1153a14041c78389044a06fc15d8135033e295a04fc6cf182a1b3460c8741180616f43658c1b26161b3460c819913fa0bcc0d88741180614043678c1508d6279454a809f013a295c4c8826f26121c2c375876f0f6e067a54ac9e50d9a30643658c1b152a187c5f1819913fa0bcc3678c150e82300c2de850108d60e4c1c48235037e07541e78b3f0f0e09b40fd87438de21d0a54ac6cd183206644fe82f315e61b3c60a8741180616f4280846b0d96306c3608e410cc617443f28c050dd61e0c1e789e5833227f43a08c03007e013c914899083332a743678c150d9a30643a08c030b7a14043658c1b0d820e4c1c489e51816377c085813302622f8c52b833305da198c0cc87df046a1b9c0df8a9498172a743668c190d96306c30f8be30266377a4f2c6cf182a1b3460c8741180616f436589e51835066603d86cf182a1b3460c8741180616f428086cb18361b0493181990ba2264404e8c0495e71b3c60a86cb18361b3460c8741180616f471785d1180a174c5b3861b153a14042c38395071e130c579807b013a027c4c88a5703320bcc0b189fc95e71b3c60a86cd18321d0460185bd1ad20e541c48cff031e05ec52b4a9d8e820e7a4f2cb670ba638ba3d4c5e51c7d1d063678c150d96306c3d48c050ba21d0401f86cd18320e4c1c78e2f0b7e082459f47a987321b3c60a86cd1832279459f85bf05e21d0401f86cb18361b042c38395071e302c30e84fd0a8e198c3ef86e70f522a742e98b672452264402689fd02ce042c2584a9d8d9a30643678c1513ca2cfc2df8e2e83331b2c60d854f0d9e3054237826f03661b3460c86c1072a198c3f086e90e121ed4077857b033202ac5598ad693cb1d0401f8393071e08223a0c6cd18321b3c60a86cb18360e4c1c787410b7e2cfc4f28ccd0416174c2e88b67180a07541cc8be30c6e187c66a49e58d9e30543668c190e8216fc59f86cb18364c44033806513fa26440d8846f13ca30142a585d1153a01ec07987070dce1e4c2094a9d8d9e30543658c1b0ba20e541c48d0501062bca4f2c6cf182a1b3460c87410b7e2cfc032899100ce27f498b9311072a0e24948839913ca2a745b3808115e52a763678c150d9a30642df8b3f0d960e4c1c48235153a075431b49e58d96306c3668c19181618743678c1507260e246828d0d0ba618dc4f28b66a5231b3c60a846f0d9a306428281b1072a0e2403d80f30e121c2c37486eb0e3e1dbc3db815d0216067c0c58a56833f1b2c60d86c10b020e541c0854f067215ec1bb819f25211d0698d930d0e814c6e3668c190b0e0e3c179931725ee27f23a0cccb0d9a306460584fd0d96306c30e86c10cc61f9437587410fc21ba438486cf182a38bc2e88c050ba62d9c1c9838926224c2411a81bf1c6a07ec31b81d5167d4c2603d809d132206cc984531785e20bcc59f806713f94c46136826f167e01944c8530d8d9e30543658c1b07324c2e60285d11c5d4c2623780f2a5f709bc2378606a5a30ccc35452638672153c33186a90fbe49863fd87f8a453162c1ca8393013a04126ffc61324512a763658c1b0d9a3064605861d0d9e30542de8c030b7e2cfc03383d5153a4c2409d8dfe9aef35dc32d8d689bc339641898de08bfb341410e8d8c8bf717f42c885fa9bff0e241ca818f14ae34340bd8d729bbf161c1ca838f02c52a766868d0b14ae05ec6b981071539342e1ca838903192bce0c68a56953b389c2c385811bfe13a42688c108fd738fc1208db68d7f0c4c93640c39c1e38fc06185811c421fac54e86be95d7124c3d1c0030f461f0c36d4a9d8d9e1b2c2c085c50bea164c29a868e8fd71b3c365851b0a4639242e285f50b261a3a3bec5ab0be91afe72485330d7d1b662d683c48d7f19d465186cf0d9a1b041c48381063e0c5c10b8c3d187230dc60e87470e921574230854b0db21b743d08729092605dc31d8aeb06c22a7435f46f5a4261e82370c7eb0de9030e06185ad1a1637da061c6cf0d9a0e4c1c78389070217d42fe859715e600846a58df7084a34dc01b80c31b6e333498e8ddf1c8a193432784c7057a07ac39e86e10efa41ae95683ac9bbf161c2c0838f070218e426b82d309de0b744fb81eb131e013c39fc73f1aa749841d64d4b87260e0401d824e95e71b3c2fa85fd0b3217142cb8581072a0e046858df7078a488c6a5801115e634dc0d48e490b020e241c0831f0a7214a418b819315c1352e7228e49071e0e241c0849b0636375c16c8311059a14a45f94d0b806636dc6eb831115eb0b2492d4af39c9216041ca839307120e0403980bf1a0a08c40c6831f0a7214a418b8a5d132a02045b64aef8a461242576c367034d2bae36384f70ab215ea2a9c6c709ee) (ReplayFast.packedGroup 6 0x161c1c4831d0cea14c4084810b08d231ec096812717d2284c30f82ed0a0a05143528c870ff213ac37386390fbe197a234c6cb0d9e326c19c854f0d9a3264360861d09fa1a943fe86e90f5612c21a8c3890702172418f40c58d9e0e042c08395034a2c5c0c9812307260e3c1c4846906a20cdc20180c51342020c6708037263a32bc1008c4f14250d461f086cf07de0d4463a4469832605e40918587071e11a4670817b1a2e13dc97b835914ae350227bc0210d9e162c1c98395024604044d0819319c201f400186db0dba1d740bd8d17000e05a40bc8a13026e050c14782871a4511a61c9838f07120e0401b803b263a1bb2215c6490b390d4601086cf070216041ca81a5162e065c0c981230b160e4c1c7838908d21fdc3fc86f30dce1e643d9842b006e041498e82011342284c1a88b4e88571b2c3678c9b0a9e06bc09186cd19321b042c58395072604046708d1b1342006c23180030af610ac37184f70a02354a234c6cf02461b2c64d86cd19320e4c1c48b4b046a2e3c234876b17d2187c6ca82231a1911a619c854f0d82160430d8ac308d12d2e36586cf19360ce42a786cd19321b041c7838916961aa45f4861b056532960448d0498c3042c08881631425313e0268b4e983335dc6b94bd982d632424c8c1b113212bf604e83a095871b343658dfe8e3f1f8c38f476d8eda0dda501c3951831048e09186cf14261b3c2c08395071e0e040d282d5162e050c04f476b871e0e24159472f95860dda168c6cf0b160b442fd4351940601342c5858707be001c00286cf129216041ca838106a200ec63a8cb3035202c458b470783620574079871f0fc61c22376c58b0b0e0e4c1c7820907be280a1acc6cb0d9e326c3668c990c3a187c63d813317d104961238dbc82470e4c1c7838907024c7403d86cf12921b3464c83590246004402d805d259600dc5a4874f162d048e1ca838f0b0e058c08586cb0d9e326c3668c990d8216041c08107024e049409181a518f62fa431b8a85162e151c30e8333194a318439a816b0dda324440084698a6e19d43524359872a0e3c2c3816302161b2c3678c9b0d9a32642c0838100e606a458b8359150a04c457e8095012631ec19b8b8f0c3a17747204359835a01ec36586cf19361b3464c86c10712153c19c8c610e5e1b9c3b58469171e1c1c5a782f104ca0ddc1ac8355013e4c0c62047078d9e019c0308c4f1342099c66644698d961b3c64d854f035a01ec630872f0dce1c1c039803f07260e04047809713420cdc23480f304c2093c5ec4ccd8d9e11b40d787070b0e0e3c079803f009e4bdc5094ca38f761c8a54ec5c1153931a6096801098cb37cc70584231c65318619c818498b7041c2504b4b8c3e4b425a4c6cf169216f45a54b498d9e2d246274c4987260e3c98947638b7e1d8a611c57b01de1bac3db40c58b160e541c980c5020130660398ab28dd71bac3854c158b0e160408384e8932305744c881848faf1fb43eb4c0b8d9a1b2c307864d0c9e18c426382bd051e3016247926b0511300e166809e97cf00d45f1c1e916ff1cec925828894db37dc71084cf1c89266636786cb133229b464d4b678a461afa5a5c5c3169d076e0de81da969316fc5a44afd8d9a1b2c098812f0c6d2a760288cca9533013c6654a95826a18ba536c5d51725295e0048007055e04dc02d81da93331b3c4cc4a038d9e1b3464c8a13169e313c2e18053199527966f382c91b8926662e885dd171d1f2e26183a08de31bc43874763809a332a3a7c1931a650cde3a78783066d1a8e085818a866f1d3c3668c690d9631ac3678c65072a0e4c1c7838916fe174c71785bd0b7e31245a5820b007e01944cc878114da06343678c65133211bc3658c6b16fe174c651833704d21d3c360807b014a279407980750e0e1f2c37387f90d451d3e3668c690d9e31943a78b4b0b7e2a523a7c39d153a01ec0df86cb18d61b3c6328763007e01944cc81b304de11bc07987070dce1d3c5018be703aa2dfc2e983370449280e3b18067140601944cc86cd18d21b2c635861f14ad1d8e54e86cd18d21b2c635839507121d8c30f861d17ce316c0ea8a9915e7162c1ca83930152029c03981028ec72a7403d81bf0d9a31a43658c6b0b16161c1ca8393071e1d8c4cc810300e62bf453680a70a9e0ce40ea8be705da2d04085810f15e52d060d78b4095fb0e5454e892b0d9631ac3678c65071202645bf85d31c822bf40ee4763953a1b2c63586cf18ca0e541c480e50ec607545bf80a90ba6390457ec2af03151d8e3678c6508de09bc0d98a9d00f606fc3668c690d9631ac3608587072a0e3c5f3833305da295c501816702161d8a52bc39507122bf4085810f14ad2bf63668c6905da1b2c63583330d9e3194237826f03662a7403d81bf0d821d8e2c0839507020a943b186e70e0e1dac07783770156066c0d48afc953b0e4c1c4823115392cfe1c9838f00be082254ecb670d9a31a43678c65153a16f462485bf16962cfc4cc892b0d9631ac1ca838916fe174c6828e41010229b4969818e96cf1b3463486cf18ca2a742de8c490b7e2d2c59f89990d9631ac1ca83890c3e18745f38c5b03aa2dfc3c08a6d026a063a59fc58b072a0e4c032810495e7059c5014a9d8d9e319454ac6cb18d6172c7174a57831629b24f2c6cd18d21b2c635838f0712186c30f861d17ce)))) (q (q (ReplayFast.packedGroup 6 0xe0402f805d03522d4c50b8b1b0b7e0bc428286050f9e1f443f286610c7219723f0c6cb18f21b3c5ef85fb016634f23b1c6cb18f21d8c02c89a5072a161c2c0838f070205940d48a17163602c4659804d167e2d4a3b1c763018a11843658059134a09bc0d986cd193a1b041ca8581070200fc02f81a916a62c6c2df80b10c0a03c43efc7d30f271eec3864059872a162c1c980588ec71b2c06283930702177c2f2874f84ae2f7a3a0c58b0b020ed422c470984de11bc077465d828a14862778c8a89ab183c326412392fa0e541c4818b024513366f984d11c3d048e4be86cb0d9a327406283950b160e4c0918ddf142e133429084d518a6041459f89a50c6f1d8c5a944cd8d961b3464e8123150e03141ca8581070200dc0d48b1b099a314c2de874e89ab1b2c4be81231bbe285c0028a87072a162c2c383930a42314c1ef84d50076040c05145218d9625f46ef8a170d9a3274179861b018a1b042de874102b235a2208c74f1635048e365863717d625f430d86cd193a031436083950b0e0e3c561812318a6104401f874105e6058c50b4411818a1b2c3668c9d0b7a387c1ca858b0b0e16041c9838f02ce332c50b8053009e2d4c4d28c49020a2bcc20c8e0b0a6a149464a412395861b2c31b8beb150e06bc4be861b0d9a327406286c1072a162c2c38581071e13340b383df142e048c179850500f613546358af308ce15346248b530b7e387c33187df0fc21fec3f187930f6a10442bd83e10a4214d464a44d5958625f436686cb0b020e6420c8c7d0c5e04443088d651af6358429985231929133636586cd193a133417882f316a6019c50b44cd87aa00fc561897d0c361b2c3668c9d018a1b042c385810cba285c28284cd0b7e2d4c03289a504de11bc384865f0c72139c64584d518d60e6463e81111aca29046ae44d5835e153404180f30e1e1dd43de84d50af51c26062846f04de1b2c3668c9d0a0a06bc3f087e70fc61eec384872301e60574041811118d60e6463e44cd8d961b3464e865d142e14141ea8ac3035e25f430d80c50d82161c2c08d691c3e198c08887e118fa1f8c1cc87b518d6119c2a684cd09d2322a32ec3d5007e2b0c0d7861b0d961b3464e80c50d82018c03389a516a609bc23785bf1c3e37cc5208e390cba183c3f0862f0fc60e643848c6b010603ca520c6cb0b0e160431c84cf09ce322a31bc6cb150e25f430d86cd193a031436083950b0e0e3c14782ed1482285c0b3803f0e8218dc629474188d616f428087408c6f25f41ca838f0b0e059c36586cd0c6e2a1c1cc806300ce31ac4d281db01061e0c054835094831b34365897d193a031408785b31ad128de70f8a1389a2322a4bec4c30d9a1b2c31785810c26183c3658395070225f40d28b1a93432d4c54e8c529313087c6c3497d8d96161c2c0838f070213ac16c8c8b029a027a1a8c351066d257e06286cb0ba6020454347fd87aa0e7239ac7bb0e691fe6307859c8fef0f540374123a44e048a3d5c5ad1b7a36cc3008db68f331bb45418a6502de28da376c6ed15d205ac61e46e7818a1b2c5438a8314ca19ec2e88e48885733fc0bd8d688247048c36686cb0b0210ac373853707f2184c48d925f0c5d1b9e21581230d9a1b2c2c086110d2216642e4862f24be14d2215c42b0d961844349442b87f20e241ca818d085630f42c08395070205ac0d28ae887f30c5c1fc442b8d962a1c5418a650cf60fe61888de882470e4c1c4823107f20e241ca818d0246164403b858b072a0e4c20e84f7020a0304938412380ee048c1c48395031a162c20e833709ee26643cc80c1017e292c06286e71c7e179453943f987120e540c6858b07260e0408086e9085613dc1fb83f307f21b9c12a87ab07120e540c680c50d961fdc54385d314811fde1ca8ab30b160e4c08080c50d961fdc2e989a517be31e404080b319c11fde556816b17151eae1c9838104aa162c1ca81011a0a34dc71f82471312292c0408b5e89ef0cdc4cc84f68857162c1c9839502020e240c6841d066e1f2c4cc87991a0a10ac4af47999a0a05ec6b646f387aa01b2376c16d02d22c4a374c393071208c2346c68d14951b9e36786dd8b5a17d2346cbd302da2eba325c317175d13de1c983891a0a08c4234c42b12be02244be442b8106021452043599b6638e41658dd48247162c20e87ca818b1b3c1ca8389024603140c68a8486a3266468240c58d9e0d4463d80c50d9e161c2c08395071e0e040d28b1702d205ac6208c910a7214d4346842b142612ec0b14351818a1b2c3678c9b0672153c3668c990d82161c2c08395071e0e0430e84fd034a2c5c0b58c910a7214d433a84870d4a1ff437487ab18c212b2096c38f07020b52062c6cf0b020e541c081a5162e2f6436783810b020e540d28b17071205a462080c518f60d44509811102590d4636780c518f60e042c08395034a2c5c0b48c410b0e0e3c1c48163021604b62348675063d031636783810b020e540d28b1702d231041a88587071e10ac50981630d9e0e042c08395034a2c5c0b48c4106a210ac509819306b2031403b83f70f963502062c12d0d9e0e042c08395034a2c5c0b48c4106a22524062801088571b3c1c08581072a069458b89490b0e05140a18c87013e1254275864b085504b636783810b020e540d28b1702d231043658c9b0672153c3668c990d82) (ReplayFast.packedGroup 6 0xc7c29c8d470f9e0c5c2948c24934b15d410a49a187c2160429c83eb07d225f44c8c9911337179c2f280c493231b3c34685e1175205b4524497d8a52394a4afc3171ca525361f0839307121d043fdc07304611f961ef839c8fc7382c3f0c59f1c1d1f3e1c983811a7a351c21185291a4e16bc12b8d450d6a03142f28bd28ec7344c2c5841d1c92103c3b147bb8d9e2c0c58085e315691e1633b8c588ed7317c62e85d316f11d8e19b86cf0d96315c3a7c5e116ee174c62c409194061b3c3658bc1160231cc057899b0122023c62b85dd17011d062c585810e7e16b42294701832600ac05e8003248a1c0239fc6cf07260e0412785fa8e4706bc08882ef02b91c86027826701021c1a387c27b02011c362f583e9246e1f12385cb9d247a2f2a353d20504211a8e23889b28cbb11e42c746058d92181231bc4810201154e1318602831f06dc0c7452186721a9a215c2f903150f3e2bf841c879b14242b384730b1d0f2e27d83ca86a306cc041854d030906a60d78335010206120cfc29d0542410a0cdc0750801062e2868162830738cc1208db282cb162c1c983890462107427b41238e7e07a202bc05701561b2c3668c9d018a0e542c58587071206a40918c7d09fa05942de85bf18a62d4c1ef806500ce00fc0cf89a5142e06cc23780f105e61c2c3e8872102ba042c088818b150d048e1a881a900ae1b2c4a683cd0246060c6b48011006e377c0cd8cca830706a41e68df30d96161c2c084bb1c3e13a450941239be61b2c0918d69020e305451b4123824638d4365838f0712042c0c143cd86a206a402b80ab02461b2c3668c9d129a03142c585870b7a16fc6298b5307be0e6402f8065007e067c0338c6b0022269450b846703660bcc28280f10e1e1c2c3ba87d10f7a1c840ae810b098a125c24c8c8b192a14fc2a943518352015c05586cb0d9a327406283950b16161c1c48073031a2a1c0d781650b7a16fc6298b5307be019401f819f00ce269450b846f05e61414078870b0fa21c840ae8111021e148463e8beb0732075427b41a98352031436586cd193a314c2de816483531b2c3668c9d018a0e4c1c783d502ca16fc1048b528337056450b4183856a375414f8bea82cb1b2c1c483811baa0c641888c4680b716bc0cd405780ae1b2c3668c9d018a016c2df91fb16a501766a08d330cb6351202bc6cb072a015c2c38581071e0e040b281a9142e2c6c0a182d51835015e1a8803f00ba0e8c36586cd193a031436083930702314c23585bd0a020f343c287bb0fa634cc02b89a504de18146d985df04921d3a02bc6cb0306015c4a683950b160e4c080839f073a024404e8c6903b9060e02e81230d9625341ca858b07260e3c1c48183134a040c08083d5073a027415a81dc830701740c183d50d960e241ca8183079e063c54380c50d9a327462985bd08550f3e01f80c508de09bc0d9805d07461b2c3668c9d00f603cc38787750f0e0d4462985bd0a020f321a8c3d500b9060e02e83510306048c6b986cb0d9a32742c3838f071230642d782b517d6188463e84c50337185c91141838d9601ec1e78c53072a0e3c2c38167142e03943668c9d018a060c0cd8636879f1b2c1ca838f0b0e059c50b86cd193a0f3c06243518d960e541c7858702ce285c0df80c50712063c32e8a870222043c63e8beb06a202040418b9318d607541cc89a086a31b2c3668c9d018a0e3c1c08caf079e01346298b5307324ca41a8465d99ce32dc0738d16879f1414237826f036616f402780f3079e1c3c3ba8786833b0e54559405d80ba031436586cd193a314c2de805a80bb01742c3858b07bd060e1ca83890d45017636586cd193a03141ca8389007e016c2de85bf18a62d4c0cf806700ca285c4d281b105e61414237805d01e61c1c386870f02161eec3ba87710f7a060c0c5819b8216048c365838f07122a1c088810f18fa2fac1cc82bb03aa02a20c1c6cb0b020e041ca81a91636042c360838919c2063c0cd819d150e0ddc0c1857a80bb1b2c06286cd193a016c2de8c530b7e2d4c03289a500ce285c0cf803f072a0e2403d865d00ba177c391810b031e2a1c040810f172607545f5472380f6031423786cb0d9a327450b850505e606c409186c102ba1c8c3dd87d30c06342c543895f01062e4c63581d507322fac3b18c7d0c4235ca32ec07b018a1b2c3668c9d00b616f462985bf16a601944d28067142e048c290865d0e821dac3b1cd0b027d1d0603d86cb072a0e241cc8c6b01060634543465d82461b2c1c783891ae60aec6a78beb053a3562290c1230d960e541c783890216063c15d8a87021e2faa208c1110a9226420cfc0c50d9609b41378b5300ca269202ec58b0b020e4c1c0865c80b71b2c2c08381072a06a420840578d961b3464e80c50d820e542c585870b020e0402e8c5308d616f42808741007e00e40d48b1b1a6637cc0cf8a1700ae016c4d28b5304de02c41788c7908b2177c30287cf0fa21f942908660833f1b2c3668c9d0a0203142de846b0d82161c2c082f3028a322c2778639033e198232ec45904ae1972290c63909ae14823a0c0c50d961b3464e805d18a616f41ca858b0b0e0e4c1c78103134a059454c8a168cbb1b2c63c80c517be17943f0405d8b16161c3b183b507be1d8c3a085df076a03143658059134a11bc13786cd193a1b041ca85870b02)) (q (ReplayFast.packedGroup 6 0xfa43c487ed0eee0c5c1fbce3d1cba380c6e485a1006a0ebc72c84cf158638b21f9c6cb066e308433b8c1c81a301e42c58587073a487405240bf846e1b3c2fd841f0432034420483f9017d034610c82370d9e17ec20f85ad07f203443f182150e961ebc3c781658a520fb2068ce031b9200d410a92b50e89024611b86cf0bf602443a040bfa4721f3c70e409187120e540c685810a720e0418f86cf0d96162c1c98231083a024405f820d01a20fcc33b8165187e30842ea8e0e87e71b3c52e8c37183a175465241658d96253433b8c2081a3344c1108e48817f162c20e85810a721b2c05f8b6d16e22da44a686771c3902fe2c5841d07120e540c685810a7202fc3a783171c3902fe5bc816d147902462c5841d07120e540c685810a720e0418f8165066e1b9c06486ec80f3164c2c886cf0d960e542c5858107260e241c080bf01561ba412a80790d221a3c576809100ea0ff41fb8101031a08c427b87810dd2033671f80c18b3e38ca048c079242202446d5409380ae2f4c33d8bae80f30e4c05f80ab07021ba412a86cf0d960e542c58389063e024c03c80750202063406083f307fa13dc06680d1048e0fe44c040c187120e5403a818d01560e4c2c5810107020c7c55982550d9e1b2c4c383f712be091c4c8868d08d2260c5228ba501820204689495f87120e540c6895f0ec628ec551899382d62db24c3c389072a063405583930b1604041c0831f1566095436786cb09ee03343c0c24708d225ec5e08bc513061e04522497b8bc2261c0588ab888d32d6c2f08b56819b0e241ca818d12be34243b18b691476020c4bd407981260e241c0831f072602fc05586e904aa02440668e131c3a01e4707824708d20c5c5ae80951745024e05f80ab07260e2404989930199024e1c483931326024a4cbc6cb1ca6257c2ba49918d1a1b3c4c885e1179d024e1c48381063e0e4c05f80ab0dd209540488e1300f2024c234499380ea08c2374c0bf0156164c2c886cf0d960e542c5839307120e043a0873f0be601d41f983fd020206343478231063e13dc06886e9047e264c4c0cba914862eb43c08980932702fc05587410d96164439f83fd0b261a3c1fc46e999e208846db40d1872a02ac55980d1047e2d64550816f16a9034636580d11b9103061068679178902461c980bf01560e041f0874104aa03042c985910d9601e406792110d221a3c185851b0dd20fb43c787af0e96085410b82471c7e173c04846e9884e36f2067c39301560e0412a83e10b020e2418f8539019e1ba45d28c25048e25f2374c3e10b0214e41ca80ab1566109c4be8ae1016e2e9a067c3e10b0214e41ca80ab1566257c12384270f7605bc5df40bf817e030437480771b564844374807700e6162c1c480bf01820e540c680cf083e16041c0831f0a7238743cc87cf1c26114435a85af1c351f3e2d585ad1c1636ac70d8ded0b4200d470b929d1586381a374c0bf0182164c2c886cb072a162c1c98389070234ac03a83f307fa0404670818d0d1e08c469b8d47063e13dc11080d1862e280c33b8b7081830f8406680730182033c06886e88f0b10741ce46e98b26164436586e90f0a4844348868f19e236dc185851b0f53103c11089a48f0b0f841c48395031a05942c5841d0d9e1b2c2c08381063e14e43c287a90f9e25344c98a59183e1e04610494d8a5226ca3e7c6cf0d9628da3d4c7850b160f8420e86cb041a1d3c5dd867914811e161f085810a721b2c3c28a1313651e161f085810a72162c20e8a4b14811d3e18b89b2819b162c2c0874108ad02fe05f80cd00ee1f8a234ce1d062e160429c86cb08d236ac1208575974e19dc5d64469818a1a342f28c2a819b02fc2c985910d9e1b2c1ca858b07260e241c0873f04aa34f46958075020233840c680cd1a6e088423485750d1e0fdc27b874f16f515d61c483811a8e0c7c18b8b5516e6179c5b544698d9e11a45ae85e70bc62e02066c38900ea0e4c11840bf8b26164436786cb0b160f844a687cf00e610742ba80bf24221a44347830b0a36033419b83eb0f1e1ebc3a58215042e1d8c2f385e318ad1d8e68482211c7d03361c48395031a0e4c1c082510d9e1d8c06687850f524adc5ae85e11a0a022452447a98d9e179c2f192cd14e217746524785933236da066c6cf042a1d2c3d7878f07da03342f085e716b51d8e684840f1c7d033606289990f522d7a05fc57507120e54039818d0b160f8420e858107020c7c29c8a1714ae25f43b18991017e03344cb47638d96162c1f0841d066e1e143b14a57866e1b3c62e8c1d18aa17844af4a1787c2160429c8389072a063436789b3062e14a46128c3714ba30f45b685e1011234222bac0730b221b3c36585930bf608dc05f80cd132e4844348868f19e236dc185851b081e15d410b499787c20e241ca818d02ca162c20e86cb0b020e0418f8539142e290452589970cee19f461049978d9e1b2c62e8a6718be1e044cb4a4b96d219f45bc4a4187c2160429c858b083a344c724920f04422da40b78aa6942f0f842c0853907120e540c6858b083a1b3c36589b3142e0c5c2948a37986e297461d87811329285e1f085810a721b2c509c52914072db433c8b889367344c2078e488f9f1644365859307120e0493783e10e821f3a4a6c5930b221b2c1c4838124de1ba4039894d07c21f3e2c083890702) (q (ReplayFast.packedGroup 6 0x2f742df8b3295db393c2698e24930b2bb471c419d812202ac37385af0b0e16040ce84eb012216b409280ab07020e4c12b8985012202ac1c083930b5a095c0928bcd0d9a2f2c3678bc90b5e0ecc5d885bd1b6638cc71c86b5242238f2576c2d70e1529266f984291c6525f65248c6e8dcf164c2c886cb07120e04937838907020c6c04886e70b560494055839304ae16042c5845900f216441fc8537174a101c51b473f8d9a25f2373c5b107020e3c16b85870b02139c04880ab0b2616443658393049e1d0439f92270d221b9c5768b13047e1c2c2ba83131bcd1b9e2c985910d96489c3488381071e0b5c2c3858109ce1b342c083f90a6e30d46188bf10dce18f472e4aed9c062bb472e4b1396263712579cdf31c72133c70f4a839b4e10a46de498581561b3c36683950b160e4c5de8bc9179a2f2c55b85e1016238cc4c2864b0b7a040c0328bb0946f2bcc5418dfa92fb25f451b8b310b7a2ca258bc6cf0d962f042e98bc4824b08fc0924b139b4e133c6d74b03847e36ca580c38107120c7a57ad2150e892bce21384291bd92bb62678e2c9507109470947ab8b5e0e041c782d70b5a0edc4cb8a8313021eaa574c5810a71290636786cb018a323c33c8c3693331b344cc45b78d9a16dc52046e78d961b9c1fb8c350cee30ca52cca59075d2ae692383ec955b1ad454ec057130f172c06245b78b6616dc4c3416582ca382a373c6cb0dce30ba54cc5a51c4d2a1e2d98c38950b00c457a497d8d9e1b344be4a839b9238f4532898094e707ac538c00325721cf2532c2c91bd11bb601a86ec94b31de43e0c6b50fb21f042f64a43948634ca52bcc771786178c6384a4b8d9a161c2c084e904852926603863d18d929063678a409487167c69b4091812227962c9859124c9265e4cb89e5059a368a520cb4d2542312a4a6c6cd018a2d244a685c118a1192e36786cd0c9528de2df85c11769285e0ac89d892fb2f5459785c317651eae3d58e388eef1344249464b97962cb42df8bc8812325f4325809101a20e4c1c0825107120c7c03c85950d9e1b343658581071e0fe43bb8bad17562ea45d786770b7e16f45d38b27174214dc104805f0022266624d8991825a090a3bbc97d0c96167c3f540bf93361b3c61385e3185502461c9838112fa09441c4831f012216c405f8d47132234f205fc079088200ec05f474d8e9a1a0c3b387f48c970e241c0831f12fa1b3c366839304a2192c2d78e3d1c66060c6d98df3062e085c4cc8035175e2ea43a282bd0bc21fb412187770cf5192e1c9838112fa09441c4831f1c7a38cc0c18e390d6a192a509c3af1407000c3bb87ed0da515d61c0838f05ae1b3c3658baf175a2ea45ca8677174e0fbc5d185d10ae9277e36786cd174a2ebc5d58ba9172a18f42f08e4e93230c5c68f8d4504821ad45d7497d812226444be49a18fda277a4c0c6cf0d9a26049528bff0b7e30024ccce3d1be600d418b9207042d264622383810b560e3c16b838906361b3c2fd82370b5a164c36686cb07f226444d089991b46085c3a387d90eb60a2c2d0828f0c6236fa4d0c0790d9e1b341c9838f17ea2fdc2df85bd166a2fb4104805f2596019406d49998b56265e16989e4932336cc6f983591baa00d492d497d8b560e3c1c082dd0b5a16ac68f897d1a65261e2da8b4493031b3c3668b3b167a16f459b497d9a4e494c6a286cf0d9a161c2c084ef05a6135c6078c0d0b7e16f4091495f8d962f1c5e286790cee4ada4a6c6cd16922d423e7c6b50bd91efe2ca80108e171b3438547ab9c66375435a8c028e171c2c3d5863d0c762e623d5c6cd0e16027c31f8bcc8f031fb43df474f97ea2fdc2df8b348ddb4a240f546e99cae2b0c71546e7990219e4641467b898e0eba2bacdb71c8a0b2c6eb43f78cfa19ec02b40c3806a0eaa049c5a10b3e2b0c72040918122160429c838907020c7c36580c307ee387418b84f70aea024a27bc393070209421fbc4f70186160429c838907020c7c367839307ee16bc1288093132e1ad47228e390c020c5c37343f789ee030c2c0853907120e0418f858b08a20c5c1fb86e90b3e3192374ce3f084637da27bce490186394c1c48381063e1b3c1c984f71c7a09443008ba889ef030c72985810a721b3c1ca8393070238f41288601179e05bc0d28ab8818716ac2d680c31c3a36ac70d8ded062e00d410b87450fda1cdc0f582cb1b9d030e2c0853907e6177c1c48381063e1b3c3658317042e1d2c3d7878f0a522e9c95b83eb186e30ec2f984090ba2030a1f9ce3d01a3167c72440918122034470982411b55034604885810a720e241c0831f0d9e162c1f980d1062e13dc120899b07ee11443d586e78a5230da27bc6cf0d9638fc4be8b6d186e174c61d43f78d963094615867718510fce04882370b0214e41c48381063e08640688317042a1d2c3d7878f07ee26843cb83f287ef059436786cb07c630f461b8c3b0bce174471f40d18122394c1208dc8817f4b2c0714091846e1b3c2fd841f0b5a16ac1c48381063e1b3436580911c3a382c6d58e1b1bda383c18b8035253a381c5618e170d3a196c621409187120e0418f85ab0b5a1d0411b86cf0bf6107c04880bf01a210242c085390d9a1b2c1f487890fda1ddc1fb84f7247214a461b8c391876174c346c5b31c5d13de2d585ad046e1b3c2fd841f0e82024405f80d10812) (ReplayFast.packedGroup 6 0x4bc43e84b718a4a2dae3e892f107d52d6e1a586b2895312a414f8c0496a7008c07380130dae1bec0454b4f86221dca50cc7c314322d3c894908916a614943e8879f0f4248543c583eb0b4210248958151073a43f41e38b5980660eb25abc31116912d563eb864282a317142d6815096a744a42e284cf21fa16b40a88b518b4244aa5a7c59f14312d3619e823096971d444074a19a1de447c89087c3210e286429283110fa21e84909878b042a176c1f54b49842a0a2c5a2c21916830a3c0ee4b3f86b20eb259ec02f084a4b841d64b3b87d22cd61e38b3188120e724d0c9a10da51ef601787bc9433171426790fb0b5a05443cec5a5224510be3ce842e82a306f450341158002047c08a828902a2054a4d8c3d5007201aa4bdc40f07d11fb6292831107da0a343ecc7610f211f4629284928f87169c2d1911e8f7b10941d747b780c6040a0d7c4930a361a62094c1af02511c8623687208f6b179c4bd47b386622d023d7c1af25ad1dd6019929e882313fc2084723943226c22a9c4ff0e4511963648552879711941e545218d8a14823b3c2f705a9198e36386628cc31b1c3304185835e061235dc6c30d751af636186bc8d6f1b0c35b46b98d861ae2076c1b301d9197e363865e81e706cc07940ef836603ba303c6c90c0d05760d8815c8d4b1b1435246a98d8a1aa2301c6c90c05007e3ba801e8eaf1dd43ab46e38ece1b8a3b0c7670ec11cb63b3872c8e371d9c38d472b8f5e1caa38cc7af0e311bf63d786fc8f371f443cd47958fa21e52394c7c30e511c4e3e187128df71f6437d46f78fda1bda2bdc7bd0af51ec63db857a8ee31ed42bd476f8f6615ea377c7b10af50dde3b883768da31dbc1bb401f8dde007a001c6d100051b8e37180028da71b4c0014b2f8d9e01642fa40f1836603c2351c5630d451a1636686848e1f06ec3874637837618da0c5c1b903152cb619e89e08e1306cc3844b278d924bea168c05905a1292617e9306929b266c96641058376041207fc1bb01fd040e0dd8102820306ec0804189836e06220c6c1b7031906960da81a48c171b3c30546098d9e18220b3c1b902cd05860dc816082c706e40b146b38d961aca339c6cd0ce519c636686708cdf1b34337466d8d9a19b20ecc1bd03b107760de81dc834f06d40d346b18d961ac2356c6cb0d5910ae0dc842a8f2f0d243cb4773851a2a0c10a415f86ee15ec0af87728dbf1b7c3ae87a58b461da62d391b28ebb116c85b46df8dbe1d748b085a321351d762d3859f21311bce3b483768dbf1bcc52486df129a473236fc5a30596134c188828d0ebe1d743d787c30dbe1e943a4848f042a129c0e88003006a009c1cf919307aa3c22581c3770eea1dca524ca4921892a1e146821715074bfc3ae4a658b424362524c4d30a4a0b2c188926c8de7167c3794a378b5a11343c7c03b07891d1e03980f501491bce16585a721861d1c4ef82211e921e3c3d7873d0ebe1bcc10692928f1f14943c746f383d647f40f28021005a009c85481ed1f4e3ac407a86f28e8f1d1c3ec875b13cb0c4494949df862208523c7c7a50f1e26661f58491130b1024958498181ea036a4bec5a30b3e42224a6c5a30f57167c862474f81ea036222dc5a30b3e42e222ac3ed25e2124a12cc45b0afe1152129c25306fa09620cec19d13361c2a091c03502451d0630b859c8e6f183c90647038c3216720cec19d0d9a25f2376c02f24651b6e5438a408aeb1b6c00143958d3a38d21acd2150eb104b62938490813f1ebc3814091872a253203cc527092501661c9838f07120e0404880ab00b216b42d7825705ae265c4f2812506320fe45ca405980b207b404880ab0b1616041c983890702093c4f2831b013e04b422c812506b22a0c016807903cd0d663658ba5178e2f145cb867914ca372204fc9e507120e0418d85ab0aea0fe41c0838f05ae1b342c38581132e13bc04f8bf10c762fda0cec6cd033a48ec04f419d8c7619046044059812202ac1c9838f0702093c02c89e5033a16b42d787ab024a26120cec38907020c6c048819d024a16042c580ab08b20e4c12783f914922e920cec39307020244055824f0d9e0e3c2d585fb0aea36cc5818df306b20b5c20f86ed098e1c2a03cc7370fda1d1403c8e030852394a03cc317024a085a02cc39307020244055824f071e0e243a78575024a1cfc02c83b30b5e371416b8de724220c6c4ef8e5c80b30e4c1c080910156093c3a78575024a1cfc0ce80790b22162c2c084590b622c9c51b84071302266402c457587260e0404880ab049e1b3c2d585fb0e8237146f39227130208fc72e83130ae91d3e31c8381071e0b5c2c985910d9e1b343658389132e0c6434883f90e9d1b5e36b8002957710642014ab3958638d2373c65b0c850e5637385b68487131c15e824280b316042c58091015611641ca8ab300f21654008805915762af60c98ab4957706745618395012202ac55986cf157625ec0c98abc95770e540558ab30d96394c7258e3f03261a7455d4b2983ea07a24c0c19d0b26164436585310d1d1f6e3e187da8fe31f0c3f846e78c8226020cec09101560e4c1c086e70b5a16bc12b819d098e0494594870b25652ca637385af16370e3c1c082dc93bf0c4c4ef4b138d9a36cc6e28b2716362c4a593c6cf0d9a2cac5e185bf17812c6e36786cd0c7617845ea4b13818a))))) (q (q (q (ReplayFast.packedGroup 6 0xf8431c859d0b4a479c25c8d4f05520e7c1d08c6b078e1a142048479232a18bc34384a3093a107400584c70a120f342778b3d07be15a44c08ffe98d7186425c839f07a60f4462c8c6b093933360de859c98ab0b341464bc984322f22061c0c305e1286619d83188187167c50c80c307c606f42e286190b3a16b462a8ccd0426085c10c830b1a820772666c7452406342416991fc98ab0f8c30c86390972353c1d0828f08123154109821704320c2c0ec869903da146c1f5878924060b4c0f24c558c321d143a58749242a48dc92583eb0a361a64636830b051644f250cc59f01860f8c31c879d0c32353c1478a1918aa085a50cd0ef0e92492c62a828a81870f8c0de85c50c3216742d686390b4a167c66680c31431354e1be831882e715d4394817281870f8c0de85c50c3216742d686390b4a167c6668d53051e08dc25c839f07420f1c64a84090bf6107c1f487890f1a0b4c90a924b0512030c89e4d538b3e169430c86391a9e28666848035143245926a7c4b91a9e0e7a666c2370c32448c25c839f074232542048d4f051e33342fd90ef041a107c1f487d90515353e0ed8633060a1a12666c4b9074210242fd841f18aa48e264ec1a501c50bc664e82f1199933ee2d683c085e333ec64e82f107c6353c0f6859f196605448c6803503ce1ce439d92132496084c10c81dd051e345c8ab4d4f87c633ec64e82f103b2086410987450b3e32cc9018151231a455c16591fc9a8331c43484cfb993a167c8894cf999f633e41cb4d2ba57a084a5d9c1ed1765349e01392ba9a2f0b2c1444c9d85e2345c64e4d238596079439c873b2426492c1098b450511345e2ed8d0d8426342e5e6874a9a1316942cf91969a0b167c89e4cff88f61832678c4090ff933861ea8208996f175c5eb4bb383b60764147821905122a0c1094b958a26058a57ec28f03b5286616589e506221d643b9920304322f240f444218fb61cea178cbb3143233345d98a19046e0f8c0de86750b8a16942cf8cb3231a281c889823f006a3fcc5ca8cb709ae0b4c57e8f790442103c1f4842119c208543a2921524061f5c1788c0099c30c448ab4afd837a48849208efd177e41a42618afd25a52e565ca915698370b4c0f44bd9805e306a50cca19047e08dc2cf8ce109a633c45ec83c7073a10245b84bd999aa2f643bd4cf196e21154204840f083e0e841ce8f750a1e490491080f907bd33867ed8b73899e2dca65bc41f196e2bd459d46df89a60b4c36f4cd5899e300265bc5930b8a107c1f483ed0812146c1d086990d1e0c2c1a082150d66086431681dc9763009c5d84bb3976632dc666c59f239d195632a86bc996f0f8c0a88cb38b4a167c8e84ca585fa08225d9cbb31431326e26982d3177d2ece64d8bb3193b134c5b84bb388121ff41d084a70b4a167c8f38f0b09861494013906f1766124264dc3e302a2167c6488ba2993316942cf9000992b272c140827d03b11c3e23e870e99232f34647c74b0ebe2d5a61acc350f210f8e2cf85a707c6421c120909919170b4c643c311150d1c3638685cd0bb617ac10986e50f8d320e11b82169903492c2ba4c7d8c32128c25084d918b131ee21b869498f31a643478c7786821aca638c3470d6531a617d866e9837109459d4c15842a2e2e541828a87c7169c5c58c1b07c618642cf90a918d231c460a851b18eb0fac20483a0982b31b460a877a98e7492c4f24c718f1a305692589e521310bc601a91fd03d208f432286430a021af41788c1498db1274263839f078e3002634c59f0b4a12e486843e38b3e169c1f190c285bf23f416dc2df06f60b6a59dcb3b07552e2e2d38c1b1716001c0048c690c3216942cf92dd0b3a171490c90df18da31be25c839e971731a42d2859f25ba433c90886190b8a16740078c6d07820f0c1cf84370892136425c8b8a98db18641e983d121a2361425c8c59094531ae26f858e98d30f8c2cf90c298c3186408384bb18b6128c1cd84d907a2316262fc51b098e314262ec22d10e93166296858e98af003c2ce4c55862243ba629c4b90741314630c84a4989f08847a04c49a5e21242623c5c5140d115629284549883027c3a54b8f8f46123a36fc03102a90f8e36f8c1b07c62e3a61ec59f21511c361f4870d0f22173c61ac6e5042530c61ea839e87c7134c12083e316e11a561e883c087c710242ed85cd04261d143a5878124fa0f8c2f546938d2a165c34945e98c8217a2615c2470425306e2d38c1a984f25f48434c2588e20e7260dc59f210d0ea621183a89833107c0c880e2982b198c095880a981308fc01681ea9807481c1094c01806a0eb25ffc5a521192fc61cf85070b1d2fb614e82888dbf177c36f8a1897d70f1c253839e97bf190c2e181e896e700d45b98bde97d3006495d4bdf8a4a1f441f5879f081248548354bd9a4f61f4236fc3e1090e1b7a5e9c51b07d52f3e11f821287c70f8c1d084a709152f3693e9237179714944cc4bc983da07625e3c02f084a48c41f44bc3873a0e841e384a7075a4a5c2474bbf82b2005401281530e2e15d25dec52507d92eee01192ba976b4aec3af828897671e9c5d8c0150dc52eae30885c50d312e8e2d2916497430a2408b848e972b1e343c8924b0dca2d5a5c9c01525752e3e2cf85a7219d2e2e6c9858e96f70fb4263841f07892dde29283c10786107c263845496e7) (ReplayFast.packedGroup 6 0x148c18b81999c5e19d41c483810d0208542e9831b1481060e2328e2e824b016436786cd0fc204946f98e2f006a0eec11b81830bee17ec2cb841f03321e2490a83af098e193457984658b4a2aca0ccc6cf077608dc3f081830bf6107c0cc8d9487771f840cc8e3d0fc6162c2c0839307020eec228825118ca257a1ddc1250fc237cc01a87e308ca1d143a583bb242a48dc2cb8b2f083e2cea232c7e103320ed471e43bb80b21b343a292030e150ed618b821683334844092c7e11b6503562e28b2e8123135c1698122807b1b3c1c9838f070203546a580390076066409285fb077600f4104899105ba0ed411f8d33012235121dacdb3012237120ccc0d50072352c3678393071e06646d982090c961cfc26383b5132217ec5898dbc8333066410c82130e8a480c06a80391a960e241c9822d00420e3c10481db08ca192c26381e703d6264459981f50c823362232c28f0e92492c6ea82d185920a2206ac19907260e043f082d108ca08dc12880d5165e165c6f9821904261d1490180590d9a36cc385d1fd057a0b4c3278e388b6f12ec1d044658fc2066410c80590d9e11942db85f70b8a165c38587791be6008402c86cd0eea0ebc9348e388e17066410c921307f208522dbc4650fc61f84717858b0b0211440c186cf0d9616dc5e244658fc21b3c20f85fb18c90b460cc821907260e0412782d1024a084c3a2874b242a48dc23245b7986a17445e044658fc21f8c6f98bd91a6506660cc84650d9e0e4c1c78381049e16dc263897323f626243f0899105ba366c3858091024a0ed42fd497387260e3c0ec8c8d0b6e1f8426389911be6135c71c45b792e6066423285b70fc226222dbc3930702093c36780391bfe262432581250bf60eec01e85b68c971cfc1dc864a824b2e0c092497387260e3c0ec8c8d03320e4c1c0824f0fc61f841688d331c5e37cc0c18b5d178d06662328009000a00ec3f0898903320762232c009000a11940ec819908ca07641c9838f191a380a232c46512e6380c68d8d4b007237fc6bf8cbb047e361c0fa8b1c92e700ec3f08d8688cb119401d87e10b4e38ba232c6cf0d9a1b2c360858b0b0e16041c9838f0702380c6a580391bfe4bdc0d38103197e2c945918b21163e27445448973163a0d7c28282f308de178c0d8855f0b4e1192701c3930702380c12782d09c071f847018e3293231b344c84e07987605a45404b7d96fa318a3b5c6cf0d961daa701c58b0b020e4c1c0845704aa11a25bec6cd0d96319c2e98b7c9ad335a425d8e1e8ee304ac3b84dff87260e3c01c8200931326247174d9b9c8a087c6cd4dfb832237b611b80e29bbf03142e88056872b031402b86010729310604f80bc8f93310405e40bf817e1f2255dc075157536de2ea85d31841339e0278706995f08b40504c4d878e2e02625c24718692efe727805b1c491f862cf87e0970310940178a6da5520fa23f0d22d0fc2167c6fb8ac3170213545df80351b6d135602c86cd098e13545364bbf9586388436686cb178610241cc8b6b0c5e148c3088e489703167c5618e2101a21b3c36685870b02375c5c084e714da312c2d98c4c8b6b339c5df8cae81a316d4068859f1bbd04960928d3c970301642d08e4117020e7a6e4c38f0702372402d82d89bbf48446db4d9d80b21b3c2e285f500b21b3c1c98381089a171412785f699db0e4c1c783890702392410f8d9c8bfb17f410f822119d9373e1c48073031937263658581071214d49818692991b00e410445b98d6a392a2dac5b50d9e1b343658c8d0b72325a646c5b5018a19d433b86cf0d9a160404985b90a6632326d7c1d5045936ae0f981e69b4f332c5df8d689b2b059471e4d7b8b0212542994afd83da2bf261acc3507d1324e36686cb192619e461c4d7780b21b3c1c9838104a2093c22385f49ae7064c05e4d479c3e49b46ea4d1f80b21b3c21f85f48e9b1d3410b4c0b83e649425eec249005a079a5eac03907852f4645388ad0bc6224a5dcc8df0bc2236a569c6cb1482178c5698ba6976f49843b74ad38bc62b4a5c0c4a71815295e5c086cf0d9a295a5d2c3990e292cce3668bdd018a0e4c1c785bf0b7a2ccc6708bb695a719e45e849f993f2051456947c9974a1b3c3e48bae975338ac35a8e2c8f9317845d4469f9c7a1ad471c446584c611943e487d30faa201458187510d3e1af25c1c2470482347a067c0cf1a8d11a636784689703266c36786cd17aa17845ee4b5f8bc22ee2234cb8108d22d7a5c0c99b0d9e2e042f18b829adb0c4c3b94199800e066265fcd6d199607cc65f4d6d83e207dc6d94d65831206341a2813a95f701dc0084a6b95f605a45354d6186da069a6aec3d3073d356650183aa9a470be416b4d0d81c6036c685c27502092f360138ee28e1b108c1f445e98482108c38645db8482348a0f2c0c30b3e0f8c6488d0d03da43bc1208d0b0426173c2ed8bcd16e21cf43e285e903c934360ec821921de09046864d4f884e091c3864c6b8d4a49843dc4687a57a0852178c6fb0dad030e06182f107c618e4343859f1c6201642c8861907c22e4c2d291e70972353c1568c6b073e0e841479163232a102423c828b0eb21d7c3ad841d242a48dc9098bd907d20fac10b8fff083e146c11b807301c61a641b3831897270c448b146878b3e1a1a59ec02517251a1e0618e311c660bc430c83e3037a)) (q (ReplayFast.packedGroup 6 0x4b2c58a81430762304c31c8b1a8763157c1b08a9e84871b3c36686cb1422174450a418386c21af2068c48b0186377c06886410c72017436686cb071e0e040c185d105b2305a0c1c48b0186377c06886410c72017436786cd071e0e0416c8c1281a3131c061840900ba122c0b281250d9e1b342c3838f01a213e4264818300b639743fe82431c724bdc3008a10830738b41d88e2a81a3059426380d1024a00f402c83c50916030c6ef85590fc61034207840b00ba1b3436586c10b1616043a887b1101e1bac35b86bb0bbe0dcc1b0835f08ae02ac07781830ba22f6c06589a283071b3c3668b150192267a068cca90762329a061c48b0e6603441218183098e0ec49558733024a03441218183098e0ec457680c302a2122c2698cb28763016436681d6848704942438d9d1625060e06887e308d22dc471240d18b16034420e8733018606f402e87e3091600f4366858101aa486c1218601046a060c29a8e1f0762149463f43b1891604942c580d10486161c1c7803d00b2030c39981bd083a035490d8601046a0f0c1ea92f7259601743f186cd0b0214d470f8525141e051458742438b16034406181bd007a107439980d524364b2c02e86cf0d9a2c5411a805d024a00f402c86cf0d9a161c1c783c3190a0f540a292f7142108d6365858107120e044af849b156503562ef805d0b1616041c9838108ae095452b40d180ba1b3c3668c6309161b2c2e58c66818701740b281250d9a0e4c1c78389045a030c71e8ced01a22dd41ea820b04862c82061c05d046a0ec4092803d00b21b342c3858101aa0f0c1e0839f0186125c27586150c9e372409240c3807a162c2c080c287630034007876a81ab04941c983d50712017411a822d07760ec4232800b01aa00f42c08381034a1b6c27b80e28db7162c1c9810313120282232c0d5007a0e4c1c0921b04aa484452b8dbc8187486c061845687770174245838f0702264416e89970d9e1b343658c13182e174c5b242439c7a33740fb8d9e846b122c36786cd0b160e4c1c4841d046a2df204ac55f06c2057a02ed2cb0db6049436686cb012a017423282430ed60eec02d81070c322acc9088499093618bc1c78389056a0e0416c83931b8a265c6d18dbf168e18ec4a6476b807a016436686cb071e0e043b580110b360b54482864f132d266e516814313591f86510814513510eee36d92cb012a017423287e1048705943668ae9133638b44d983bb048605947168ae90fc6049401e80590776131c1e2841f0fda37a21ddc7e30a4a122c092803d0b160e4c249845516e21e8420f840919e2484c05183bb020637b410949b382ca38b43f18125007a01642c3858109d639741e2863b083e11524cdcb0102ca049402d8e5d0c7a049402d816509161b3c365838f07020fe416c8de917f22fd42e98772929b0a7c5f047bb900a1af22feca6715ee05a460e4465812a4b2c232809500ba162c20e85fd0f761f861c486cb0b020e044af47bb8f762aca2fec76b0bf91eee2c585b5883a12641d0405d812a4b2c36d805d08ca0e4c1c482310b16107424581250fc61b2c2c092270d2614d402d87bb081e34441d0863b0b691eee36786cb0f761f846db8c1e8fc31b3c3658a6b0ba62be40b48a688f772da451e8169154d16d62c5841d091604943f1840f1a221ff425d863d0b6911960b28d130fc626cc2c085390b161074245839307120e04118831f08ca0884067816f16d1017602e846981861cca067ca1b155605b455140c39b3a049202ec0730fc6122c092803d019e11a402e80c288d3033c2c086cb07120e04243895e819f162c2c0845702ca033c3f1405d824a00f402c858b00e6160422b83c507021b34365838900ba184431787e10b02025e24a853480bb01cc1c9838104aa162c2c0845725961b6c02e809708d21eec0c98a4288d3122c36786cb1336178465b8a9c80bb0e4c1c082550b16160422b81250fc611a44a684271a5e016c02e494d87260e0412a858b0b02115c2458b170bb2253204ac125007a01642c5858107121ccc5448dcf1566063404a85351b3a115c1e2849507412c4e3f1848b024a00f40614ab38d960e241c087e08187030c5df4a9d8d9e266c5af4a8993121cca4e8c5990b3649ba4c4c03d0d9616041c489d3244e1a4c29a81070c3200444b9c5990d21257e29a87e186321a4a3c1c0b1015e30d239fc0f500d51cce0b2873f091517f601e86cb00221ccc0de88c7014e17f23b5c48b007a016436786cd071e0e0400887330b360b5432789971166174c480473f8b3e38f2399c03d002206f43c1470b8dd61cca36dca9d0915192e3008e248917122c71080931c5d14ce11b8a868917122c3f18c911bad122e6c685a31c5d0cde6ef833688cb1b3c36583bb16f22e242e88b868777086436786cb24161daa0ccc69f153905960b287e30332148c2cf80931c4106660b286750b0206640498532833305942cf816503320c4c6eb41998cea1b341c4838106361b6a0b2c675024a00f402c8e2f02ca107c1e284c708ca0eec2048ddf0742129c6bd864b1c3e0c5c24587a124261fbc0cc464b807a049402c83c107aa332c1e284c70d9a161c1c7848700b612ec6b48e3925ee369c0ac863d141d0eee3f1846507760faa232ce2f0fc6148c2328e1e82cb05941ddc7e30cea16043c687910fe21b940c185331c3e) (q (ReplayFast.packedGroup 6 0x2836259839e9417171c20348c7878e231a502c1bb036e028c67b49f38b3e340a4ecc1bb036a0e441bf825101bd27060da81b9181a2c240a18a0a936706d40dc8c111616050c50649ad89a649b24d4c1b5037227040a38afe93471344164926c933f06ec0dc8068932f06ec0da89918076110406d498d878e01aa4c4c1bb036e02824c3c1bb036e028a4afc2c91b491d0600485ab0e81254e38f876c929b0ce4352494583ea3612464cc8105190a1e0878286918f06ec0dc81ed009a01c465547eb836a06e4549814313b11f8e253828f027d03860dd81b9166e27cc026898c812f158404b40df81be001407047b192de050c4a9423385a636a2117c22f070a08ca278c06f00d21424240809289db13c42be84ec8ed71424273476385e6197a3a3c02d00463afa39bc419073908a628785070785089e113822900b51cce03b844108051ba62e3844708051b6e268848e8d9f09ec0ec46cd98821f12360c6c10d9a109c21491388d9b453c21291408d971ac431a46c19f9e3f142118fc68d3f145434ec511073d1a3634986990c221aca32ec5f50bfe09dc306465b8a122a92325c3a1080a0e74287856308e6024a24dc5610935192617c82d48baf2edc35245cb8b5a17e22dcc1dd05fa07620ffc1ff03b5163e39687908b1711fc305458788e2115a2c0c06102cd15e6327865709ef142c33944d58ac6159c25244cd8a623142264c483095f0a0c305449b8a12059224bc3d30125122e2b585fe88d305ec6a84465837606d40dc8a0512a602c44e2440d8ad2068a205c155075e0fe638d877e87ef164401c83d50ffa0e7c1e183c108e20fce28383f18ace024a1e6c53108090eee1648a7103d10e5e03980f50e8e028c1a4c34913a50e5628586708727141c24a84ea871f15cc2bb85790cf20d5c6354389860a19ca1c0c2690c050cde2b4836b03490c8e1a586b0864314640b142b98a3219ca15bc61525c5090e05380a304f6040a01ec03d18c108d601e8bf0842300f463e4199807a31620b2c03d0cb9049601e83cc819b00f42574093807a163a02dc03d072d016619083790645015e15c8383056d00f602b9277007a015c2e4926480af0fe401e805b0b2e015c68f80930b3e37cc049803d00b6165c02b8b2f088e4964049805b0b2e1b3c02c80570bee08dc597841f007a347c01782170e8a48541d785a50b3e38d43078ac315e5024e02d85970d9e016402b85f7046e00f45978447083e347c6fb8d37005e085c3a29215075e38bc04985a109aa3902062c02f0755015e1c483810636033402b80c507e61b342e58dd706260492068c51b083e101a066c3f30d9e1b34365838907020c6c0b28dd70626033461f868d188503360b283f300b603346eb831301a2183c720838907020c6c24385810cee4a0429b8c9282cb0e241c0831b07e606640b28679007a1b3c1c983890bb2175c5b78c1f083208c20ccc5cb02cb016c06681650c1e16946f0416582ca0e241c0805b019a0c6c0688487007a1b3c3658393187e178c2f08601175a30a412a8441149619242668c3282cb016c39b80cd819a0fcc35a82351c89034602d83f30486059430986170332034471f86b51c8906662dc8e5681a3090c02d81650c2e0fcc0cc831307120e0418d86cf0d9a1b2c34e8c43187e03449478e4e833306646ed41658486016c710821102c9090e02d83f300ae090c30786171c4e1a74710424380b60fcc1218e2f1c66387c309839484870e241c0831b018a016c1f986cd0486184c19b8dd71c823914189865b18890cde02b80c50c021a7472542438c96388211ac59f0d3d08463078a98833b092492d41998d6a379a0b2cba91c49056e7038b10818305ac531405b807a0164367805b0b8e35dc2fb40bf9792084202dc0c100b638fc1f9839307120e046eb831b0626094405f41258d1a3112060c05b07e60e241c08dd706360c4c06040d5975a2ebc33b8ba6818338fc01e80590d960e4c1c082510fd62ebc4678bad0cee16741fd8ad280b7016c1f980590d960e4c1c4838106360354060859d037a08b445a88c90cf2231a060c05b007a171c06040d5807a1b3c36580d50b8e376c1898763024a30fc20c8db6824b00f436785d30bba031460f867707ea290206ac03d00b21b3c2ce81bd1aee17dc6c8405b87e6016436786cb07260e241c0805b07ee03542ce81bd045a0c6c45a89150ba6246206ac3f300b6035433b898681ab015c1f9805b07ee00f436786cb07120e0418d8c3f0bc230a41f885cd18410346300869e80b716941f980590d9a1b2c02d864d01a218bc31884a7051e03546f3831324fe1ba206ac0590d9a19342ef803d07260e3c1c086b5066e0b5c128819d07e20fbc4a2859c80b7016c2cf819881a30fcc5568e5680b749e436680590c9e0af426383f301a2016c2cf83171a8d03462c38581158613a2061c1ed03b5023e220840680bb0884109403d8d9a1b2c02e80d10e6600f4644808f046a1daa047c05d007a1b3436592cb1632049439983930712122c06186cf192e17545c882311b3a0e04039808f01aa09544d18d3d015e2f6a01ec0c3081204943fe81250e661b3402e80d10d9e030c24585d1190a0e4c1c485dd171a08c46ce8947007a161c1c792f70486056c66880d5046a486a0adc1b10d9a017436780c3091617443f1840d0816377c0b286c102b6) (ReplayFast.packedGroup 6 0x11bc1c3815b0d66186c358868d0b9226ec17985050b6606ac70486630a3a1dc20adc15b036e01040b58aed14be03543498e471ca2180471d415b837606dc020816b12b22bb452f846f036a1e6436181950aae26ec06a8589071a06ac1c385df0d7a203c0bf86b1018215043a88505138e056c339417f870e1714346415b8c362024930880f035606dc2a086a50ea20ccc27f8a4d0c56296a020c0410b1a0e440ad8af882fb157c0c1415b83720104500815b18721414179820b036e29740dd8995036a2b841c681ab072209bc237835103020cc419a817d02fe2f945b68707007e01349898b428303065c237826f02be0ddc0c0879303261c220adc20b008206e450081b7037626540da8ae101aa1624186815b05de0bac5a18be515da30dc3cc846f0abe0e240dc8a01036e29740da8ae10356186c3158629185a381c2a484ff0bad082e0da81b70d861e620adc04106a20c340ad81b9140206dc52e81bb132a06d457080d50b120e340d583770f72328c93082a5168601342a98c2d041619ca152c04106a20c340ad81bb132a035457682a508de30da1a8c1b515c206dc1b08798861b06dc0208a5d036a2b841c3833106722f942f78e06854b06e450081b714ba06d4570858903561ee49308389041630b42a484ff032e057a105c61b0c4e381c2a786a482b706ec4ca826f15da30da020c0d5037606d40d581b702b6082c0b4832b12e201042b785770ae613fc2828b05161e0c343cc835106e20a9458143718b1206d417782eb15362b24315838886a316241c681b51022200c35d86390cde186c31384aa861b06d40db8350808306d4105816901aa06dc0208a9b0f32056c17781bb036a05a44b8826b009a0cac0d5858d07221b0c1ab86b916060ddc0bd88110f2603cc2b8846f0d7a2c342ef860a808306d41058169037625c40ad80d5035606dc1c3830d00820dc417382f305d62b445878ac915da2c3423787990ba618e43238b070ab21aec4078751135e17be31486b28ba716241c68670808306d40db804106a30d5c3cc4041841605a40dd81b512e20104152c26f054901061058169061a06d419580d50b1206ac581880300822b241a88b0f0712186c31489af09571a945884351841605a40da81ab061a0cac5768b0d1606200c3f4838706a21acc30d86a0808306ac1058169061a0cac3b6871f02b6043c020815c86a3082c195816901aa06d40db89af16221484352861f0ba6186c5648a49019d0c360da86c9054b2bb45864041836a082c0b4858d07220104364860d1619010610581b502d2056c0dd89710082010c37187a7009e2bc4087828f065606ac0db8b0306ee1eb439a83510bfa0a941cc8b04854b0d440dd81b5036e16340dc84a70a9204fc0d4818500f62d4c20e8d1500ee264425587771ab5082e0ad838d037606d40d581b7070e0e440dc8a2f12ba0d542f78a810d66186c18686290c4e293c09f8a75064e0bac08b84ff193e1ae451c8aed14fa09bc3b6871f0eca0574152803f037e082a35cc04d04d6254c0ae430d870e06dc2f78a810d6606d4517835502b616341c88a7f0c1a29f435c8329064e0c3451f8a4f148e28e42df8dd2948f0e1c1c88dae8d7306dc0dd895d04de141417986c70c3606ac58187e90d4316cc33145ef836a06dc517835502b60cb435c8a7f0d360bcc28286930d8a06dc0dd895d036a28bc06a81ab0b1a0e4472387990abe17bc3068a7d04de180432a45ef836a06dc517855f0d8a06ec4ae81ab0bde29f4137846f1606057c3f486a10cc517be0da81b7145e157c36281bb12ba06ac2c683910c16177c35e880b101e20440958b030cc609843508a470ea217bc2318a6e8d730cb4362869b036a06dc5178355037625740ad80d50b120e340d5858d07221a4c3cc8e470c1a19c43398e3b14fa18e430d860104de1ae4404881124c22c0c35282eb0a8e293c3158a7494c306ec0da896704de2b8a4e3c1b5036e2b940b58a60818306d40db80c0937706d40db81b9135605ac4dd49af82d2153c588415b836a06dc0dc89c702d226ba06ac3870cea1ac40dd81b5036e16341c8879902b62b4c4ca80d515e609bc57c4af3836e29741c386750d6230ec2a78339036a2b842af83610d8606ac2c6839115e62c0c40892d90c722bdc57cc60d186d2bde0d581b9140206ec4ca8589071a11bc0af85050ce230e2579c1b515c2157c1b081b9140206ec4ca86c30b120e340d582e705e60bac5f98c3917ca2bb461b846f0ce22a4c31c8647185a4b6461784f516952bb62c683910c1903561c386750d6206d40db879902b62b4c2c683910bbe182c61b85e301aa0e441bf825095d31bac368415b836a06dc33e867902b52b4e0da81b70cee03060608ae6824f049c0b14ac38c9e13dc96f4ab38482322a556c4191576101439980cd07392aae53380350efe0eaa1d4c423073e0e841e3840925c20ea2551c391070e06dc0dd8cae953f0bfc099851302cd2a762b481a4953301bc0814a93860218ac3394a8984f60412535c4bf012529a636c849b19f5299e01a86e28f930f0c23983c48ea71f2410b407980f2149c3a94a63880a11c42034a5787aa2f52525c023084e2ae2521c75b0f420a2c248828f094e04f2520c22f117128f624d839e942b10642004a118b9231e2507c3fb07de0ff432543f388e2186462883f30945)))) (q (q (ReplayFast.packedGroup 6 0x14d434c4af385f619ca578c36703492bb68ab810720911bb621286ec95cf08dc60c4ae589a21f42570c21f15c12b8e359869095c30c444ef8a83249d2b7e189821695bb0e9c3e84adba0da041c8e64ad98f221c32046c22101192b4e110821494ff064c53f4ad18ad6069233dc41f0cf52b26150916c861b0a841864a69943e4a5c36d499193220c445344ac784fa1832537c3c714dd2b063b6925514bd2ab60bb872b0ebd1cfe28785130e7d2a6e14f88029527135c166840a950310a4380c2490e0129fe26b815494fb02740344a75806610a412381930ea529be072806c94d31d2c10a4a618e962f3a52fc2c9181503463ac80d10ebd297696786de94b700bc3714a4f85924942526c4d12532287a524c4cf0759291e0f68068948342640fa907e94731d843fa4a31806628c251ac0f5000e28d2377c5250ddd28d639f85718ae201b250aca1500d128ae00580f51456159406d4a2b800e002c5154a3389a200cc1d74a3189a228be95186da945703d492180db14470db40d2448d8a4a1b8c3d3848c943f13445ac40d1a42a49f40684a15a61e058c28b806c9403274c05049c380b6270c2c484e893df158c29c49ed83e607c474349c7880e158429b4343868608b24ddc2b3068a04e24dbc3010ce526be17f89a78a1a4bda4cbc17902e9265626880332535264601992ba92e30cec1594095835a02524b3d26b091d257601989a092b30d0418c495386c6016a4a6c41701250d261a480a490070c4414543f1880e298c1f8480186da17fa3fccbe1157e05144f647f78aca068a3a8c54b0ea11fa63f48ac7028627ba3f4c14d028e26da3f3c4231fd11ebe0dc87ae8fbf3f3c14e900e8f5f06dc09b47ad8f5a3e6414d8fd08f5b0a741508f8c8f3314941f54777a52a054a3b8c43f080e29a4201476d853a0b423b3c50d027503461d780d109251d9629883cd07e6101a3b1c52524911d1e1888c81249d1c8615e86568e3b0c54293926c8e2314dc020470b8936101a384c277049d1bbe3d18490812b1b0c04a437189fe0dc21ddc0310775102e019840a876306b41d8432983660ca235cc0751559125e1e884968c97192c20146a58a061c822b7c4710add154e13785528a3b098c28e43518bbe0d42350c1bd14810ade2e282b6871f14141c7417f88de05fa349c54f1299049e2898126840f130c1cf4205840e0e2c102468d805e1d1a337c5c50ef9198e28287628cc301d450a43938ac20e4a1e6c5c90799187e30a92de8bfb00d40f345ef80721fda290c54f0a41175e1b487668ba71444549457780ee265a1c4c51507110ae618382b886430c1c1904573837a4b4a2b8c30302c515be239839c8aaf0df41c582d48aa711bc07787df02fd150e26b83ac8a8309c4127451d8bca1812256c591095710541ce847308050e3e179866086530ca41338b0286e304440ae84b10eaa1c721a8c1b5036e0e441bf80ab0492095c50e432d99b6335c35a8cce861f1494575430d82421c4400142ef89a21152152c0750809082e2678bc2832b16ac3fc4183888e282a0c0c1bb036a003400480da82ff09bc301415f8e1603ca06ac4271895030601d80d8808316241c681bb036a06ac0db83870372035402080c102de05b44d3895515da28c4364846f0302057c2ef879902fe0d5c35886bd146a20244028541065a498437786a50a0a186c3398a3282bf06040db8041018205bc0dd81b502da25545768a3108de09bc36481b9134e03541c381830d6628d42a0832d0f321a4c1ab8e470ba2289c0af84ff0a0628ac1cc8a2482bf06d40dc81b7134e16240d586ef02be201417382f30d762884519863918d1060e0c081b7008203040b781bb036a05b44aa8aed146211bc13786c90372269c06a81ab0c36060c51a8541065a1a94400875109fe14145158a330c56287c3cc82eb071d060e0c081b7008203040b781bb036a05b44aa8aed146211bc13786c90372269c0d581830c5218b45198a2b05e6141429e87510f320d5c187837683070e1c3588181036e0104060816f037606d40b6895515da28c413786c90372269c06a81ab0b1a0e441bf8a1f064e0bac3cc868d06ae17241bb8b030f26204435e85e3143a0954055870900f610741188a27010a033a0c0c041036e06d4152415b94ce1dfa060c1bb036a16341c8815b12ce06545768041137603044e38505035606d40db815b1446150c0c187990aaa1d443e987e705e606ec4b38ae30302198c2d28b26830306d40ad80410182271c2d98ae28183060c0da815b008206dc10580c103020a962aa8798830706d40ad858d07221b240c140c1836a056c0db8a23008226ec2c4838d09fe13e42818add15be2b643cc8aed14c20a9433886731526191c3138ac115960304199810f05d60d6c3d742a5836a06ec4b381b71446020c1cc8ada841706d40dd89670b1a0e440cac46f0305060602081b5036e056c511854303561d443b788010eaa06020c1c60d15c5060602081b5036e056c5118543137603542c4838d0302186c3394181836a06dc5118387129a2b9c359862715ba0444258415b808226ec0dd81b5035606dc1c381b902d6155c4ac87990d862bb452f846f02b61ac4359868d0c3617240c089c70c4e18a452d8a4d027e14f427f81170ede357c3aa8525095906060db804102d62bb452f8557036a1e6436181bb12b2) (q (ReplayFast.packedGroup 6 0x6ec0da83870462291c03980c0948f347459d8d208f6b345412082130e8a480c3a581bb037200c459e8cdb148e32c2119cda704660e341bf82d50f6a138c6e24ccd999a36fa6e2c5831b891ed630a85af0cad08ce2c685df0722182c1bf85830bbe091c2c680ab08ae0e44128838d036a06e416e823313ce2ad40a18b9684670e341bf82dd037606d421387b51c3208cc5cf4dd58b1216341ef4b2b837606e44f38983009a2caa566c193135306d44d48acc9b9f108c2138d249b93369c2c186191b8b14d46ce4da78b0614e46d34dbf870e0e441164dbd871a0e44101899e9afb07dc0fa8d7c99d733ac2d18cfc9b6f33cc18887dc9b6714c46c84daf847e17f2558c38d036a0e1c1c8837f1a2a2d1c6bc823f062e064c5584da780820e1c1bf831e9b4737d42cf8df09b3f146c18580409b3b0e1c1bf8d909b37365469d8d1d0482108c61a4d95884a035461a823f1b75364618c80409b1b00046014d898982357404944c18982024a6c3c305136f09e410443898d3e0e244db81da95f700dc57d4d7f8606062a367c69f0ce107f60fe86cf00e135ee28884a09aef143428984a08267144c0994d6983aa18d26a5c50701251ab61a386ac9a8f04c40c54bf19a8e2fc48bf4d478a4a14a48c84d0180ea0042674cce91b1208746804d459086004269ec27b045533a610f822119d134de43e80109a67026c0c64d2f88fa026c20e4d1f88fa0e72653c483194d346e0fe81d8971300b45c48d13805a4aea688c4c302751b6e36d8beb143d340e1e38206934f0be44d34cf185f24bda676c0190da5254e17a895299bb0c4460a4cdb8482079a66cc31117bf1d2c3af89df039f073c14547d78fae480c90a8035099e0b2c5ef8cd499a332044f24ccf83ba076414781ed17c51fe60c681368fd31fa43fc41338266058a151c2a30a52149c85a4ccba26a14a48864b8d971a44742949106971b149c5c64cbf941e14e23e7c3ef0a711e063c487810f9d32ee30685fa95a3036456880dc996f0c9c17486f2995f04bc4e94ca98ad603240d147578eae2042653c2830201328e309800718c6128264fc6130945325e1448759242a150a649c36904ee016a646c5150cd9322630886350c5e14541808670990b16b422485f498ff184c25c84a098fb141c1f84c798a0e15840494c6b8c5e0d1c1584c6398c60e7a634c36b05ad319e28c83070ce1319624d8125080d318e1d0849b0945318647288e7074a23aa62cc23f048e445a625c2af03b5312614780c381860eea622c5af21a51006239840080ab005402a43718a920dc21d8c6c307611c2e03b870a8ecb17243b24a3d947a0e8258cc03b16311476230851c988703d401b806c988300ec57d4c3f847e3eaa3dfc03b00ee1efa61dc2ff056530e611f8a72986f08fc5434a85847e2a12619c33d063130be0fa83ba8f7f1efc5c14c298b5e172421f87710bfe0dfc1c8824e8db310fc36c4b4f85922d3a60bc2c9006613442ba8aeb182e2322593c031164d2e0e03b844100762e0a3c7c4410f1d30861658c08983f00d45b441ff855207fa4b3c77b0efe492c9538d1712ce4a4a60ec311182130661698c08982f1c5c0b781548d4f133c353848f0f3e1e9c901876112ce345a609c2c90512259c1464c11806a090405f4967851e0a140ed81ed24e91a9e2678967252502fe353828f05161d643ad9203242602fc0f346a783b607740f682190d4e079a606c6c30d8a19fa4cac4231329302e140860a85df108c1774bf98f462b925f9c5c703292d2e2ba87f1a4961fc41458b4b0d0126b616689ac97e3149c8c54be58e7a2f7251cc23707691a0e51c868297c3146c9434bdb862223225eac06f00d609fc1014bc589a60b342ba8aeb0e2e492c0aa816f18a92f0e0078c469783091c1da4bbf94e2499a398c731250d2ede1659266975f00940ac8152975b0c54096926b25252ca60138b2882ef064c0bb4ba98a4a31243cc48c980620b244644b91848e085a585c03105922c2a597c31311912c2e1898b0a8e2300b41898b2e863b0dfc1c3831d0e212e3629291108e5f1cbc32f4b898e7a07a25c3c317258d1c0e2e2870296fb00ac0c98b7d0ae92e0e1e0870b07891f7601581930fba15d25bec71702a910062bf84790a6e10025b4c57525762da25bdc31d00812dd612092bb0e7a1d2c5ba49eb8b9227aa385c57708821c2c39942c1855e0b042b94b5d8f422d743d342c183b608640f682c096f309045bac2131792079a5b7c52907d52db6191863096d3492c3a58b5696cb064c67a4b5f855a07721cac6350c5e0c041ca47718b8e1dc25aed21316b31d845ab4b4b8d360a3c31a4b3b80620c44164920894e700c41648a72966f0a7c8574b3383e600b458d4a61805a2982597d2bd258d2c9e1648bb4964b092405e4b2386760ad2366c0310326109c366472584921c92590c29f05110ca61728328963f064c1888752963b087c1094b1b94e22f72225c44b0872024a58cc4e508960f122c7c3eb0b1e05da556caad05192c5e29287a70f222dec3e84a61a5762982366c2490d992c5601582471a551b363668724962700ac37147dd8e5205da373c4d3059a1b9c247927d0fb92c461889200961f0da41274b0d8592499a585c24124b52c2610f89de960b13741e1405580660f240ac81f500a92c060fa81e695f34524083904495ef) (ReplayFast.packedGroup 6 0x6ec0da81b7011202144aa47dd8a521f72374c0770dd1286e2698aea92c306ec0da81b7154e286c041896094634aec90b4a17806200cc6d241738056064c0b94a05862e371a501c41f14251f8e0db81b90dc64aec3d3875f09221f8c14549fd9b6e337a4fdccf31a0e337c67b831114e9279e11f88ae92af007c1c8837f0b8a255c12a49d98972327a3c2c1070f0917ce0dd81b70be526d64fd8145181d2696359868e929f06ec0da810d159a064c4ad80b312c9012e0dd81b5037225a4025894e85770e340da838703720aec6ee8d811aaa0a843f4498d94e2079a119c2331b85262e2348cee930f00d453885fc9307109c5de4979843a48e24bbcd5b02f633da4a2c9451afa36c24bac1bb036a25144bb823f12ea02c45454977837606d45958979015e2a5a4a2c1f11289256e0dd81b5172d255e039898881ab035496348c7870e0dfc6d947fb9a4a36942c181bb036a16341c8837f1bf2095c22c8249172d0bae1758da88fd708fc64547b5853a35c23c2c1b7037212ec09c478399022c82391c58d0f091bde6b3859f1ad5194e18e89eb1b8917ce1678dc48be3108c53643519b4a37e42c181bb036e16341c8837f1a4a116412b824906a2255c0588a4488cb3204145431d8b060c72217c6730ca50d4e26884d71c5103862c1858d08a606d411d8465180e050c57f40c193f627dc31d89fc815b1bdc369401f815a36846d4801f1b4a0d4c68e84251b3a146c1888b64815b0e341bf82d5018210bc6df801f015a00c40028219071a06ec1c881b901c2076c0f6820900d60f1c2f882c903d21ce490989de8be3372c0488de4885f36fc08cc1bd056e369a086c2c905a63792070c0e1000a08640dd81b9051e0754034810d0232356c6618df1050f00546174119859206e400281bb00d2046465a81ab196201cc6558019132104661648118821b16242c683df0372372c6608dd31aaa0f240fa8a1681c3002c00282190b1206ec2c681b90f5e0a3c0ea806919ba0f7c6e58cc11ba60f240fa87eb01c103061c6837f05aa043401880ad0016007c10c828701821ebc1478cdc86a702b41c383910ff50a1e6e58583037606d42c6839106fe11441288dd901be09046e7828682332c9c0dd81b9023225dc02189d4823306ec0dc8049008a2542086c0ad0016001400f8dbf1b9a0b2408c81d50f5e04346af41199c1237ac2c481bb0b1a06e40348cc507be0f24070410d859237ac0da81b70372076c0f6810d0776131c3f081190fd10bae2128d1c821b0e340dd8391037207b4104898d02450306056801f043206ec0da85830b1a11441c8837f04a2037c00280c1047600ac0868287047e091c6dd4287836a06e410989e7156a1d1490a8145075d04361c8837f04a206dc0dc8df9048e356c52289e7021a2c5211dc23b1bd6373c6fc423b884a10a470841ab979e03569028c08818306ec0da85830b1a11441c8837f04a2037c68e87b51a7502b60608219015a36846d385c51b8a0c444ef86190e92333492585ab18aa370a056c01f015a08645a78dca815b06ac6ce80ad006e007c06a80c10b12160c1c6858d07220dfc6d385350b8a186466685ab04120f7c33882dd09de08ec14381b909ae0b4c4fb8b3917fa303c02985c319910a1e1888de48477146c10c8387072226942048987046108ce1648de4835702b406081bb036a0e1c1bf80d901b617cc2f88d910b06369c29a861919990356056801f037606d46f58da901aa08dc06f80d9083e00dc6628007036e06e40d58d5f0272129c51884bb1c0906ae0038035176200543bf8a131466131c7028c7f1c2a169470640d5803e37ac6d480d50e8a480c8fe82c91b99035610c8212815b02b46948da9047e086410980ad1a5236a411f801f1bd600bc1bf85410e8a48549018c090bfa07b406a8233198903560dd81b5037201c41e383ad016b051c0a689b4815b007c2c1858d08a60dfc2a08dbf015a02d42048d31070e0dfc6c885830a6a314c2d08d3e816b36fc00f837f0a82160c2c68453015a08646ce851b134a0c4469040ad843206ec0da81b7015a10946d28bcf047e1d2c91b80b512c6255c06a816b07d5035610c8409130e33dc0438a60816b2f3c3a59237047e10940da81b70162287405a83eb0812020c50240b58a363672056c219016a03541439239186a0fa43c1832b06a608fc11d80ad0f121e2c6d29215035601f436b41ab836a06e439180c5194206ec0da81ab03720f1c027846d197a03cc038879303aa0ddc1758ac4850f03540dc81b50e4608642048987010633bc67b8035179e08fc3a2921524060eac46385fc81ab06d40db8a45015e28a205ac219037606d40db898312da256c11f80b51b4a0354204898719de021c1ce83c7032f280c06240d582d248e2060c5830b1a007c22889d907220dfc1288219037606dc1c38231014610240608df91c22365469d40c18b06163422880c101aa366c69240c1836a06e46f58da91a5210a41248a6113ce2ad40a18d8c803f369c6e28619003e16b42e28ccc803f0e341bf82d5070e0c64020851b072208c403d80c1074636fc0df8219037606d40db858d037238446dd8dd90c16277c188803105921d2c3a4898b13e22b2c5298bf5246e4aec925846f0086064c0cb828707da007c2174b97972e25fc0588aae846707d470440c184660e441bf85df04a2))) (q (ReplayFast.packedGroup 6 0xb3c67c418180864aea070c72902e902461bf8387063e0e340db8391037233bc5a38cbd08d228140ac89aa80e30e442c6860d071a06dc1c3837f1b1636146c78d9313724c8c300829f02f62942023c38d037606dc1bf82d5008e0b3c03887850c2e02442d585c70b3a1d040b980e112ee138c36c40e187220dfc0c0824f01c10606223818081c3010c019838706fe0c6402086e30efe00342e381bb036a16341c880d901c218342fc4173836a06dc0dc8863106a050c42c40e18746107c35192ae812301c4023838d06fe0b541c383910122038418c825102e60102048c617012103860db81bb059e0e441bf82570f0a010c1c38319118e01fc4fd817102f62ac2038c047071a0dfc16a80430b12160c1c3858d07220c7418c804101c2094403883a309d205cc03f8459159a10a47118dbb182e37620b9c1bb036a037c03b8a2107de37541ce40e1871a0e1c1c8837f056e187c0068009138615dc6144071808e01c42bb8dcb1bf22cec6d2407187220e1c0db81bb008e0b3c11d807f00e203842d78653037a08ac0c9817281c30e341bf82d51b96257c3fd407180fe00ac0db81bb008e0b3c11d838706fe0c64020851b00860e441188071010e36846d683110fc5021e1c8837f04a206ec0da81b7032608fc4b18a1d01022a82038c387036e06ec02382cf072208c41bf831900820fbc11d8251063a0e340dc8071136216bc32980870ca20754070423b870e0dfc18c80410a36010c4fe41d587220dfc128817b08d234544ba8cb481c306dc432885d041a217a038c9fb06a205ec6ad40479b8a0e341bf82d50c2e01c41d0839f08120f1c02380918b5e138c32b4047870e0dfc18c80410a36010c50b86e30efe1e4402384c7075a0fac6f540479b4e0e341bf82d50b0606ec0da858d0722187c128845101be011c03fca471a7501c61c3837f063201046d38617071a0b542c181bb036a16341c884b9012e187c128807f08a2037c038407f8b120e342d7842e80e31e140218a1725761d7c1c6837f05aa12e404b80471a3a34546908d3f05922c82025c53916f5011e11d85830b1a115c0dc89a901c205340a289f48087011c0218aa3000a01fc0388785009501fe0238dbc80e3011c0388cb9003a32d2038c047071a0e1c1c8837f002e00544dc4047808606dc0dd82cf0152102400081b9003e07644c481ed000a01cc6e4804b0f0a01c468a8d29002a32c44d8806b1a4a34741e3809114da350c21180471a7501c602181b703760b3c00f898900e6160c2c6839106fe01fc0ea824f00e2115c08c41d5837606dc1678dc90b0616341c8837f008e115c12a8119836a36a46dd84270326091c55a407f8096010c0dd81b7059e007c4c48dc900e600140ec8583036a16341c8837f049e01fc0238457047e046411d8abc82330e341c885af09c633841e1407f87220dfc02181b703760b3c00f898900e6093c0ec81ed015210240008583071a163416e807108ae08fc0f3895b0e7a0b4c91b8e191c9a01f621383e880e3012c02181bb036e0b3c00f8989001637246d3800503b206f405485890b060e341c881b90b8a16742d6820909de2e94035404b8be6010e03881190032012c021807f07f1012e0ea811900e201f402541d5823200643c286f6823327cc67e407199d6006c6c2859f1b15012e00c8013196a06e40dd89b11ab616242c1838d06fe358c27484d100960b54038407d8b12160c1c681bb036a06dc1bf81b90f0a046416c84eb00f904663c281bd0b12160c1c681bb036a06dc1bf81b90ca616bc16a84e900fb012c03881450fc201f44a84071837606dc52a807d131d012e0dd81b5036e06e40a6899b00fa1ec2023c1bd0b5616742e381188087010c1cf84a7037a011c0258cc9196a1e142618cc71982334c3738cd700e2330c2d7865280e316242c183a309a213a4516404b83aa0e7c1ce81bb037226c4545806b000a00dc02587851ab6354468a8071145a125430a841f084a10a46af8a0b1add18566ad840b05923552038c7851ab6131c26b83a51aea01c430b86a3094907560dd81b5036e25a403e8a2480e306ec0da81b7145201f44b6404b837206ec4d885890b0613a4516896b037206ec4d88071151607543d74047837606e46718cab0f0a26c430a4043836a06e40258043008e26f230ac37f071a0e1c1c88cf90b12160c2748cf709a22a5a043c1bd0b1a27ac20e407f8b1206ec0da81b70b1a0064009807f0732021c30a83df12aa1e146aa89651aa125564aa896b9ab613446b14955836e06e409c813f000e267c0eac1d5000225542688dad14ea37424aac0011b4a29d46e54615898e16241c681bb036e06e44d88cb50f0a04fc66382af09a60c743398cd70c2a4b52043c38d06fe0b5203fc1bb036a06dc043895500fe289a043c1bb036a021c03e896a87f328b40098019037a16242c181bb03720fe44d883b7196a1e1432984ea87f30f1c00085890b0613a43c28d551ab6354416483ad07f2055254bc38d036a0dfc67982d519de0b245674a2d837606d40db896f00fa28b2545c1bb0372001c0354a21837606d401b80d892cb0b24510807d12c929d61648cce948b08745a949e9803e26224b0cab7028627a20b8c02b0aea1ca40b840a9837606dc00f80a882e729144b04171832605c46cf8172948b06ec0da81b7148a289c040896a948b) (q (ReplayFast.packedGroup 6 0xfce213878107d90fc635a831704821d321f7c34d13a50ece1d98ea91d6e0a7c74743b387663b6c1508e9287670a7414d8ea0875b3c34758829d1da90e464f784a4871b184c25c801e870f17245c1401f803e12821bfc3a1073e10246264353a51217f21a8c47308fe19ba00fc01f18c50cb600f84c0863f007c6a5431d803e324a186c01f1b110bae00f8c7c85bb007c1f842d9803e328a167c01f197d0b0e00f8c788577007c4a94257803e319212ac01f089508d600f87648467007c4a64227803e1dc2108c01f14d5075600f86b88377007c11341b9803e13c20dbc01f141d06d600f849a8333007c51e4197803e0fca0c1c01f07ed060600f849682e7007c325403d803e00f20b8c01f0469059600f82108283007c0cc4125803e0592090c01f0249033600f80cc8127007c049405b803e016a08cc01f01ce100c203839918f20ef2073c3d101bf10541ce40c1803e00ec03b83bf18f2101a05ac6df1bf64892054c0770305021e04e8a8880ff1094017819680e3015c471404b8b5e1932023c3b30739010e95d80418ebe315200fc583070e0dfc00f804b003e01c40238043037606dc1c3837f059e01fc72d8e011a1e00cc36b8727010e1e146ba831f00820c5c5f04087803e0c7203fc0711b4606dc0dd82cf003e160c021838706fe00cc26b89a1078e0c7c020851b0a6e1e1463789cd00fe0e342c480470b0601c4277801f06fe0e1c18f80410a6e1e140da81b7037235e40bd899b05ba295203fc01f070e1ac44df8583008e162403884ef008606dc0bd92c314f619e453c401f803e011c038804300fe231c0438e291c02134401981810e96280c0db81bb059e343c0da80df046e01747214087808e007c03f88c7036e06ec1678043036a021c1a980330302284c39e874b083e037c11b922519de01746da408780e2007c4638def09a6285c6f781b703760b3c67b804303022bac3a5851b00820c2c5698df480ff011c2c4858300e213bc00f81b703760b3c05a807f015200ac02180870f0a0302054c193005606dc0dd82cf07c2010c0da81b914b6135c0b887a7142626845be89c5083e0b0c05480e702f6044424781d481cf06d40dd896f037227141c383910d4a08c4554407f816a06dc0dd801f059e011c03880431c0201fc3c2835304662df2060cdef178a372a05ac01f008e16242c1807109de010c6928d430066135c36985751426485493d841f015234b424784a709ae02d2054c5c9099a14c40058406803f011c0388043003e02a420480c101ce34946948d431a6a00cc26b86e312ba1d8c3bf83c71a5a31bc2d2811881cf01c4023804316261e440738e191c02043621283e881cf010c01580710da60aac95d875f02e22c4c3c8877f01ce37ac1f5816d18aa372a073c02b14fe1dd416982ea818301cc4f4407f8086343c6a18d7502f605c200fc0c10f0a010c07380330aea1c4c3699215008e01fc25c84a7003e04342a183c70e450436687810d1ca9046626b8e150f7a34fa086c0431aea0c340908b411b31039e03f80c1097201c46fe80710b4237c2060c07f094e01c402385890b0613bc02181b5037214d40608e011bde37ac269848d0a4a28240a08b068183011c1a980330b0614d4020830b00864aec36985750e96485493d80c1091e00cc02181bb036a284c20f87bd1a5a320c06f40c1891e381203fc0470b12160c03884ef00fe02440dd81b7018238046f78deb19ee134c2928b71133a020c53b40c1808e010c01983530da6485405ac03323fd024630c849c810f01c4021897702e2349203fc071008e16242c184ef151e16342da853480e30e1c1bf8d910b0601c403f85390a6a186404892ed0b0601fc29c85350c3201c40238087072602442ce83b7073d02462c1807f0a6a1e141bf8047071a0b640dc81bb13620e440de800d02e6194400f8989075a262c0868896810f0e44023838d037206ec4d8820906a101fe038807f0122160c2c480470a6213ac2bb81b703760b3c1bf838d05b206e44d883870b1a0e44305825704aa08c41048087016a0302048c58d0722024203fc0710b1a0e4403f80918b5a10fc30685f480ff146c18e878506fe011c2bb81b703760b3c1c682d9037226c4021839104aa01fc048823f021a25fc5cf89fd01ce0cb2038c37f008e0e3416c81b9037626c40db8071059e15dc1fd85c90b8e0fd4129831d07421e141c9807f129e0242038c37f008e0e3416c8583036a0e1c2c681b90a7214d42e28785003e046420e83a118a60e4c15a81dd0fd20aec038829b0f69046600f85c506fe011c1c682d90b0616344c4807312ae115c08c807f021a08fc4ad43ad928a332465c81f319790d461c6837f05ba0e4412883ef04ae03041d683510bc602d2060c589071a19c406089b31732303c59c85e30b7e38c2060c589071a19c40da80c1155e2b5c56a85e30c763932060c589071a19c40dc8145136a03044ea85bf1c6d095e0da81b904ae27e44e043ef8b1a0e4430540b5836a06e405a896086a30d446dd43ad836a06e44d9814d028e273a043c37f0b06011c1c682dd0b1213ac04382470bc6350c69684d31365021e6838dbb010e34ea1a8c2d31c99095e0da81b9138205340a389c8816b06d40dc80b4823306ec0da839106fe094406f81191a3908ee3b189850ddd07561c681bb036e0e1c1c8837f1c0a) (ReplayFast.packedGroup 6 0x228a27cc4f911fa050c44244f9828a051c43d44ed822e043c4354413866619ac004800d0b3216541c5837b0902024c08183df078a0dc62b480e30cba0942199c6670cd6186c004830506020bec1838383071601a40378481012615441b886270f6617bc1cc84b9098613b443784f9066625040a3885486670024037838307160ccc3628147108e21242a5845f0ede174435484130f2a1ffa2e8c1bd0ba217744e5822d13c51dbe0de807b0456063c41d808910691b160de8383071624b4494854b08be1b1435487ff0f2a104c03d822b031e22fc044886c8d8b06f41c1838b0ba217744e5822d170913e60de884111ee241447e88f90362152c22f86c5066613e43b792610d5217442ee89cb045a2d8a437c59b001a16641c1837b0ac615ac34784050636274c497886f10c623fc0b5887a90df21bc491492f81962a32491c85f11b205ac43b48c1971a2304106891290df16642cd868f0ff62294439816f11311fee0ef8b8d109e051c49d47b3801201bc41f88e107aa12e4276814711d50dc63358307060a199c18082fb06e20e823d7c83903be20f23a9c8b30132218a377c85d10c2216c43781c10e450dc6007813b001201bc034848101261ed401f861b037a0b841c1838b0ea608ac0c783d50dde13b43d787b306e2218c0a3886c8f6706f441f883b109a1d940e0902d09a6408a3a9c00900de01a424080930c360b8403d809d01361d4a195c32b066a0cc45b047538f6a0024037803f07aa1bbc27687530f5f23ec4258147126d1d4e3a9886310da051c41a47538a920dc441f883b0eca07043d946ef914220e41b8885a8ab70a040de86ee8a67156c2af8942889313cc289851911f6240c176c62105da197a194c5330ace15ac2b1841f00620b6c3d787fb12460ca47e99145125e112418582530ea6235c0a688cc924708fc1208fe1089240423fdc7af05b6166c00785330ace158c252856b0ff60b2419488fd047e13447fc47fb8f5e166c00785330ace158c252841f1fa624bc8ae823f06164afc51947af8b36003c29985670ac6129420f844f0f5e1fec497915d22ea0c2c5198241257d1fee3d78533089e0b6c2cd800f0ace158c252856b05920ca447e824109a247723d7c533089e15f412a856b0ac645148d18241065114ce2cd800f001216544a783c50f5e1fec2b284a505b60b2447e88f911fe14cc292918e8a670b242cc859509a2108c8ee83110a6617fa3fdc009001a09dc071823712461ebe2ca8009129e0f1413b800d037a42848a2895312a20c2c3fd80db006a1e143d78f7101ea3b723fdc59b0b3215943fd4953801200342cc8595046e0904071848b22e925462ca8009129e0f148a28035037a428413b82170e8a480c2fe91fd03da07c476e82170e8a48540de90a10afa15fc2cd800f001200344a8915d094a05042b280591222053469b4951943e1e141e38c431ee1253e13b8009001a06f42b0856901c608dc0188329214224bc18582170e8a480c4a6cdab22cd25162d3916e925f166c2cc87fb8d3224ba194c2db059223fc43d816f150d09de2cc8595065215843fd823704a617d413b824f06ca166c2cc8699124624be351917c92470b2464347fb8b3216542ff89231fa6404412087fa924716542cc85ff047e235421391750ff70b6c1aac2c911990ca6194859500120f147f0823f228a0b6c16483550aca064c43d4355a28a166c0078599094a23fc8c78523150e469c18586988653248c19482530b3616642ca84c70ac215a42fa8277049e0d9434c8355084a1bb4440816f12190d5635190188653248c12985df0b36003c4a2842506521294497852522ba0b6c3fd4329884a08dc01a85510a36159495b83ed126a22041aa87890f221b0c96c82db0dfe480c372881111f202ec2fe8329179d25160de8faf128a3fe43da84b90b5240524a2cfd305b60b2426888fc924716642ca8945047e090449149458b32165446a84250846248e2ff90108fc3166c00787e091df0cb41cf48c78b36003c25b84a090630a6c5f147fb859223e23f4c8fd074a23d23f1c273049d1f86287850909411ef60048595086f0f0c67d8567086e024a3dac59b001e12842b084a28f63166c00780090b2a137c1e2856309491ebe0f88017130d1e1610e801b1a551dc60de803f009a1dc23c0c131151d1dc610288948ecb047408b88348e9b166c0de805705fe31aa3a0c1bd040918c645388a90b7a226a1a1c00900d6166c00781bd068608b409b83830696080441889230c6223bc455805107651c9e48d85e7119d1c8e0de82a28e270a7c84d46a1a04e08847934615862e06f430a433d801a06f4117833d0e25088e111840f0d411c4e051827b04591bde3a5872b02e91bbe18182028dcf0e141c182028d730d2c0de827d04591a96352829b15911a96825829d20e91a8e2948679862e244a329c2a1062e238a328c27104a1192e10e8f5a829f00c40a746158622428a2c1c583122517ce188831722e10f2e1d283ca8b6b0c5c1888f728b1b05a444345899232245c30e890e8b0705ac43e45778102020c45c4575837a08ba2a1c3191a8913c60de838507160ac2260c3671431126e7618f0f05963b5224bc26f01e112361c2838b056911a617f930e8897041c25d801e885f158c04943f9805a48940c992ea83d700c40f592cf02a90fde3ac879f1741)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdec336818f050a1bbc029832b1212120c337831a8ddf003c004800d108a3514028831b1026120c337453d860e0bec18280950a8a021c0de838b06f6094429e854b0dde1df43d7883d108a179402888510906204a3d7c0530656234424185e5123d1df6424805312391bbe0de854b0012003424080dd0dde20f4026881c8ddf091c2aecf9d0b523efa2a5d12103ee422a2a2c8410f2a013424088208a7b1ebc0ef8053009a2344240881c86ab195c336409b81363af2199c087037a161404a859905f60e2c1bd866d06e2026c1aa83330d8a1df21aac5df04a209041aa409b9d920a747534095810e025404d866c86673ad43778ed881370c1417d83070a16152a04ac53d06020c1444a83071072021c00481bd05f60b841c1838b0cd2026c04a847708e611d4238845d00d2206444d88a706660ecc281826f0456042c03d8706813719a42ae830700120c1404d806f0902024c41c82fb0a89026e2ae86690a7a0c041828895010e003c0de82fb060e0e2c1d9854b026e1ecc049810509ca026c3f247b388fa1dbe240839c8ddf0a74789455d860a19a41808895010e0bec183838b06f6152c377855d0ad21c8e04986c588f6177623f839c8abb20e43fd88968a97152c41c453d860a0c1c41c8301112a021c1c5837b0aba14f42ee86c5090211fc377c8a71032227c004800d0b3206f4456877d0bc2094444980dd01661f7c7d546c59072226c0278d1f1031177634f80870cd9157634f80870cda0c1c17d83050d3e024c41c8545912e1ffc2cd85950cad025604a88388a7b11dc239881908c7013c44d4333913a229c40c800d014a224404285d51ce1021e043866b05f60c1c2b7833288230b341648eca8667024c2b58567012a210441b814d1099025604985670ad613e2043c305010e025444f855d115902560438301012a239c2ae88f0812b0dec18382fb0666021c04a866b0aa2024c1c184110a7a1574231453d86e223e414283191219118e04382fb0cce19ac2a88093060e0c0419980950822003c4838d110a791046029804d07921574419848112490f2648e84811051063e52081f103ee43ba04ac8490aba215a043c1bd060e0e0c1c58095010e118a094c0511089021e1838095010e204c0948847060a20e4180883f05f6210419986670b3600240de85950382063c31a83990782211402884110791063e1828307012a20e4180883f038208640438813001e00341c186270276212c500818e8a7b1b141b844ffa03607d4812418f837a063c41a876501023c9a094c307060a20e4180883f001e00340de83830716102409486270276212c3b784ff107602940e0818f0eca3c9a27fc1bd045904a640981bd07060e2c42a812908c708b441d4129881200340de8219038202142ee80a51e95025604383330cce19ac0de830506020bec18382e107060e2c3778723112e225444f881908c61ecc1158891065e099c04a889d010a04a431388ab0bba3d6c7b682cb1f0d04a644a800f027622840c784ff022e151442d8ce502510256004859508f2024c1ef8399078a22840da856909fe229443988ad0a7a02523d9c3050e46021c17d88970dde0ccc33580090b2a1ecc44e847901260f7c1e287ff8ad21fee0a188728f6700340de8383071610243ff47238e461bbc04383330cd600340de830105f60e0c1c5837b009a20843d987fb0fff08b405247fb904200242ca847901260f7c1e285690286205a3d9c81f037a08ac40d81c114820a1418c88228e471bbc0078301060e344419986670cd60c1418082fb07060dec3d986270e46225c44a88a10d8a045c7494723837a0dc439186c50ff623ec08b8e9b03e63a3a391c37111c21c8c1668eca8f67166c31a84b9037a1ecc44b889509361b142d18ea88d8b06f43fd82cb0d8a3ae23fdc1bd1d4e0a6c74847b3837a0dc43fd83df0f6615fc7658ebf1d4e3a4476084e70536133c47547fb86e2166c00485990b2a0f1434a82c3012615a4347831b062223cc0a1887c86e306f41b846ef810e0ccc3338009037a1654182830105f60f041cf84c318de1fec47a889b06561bbc24d87b303e63aa23fdc7fb00a6013c40c47fb8b2a00241e086ef0f660f242d18ed48f6706f439187b30d8a0a6c44b81f31d351ece7478eab1d723ac475782cb099e1f5c1fb4723837a238444a849b059607cc75c46ef837a3a9c2d18ec28d8b0a6c1658ea28d5307cc748437186e23aa22a1c31912110cae02680531049021e0078301060e3444199866b010e0cac6374413850a150a1e4c1bd1d52424c1e4909888233ae41658ea686e33af40f98ed4865712041ef87b10125031e44981c1115d021e19986670cd6166c004800d0b321654182830105f60c1c170838307160dec209847d010e024c082810300f6026c3548371078a0f7c3628565018e101c18c86990dde0cac391810f0822235c46a88d111b20e945f84411918210443ca81df0a951e5644b805311e910462088e931d463a645d68ea48e47238444a87fb11951b16199866b082611f41bd838b060e0bec333810306e20e0c1808305010e13e435443718126002400685990b2a0dc2354c0930b3600342cc883f107220ec0e086a90ac2101c42783190d321c8a354c849108200240de8595078a21341ef8845074a42c416690928827104c1ce45d18b463b922a5c897028e) (ReplayFast.packedGroup 6 0x14433947138b2a075c028859b0cae1664348836305a91a960de86a5204e1c4c86c45438a862ee42f385e5129125c60de89708b1b10ec0494583867e0c620b6c58302da16324e4c3650d21181e136860685af0d8c16b498782f639ba354c5a31e3d13fe354898709fd27160578ffe8323064426384f9029a21024e1c5610125270626982d311f926fe2d1918c8c4b158c31249bd8b5e138c1de49bb87ba0e7c289806a9373149452544fd89fa12821fcc24907f11a0e3418c54936b3c641108fa88863138c21e84310b5e024c09485110786001c3e949b38c2e1292398c5270e6204b2099c2ff026526c601d8cfa92ff15fc2e3897e935f00dc03980f515a1267e01a899e935708fc5e7802d1b0526a601480132575267e66d920524e507a616581e8933b3db44cdc59f1ed5263e06d8a2301b9262e005838c9313005c5dd498783e207dc81b49858a6e0ffa041c04f010518a61a3862892ff110c32e48e9821e044447449778502080a4bac5990b2a197430446a99d361aa474746558d8619524b7c4fb0a0627722a5c96d0a963b1a4b6c1f103e63c2a4b5d0250b4240aa4b4c59f216d1eee36183570f7632da314c3010c520aca35dc3610d752596092852f079d258e2bf858509d12586270866f08f6024a4afc1210739256e20492ae92af1054049466d991a283433647d58b922aec39b928d08e61f524aac5630aca038a4a9c2af0ae6312c6c3863292a301dc11a494f894a250626f809282bf099c0af493b8692028a49bc5930c650cce2d78332925f0f44049492988e6120406d4923886a100a47bc4bb073d239630c844a918301d420c8404858f01d4163432d8072295c19683c0917f11f43fe48ab804e20c2450c4cf091d21f626c809290df146c376486d86224ada435c5610a7121561898c14909f3b9c2d28eea908f4b2491b8bd885b30f1434a82d8903f09c411647ff8aca3582047c077011d0aee19d82ba8ff7158c23880928fcb159c0b847df894e10245d447d58b9208441cc852f08091dd61bc8385049d010659e8040865b159c19643598eea0d6462a47d38c2e128426d809280f3064c26880788f7330ac2148af501890cae0ee85b904e60caa3d7c2cb16511df618182088ee311e41ef432d873a0e7c238832c8dbb024c23f86dc8eaf26ec09d4743870a0e2c15947359aca04e227ec9af02710bae17584a2892f143409c44578ab213f20d4c559092d057e0d4808102bd0ff60c680a507fa01cc22b424ba5b21d5c12546ef8606080236ac2cb1769020e041810f1cc119a692383e88b170a042c5454d869a34ca2a2c6270ce513f631d86ba85db13f41764307860e146497b44978c821aea209c46f092d104620890ab04423d0a208c21f043a3dda112c4710da903ae3dc80eb04490d5662c8fb686570cec18dc36500b50bee259809285b34a341618660858f171c0fdc41902e5078e2118241256d03c616984d702a5021e25c82d880a30bec2ca859b010e0144078857d0ace0d52094c51508e6024a078c0510d3e15bc049409b865604a44094095859a078a034c41106e1014604a80f100a201a40fd83710136024c33484108137014404a81fb06e201a40788087001206f42ca8301060e15f420983c10592026c75f883f18c2050c2b4887883f701a40788095010e0024182830105f60c1c1c5806f0a2a3234049860d07060e2c1bd831b03f620fc0a1814710f215a447541fb8dde09440de81fb058e15140ef82471f660a747df4545837a08b406342c7837a0b1c84385a121190b1e0ef8bb9058d07ee0fd908b059242720fdc1fb03e6479c14e916283f707ec898406981e2021c0de830105f60e2c1bd88e111f201a42a689010dde094446685e52262422c0fdc29d21e501a618382fb108223e4180805101e202540438009037a0c14170838307160dec2a2806900de145464680930a9a24043778251119a07ec0f9831b0bca30fa18dc59b0b2a0c6c32b46ef8b3216542fa454d871618322a2c2fb060223840288095010e06f41d681f30b423ada28ec26d04ca230a0fdc1bd11c22404466826d0a3a1f4c3ea87350e8607ec0e088b30456027403d875311ee0cc4087854d0309150e46a89310bc624d2163c8f903be2352028c0f1012a021c0048595060e00fc34f8093058e150c4098051082621122a1c0f10d3e024c163803f012a021c00485950656104e33683df066713941e242c7871603c401f81030666025404381bd0b2a0c1417d830707060dec0c782c70826014c3ca82850a85104e0078009001a0e0c1bd841310810cce01f80f1012a021c2ca8301060e0e2c41f877100a6207c47281030a2a0b1c049431b801200342cc859507160dec2b485f504a2038a163c5150cda2c641ef40f1812a0c0418380f1063620fc3b88053103e120447240f18dde347c1838301060a14f419988e705f623842c2845d012a021c1c5837b103e15141358a8d04a202ac2ef80f10cda0dc43828639100a0b1c96d88f08ddf0c1c18083050a7a0ccc17d88e1012a16642ca838b06f6120423f85450bea09422a2c81f11ce002400688cb01ba077c0598e7e8a7b0024034848100dd0c6e29e86ef09020c1c17d8305012a15142c28087001e002400681bd07060dec336818f06a20a1418d8823009a3512377c53d060e0bec18280950a8a161404381bd0706)) (q (ReplayFast.packedGroup 6 0x15dc044881a8aa7206c027883a8a9f06f413f80610401153604285d50aa5151e00481bd060614ce03582048a4306f4415881b105220941d28410885b170c89242758b32165423b82750bf105fe375879b0f9a03bc216840f02fd13d61628ae8899710ec004800d0b32165406e84830bf112f61398250816302c443b80b3102d12c623c8402816302dc058881c88af014422b44ab8012120c23f806c88af06f44bb44498012003406c847701c510be0068599095509d613a824e87970f2c88184d122350f2e26984d721f10ec6004800d04a2094c13a80da843700240de8bd48323064410d433993fe024a0fbc1bd067207d40fb8f9c86ef08fc1239120867306f47d381f11f710cc623d839c85630cc41588fb2866308fc12390f2856309047e741a98b3606f41a282b1152a0aca0bac91b0c76245a0a5c14b05360a7482c414b966e407a076c175029606a407682db06520c946338190865318ec31f8906864b252c320890282eb250c0a580ed02ea0b6c47e863d0d3e24fa148c51b246909b617e8970830b0d9418c417581da052c4a182db11fa18f449f80510ce1052e0d480ed029643d413684f902ea05240a6884d13fe10bc8a281931fa6061414891530652024c1928c2512590c96004800d0b32165420f842301b645d4174c4830be90a46004800d0b320a44509841f080e100c06d852f08fa024a148c1bd2142006c39b8f70830b43d40de90a10b36002400683c712522684049801b06523dc48a9852f0faa28420bac0ed0352052c136800f030a14cc33a89070d76202c09588fd0322166c0c98fd30522218c0b588ff0d1605d448291450a9e134426583b122ba11746bb814085230024006833f195e063418c88e106f60d94224874f25ed061647e81910b36003c2cc86910d3223cc0ba914509a24574250816910c604c41f7414b835203b4174832506ee052a0bac0090b2a0cc20a5c5330cea0b6c48386bb101248fc930836111fa06440a588fb0616003c2cd84a1035a16640de8595032605d488d90c91ff22cec54391dd046e08e42ff8291088e113c4708a8f067632bc47f816b10c505d6185867509120a3447f875f0eb61a2c39592bb242624140ba85470672148408d8ad303090dde007859b05d212840d480ed06ee050c0a682c9109a064c7e083a1073e102423c851716e2024c887852f088a15b21add2bb19b10c960d4832506af05341a7c31112210cc61e18517069d0c9e16d88f285d30d5c174832584da0c4447942e986160d5c07682db035223f40c8813311c206f4174908f05360a74193903e85d306a40c980ed05b6241c1b08533035a19d459d8a87046e08e4174429185220a5432a42e985b60a34464875924064944004800d037a0ba40e386551f5e0c94198832f01b222cc3a98d3c86af06a407681bd02860534164884d211e04cc475829b053a0254193c4c3226d0b5e1b28775063106a607682db0352086e27c8836835303b444782d711060c9c22b88850cea0b6c43d835b0352204432086c30b3616640de8513026621e417182c906ae423c6e09103052a0d3c581868f04b6086c1a08c5c86af221416d887b0c8206f416484d1211e0f2c14d829d012a12f41ab44578616221433a82db10f60d6c0d4880f0c821b0c2ac800f1bc613e441b8513085e451426884cb07961334628814122a6146c345845d0b1e1d44446442fa1ea00242ca87c9078a024c194843d22a50c9e4428675111e03b416d887b06b606a4408864105ae220c361859b001e00240068599037a1a4469b84f9106e04cc43c832705c60a146f190f521422c0c12d821b03de21d443986b90dde0184444826f102d0d3e00485950f9210bc1e242d7911e2214076859b001e129c25082d7069e221c24482db0797221443d864122ba0dde164911a85af223c44280ed0b36166433a8691111a0ddc02882d710f60d6c32081a9101249841e5861b0c4625c443c43cb85ae21ec44684a70b3606f41ab863506761a4c1588859025e051c41b4377911a129c442859b0c5e222c30e863b06af45e489b82db059221ea1a7c00f110a13d444780ed0012003433a868b1a6e0d5c1a7888b0c76115c404880b0eaa04ac176887906ee20dc16d84f886ef0d1c25381bd0e9a0bfc085812f0566216430d84b0869f03b413684f918ce20da136c0ed05b5075e219843504a503b62ca81d700a2166c32b80ed04cb0de416a40ed8b2a166c32b93030b2a075c076859b0b321a642b1812904ca1fec1ce42658ac6097e094869c81db1654389859b0cae1664076869906824c0a076c595001206f40eb87130c52166c32b8639001e00342cc86750d16273c1a7837906fa0da42ff80e301da34dc442888f110221e443b85590bce0994439825f0f7634e411f8db884cb01440de820281db01440de82030a6606b42cc85950bfe06f431482651286246c49a88f1115a237c19382e904be02dc1368b0306ee1e1c3c98169028a21c442b83ef031a0c1c098807b007e24e4076883300c6153449283cb125509b60de81c91a3109960d681bd0d861aec40289d504ca02dc2f389dd1f563ef47e788e311320a540f782910de509964658893139a09b413288db0d7222ba4eec0b70bce0c447e749d5921a239c44f88d504be32da4e7c59503ae01442cd82d50cad27364678cb7112512c62a484b08ce7) (q (ReplayFast.packedGroup 6 0x226c40c896f05ce11ac673417f801a02040508387001e06f40bf869b0c520d0c5ad853309e102061c3804d0ad2166c0078599037a0204260826b00ae1cd4283809305ca1a5c06fc0df012d0b960408c7104d702041c3826b0c5a0e7a135c08102ff13042cd8972821f11d423d8402810302040078137021e0ff40bf4267813606c602884f6821f043c1c3804d0a0e06c43398324836301342b485070126043c1c3859b0b320c94313868f085e025a087c387009a15a408785070662024a087c3fd001e04dc0bf80808137002403581bd0e8213fc1d64081837a08bc0408009070e01ac0af804d0ad2003c45988b7103621742a982e70a0611b40878741112209ac04d810b0e6a1c1c28382f7012611ec2e983248137224445b81bd00ae026c08888bd0c5623142e18986813706f404d410f801e06f409b810f01373a742d38e8e81030e1c0af81bd10820204117883a81032114409846d106a002403581b101021d0441c809b05ca32b419a8267010203cc73284f51ccd14d648185c311e90c96004806b037a08141178325113620e444888190c62216c02780811cdd0c960de800900d6026c2e08f090b4e3ac213dc1bd045e3c8c19289e71eb9069e13d81a68a6718b409c449b837a3d2c2d18f7c87fb13b42c78860870f01342b48121001200344c7833b881a01320afc337009903b6004859508720f02026c04d02be14f4076859b0b32068c578833b088e2bda19dc5990b2a20040d2404d809a14f404980ed0b36003c2cc84a1096a0694578837915c5067e0a59143033e424a16fc00f06320cfc19d813682bf013429e809301da166c00785990b2a0694578869106f20df41b5836d0d32195c28d83870a6613342a48ca90c4a14d40af82df22ba43d48a2824109a2235a16fc0ed009a14f40498af10b32166c34881a506f20df41b58699070e003c29984cd0a361524654862502be14d42ca865705be12141fe42df801a06f4051822b05ee2cec7b0415f8b2a166c32b800f001a06f424d82df0a2a1444314813b13a624ec11582f702bd14d60078533099a0e1c2cc859b01da14f457886990a3616540d2836b0cae013429a80928a9316542cd81a506d6195c1b6837d0126182c2a185358a6a152489991a323ba0c444d145498d3e0b7a29ad17522b62704879453381da166c29e859915e21a640268093001e14d42598a8e870f16642cd80ed0a7a2bc434c81a3009a024c00780090b2a08a41c38a8e82bf0024035800d014216f430e815f0a6613b404a8f2a82bf218c45988f511f6208423681110a92013c0af461d8b7a39dc0ac8f3a8b7b213442085bd079506c60d981b1102509ee004800d04f609c406e45bd85a60b247b8458f89da23a441f449b8c72146424d82de8a7b03b42cd85990aca14f4347836712b109de8998277238d0dc61b8846381362064231883886e306f41d9889511c60c441b845778b4243922b6c29b21bd0eb6004806f037a20e444a889b0c62206402783ac8ab344942d091368a9b168c737453d8b3616642b2869889db1d94276884a8a6723ac47082d3079512f60de8c3a809b1b14076804d00a216542c2859b0ce2195c1b582d48963152c2b6908b03ea433a242c1bd264d0c960de8f4d043e3e1217bc57705ee22e20bfc1bd0c3901362ca857f01da166402685f70bea10ec6b0404d81da16542cd864d009a126c16f800d0b321ecc192856f0a860db41288385071605fc23c840307b616142bf859b0b32059c225831915ed05fe07685950b361934026849b05be1ecc192856f0a8605fc1b68251070a194412980090f9200342cc848500da0c6434c858f014212c425e86310caa252c2f08946897b06f48cc912521a63c3c7c181f1043a267a258c00d014221a4414891d126624c445d80810b7a3e0a06bc0d704a50c96258856f064912c689981bd21c20db4129865102fe02ac8f481f31032229c318889108f2153444e43258012003406e832489370dac69143258b2a00243e4800d0b3240448d19133047e235c46a83a5084a234425891c685bf0b7c192893e809b1ecc2ca857f01da00242cc81bd009a1d0403584730bea05fc29981a706f60ca61be820285bf0ca44a1863d11f905fe1b684bc809b16542cd864d00121f2422e800d0b3219d429e849b08e611e42fa84030c7e01344568819114e228c44f889d0ab209bc31d85e10d6e468c8e3880d084a05fa026c53d093611cc31f85950b3619340de8641129224f441688510c76013416f8eb903e63b2a320c53d093611cc31f85990b2a17d41e3859b0c9a16fc34e82df10ae1904349884885bf013416f469d906620ac1e4863b0d2717848f4463f8b3216542fa894b128e20bc42988a9126601342f0856c893714f431f849b0b8319544a385c1124119562df85c3123d126e29e863f0136126a320c84d10ae18ec429449b8b2a166c32682df9e1e126c16f859500121f2426b8ee48c7f16542cd864d115a22a440c88a3107218c444d863b009e3c3a2b6c1bd1d6a25b47634533801200340de80dd08e614ca087c85d1162043c41d42f78aee15b442e421b85ee086a311c3db00d915de31180810aed188e40a808510cd1876350821d043e3cd22f3c1bd19d1096612c89311202245447682850d81163e2bf800f0012003423880dd04a20e140c689d3082e1e022bbc8270adb) (ReplayFast.packedGroup 6 0x8042bf85850575059e1008063009a166c0cb850d0f7a08341bc838304ca024c15c82e509ce09d4225816684eb002403684ab01f609d2184c5f708ea17fa106c201032e018c026850d0f7a08341bd805105ca06d427742e58b361654327420d80c601342cc85950576016c2b3818b06ca17fa0cbc20100c601340078599037a165410681970eae141c15d85670316099418d85fe832f065c1cf42bb80c601342cd85950f7a2b0c277426584fa0d040c54259869a0b92106c0510611065e031804d001e141c26287bd073a12540cb896109de09f463b818a8403018c026859b0b321654100836906c617dc2ff869908ea0b0c1cf4201809a003c1008259134e083409d425980121924037420d809a141c100800f19e204dc172834d0d6508060268063001e0e7c28384c5073a12540cb896105b506d618c818a80c7018c1c186b300c60dec1c189d080c7018c1be83850632018c1c281a78b361664571406380c6166c2cc81a700b60d8c57141b1853e15b20d3c26500c503be2cd8599037a1d0c17a82bb01de0aca063c24704823c6a031c0c7009a257c031414b837a09cc100837b04a104be11f908a815f21d4057881a81fb024c06fc1211549031e02680630242159c238817080c702042cd859900c60ec41bc86b31391029e0de82671f55018e04080a700c613240584063801a020400480e3013206f407e8063001a020400480e306e20c444678241037a1572053c063001a020400480e3013206f4053812f034e031c06f88bb041a2352097c00d010200240718099037a03f67cf82b1115e087c7e640df81be230c10688da81bf06f42f28877119a0a140a188cb107a015c097816910bd031e48a88cf0bca2432053c04d03620cfc3598081009a0264031818b01620bdc19f80c704fe16540de820305fa06d4004800f040a01841e0800d01c6131c2cd85990d2e146c053817108fa03f406f8403031a1fe412c835309da1a94300814b0dda418a053c59500120bdc1e0817108fa03f40c680a6818f165400483c1070e02c400680e30b3606f419880c7036a12f402b87431532112c4b1433f80c6166c2cc833f01df0d1c34840a7801a16640de8403014e0d4c0778247115e2354214841081df06f4077433f809a018c0c5808101620bdc1c38099036a06c41c18385037a080c19880c685ef14242408092831701342cd85990ac21a62063c377037a233c06382852131018e0408099009a018c0c583ad0a86003400480e3037a0cfc0538ca701620bdc79285a91e310cfe007800d067e2a4418c818d06f602944b884830126141c3b343ad80c615fc19ec6090a85062e0c58c7704f9062e031804d031609ae32d8092831711ec2a1406383160024031800d0102038c0268371016211f463b827d02e106d646588e7016e21e20c5c063073903be8f390cf15c2477a04bc00f027a062c077406381320204031838506820cfc135833c80c70134185808101320c641bd837d12e2018c0da8399009a00342cd85990806025c4d24371837a069a0dac00d010200240718099001e04f409d818d036a029424087b6836b1acc13540638a12003400480e3098e16644e9833d081211e40da839901260b743da83710162040c03180ef87fa03ba1b8cfeb16e23fda19ec00d0012038c053863701620bdc79140efa09a40ec5428f96813301342cd85990aea03bc04e809906e2142424080930ac20cf434c438790f623e405b88cc86e315d4077809d07390d4e36082b111a90d2e2d08e8a81df013432d80ee867716140b843318b8218c2133c2411f3908b601a835281df0cc41a581bd01de09e411640ef890a0cec07783670102057c026859b0b32099c049856118661a621b3c04d068b04842b38343984a024a19dc3310d720204004800d0b32165424283350a8217da19ac0db089e1632077c33106961ae42ba807b037a206440f88a708de09bc04088730cea224c05780ef0e0a20145e8817d1159096e7dc81f784823ffa0afc00d0012036c12981bd02fe096c0fb815f1cfa07cc73f43318b3616642428c330d210b962cd85990b061a4209ac2e502690c96238845905cf137404942e5801201b400680d904b60b9444988a70bca227a172c5c102bd09f6026859b0b321584347426b809a166c2cc81b50d1d02c60588881105202bc46a42678012188a12dc0b1048e23520d3d00f0b523eaa0bfc1bd0961057e0fb8e86826b002403681bd026a17042a590ce826b002400680d910e620644498631138902060268569010203b62c2850902e1028e2d3911e8103020402685690f66024a040c15f009a15a42cd8595070e0204286809301460cec076864f09dd028e026856901020e1c00481bd00a20c1c03683290349020604080a302fe0d1409a89d282ff0e1c1cf40a38102028c1c3804d0ad2166c007859907de069c09d831f01be1a62051c081070e05fc05141a786ce0b7c548417f809a15a428380930b36166406f868e81470024035859b001e06f409d863513a62a441c2838304020dc2040c387009a15a42cd800d0102028c050817f034e096c31a826704fa33fa133c3fd001e04dc133425b809a141c20d8092834f05fc00680810142028c03d838702be01342b481bd0d720d2c242822d04b609e4135831f08e2069a135c00f026e002403581bd07fa13fc41c8897114e)))) (q (q (ReplayFast.packedGroup 6 0x25a029c0090b2a0d9c2bf810f009a014c33780c708f231ec629876a818f0d9c2bf810f0cde1654029804d0012031a052c04d068a018c04c808100120034052810b021e062c09780e306ca0ec2097c1bd04a622bc2a18fab043e401a087c06300ca02640408009001a024c087847908fa01b406d815f04a6224a087c009001a043c494839c821f166400684030012165412988af11aa234c46d85d50d2a0612085c723014a15fc0c582651aa6182a052c0a5021611ec04981370315042e0528053009a00242cc8595041a19bc0498479018f0f0463784e6814b02040268009001a16642ca80a5066a031c10682f70739031e006808100120294071824d066a120c049818b04ca0c62052c04d0b32165405280930316083403d80af86ca1c22052c5990b2a17742fa40a1936a087410f8f2080c701342cc8595046e0d9c031807b0e4617e2031c36700c602840068081046e0024071833d021502860068081046e00241b380e300c6029c03280990b2a15fc050847b08f211f41e0806d02be224444f88a7043a059c2f282331e4502860068599080602843b780a48143029c11b81b90482096c034c59f1f75018e11b8081009a16642ca806900f6024c03185990b2a17e424180b080f7159c2ff4069848e02ac04c804d001200342cc823f00d2159c2b082dd221a043c89484e509be09dc0f28c5880d308fc0638247013202040499129043e21d405780b708ee22ea032c09901020134004800d0b321654034807b046e02842bf85670ac2038c16e8c0b0a86042c058827f020601941e0810f818e08fc894910d21fe087c21288ba814301ec11b806901020134263800f001a166404984490562028411a82dd0a3604bc053810f0482169c7dd410fa00e043c7fb412f801e003411a82b1009a131c12380c7047e3164894810f89261bd458440c7848e06f409740a18126013403180a1010201ec11b809308920264034804d001a043c1e382f708f202c405280a70372031c2f288bb0792021449341b9a00e3fac111827a834f0904803410f80d2020403d8093009a014c04c80a1034e043a0dac38513a5069e2ca80090782098c3648237012611240de839d0836081c23e80b10bce029c102854702ce00fc0358203110220a4209842b09e20d7437588f911ce0b8c19786d0821f08dc2248875117602dc2f2810b814e169c80340a1810201ec049809900d20134050810b021e162c1ce410f846e112444488c312be00240de8595126202dc053816707820f5c102410b846e112400485950b0e11ec23c847d1262230c1e080b102ce029a050c093009a1054006859912be100a03dc099009a003c0068599014201ec11a82dd0a5e024c085810f11b5042e049800d0b320b74457810b11aa1fec23b88d3103a02942ea80850935042e0498009001a16642ca841f080611e41e084e880f702040508877013222bc034804d0cea042c2bf85510ace235446f83611816236c2a1826908c21af440686eb0f9a01ec1c085d511a501ee0de8205007e09942bf841d00f603cc40e827f04060dec0da410b813202844578069010200242ca80930892042c240847d090611dc46988db11aa0f042ea8185830a069c8ce84272305069e2148425237906160de81671f51042e22488af001206f42ca810b0b0e11e446a80b10782059c7d58fa308463e820b3c167043e3f720b3c21f0fce401a085c1bd073a0f6c10240a180d206f4139824f04a101a6040804d001200342cc81bd0b2a01a42b38093040211d42fb8273151a080a04dc311146101a604085990b2a19742cc85950bea17fc004800d037a080404d406382423092029c06900a6018c0408167026e069a034c1bd00d2042c02b804d0a0e14341fe81b913a501a603481b900a6018c040804d0b3216540508167034e159c0c241b986f20962050c6b3009a1434283806900a6166c00785990d222a44136813a80d3018c026808100a6059c05081b9026e069c284850b00d206f4112824f86f6080a112c053009a02040318167026e069c28481b90142142c03481bd04060e0c18c41a7801200342cc8595012608040d38308840310ec1748334837302840b3805300c602040268009001a16642ca850d0606160419a855b0bee069e1b287e2826f01342cc85950ace0802050c05302ce09b40078137001a026402983030a9e0284031804d034e06e412782c30ab60d4433782250739093e2cd85990b2a1a3c1a093030af106e602680530606069c2cd8599037a0e4c347834106520c620d3c00f027204f417f8970832f141c24b416780a606f437381a681df003c2cd801e81372a344bb4069837a015c13f82810135014e0de816700a6166c2cc82b3068e25c4348405382ce065c0de80ef0e86018c04c8081009a0024006859906f6014417f82e50372093c02980691166225c29a88410f2a0714758406980d2050c41c4069837a01a40a1818f10a6211416682c90859014e439805310f5093e090850905ee024c27780db08fe093c2e5405385fe20dc43f805300d1065e0de805700c601342cc85950ace062c13285ff097a0d9416f416780c601342cc859502ce04840cb818b040309940c2c1850bfd065e02681670a12048403185990b2a024c23f85f482cf059c1c281970d6609f41008092841b159c2fa4201954a01320cbc1670716) (ReplayFast.packedGroup 6 0x166c00781610722159c09085390946141c1a14161809a14ec2574071809a166c0de826d00e24254150853b0a72112c2be816080e309b4038849b009a127c29d8529037a08140c788a4893f09b42cd800f0896007c259849f02c3013402c85390aca15840b084ab863e0ece18b849a863f003c004800d1a6e24440a28d4480e3126c02680590b36003c0de8ed10d460c5c29d85390ac2112c63f83b300e109b618f826d093e0a8624d804d00b2166c00781bd062e244c134844b13b2411402b82a122a109b6136831f0936013402c859b001e06f429d85390aca158422587b118fe015c0cf84ab208a194c8a842a18542238a0cfc1bd00ae013402c83fd033e238a255c49b009a016418b81bd00ae0024006890d1222238c21283a70f5a038c11b8a30863f013402c859b001e06f430a84b10a7614e42b0844b18fe015c25e426d809a01642cd800f037a0c7c136853b0ac2112c63f80570956185425ed09f11c6169435244ab803a16a4827426d8b3609b4225849b009a12aa258c49b009a01640de86a3212909b624f81bd04da425218fc04d0b36003c00485390962112c00f84a5063e0f6c1ce847d00da35fc03544b1809a14e4257c49b095701641348678893f126c02680590d45126e02681bd092f428c2d19168890b091c51844818c9a2bcc32b427184e24c94128447f8b5e185c326446f992a0e72236c4bf251911ae30b87d30a56128a234c3690bf5118603a893a87370c5414542df886a0b7a17bc39b05ed0d562ef824106a90f4e1658d6c877331647fb439b89660f4c1cd42f788c2039c17b83b888c30ef42c88597074212cc1ce83d1085a024c252843d000e0f12210c4210e6511668da85a1238911360a08090887f164c21d867107060c04365443b8b2624dc1fdc3fb0c5d10c6049850b0a221c52217c039077d10b6259811887ff1e3c21585910aca0ffa215c08f084316443c743ff812e1efa1a3c3230d620d1c0ee43fd86220c5c8a343fb868e1ac21fbc4bb020e127a19ec4b90c261272141ccff05060cf2069c0c901a601aa1ebc5af0c2e10c432643cf83ba16e459143bd89be13644ab83cf09b225021dcc0e702320ffa023c075008e0ef400883b90e6d0f3e1e8839c879309e45a643bd883201d42cc840302421cda1d6c0471a010e4e01b83db01f601aa1c7c4bb1861049625c8c53024a0e7a1c3c41b07390e1610f89aa87030f441cf43718b92039c01d8077011e110438580c10ac22aec618810485cf13941734367a40a336a1b2c3db01250d06120834086c7262c629825718dd04164c781051a160df464e435d85a607aa1a9c07712450d462d08f5e818b10a496480c4869b1344376433387aa081a198c0190036004c74742359e9e16847a441198a56024a002c43f0b5a04640738235000a282c2958181012613641de4235887e16b411a4119887e16b408c8a0b000a08d61e085ad12fe0602113c3131509046608c85ad12fe14da08cc43f044e0cc4002823525ca14bc2e384030666024c08c8d5c86830b4c1a09224868b3a8c00b902c86831084322433f85a62df219eccff158e0e1450043338b5a161423d84790cde13ac1de4331887e16b41e085c706620ffc23c865c866310fc2d683c10db214242e3852f0db905a606781691325089e0058007044d04662d6843f0b8e001408c407b847e01ea0fcc5a723990576282812b0e3e0e3c0fc815c83d7064c11f81ea865f143c049432d8f3e170c5aa432980564aea06ac2cb0626035218dc7eb1ed50c6611f83190e8a085a18cd20318310c26263886e8607092458682ffa5d209da15bc04d056d0b6628689c280c30c0c03092f684bb0274387419b847e2632075c25d065e0734075417b884e091c95b408d881e05ec00c808c808f001c20c928d0e6e0b640cd804704520f4417bc43d01250b6600381d50b220fec16c42e9805200d475342e5a51a1cdc55d82e38a1e0b7e2228092859f12d426d849c8587001c13a83330125054e1fb81528577172450342b987a613641e142b383ea336a153c0151d4d09f600a8eb484f710643744277805635ca012c031004909d61e98b0484e710340d1856b078909b600e904484d309a48af8529229109a6292852722a9099638c825a84b3091c12c40258056009473f4263804a1b8a12dc4d3059a055212cc02b163d08ce54d831104661d6a127cb1115062a6a125c51b015108ce9098b90827f1e5c09f4225953e11a415392f8827b13f409e4223879e14e2106ca5707aa07943f283c083cb15bc34a41b986be092a0c5c033192d06160198a7e82fb01d43ea4167837e152a078c03101e1030622080c082bf0f5419641378ac60b3a097c0311835043e2af86ba821716b463d40db8b8a3212063c44d136102be2878124814b16bc58c4097800e002c07180db012e347c68540998b4e418204bc007001624a468640818b4e3e5203dc0271601019620785232491014e2b187ce809b013432d805280c70c4437b821680a7014c03185dd00a60d9c05280ab010201342cc85950126062c057807b095e02c2031c05306ce11ec4ba405386ce0294055806300ca0264040804d001a16640de85950cea014c049856104fa062c10682dd0616094c44988af10ee235446d80b10a86237c28e846102fa20343e686030c0a17542df88d311ba34bc02885450c52)) (q (ReplayFast.packedGroup 6 0x12c09483c2816f15bc03c40b180f202c4069856f016d034e02680790162166c00780d31aee024c239826d00a60e72069c0b101660ce2058c01f062201e40268059001a16642b385630ad6029c488891302da21940588443080a094c46780d30912243c09884190311034e1aa83b88163013402c801f062201e42b18913014e159c2cd8595010602c435185271fca1fac61b8721236102c603c80a7001e00340268059003e0c44004856b1a6e158c0588912816f00242ca809308a6143428b83c28167013400685990afe14dc53140a78b36003c26a4079815e01e40268059001a16640de890d014e100c20380ef119e03fc05b8117082e02cc1a140b7809a016403c890d014e00342cc8403080e03bc46780ff001216541e2851b003e003c29585650bfe1c9c69b80b701a5045e026859b001e14dc6bb8092816708640048595078a00342cc8403037a105c23e84790166148207fc1bd05b2105c23e822f104622d4059c0b3014103be2cc800d014e101c20180790b2a094c2fa80ef08f60b62077c04d00b22444007800d0012166405384070ffe03fc69b40a7809a01640078009001a045c69b80ef0276244405380ff830e053447940a781de013409d853b001e003402c8009022e34dc48685990b2a233c2ff8727016e029c2d48c7f201d03be03c81970a1a013402c8913001e003400481171a6e166c07f8a8d01de058c251813102d621920cbc00f022e166c25280ee822f013402c801f022e020c98c836b059223ca0c8c04d0aca14e20c3c5990b2a094c3ba8a8d063a17d207fc04d00b224342cc8595119e17fc39380b71fd61a8c809407980f2013402c800f0012003407f8117015e351469b8187122604ec0a28910830f013402c800f001a045c0048d37030e146c0cb8190833f050c4794197809a0164486800f001a045c0048d37119e02dc2cc85950bfe1c9c3518fea8323243446780b7009a16642ca8fc3048217fc80941878a36013402c81170b361dd40b688650896274a09dc04d10d504d62ab8b0e822f166c00787f7081a129207fc07901de103498c836b015e013402c800f001200346a28911028e23ca077c083009a14ec00f8059001e002400680af122634dc05885290a4e089c7f240b1816214940c98ffa8163064c7f840af8622007a041c04d0a76007c02c8b8d0622244a03cc01f009a01642cd8009001a16642ca8083138e0f1403c8657015e0f2c1a740af80f2013400685990106271c20385370aca03fc00f407980f2013400685990106271c00484070a6e15942ca83c50afe146c201801f0aae2c3c4e585ff0a86034c0588419020101e6026800d0b32020c4e38009080e14dc2b28595078a146c00f80af01de045c2fa82530a86034c03c821b01fd01e600f804d226a43fc88b831300f1045e0068599080e013404185370afe25d207fc4f9059206444fb40ef8e8202ba069c04d1fbe404c7fb8fbd0626268a057c04d001a16640418009080e14dc2bf840300de02bc20c80fe815f118c004806f009a00342cc8083080e14dc2cc800d080e15942bf859512fe1824129854301623a22041c599001a101c201852b12ae166400684070a56100c026800f001206f42ca85850fc2068c04188c7032e12dc39a813b0a16061c699806b0d6206a432e82050c122a3409a4083809a166c0078083096a128428583fb0c65020e2ca80090fc20f04026807107fa007c2cd800f037a015c04184a118c2144414280af0c9a0b6a057c7e911f1020e2cc800d080e14ac3f0833a80e3165400487e1078216640068407003e013402c800f037a24246a2890d00e2015c0cf88e3074a244424a84db121e0b6c08b809511e501c62c2801f009a01642cd800f096a1284235890f0a160b6c31788f307de02540888864803f16642ca80ef046e007c15883230bfd007e0778237054201c4026859b001e075c29b80af05be35dc0de801f05420134077823703ae14dc03880af05be231c007859b094212d402b82eb00a60164004800d065e034c064846103120ecc48589091a8a208c471808310c90cbe00f804d00b212aa057c01f001e166c150804d01de08dc0eb8537094201c42cc87bf00b20024006840301ba0ecc057847d121224344888093074a231c25a819e83af0024006895481df013415081d70ac214dc24a80ee83af013402c83b3119e0a84038859b001e0cbc1d3856303ae14dc6bd8092874f013402c83b300e200342cc8403037a106411788b5074e313c84d43a7843e08747b64343845e22d2197c04d00b20ecc48888cf054201c424d859b001e16543268175076a1d14901832f0ac6075c29b842d09410cbe87a81bd214224440048595078a24348a283a712990c8e00f804d0542014c2b1800f0b3614dc19184a0803f0a842b0859b009a14dc0078495003d0c8e1ce82eb88e60cba150c49b009a016433c804d00b2126c03882eb06860a8413683b3095e08dc48d867712320c8c45a81bd0a4e0ed484b90ed0e8a480c0e285fc895f0ecc038826d0b320034203849b009a0164467852721da090411f915b088e3f2224fc69f0c990d0e2cc800f00121efc36c82b104a62364467867d11bd0bae2cc800d00e2101c090856714c605c2150c07104da126c026805907fa44ec293891284db166c007800d0b320bac2524161809a27ba038c071009a) (q (ReplayFast.packedGroup 6 0x460048010826b00242ce413198fe21ac4ec412b80720832094ca7103d1022604480ae822f07245da40ff8d6a0d0207ec7c10e7103ee1578573040e019c07640ef8b5e0f5401c83c303ca13940b840df92ce037a076c4c3027e0e8206fc6a701bb2fac66a40d989a60b4c5d792cf025d035e21482490459034e5c78beb1341032e1658bb525760a3c39e81db03da07a2064c2cd031502ce25c8c530ee20e7a058c15901e102be043833d18a60ae43fd83c48113137c26c84b90702024a042c02d177d020e0048d0080f314bc1cf807187ba0d92035c4b918a601861cf8409078e17c2028c3c718dd013e2b8806a809b186420e84b91421012e30c8c5a803f0d447ac400f85361192006c5a31d0d0026057804d00b2003c028804f0096166c2ca865700c2233c1268a9d009a016403088cf001e166c02885950c9e195c28588f3009e012c00f8009001a166419a82010196024c27089c70592020a007c0510c72013c2ef804b003e013402c800f0012003403c837306ea01c448b8085066e246c69b80610abe233c96c824d101604ac16a85d705f20bd444c8d4511c6057414f8662810b01442cd85950cb2193203cc04d00b2246c0288639009e177c025801f009a01642cd800f001200342ca86c300c2233c1268071122e193419b8d37035a157c1b092d91016201409582d505c20be417a86f31a8a238c14c866280e3013c025804d00b20184467824d01610186027804b0b32165411b84cb0bfe113c049825f009e012c22780510b36165407e864c80a3013c025801f009a01642cd800f0b3206f42ca8061123601e4467848b099617fc1af8093088e032427981611046244c0d98261010a23cc19b8c6912220e44170805105ea0a8c48b817500e2238a042c04d00b2018448d804f0b2a166403c85ff0096111c0b089130aaa233c064882304c206cc24584cb012613cc1af85f70d86177c00f81bd010a0b2c15f81df25b22264405881108ae0a040958b03122e197c14c820305fa238a042c04d00b2018448d804f0b2a166403c85ff0096111c0b089130aaa233c064882304c2132c24585df0156003c0dc80830c7a10c448b407980c2013c025801f009a01642cd800f06da0b6c0d288f30ad215941648911146e12941e54061809a01640308327059a007a030c00f001a013402c80091a6e013c025801f037a0b6c4798143059205241ab8843211e143406e8335046e018451888990386071c66e40718d8e0a7414a872e809f013402c804f1222012c00f859b001e002400681bd0b2a01e416488f305b6155c03880b3063e021417c841f02c20e4432682d512261464183837906d20a8c12a88cf01b22fc412080f509a208ac0c68f7b235a22d4432808912f102ce16d859b0b2a0dac32680b180a20b52042c009001a02c40714071809a016400f8079059223cc025800d0b3201c404284070a6e15940eb80b186d20ec2042c04d00b2007c03c82c911e60b6c027804b0b36165416f864d00a2146416a836b063d01c60268059003e01e416488f305b6013c025859b001e1654250807105be14443264071801e166c252852b00960024006859900e101e60268059009e2444025859b001e0024006859900f2021405884a5016601c6201898f08fa024c08b88c700e102ce027800f0b3601e405884a1009a0164488804b001200342ca82df1aee14446a2864d028e0c9a058c04b009e013402c8911010a003c2cc87bf0b3616541e580b3093e024a042c00f0b321efc2cd800d0b2a1114203852b0aca075c1e583b106d2195a03cc04d00b2013c488804b0b36003c004800d01060e4425285390322075c69b83b1029a0da4479404f809a016403c88cf009e15fc2b38569121a0ec448d837d010a17843058914810b013402c8079119e013c2b3856907620da4479800d0ac2244c2be859905ba007c1648cca809f013402c8079119e012c48d80ed0126013c4868085090603ec48a814b0bc205fc44c4085809e012c004800d131d013e076809308ba013402c8079119e246c361804b0156003c004800d05be048423b847508e2035c29c8909104624544858d37122606cc137853f0abe013c42180851846140448b805102da219427d8d47121d021648581bd010a09c445a404f8366140c027857b0de2104a03cc0790096002411b800d066e038c06f80dc80f308dc025804d00b202c4421850d01a603742b4807901250376004800d01c611242b3809281a7013402c88f30592007a05bc241238d02c6026805911e6007c0078009001a050c1648d370ad209ac03cc04d00b2246c11b804b00f214e44898ccb0e4e178c4868475122901e6004800d0b320d4c21a847d01b9012e0268059001e002400680b1016e10340578d451a6e067c0588009009a0164006800f015e351403c80b702422424281840d1a6e159c025813505b6191c48d88cf0c72245c1af855f05e6034c2ef843325b2024c40585070256243c32f82ed0c36162435688e281a70b6c03c80b70242159c192839c816f02bc03c80b70ad602c40268059063d02de05881a3009a0164057831e814f00d49449274809702dc053804b0105029e03c804d0b36003c053839110fa114a025c04d00b201e405880b7003e0b24057800f001200346a288f305b6012c2b3856b1222051469b404b8b3600242ca845305ce) (ReplayFast.packedGroup 6 0x2ccc77841178da6480c165811703d10c0e2138302867f00b4369920316190c6e01686d324060a9452f91b88613297c8c0428d8da6480c5938a5f069d0a068c4828d2301061e18d833f009a003414081870c320c2219fc04d0681061e1a08425030e00748258193066e414482486cd056e41320c3c18706810c2625d8d570612128219bc4d705a6102a0c3c425005a061a14cc425030d0a0614c800d066e0e3c00e8280866f0a6400e800d0c32112c8214299805a4aec14c40d78b46415a040c42707f1003606b81b301ae0cfc00b80810019071e26781c70fa1048e56081231a063fb20efc1d103a63372040c0d7067e0074026808103bd060657292f3025d0206040832f0a4a060410384c3078e0e842048a1f245e0faa0efc0d7066e077c1a6c3d5073a1f7c618433781ae013419741d783262a4a06bc1f903ae035c170c52506990a5615b905085230b2c00e905f030b297c967818484ef3bc42cf8ef284b7092413b92ef1465035e18d80d6838707440e589aa82eb10a418140d7809a075c06b81c302e908b615b8ef882eb177c8a98175229a1d1414841c383ae133c1ae40d7867e075c02684d1229e000421480d7075e070c3bc92131855071e3d387610f3e480c00081e9038e345a0ebc25b03ae0cfc00e822d0b5a056415b852505c208fc18880630b464b1c0bc8337052908b615b822d0fd6168c8cc4337a426290a12dc1d70b8a0cfc026825b0b5a005c095833684b700048c091390326297c560873d230e1c640a2825b2311075e19f8017009a0d843d2835306aa075a1b0c33f06a20d4c2d191df07c647a21afc5a31e150d5e00b801d1d3a13fc1c243558b5e168c785803907aa2dda1a9c9830f12480c0e58bdc86a301343d2434f8536417a0bad14b229e07cc0ba43438b4646e21a0c5a722990a6611f802d0e7a1d2c14c433f84be022a19dc5a70b5246fa19cc4090ec50cde2d38ef2830316a40c0432f8b463f9a170c5a90b46459216ec5a9236e4724146c1f303d102862d191b4809b1724026853111820134050895103cb186429885c903c9013602682e084c31eac86140d18b463f2a045c5a30115013616e826100ee1724026803506220b2426880d105190c9e59d90d6864b409c2cf902486470b54869404d809a098404782e4863b167c759426184c2028616e831d06220b240508772863f3eb42d08fa6863b0b7418dc31115090c1e867859f21ad0bf6759859f1d610ac615890a885f33e9c2cf8fa885eb3d0c0028f4c85e7311485442ed9e9a006481442eb8662398c00a8f2685cf167c81342e5a1520b8e2cf90aa85c30134861859f009a431216ec04d05750b6615b909c85ab167c86d42bba132167c84d42b18b4242ba150cf430032407a053c2d309ae029a0dad1d3056e473a081c243036a040a14ccdab163a4582026c04d0b922aec2b782e504c20132140d0490502412a0cdc035255a3562026c04d00db168c2d38f7c809b01b40cd8077003601340fc806d0036168c60b815b8b4e4582026c15b0099083e15b9070839b4b2493e80dc809b14c430c83cd009a31b20cdc06d006a066c35485c900364aec10e801b0e96168c9398fcb05423ffc3a381452001066e0368035047e0ac414c81f31b56066c39c873b2426492c58e8f6d0622083c0e6828a85330aec15b803505323dfc3a281c52406072c6d742cf856e459a15dc31b1f05037606e88a0856308fc01a8784809b1054298804c854b135c19f41758b5605d2150cfcb19a2400a14cc23f053208747bf8b111ed509b62678aea813b02744c741438b5e050a115d2bb0e7a336a0eac03902c101b603681d504ad06062d1900080db095c036808f8b92023c297844100760dc40c083be80db01b412b800504da08ac00d80170a9909b6013802d001908ae95d873d0e96168c115819b19b63ffa115c1f112da09b4737406d84ae172401c806d00ee1ccc220808f0a5e08ac04983d906e20efa036c2570b4601b4045c5a71ff901b63fe840907aa00e4036801b003a3ccc7be83331f022b847b5406d847e00b40cd92bb0dae07b43a586fb00da2c740728f7d043a022a14ccc2b1726083a14ad0491f261fac8384291847e2c72142c41906a60b92140c1f3070909c60138e8284df16a42d3919e84db087493941c5a5761cf43a58cdb038a49ca12fc02d14c207140cd40cd84be0332135c02d033509862e480cd8e6e106455d80cd0549095e2d1825684bf01d439b928d157612b417142578b4e464a116c5a7227d08ae01c844108fa263a0fcc5a303f1086e8e78ab323a507562e481d4841b00dc00842038a621724100c3630679079600583cd14c601341cf82570939077e2d18fda83af168c8ca41bd83e226245f241b98b4e45620d9c5a31fe506b692a8bec835309241f941a5a40a085a0d1c5930b2249ec0d7419f897230c20c8cc7f032227620cbc51b067906561e3840914d9064626382908317108c51784a70751061e5098c5f157105fe166802b176905d690192150b8a00d493a85fd057a08dc30f867b0bfd02ce05981718c2e15f429c82ce82db02242718617094212cc240416b8f462bba0b1ca6715b10026004870282c300241d6415d80120aea0acc009188d05360048bf28297002457d4149801248aa0a3c009188105160048194828700244f5413f8012487a09dc0092435))))) (q (q (q (ReplayFast.packedGroup 6 0x421a051c0a3210d059e2d4912282bf0c5c3ee412387c642aa08ac1d702be07ac08a859f024602d41934123816a0adc09185250aee0c444d64115816a07040f58115000214942cf90ab21ae0d5c21187890f1a485493d83ab17d6124208ac11502cd060608f88a0822b057c0f5859f022a02d48554167856e02d416a41158fae133c3cf87d08227000408a8c05091e044c3bb415f816a06040b3909702be42740d6834d1d5106b600381f5035a0a048508f9f0b5e029418681ef88721a520afc0b5056e16b4850815f035a07d4754416782ce02d41734167830207bc0e08015069a059a107c0151d5106060e08001016a424c84b852503021344850923505b1060629284d105a606043e8832d149907be05a9096838307040ebc04d08b507060eb8bdb0a4a02d40188bf914364aec84990a10e7a070415b8ea9056642720ebc0b5212e00c40eb8b3b218d07ae05a87aa83af02d415b8cd12191053e003814e82a71dec90a871702a5070619c87fc82cf0c7405ac5a30382005c00e801b016a00340fc81d711ca059a0ebc01d0b4e2b6a0e0c03102ea0c4495d874b042a07240e083ba83934aec3af8802838f04fc74a41c58b3e45620dac0f5135e0de450041679e6604fc74d40b5816a0d440b3800d0016001c16481b38a4a0c4464387ed15ce2ab205ac5a3016906b6269812f25e61f4205ac35102ce0034003800b016a06140188241038a07440e583670425061e93e86da82cf061c0ef8166830f029c0b3c00d02ce006c00b85a31ed604fc76a41758b46056a0b3c04d0b461da4018823a82af452c2cf914c81e74b2491b80f2829f1cfc51a40f38846256c38640b589a61f4422a879f083e0aac90180b4814f0eec0e48b2681431344069407f9dda0adc774406f8b5a0562006c04d001a03cc2438619020e061c053806f003a01fc05081ad034a1cf462984b9259248dc087c40917a631b2050c01d0b46028205ec2b71d3d0286212830303ae083c837407f803a0cbc1489067056e05d4831406f806a001c05092bb0e7a1d7c03781ad05360b42037c5a300fe0f1c01a86d3055619d405e82a50592064c1dd814f03da07c40ab806f02ce0adc78740a7821e007457c8f8d15da10940f98281014e0a54826410f8682034408785a322c60a941674187801a03cc083804d036606d400e80170372061c73d8f8f033e06920c3c1070606061c82b8e9b04b641ba0dcd05320be3a5c560819f20c906d60838c390b463e4c14d80310daa2cec0f541b3801a03cc0838487009a06cc00e801715f23e34749904315da04ac0f982810b5a41320d9c0d10682043c2d18155a27a00248b140f3801a01340798155037207bc0da81b30a4a071c2d1899503d506d60dc82e10b4606d2132cf01056e3c120dac4250606075c0da41ef806a299c3c881ef0b463fcc1878357099e07aa0f7cc39037306e4068801d084a0b84576819303e60cdc140915b056e45720dcc1b9036600d453387910a4a0d5c13685a303d73ffc15b9002837306e403f83c7084a299c3c8852516620f9a0aac155036605540f58017009a003407985a304ca3f6a0aac1eb002e0004026800d01e6001c0f782890592064c181810905ba297c560873d0e32055426389bf05fe16b45e183c307aa3c0a17fcf010666476a16ed18d1dfa096c8e742898a4a0b240c98311155907be0f58017003a013400680f303de2bb40f9828122b644ec2d6812b1da50a06213824905fe2f720f7c1eb002e013400680f306a60a040f9819303de0a2416e82b7070a45aa16ed1750b5a04240af8edc8513450415b9144850307ac026800d01e60d4c0c9818509a61b7c94a87d083d7013400680f303d606cc2d18fdb0476009c132c34d1d0d096e2d6812a83d730e40dc800d009a03cc087802d0a4a286c2d18185859e458a091c5ad1785043e213870081e703cc087801d030a3f947f38fc71f2207cc16484d10245061600e825b04ca07ac8d491ad056e46c4164818483d7007412d82c909a207aa132c01d02ea096e12d914b15f20adc0f9819305010286197800704ca028415b831a84cb00d436b92e7069e2c6c214824903da2aac53780ba821f03cc1978a8101420adc152834281e703cc00e8017021e09947eb8fe71f223a141998ac11fd9099600e801705ba0004144819302120c241ae82b70b5a2f0c1af8a5f15821cf413291c886bf057c778435da36a3bd4560833323890c268c28309056e1cf4132918885bb46a482e917f1dde0ccc56091ae85130b24586873b2496074c144410f9f8e452c57c81f30326043c140d15303df2974097410fa27203bc76840f386820cbc01692bb0e7a0cfc05082b7050216b45e182dc817b00b436b92e70dc61e4495d87c50e7a092421381bd16362edc03e80bd017617ac2f681ef021e119c40686eb0f9a03cc4bd860686af108c5de425ba29e2be4214825a86ab1b8c3c88bbc801b003404541659d16059474642999f9616847e8428d9fda16947f441ad9f1a297c7c941a59f322b047c94165859606b40f4400d801a23940b24187805a08fc18881a51b5505960c38357051900f625d803d08360592146c28d11ca0032146cc39005a0a340068299001a0d541ae85a3001244f21aec1bd0b46458a1aac187001a0d541af8ecf001316b4004435596663b52146c04d005a0a341a0434f837a) (ReplayFast.packedGroup 6 0x2401e80c30306064c00a836883273a2459d8e7e83070d9400a81831e2a0c0c765418382723b146a78ec6812b00f430c8039033e0f540c18c310ffa12cc027825d03ba0f3c6a04057813e015c00480c3007a0d9c0c980950689064e1b38225012b007400a8eb506063a9a01ec1070079015e04f82db0c32030c01c838f033e0ae402b827303260b241668095003a423a0c9c193036202d418f41b19f1600747ce419383262afc14e80b5060606c214ec29d003a0a7c846429da0360a7481e43699f163e6c5598f9686cb089483c8303207d08963f58225207509ce13987f725ea4c5214cc23f017d04e61658138844b109c12c4139800204e204fc09f02db185c27185af015f02bc0b68007035a12020b2c77302ab08646674131862602fa04fc131013e030c000816502be0a641648ccf043205543b940e5834a041c07284bb03ba089439a41a5834a397c00a8f16834b00640098e7a82cb027c0344131813e030c098819f0aba0e3c18f801d034a3e32098c09f018600041f08367020e0d94098831f002e27b40b28e8086cb0d94061436786ce39f400e8e7a86cf005c00a8f8886cb3e7400b8e7e86c70b3c878409f813e057c1594361a2ce167c8b742d18b3e43c20e0ced500263daa05ccebd00263d5204fc0b9013e030c00082c90273333c10c81aa81cb041c25d85b70f2e493411281388173030c00082d100720f5461887fd097612cc204804f01ca11f40e083bf083e0fa43c486ff032602e2168c2d106bf44bc2cf912686af3b340098f6285a3030c1f082d11d9644b400a903f020e04c40c983150a521fcc89b434f9d86167c7624327864e39dc00c8ea2864f004c00a8f3a858739bc2d08e7483533a6c2d08ea081d3004c00a8356813f030c1618327013e070c84e90a30352428204fc001069e0a04871842704922c3439e809f246e02ec03e80e908121ff475d435d9d720054816434f8502072c18191f883970b240e581d316fe04ba193c32720fe030c193801d002e0d3c0cf815a869f0f8474981070262056a193c327069e4242193c2c306ba0c9c0cf82e6864f030c00b832686bb0b440c983150a5233d4213913286af3ce42d08f3285870a54161815b052a0d5c980828185920a021abc29505cd0b0e14a815b052a0b0c980834f85a2423a161c0c3002e0b0c19382b98b5a00e41ea82b9086d0c9e2d18f108587030c00b85ad05860b46166828183260c542948aac81a31cf43a58b788187034406182299f9a167c7e5415f897202246ae843e82ab0c4c168900481a303440af8155050200b41a9822882ab057c1a98155064e0a0401692bb0e7a1f141ab917522de0d3c8b34357961a0ce21a9cc53097202241cf8d5d08f20edc226435183b626dc0ee434f884e1c920aac28105a60c9c0af80d1005a0e8c95d80850e7a0bcc0aa83418b3e45aa19cd1f30b4a47da179c6d515fa07a20afc28105e603440af802d04510bce1408327018600b4371879125761f1417982d322ea45bc213824906710bce140808522d6167c179433fa2e616848b1433980fa17342f540c385022c9c14780c301a10cde5308bc904d50cb682583298b3e4122193c2950502034407e82b2863745e42d2916e85670acc167c59f17450ace159916081fb312459340d18502034405a80fd1f3e0a0406880b501fa0eec7d381f51cfa067c16740fd85020c6c068832709c616bc01680b503264aec36b873d25ce0ca484e82c914ae03f2194c02d084e2c92193c31b0502034405a832718720206040909c836306c48144327a1420cfc870431b8012034214ac5ad011103f675a8b29219d034607e80d102bf16bc27180ae81a30a540af80d11f3d0bce8b1916722d206a629481a882bf0a540ba815f21450a5607e829505f2184c14085a32006067c22582cb1d0e27b44558f92852b03f41408295011216b42d182c9077602140fa819f1d690a5614083a3052a029c96e832705e50a5604480fd82b60a54140831d0b5e16b418d85a30b42437c87380fd21c90c6e2d7831b25ba434c193d0d501fb109c12480fd176d0c6e01685a9022e47b217fd0d51616433a14ac2ff0c2e138c390831a82b70a540ad909886370a0418d831d85ce0c7a18dc3290e7a302217fc2ff05010c3e1738309a1ca168486942ff861200c417382ff14e62cbc11f8fb086130b24169894521410bfe14a909885cf168c2d385a923c10b767c6842720990b661888c5485a3168480b42cf8b42168c7d642b38b4245b214ac5a10b46427a148c5a523dd0a06140806980d23ee2140c2910b5e138c14082910b5e022414880a30453185c27185af052a146c4d9849d000e08a4240429589c62ae420f89bd071211fa148c02b01460a5414886e30f220b3c0a8859f05650b3e1528291852a028c87791250056186495d86e30ebe1e442259037059a2c8489181510522314a14ac02b05290b0e0958eca852b1b8c3c88295054a02242d683e118a6102403e8ccb07d50ace8948c53081201f2152c59f16a105e63af874b02f10a5637187910512448c0448c530b5a0a46204807d22410a262d2911e814725f4051417f853605fa140ca57004909d62d085a3211905e61898b4882d305e40b442158b5e0b0a076c0ed0ae5075e20a83a0838312cc4a040fb81f6312a0d6c5af04e902d60df80b4827b041c09e416782ce)) (q (ReplayFast.packedGroup 6 0x108c1784235803208d2030c4bb00c20e82175d0c101aa42fa0cbc019258a065c4d041e383c60a9485a8423210a090485a816d05d5078e17a83110a4a078c05142f5854a1d72178c669166a3562175c2a310d90b7600a902e85a72b4c00992bc832f131c0cb42cd80ee0b7c97242b9897e084416f852f25c90ad600980d3899e034a152c3070146013412d8b0b05750a7620c8396853310041ef42958c26112a144c77f18d909fe81692c51ea1096e12d90d484eb0064069427397d21d2c02e425b8b3e437212acaef04a3148c112c4a718e9072e00b81f10775045e0e5811683f300240cf41eb805a29c461041c5862609720d2c24105962ecc2ed419f83f20982080c59f1eb5013e1ea8039066612fc027847d02020e2c13f8b950bdd031e18981ee81730b2c5b340b7859202e2006c00d033e055a006c225033e071400680ef07aa031c01c839f016e07ac128845915660692128c39f094e12fc12a83bf098e2d7424741eba17e2acc85d40b7894e02d42d191b9175a46ea006c0ef033e08940e283d5001204ac1cf85910b2616b425380b7016a07ac3d384910a361a64347830b001a063431681dd03b608640f689ab0ee60b2c7f7400d816a00343f590be83d71b943b08b5703d502de129853b00b2094418a8527175a02dc5d34251a3961fac7f84225833e057a10dc02d17122bf45da41ef859200c40b241eb962242ea0e2c19f001206e68d4859f2355067e1a6825b0012067c0d8c1c522ad067e00480ef033e086c2cf91d500122acc8ec419f8012064a0cecff30b3e3fd20c9d11302ff167c88a416d83d602d486141678dca2d620afc1b1221100260b68008829f14a418b928682673e042d48f4882170b9c044c1b9219a169486840418b3e1e72004c041001228dc26f84d90076042c0494041808202240af8363067e0c6c12092250e72484c09985a1076a45a2099c3b522f50226020813322c60d4c0444133808205fc05a8353001200ec0188133214203444729051167a2fa476e8f7107aa30c40a7813a826709040b38009244a1ce490992730432056c0ee81d90b7223942468ca5056a30c43fe8379026609444d78393083905fe1a98362825f0b44877404180820b6c0bf819300b2057c19c82cd00620c444f28bdb0ee61d640e58219240619b4667812f17ee16ec17f4193808205fc1a98339059a00c405a831102ca437c2d090ce82ff2cec02040b9806202e20b3c009007601dc22080e7077a05fc21581610a5604120aac01501f9049e13a816680830104072c2a50512448a020c613033e112c10780e50b3e3b0c020903681cb3b1402090388173055460140898b4245ca042c03b03dd020676a859f1dad010e178808c80830c44020400980120894040800901120ef417b817f0832064c0728229017200940428315008502e6806859f20090216801859f201502060048225077a0bdc20c8193011205fc0028085017202048ba90f3062e0c62040c2271d8e3d748998013010102e68fc9135018645da042c009077a0bdc20c819300b2001412982250112057c336817f004a0b6c073860904e6067405c823f010a3b7414a8f70810b0b4c0428b9d173616cc0e040b98172049a0cec31505320b240ce42998ab20c5416686b517f509ce004817f077a0bdc01284190326022413990f71ee63b7c14ac01316e909ce0128b3b06ae027a12ec02d053106f67f3859f1fd106968e485a1237100260d281bd001206320dec16d02bd06960048353031b06342d085a5236506368db859f237d04e68dc859f2381030e11f813914e5022604480c3077a0bdc11284190326057c18e40c3801202241978fa281130e8c0c68089034a001417b8225009a05fc20c815f0186438485082c90379030e02682d3037a438c84e82f51d6a004c06141bd805a09240ad925b03720c5486a41b98b3e29920d2c08900121d72044c18d0112089405a81a482ff0ef407383d5085e0e7c21e82fa811300240b683430012022414a833a8113063400483a30112164c225817f010a06f400e81b9208906c62cf910a831b063412e81b1044a423a12ec18d04ba00141de82f70832064c845907f21223cfc35a831501021a0c00c851b07ee406a12ec18d03630024841418d836206341078225877a0bdc07383d7042a26f41cc846a841f44b42cf9124836306341de82f70832064c31c81a582be0b9a0c9c1e5099905fe8a79063003a05fa0c6c0090b464422044c089067502161698084824f091c05740c3862a2322057c317146102061898080813f0c4424240818056010a02bc313090900367da800d1f45012e0c68015003239ca00fc3d1070d002600484e30b5e027c30c80ae8013027c061801f0012049c025803d807a005400c8e66807b3a4c0098f2a8013027c00480c3013e007c01e808100ae005476b8ed51d7a3a043668ed8812b025474980172039025600e820e8103027c01e801f01860ae404a8057003a41fc7cf80812141015e7c69051209a40c416e83f8803f027c00480c3013e015c093804b034a0d4c0c980150032007c1818e72832704f4181818d9e6e004c74f413d9e52004c748404b8c32041c25d804b027a1cd426c818d07064bda093c039071e0f5461884b3009e22fc2598619028204044a7838b04fe049c2f7418385d60cc400b801d1cc1015e04f8057012a) (q (ReplayFast.packedGroup 6 0x22411541d78152075c29b41ad811232620c6c0130141022607d8088814b00d4138409799660b3c04acc910319021604280950216081c261804500ee30f4030814d088e0d5421d843f0cd61a1204ac0850216063c0cf8969040e0f1c2918a4d18790216022807d0546021408587cb081225a41f5859f05761e3463990d280fb00ec22081470182058404a80970ad201f2042c045007616bc05281ad010a024a13ec59f0b4a32cc68480df23d902262b98c4b011209e43be426b84d601c41ce426b882a01c4477425b8e7a1d7c609424981560924022406580260192124c02d047e0b0411581c5059d08ae2cf8290832308fc0168191254e1b940f38bc9179d08560ee81db043207b44d54115806e045204ac0e7012906be03b82b8831f0a1412d414585620d2209ac31906b903b617182ec81ab0bbc15040bb81ce085204fc0610605022615780ec80fb11141ff406f88f60a0a022c2f9026a01140a281f9214d0116051814505ca01bc0228023060d011606a806f01120134006802d0f96102418382490eba109c03e809f0f121bfc90180bb17ba01146a78eb281ab01bc044827d031e008c17a909d035e03540778322831f1f2c199818f0eba10641ab859f063d063e1158711031e09aa115cebb04564352057c23f005a02ba13ec3e100de0224006828105d609f2140c3e105fd01be044806f050200143ae428184b60a0415d43098dc61e443d3825485ff00340168d130dc61cf43d387911332148c75d807b21a90bae3e584090f321e443728b8704b50b8616592571a2d063e0c78ea884c31ca44cb41af84fa1c420a2c13504c2028c17082eb01120aec0268145217e013430880610b8a42dc3eb87590f3e4a4c18581ae828b01842e2814485d70aec04482eb0646035412d42eb80c205343ae4201856e01820ebc5ab12fd04d600482e500c20bac2e38135009a14c4844820117fd04d603082eb0b8e022408cc6130972080409a81d7023210ec28a8c6e85d7018415d82eb056e0bfc841822721810bfe184823f069a4c0417f8ade861342241a68bfe85d71d7417583090fd60c8a184d08f07c64222175c35905d60d3418480d526010d66841908f21221094189835886af3ac40098f4886ab171c20184150cb903ae01780ea86a742fc26b8b3f18a90d3625c837e86933d1400c9020836b109401784cf036a28ba0cac0010972314c0ca839e83a7074c0e8885505090d162988a10868748dc93e92bb15ba2ef2121c77f0f4e0d0a081c1030692090a1a1ca4917d62282066c59101990cfe00e80171d29073e95d86870ebe073a112c22515dd0cee25c928c8673145c1ef43318b3e468218ec59f227d09f6011827d06390cbe7ba859f1eed0c96773859f1dc90c7e75980131e950c7601190288637167c8c14319803a005c7514303804642b2158c01b003a3cba07bc0f7140109be13782b085fb007400b8e9885ef341489f41af899e06ba17ac02321c50bbe00d801d1e590b8e00d801d1e6d0b7695e89de814300cc05042cd8b524692152c7a921550a162d385a323c905ee2d39076822b03d450a40ff862e0b4a06cc2ad0c69008e2ef8022813f109c0168354813707d406c40958076110403b80c102c20412031c4d301fd008e03080630045015e4a885c9050a0792011c05700460b34006804d184d008e08a8023012a015c7cf8ea9212e26e484a804d20fd008e1528115059a07e417e8023013e0904188852502f6026a153c9db07410a9608a805700c20a94026809e854b3e8c7569083054a42dc115c1f504d5027e1198f9d013e3a9a08ac1151d52025483f8027031e08aa08ac2cd00ae0c4417e82a7030604540a442a785ba028a08ac01504660454812411d814a0844153405780c2015c031c009215200241714057859a015c03190a320fe425c29383f101de4282031c2cd00ae003417782f50072058408e8325033e149c18a928700c63c6217ac2cd00ae424455980ef21d10bbe1668057048b0304006405785760bbc02b90231d5e3e9400a809e80af0bbc17a82f7048a008c18a801500ad008e01180271f390bde74780631cf90bd675d82591f62027e011809e85df096c1778ea9012a0c5c16e907e85df067c12d82cd00760bbc084813a85df0c540c182ef1d1e0b7480d42ef83060c54293811d250e398c16e8f3e823b1ca43a48b110145018e2938bc1048e1d2c3a4806324fa492c248811d07350b76120802714610b3603082e482f705ec1b342a7873e3574052892e81830f540958c3101ce0302152d0a52042003400a8eac8527407c00a8eaa818316440604267862642ac1698f4284b30b7475d423580661b8a087c4b9021e314a119c2a72035078e1cf811b88f21072070c78d0236038203cc07907ba0b320dac4a706fd015e02b826714610186030830682b7004c11d406180c20a940da9095006601ac0ad41b585ea0184177909683231dfc3c88bd88317133c0c540eb8852091c52c406183c60bd407580330622108c0308191001603cc03582f10e961d7c4ef8b91042e086411b896b046a2a6c0da8fac83230184211819105ee25ac11a813f04b208cc18f425984b23eb2075c03301d5091659d901a81d70184188842301e60bc43a5875f0662277c10b824500d60c0c6a48d4d20560a2c2d2829301d50c0e00a8a9b1d6d0bfe423874a85ef) (ReplayFast.packedGroup 6 0x12c0d28326817b009406f8327056e3074025408f817a04c46488277000a050c04781ab066e069474640bd804a03f407f8e95006a037c95d8ea301a202f207fcc1f01fd056e1168ef481ff03f46488ee10b9203fc04b8b7519a201fa07fc07702e63b9c2048221191e1bf494540fd804a3a64771803519da4aec90180d105e60992063c00301fa031c73c40fd804a03f400c80fe828f3c1c6488efa8263074c77e40ff818e3a92074c18f0b8e046206ec1e5071a019203dd2bb01a201ea059c33703c5019630c8344807b108c0328162800700f400182b280f70cdc7e740658812066a01ec003004a03a41034003804e019400181510436009401e92bb0e7a0344059808f1f9e01ec8b140b384360194004800302a2009c012803d2576034406e400380ca02cc012803d004e4aec0688003000a02c2001c02700ca02cc012803d00061be4371899d00120236012808d045503760ad915a8177110405d81468167009c059800501ba2da40138025002a012c79e82410261037601381868167080405980270026088416e40b38012009c0128b69002a3cc46488f2e80cb086c012803d00ca046c01382f703f6009401e82f70dc61e9c3bf80dd004a00f495d80d105ee046c059916f0b3e0702046c59f011902ce15b80b1a2d6167c8b1406584360194012803d004e4aec36980d1055602cc2e3814d02320634058914701fe44fa0f1cfc51f92034c7e940b3a2ee3dbc07f916a80cb086c0598065031f12e40f18c5280cb009401e80270dc61e440c68065031e08ac207826907d506367b28f6901a63dc2058c18d208e02c48ae40b38166009c012821b007a1b8c3c887a704623da45e58f66846300f4371822b0b3e000c37c808da09202348a5422b8f221e9c8ac8bcb229901968a3913b227e019489c421b804a081c00a80131e6a167c799411b89720e34629839f03ca046a096c6e30f4e0c540968527094e2d2a061c1dd0186076a103c02716d1061e0098b6882a70b242688153030e096a100c027004a2da400a80131e6907ae18986e3257628c434387f50ebe08f412085d903d64a4c340867f1022147c96c41fb804e000c370904700aa455a0fbc3df03df15f42848539067905b6189816d08c907ae95d875f062606845188c0d08ca0b1415f8239052e2c0a0d5cf1503d63a220b6cb450d0d059601882c924b903ee01a80271dc1036e2918313051630543af875b246e484c3f7827107da2b7c340845f04721aba061c27904620e0c10440a58636460204ac2cb02c9019e95386e516f1009603388e5012a00940fd4095804a025403381f9014a042c18887cb08121e643c6924b2509029602680b50eb9025601280a500ce021605a82e4804b019c01280fb0565009601281ef00ce023c04a402583de05b403380fb004a069c00280c304020214115824915663a22061c12b04d6164c05bc52f142100960d5806701f607bc006821b003e0c34012859f0b42030c8044025859600946678ac7018602dc06d81f68357019c07d816d03de0034103824b059206aa125d1ed0b4a478a10dc21b03de019c00680fb018608ac1a58249804e1ebc39e85a12576004c792422b9d0e3c7c01380130195086e0f78067001a05b407d82018592081c0d58200840f00b40138e8c8357333c2d0821903564052100cf0f2006086c7c141ef8402019a0d3c07503dd05b6052806701f6069c0a1816c840303ec052816c834f019c04ac09501f632cc125416d9a12069a052c16d014a07ee03380b5057505b603380fb0566029603381cf02da07ec0e78067009a02d401a8201040e0f1c18880a506a5080602680b525fa14941878311250507ee03380b5039e08020f7c5c903f5025603380fb0129079e29283110f510596188803502c903ee30880fa83a7167c77f40fb898603ec4a941c1a2ae459c0e080d2839f0c440f7418fa2923b447b382b522a50216188825c80db00d493a81e7057a08dc1b7406780da041c25d85b7073e11e40338419031e04fc042850903a5063e036818f0b6e019c20c8409052a073c142828f05660a0c1158248850b4c14188825d0519073e2db81dd0f2e4932033c06d09760e7c2db8479020e019c0e7873485072dbc3ec839a80cf01b40c784bb073e0a54083873500ce076c0ec828f04323374159427d8a120f7a0e9c4bb020e002447b85b70e2a106c40341cf80120ce447b418f80da0a5408540a58a4a268a04bc02d0149006e00d8096810b052409f83de80db01b40df808504f9025e18981ce80db01b404b818f02ea095c0e98313006a073a045d00506263f2a036c28500fa025c14882830f960ccc20485a30b4e01b40458a451e110a4620c87cb05cd0a1600680970b46169c0ba8f090be6074c6938bde85070b9c04b40f3806a03cc0684281a37607147f342258a4605e491b927d0449056e76c8f6f02b6453a0d3d19f0b42464a05fc0bf04ba069a13ec0890be607bc159421b8026086a138c52307d5092e8e685a123ad09268fa85a123c9075e3c681ad862a1fc204bc045010a025c03e82bb21ba4314855831300c2092c4d14097810a025c08582070f960f1c2048045218a42e484d852316d62c2c52684c721ae28dc8554097a1ba021612480850112025c0d6808904e20a040eb859f0b4a2c2c8f341d7850201f404481d704f90a0604482ce84e3)))) (q (q (ReplayFast.packedGroup 6 0x1ec0018737078e019e18e803500ce1dfc1d5859f08523f3203dc0c7003d01e600f8003007a009414e403d803e000c012803d017601b603a841901ce040a01ec01f0006069c001801f007a05cc03a873708da0a6201ec17300060cec00f4003804a000c0e7832c8007073c01e8173003e000c027c7fd1862030402740658c1e199425a862e8097084403f403d85ee00d40b9804b0006007c01e808d00f2019400c807a80cb00d47b58f6d1ede3c743008b7508520192025c2f7003e05cc0a6803502e6007c001804b00f200f44ce80190165012e046803d82e6007c00181ff0c26314c25c80dd020a0d1c295862f067a1384367401f839e009400f904b004a0ca200fc06d003e00f4025800d010209dc01380ca80db012c0ab401f82e600f4025806d003e023c08e8138811f012c040833703790206025803d001a005413b406d807a0034001404b809600f4006806d02aa00246488efc80db012c01e800d050e00242cf8c911dfd012e01e800d012e02040138009036205cc184804b0b3e45a40a88b7522c5012e0b9804b16ea45aa025c151061245c201ec03d014a00f4036804b02ae04e406f81b8809702b4036803d011e05cc0128c530972012c16d841b073e0f7c19c8c890a120fbc19e868b02ae0b241888bef14a604444f840ad80da023c0b986130972054c1a3839f03fe1a14317406d807a029401e806d02ae02b401e8c1d236902b660e803d00da167c8de406d807a01b4052406f8c1e0774087835080db05cc04785ab02b2183c01e802500da02b403781870502167c8e181c51fd102c60ff81bb16be036a037c1ff0b5605643078c530972262c1a3841b01b205c4037809301b6138419e8657026e11a2056c035007a05cc08f828f04ee00540e4406d807a055a032c06501f900f60e7803c809705cc0ff80250c220e3462984b91316106c1cf806f07ba01c407b844d0ace31b427083950ad21dfc16d86ab254e036c02580ad0bf60b5c5d5406580ca1f1a025c5b118ae1a24036836f03da0454129403d85ee06140478173007a009402580ad01e602c2056c03701ea26ec039818718a612e4092841b012b11342b483348097023c01e803501e6025c178841f0162025c0b98025009607640ee85b9055a0252025c173006a4aec3a586e30f2208641098687046e0c2c0254097802a0202025cbab0a360fac2fd840908dd00f602580bd015a025c098803d062605e491b927d04aa09747ec413182e607fc3098c53097210241a3839f0c5e01c41fe86cf09c20cf428d83eb0f1a1e443f886e5258e3f8a04bc0bd012e012c09880ac817b00940478173017a061c02580ad004a05cc04780bd026232440a04131807a05b400a8324817b051c0a94095817a3292025c18d026202b404780950322307c0258c911ff5012e0df817924fa012c0ce4095804a05cc0ff8613010e314c25c8347073e01c402c80d90c5e025406d83210d9e4a9c270833d0fee01b40f68a7d03b106360128173011e04c40c3814781ea01cc0ff8613022a12e41a380d91ad22802098c0ad031a04c400a8c1e826300d4098816d028d04c60df814702f249f40258130831b023c0b9815398a612e420d81f7073d02b605682f6817b0df402d40ad811e054c0c680ad004a00d4371877f0f222f640c38228815b02040d880ad017a167c8b8418d806a1b8c04a4153811e00540408153004a06140c3c073021208320c2c1910451054e0128173071a184c043898b18a612e404a819500de106c1a3839f0dca107c212862f0c6a07bc1ef8301024a19c4270833d14561b047ea8a390bf5043e3338b6c811f06140479183011e06148a6818702a646aa047c185011e073c89f408f839e00d40478487030a3db4079801901a645ac8b782b70119023e0e78185227e000c01a81851eda0064371877f011d02563c8877f02e6184c087408f82e645643098095011d054e01a8152830b073c6828187031a063c01a859f229617a404680d30309063e00c899a831b073c0c3913b1ed2452401a80438032010a0c3c18f02e5041620a82fb00fd03e603f810481a303e494640c5818a034207cc4b308320b7c330842d01f21182056ced522ae02f48b44055802a009c056805482e7073c159416b806a00b47ee41638dae1e2c5b7411f83ba047c0ed415b854e0e720a0c035179902f601380bc823f2db41828350817b00545d880bc81ff07741e481da81fb09042f5405b80e6016a07bc52d028201c41c3405b80b606ec07b40db80b606ec68d408d839e02344ce802500320cb2046c1cf011a0bdc01a92bb01a206c40698361018f0acc0a680b0811b073c0468f731ed23d947b3803514ce02f60b5879104a1023605e81cf006a1b5c37d8a67011902f60e782f680f3057403b84ad035e01e204acc5309720e7c53383dd12ca0a22047cc530972088c636407f87420e7c1ee895680f301e41cf40658002019a025c01901b6148c08f8490807b0cc48cd40038006020406380030096046c161811b004a00f400c81a8807b002408d8065004a00f474b8ef701f60a7c95d86d501a2056a01ec0090236009401e807f012a213a01ec03d1d2a093c775407f983e01fa025c0c70006012c736808f1cd232447358005028639cc0d28e76811f037c73b82b7183a39ca025c025011e006474c80bd1d2a324474b80050286) (q (ReplayFast.packedGroup 6 0x15f40ec8451013900f625c839f18a611e42048057052a00f415b80090f86027a01ec3c70c2600240af803d0f220fac28d827d093900f601e90331d7e420400e8262807b00f411a801d002e3a4201ec233211e135c4ae4007800e01c40428009052a02d401e84b90c26314c1cf8479078e0f7c28a8633051e0154064807880e3002414a8003016a027c03f898b0972021c08d8c53073e03d420d83dd012a01c2042c00900060212003c009000e02c400480030b4642ca003c0070116169c8f2408b8b46001e0608035000612e414a808b1d760114817838d18a60e7c851800708120f1c86082c914da107c1888a87032e08dc9218f52818312e4004803f018e0304946815281970fd408c40c78006125c0f88035052a05ec1648830818303a404540b3873e0f6c1ee8c530812262c3098087052a4a34092815f016e02cc3c883e907d6043420f851b00d212742b48980816f002405e40b3878e02cc22684c7024215a44c08bc700d102ce82080330dc62e0400e8069028e4242049c39f07ba0f6c22684e1012502a600180e48137087c3254099800601a2046c06900ff000c05a804480eb00543c140678052034a031c03f002a04f202ec2c71eb5003e00e800e809b000c026404b806e0562023c031000600140048045219628dc263800d004a096403a40378b2616ac046804b006e011c02e80630b4600d4033801d016a47c42d4812d23d9019e14d8d17039a1d7a031c05d006e012c001808d008a01fc03184cf0596026485b804d0152019c86a409980960174031808d006e0264023406380fe012c001808d00ba011c01b8035004a16ac85f8d97009a0334874806303d6436a03fc08d009600dc023805d00fe026400185ab05a9026601a87d70eb21e7c36981811a2d01fe01b804b000602342d590d3099e02cc86a83e3219901ce3eb87592525017603c804a808f012c03c805d019a012c001804d006e009404685ab00e6011c2d19070808f011c0f99073016e3cca039c04b000601740268037004a02342d58045205a40bc05484cf0596019e28d86be80bb00dc0258025000602342d5807900ba40845b9902c80bb026405a803500ba045c83e405d8b46148c189928320e1011e16584cf006a164c0f48be70e7a1cec147927d24961f6c45084932526190c32284a706161964310867d034618cc83d40378096009400185ad006e035c80f40378096023402e8037003a00c42d6809a806f017403f808d009616b42d58003008a00dc85290b1008e0b2c03380730365019e00190a52162048c033405d8096000c2d685ab009a033402e90b1008e42cc16584111ad902de10e83d300f1026e2d1823b230101fe0258003011a16b42d5805d216242a404d8eaa80bb16b412b404b8146031c0af80cb00fe16ac025839f07ba10fc072404b80fe1644072804b097e01744ab898480bb039402584a7058e01fc060808d0b5615fc05b81dd1a360a3c65d8237041e22843d087a724261d8406d828b0be601742da40db876a43da05bc57f0b5603940ff86cf00960b1c03f859316da2b1c15689e10bf501fe06d80dd016e14bc03f8071073a105410880e4816f164c2c880a9016e0e7c03f8c95088617ec16b8698816f164c2c880b7058e1a3c34c862d01fd02de2c982c701be164405b826b01ce06dc0ad84c513b6105428981fd197603cc3488b2d06560762079cb5b18e20772073c5931421037e1cf83a107ba2594508404b8866110c02540dd818e057a06dc0c702be032e06582c701a304047ac40cb8b56023406080d101960366014834e81a343d4765831100520b4c89640cb81a6004c1a740c7811a0316648812e818316b405e40bfa1f6168488040bda1f6167c87e40bb8112039205cd113011202e2046c08d032502e62d09118816702e403c40b1800642a405a919a815b44247dc814b1d85025e00190d1016a47ba047d23724fa0952046c003033d00b601689d68117000c01282f48103071c7c7407b8386097a03cc175008d019e00180250546019c7a1901f214a42cc0a783170e521cc43c6825080cf000c01a807900cd015600180551d7101e60128003028a2dcc031407585462baa033c26d047642fa005ceaf002a408a003c10701a2001c00580a9088e1ba424c852b082a03e2031d02d00323d4202ac003216240b402a90d2808f000c15d403d816a000c01282b7013d007e0858003808e000c00f8025007a033403a403d803e000c0d3806300ce01ec10a823f051e00f401682e0807b01e4031803d038a47c203dc06300f2011c0458fdb18223ffa03cc0790006007c0ea80790006007c023802500d901e600f8003034e011c031808100cf007c163800280c700f400f800302e605f4163833b00ce459c8ab916900c6458a033c003003e0334012804700ce01d6095806c80cf011c00f80030e6e0f1c16380670681011e00f8003083201d4023842080eb000c00f817308da009419d829d0e6e05f403a8298807b00f4077801f0006069c03c807b003e05cc0a68003007a009439b829d078e0234047919b038a3f6a047c03518220314045408da3d607147ff407ba27a007c0b9814d22c609040019161007a009420c873701620a7423783c706f2094c7e587b90d6217642e78bd680f3007c00181a700f201ec00f8173029a02062cf816b0be602fa03dc079003e) (ReplayFast.packedGroup 6 0x1e401040018002014415d4001800e00040148013002a009400581350596133c12181130e364a9c52780f100923a3a00ac0070002421484782430ec20b62009c0070002000c0098ec100a63b2a009c0030002004c00a804100aa014c7b0405580060b1c0af822501020d7a020c00700060152014c00700c2000c014805100823b0400a8055817240d2020c001000601547658ec70416062c03284191d8a010401e40558002000c00a8053017640fa029c167048501460018ebd002a02b2020c089008100a60038003005200868768ebd00ce43d2008c0210d1a0044034807700c500a600380030326014c14781dd0052014406940298432000c0148eca80a701440e4404d800e011e0018192805b091c016402980520b72016c311003d006e1a18c8e802f01cc85b400f83ea04a2004c0bd009a003c00490b3004a027c025826e8013001c007804d00120cbc02990a70a4601e418982a4801f002419780b500f2003c023802d231603ec00d400f800e0024197821d00f202d4012800f2322415414d8854801f168c058807500f1002600380bd00d6009402a807900120c4c00b80751fb2415404a8141001d01d6189808f17bd002605e806b016a009403c800920b501ae00380bd004a013402290a7203e027c03c809501223aac046802119360b248588b2f0109015605e8053808e013401690a51dc2055c05a81f123160c4c0b2404d800602f2016c0470006013403c802d00a642cc7558027004a027c13d826680a701e42d18053062602c2029c0790ba207c40b2402d80060114016807b1d0500b60018045009a07c42d38fdd07fa00b2023c0bd014a000c02390a90162005c04d8fda808f000c2d1809b0089010e021807905a1010e03c90fb1daa0254021807902be011c2929125099e2dac7ac840f223d011e00381b08087010c02385a30575011e04d80031d79010e1f080ab00f20272019c003008e438a015c0990305007e5c58216800f001c015401d806a022a00bc1c3015d002600e80a6800f00cc004805500660b24018804300a6005c05a8009165e001c1664017816a002400b801d004a007c03f905a80a7010c00180330012011404a806b00a60232035c009000600cc01882c925762cbc3af806b164201d2021c0310592000c019800900864aec3af81a100d62c843b6807580a6407a035c003001201ac05a8007215d01ae00480072349010e0018009004a0352019c0750086001c1648003006601ac04b8eb70006011404a8f4f017e0064043409780060b2403580450b420304758829f176a025400c813280d716a404b831300d62cba04bc5a3012d01d600380a9024e0b2401980b700ea072c05b85a10183009481240b7839602dc05fc025205502de00a808680a7121c0128052816702ec81c40ada1e2167c05d90368103012c072401f803e020204ec01f0159020e00f80828137007c0a54099803e052204ac01f027d024e00f8a428123007c09d4011803e0042005c2fd0015023619f82928117334403c408797b601e203fc22700f1012e003804a80cb000c0af401f80ca007c05d801f0145018e648815e803f007c243806280cb4cf400fc07f003e0192042c2b7216501fe021806480e3077c1ad406b83a21dca032c109004a064a00fc007003d018e012810880b700dc2d84057a252167c8904055800e02fa029d0850012420201ec13d00c600f2021c00701c900f600c8e6480570acc003c009052a12e40038675007a00ac62984090086014c001819900b2057c875903100660c5c5b7852902c603846164053808600ac0ab804318a610240038295001201e483f903121d6007401981628087314c204802b007a001c30984b9073e0f1c029804302be131c00480550eb248549018c012302297c8524055862a4a12029c4090006057c021c5290085014601880d88057314c00386750232171c14a833b031200f42638613097200241fa8c6f078e14244ab84e10ad200ac33a8059013e08bc028822f00aa10440e880351341014633a80590136015201ec0070cea12e419e83a1019612e430983a1067a146c003867500a6262c04382950a72159401e815f000601e418881ad0e922e1c10b823701c600c4022800f1f2100f600384b90c260e8419e84090a3600f4021c1d716dd00f614a800709720e842048079067a19d429c85650a36014c4c5808700122dbc3c687910e521b9401e907f01b60c5c11b817701c6026201ec03d046a43aa01ec01d206100ae1a38394800f001c14a802b20820024882803d1d9a0054021815f067644bc7b18221132243da021c3e1000e00ac01e8009220a00cc035913502a603a201ec007052a00ac8208009220a00cc25c839f21ee0f1c0598f630622065a015c0070406057c003803d00a2023425c8295001200ac1a6903321fa02cc0218f5680a312e41cf83db07ba11344c580870012024c277811b0ad2159c4c0403d80a2314c204803d011a015c5c080b680af080c0af405582d2033c51d816f147d00f602b815f0972046c1cf8c5308f2002414a8613007a019402d837d0c1a10244c5808707be0154284824d012217ec28d841f07ca1e4405e81950469016e1cf83df00b63222032c4b9073e314c23c80571316184c043829500120adc1ef805500ca016e34f86ab0c660aa402d405586fa0dec23c83df0412))) (q (ReplayFast.packedGroup 4 0x2c022803b0122008c00a908b21c203b4867800f048a3ad2007c079004e003a00ac0070016008c00880010012011401d8091006e0014025812b040a00ac00a90851e7e406c0af9091162e1cb40a74015800e0004004800500160114008804b054614ec51b84c700f200cc0fc831100b21c7457581e116850046085800b8002004405480030012002c044807d00da0014034801301860a3c01680568027000c09740118006019400982d119220044009c0070006444c64890ee8017003401c800302c2013c0724001800e0e8c0058003000201340098069005e016c00a8065002e133c0698019041610640728f59011209d481b40198006167c072808902ba0d7c07590392252006402e40178006083a00ac003036a211c64790f48027013401f83a30086026c64880648023001c001817e8017001c0228001012a002c0128011204643247a380190039004603083a3008a000401f80430136002c0088035004a0c4404a8525250609fa005c007008a026c1d1803f008602548428f3f02be079c84440018002021c0054011800e009485a90bf2042133c16584a9217a012c8608313002d002e00582e90002423c00380d32109002e00380290002002c001819300060e8c008800301a63b2c00982c70036057a009c0031ec226a4647400b800e) (q (ReplayFast.packedGroup 3 0x17c25381d914d208643dc911680230044004800b0006003c04d8069005e0054005800321e2323c5f480b2802b00240058003001e026c034802f000203942cf8089029a0ddc13990368023002c00180d0801f001c004800f00164a3439b84a7078e000c5348192801f001c0058003001a022401e80a103250036054800b8146021c05180250016027c022800d013609ec0c1400d800e028c03c800b001a002415183111346067a006c0a3004a027c15b80008017011403e80a3004a003401580868003003c0038011000200240058045004a1f2c03e908502be102415d87990a4a0c443c6878b04c2024a007c0010012) (ReplayFast.packedGroup 2 0x80310005000600280710001001603c80038f860006002800b0002019400180c4800b001c023800a8003002c00180010012050c1af807d00d203bc002800d002601bc189828f00ae091c00f40098022001c0058003001e026c034800901061cdc94682c7078e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37305 : (runProg 6 (evenMask 217) (s37305,get4 s37305 0) p37305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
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
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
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
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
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
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h11 h13 h21 h50 h66 h75 h77 h83 h85 h89 h98 h110 h116 h118 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u9 := (R u13 (R u11 (R u1 Z417 1) 11) 13)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37305 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R Z7160 u116 116),(R u1 Z3 1)⟩,⟨(R Z1036 u83 83),Z5007,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R Z1919 u97 97),Z5669,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2841,Z6594,Z2841,Z2841⟩⟩,⟨⟨Z261,Z4222,(R Z7492 u83 83),Z261⟩,⟨(R u96 Z1245 96),Z5185,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z5855,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6737 u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z403,Z4498,(R Z7602 u83 83),Z403⟩,⟨(R u96 Z1452 96),Z5288,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),(R Z6081 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3385,Z6865,Z3385,Z3385⟩⟩,⟨⟨(R u13 Z680 13),Z4815,(R Z7770 u116 116),(R u13 Z680 13)⟩,⟨(R u96 Z1647 96),Z5484,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2475 112),(R Z6358 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3654,(R Z7024 u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z88,Z4002,Z7207,Z88⟩,⟨(R u21 Z1105 21),Z5061,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1988,Z5723,Z1988,Z1988⟩,⟨Z2962,(R Z6636 u118 118),Z2962,Z2962⟩⟩,⟨⟨(R Z294 u66 66),Z4286,(R Z7520 u89 89),(R Z294 u66 66)⟩,⟨Z1327,Z5208,Z1327,Z1327⟩,⟨(R Z2133 u97 97),(R Z5903 u83 83),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3175,Z6761,Z3175,Z3175⟩⟩,⟨⟨(R Z484 u9 9),Z4578,(R (R Z7619 u83 83) u116 116),(R Z484 u9 9)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5324,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u13 Z2308 13),(R Z6126 u89 89),(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3436,(R Z6896 u118 118),Z3436,Z3436⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R Z4900 u127 127),(R Z7790 u118 118),(R (R Z771 u75 75) u77 77)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5532,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R (R Z6406 u83 83) u89 89),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,⟨Z3701,Z7086,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z146,Z4074,(R Z7226 u83 83),Z146⟩,⟨(R u21 Z1161 21),(R Z5101 u127 127),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2016,(R Z5749 u127 127),Z2016,Z2016⟩,⟨Z3018,(R Z6680 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z330,Z4350,Z7545,Z330⟩,⟨(R u11 Z1368 11),Z5236,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨(R u98 Z2177 98),(R Z5986 u89 89),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3264,(R Z6811 u83 83),Z3264,Z3264⟩⟩,⟨⟨(R u11 Z517 11),Z4686,(R Z7701 u89 89),(R u11 Z517 11)⟩,⟨(R u96 Z1549 96),Z5363,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),Z6160,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3512,(R Z6948 u89 89),Z3512,Z3512⟩⟩,⟨⟨Z894,Z4929,(R Z7810 u118 118),Z894⟩,⟨(R Z1814 u97 97),Z5562,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2647,(R Z6441 u83 83),Z2647,Z2647⟩,⟨Z3821,(R Z7105 u83 83),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z184,Z4138,(R Z7267 u118 118),Z184⟩,⟨(R u32 Z1209 32),Z5145,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),(R Z5810 u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3077,Z6714,Z3077,Z3077⟩⟩,⟨⟨Z351,Z4422,Z7562,Z351⟩,⟨Z1413,Z5263,Z1413,Z1413⟩,⟨Z2227,Z6032,Z2227,Z2227⟩,⟨Z3326,Z6848,Z3326,Z3326⟩⟩,⟨⟨(R Z613 u75 75),Z4769,(R (R (R Z7718 u89 89) u116 116) u118 118),(R Z613 u75 75)⟩,⟨(R u32 Z1582 32),Z5432,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2428 112),Z6204,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3561,(R Z6969 u83 83),Z3561,Z3561⟩⟩,⟨⟨Z944,Z4950,(R (R Z7834 u116 116) u118 118),Z944⟩,⟨Z1871,Z5592,Z1871,Z1871⟩,⟨Z2795,(R Z6524 u89 89),Z2795,Z2795⟩,⟨Z3860,Z7143,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R Z7164 u118 118),(R u65 Z26 65)⟩,⟨(R (R Z1040 u83 83) u116 116),Z5042,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1924,Z5684,Z1924,Z1924⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z6606 u116 116),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨Z267,Z4238,(R (R Z7496 u83 83) u118 118),Z267⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5193,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2084,Z5860,Z2084,Z2084⟩,⟨Z3140,Z6744,Z3140,Z3140⟩⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z4514,(R (R Z7606 u83 83) u116 116),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨Z1463,Z5299,Z1463,Z1463⟩,⟨(R u112 Z2273 112),Z6088,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3394,(R (R Z6869 u116 116) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R (R Z719 u77 77) u110 110),(R Z4825 u127 127),Z7774,(R (R Z719 u77 77) u110 110)⟩,⟨(R u96 Z1651 96),Z5501,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2483 112),(R Z6381 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3663,Z7039,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4018,Z7211,(R u1 Z92 1)⟩,⟨Z1138,Z5065,Z1138,Z1138⟩,⟨Z1996,Z5730,Z1996,Z1996⟩,⟨Z2985,Z6646,Z2985,Z2985⟩⟩,⟨⟨(R Z299 u66 66),Z4302,(R Z7533 u116 116),(R Z299 u66 66)⟩,⟨Z1348,Z5216,Z1348,Z1348⟩,⟨Z2146,Z5950,Z2146,Z2146⟩,⟨Z3184,(R Z6795 u89 89),Z3184,Z3184⟩⟩,⟨⟨Z491,Z4598,(R (R Z7623 u83 83) u118 118),Z491⟩,⟨(R u32 Z1521 32),Z5330,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u13 Z2315 13),Z6138,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3446,(R Z6904 u83 83),Z3446,Z3446⟩⟩,⟨⟨(R Z775 u75 75),Z4909,(R Z7797 u116 116),(R Z775 u75 75)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5538,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6418 u83 83),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3708,(R Z7090 u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z155,Z4090,(R (R Z7242 u89 89) u116 116),Z155⟩,⟨Z1167,Z5111,Z1167,Z1167⟩,⟨Z2020,(R Z5760 u127 127),Z2020,Z2020⟩,⟨Z3041,(R Z6688 u118 118),Z3041,Z3041⟩⟩,⟨⟨Z335,(R Z4366 u127 127),Z7550,Z335⟩,⟨(R u11 Z1374 11),Z5242,(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨(R u11 Z2193 11),(R Z6006 u116 116),(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6815 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u11 Z529 11),(R Z4718 u127 127),(R Z7705 u89 89),(R u11 Z529 11)⟩,⟨(R u96 Z1559 96),(R Z5381 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),Z6177,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3522,(R Z6953 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u50 Z898 50),Z4933,Z7815,(R u50 Z898 50)⟩,⟨Z1828,Z5573,Z1828,Z1828⟩,⟨(R u113 Z2724 113),(R Z6448 u83 83),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3826,(R Z7121 u89 89),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4158,(R Z7272 u116 116),(R Z188 u66 66)⟩,⟨(R u32 Z1216 32),Z5161,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),(R Z5815 u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3088,Z6722,Z3088,Z3088⟩⟩,⟨⟨Z359,Z4442,Z7566,Z359⟩,⟨(R u32 Z1424 32),(R Z5267 u127 127),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2237 u75 75),Z6045,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3333,Z6852,Z3333,Z3333⟩⟩,⟨⟨(R u13 Z621 13),Z4774,(R (R Z7722 u89 89) u116 116),(R u13 Z621 13)⟩,⟨(R u96 Z1603 96),Z5455,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2434 112),(R Z6212 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3614,(R Z6985 u89 89),Z3614,Z3614⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4973,(R Z7838 u116 116),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z5649 u127 127),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6532 u89 89),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3864,(R Z7147 u118 118),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3886,Z7168,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5051,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1946 u34 34),(R Z5697 u127 127),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2924 113),Z6614,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z277,Z4254,(R Z7500 u83 83),Z277⟩,⟨Z1309,Z5197,Z1309,Z1309⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z5865 u127 127),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3153 u127 127),(R Z6751 u83 83),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z472,Z4530,(R Z7611 u83 83),Z472⟩,⟨(R u21 (R u13 Z1483 13) 21),Z5305,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨(R u112 Z2280 112),Z6096,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3412,(R Z6873 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z724,(R Z4848 u127 127),Z7781,Z724⟩,⟨(R u96 Z1655 96),Z5506,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2511 113),Z6388,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3670,Z7045,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4042,(R (R Z7216 u83 83) u89 89),(R u11 (R u1 Z102 1) 11)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5069,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2004,Z5740,Z2004,Z2004⟩,⟨(R Z2994 u114 114),(R Z6658 u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z309,Z4318,Z7537,Z309⟩,⟨(R Z1354 u89 89),Z5224,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R Z2162 u34 34),Z5958,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z6800 u116 116),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z498,Z4634,(R Z7627 u83 83),Z498⟩,⟨(R u32 Z1531 32),Z5337,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,(R Z6146 u116 116),Z2338,Z2338⟩,⟨Z3454,Z6910,Z3454,Z3454⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4921,Z7801,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z5545,Z1796,Z1796⟩,⟨(R (R Z2626 u83 83) u116 116),(R (R Z6426 u83 83) u116 116),(R (R Z2626 u83 83) u116 116),(R (R Z2626 u83 83) u116 116)⟩,⟨Z3758,Z7094,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z160,Z4106,(R Z7246 u89 89),Z160⟩,⟨(R (R Z1196 u83 83) u85 85),Z5123,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2024,(R Z5787 u127 127),Z2024,Z2024⟩,⟨(R Z3048 u127 127),Z6698,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z342,Z4382,(R Z7554 u116 116),Z342⟩,⟨(R u11 Z1379 11),Z5253,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R u11 Z2204 11),Z6016,(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨Z3317,(R Z6831 u89 89),Z3317,Z3317⟩⟩,⟨⟨(R u11 (R Z534 u9 9) 11),Z4739,(R Z7709 u89 89),(R u11 (R Z534 u9 9) 11)⟩,⟨(R u32 Z1573 32),(R Z5416 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2401,(R Z6182 u83 83),Z2401,Z2401⟩,⟨Z3530,Z6957,Z3530,Z3530⟩⟩,⟨⟨(R u50 Z902 50),Z4937,(R Z7820 u116 116),(R u50 Z902 50)⟩,⟨(R u98 Z1845 98),Z5579,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2748,(R Z6506 u89 89),Z2748,Z2748⟩,⟨Z3830,(R Z7125 u89 89),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4186 u127 127),(R Z7281 u116 116),(R Z193 u66 66)⟩,⟨(R u96 Z1229 96),Z5168,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),Z5832,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3103 u116 116),(R Z6726 u118 118),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z378,(R Z4466 u127 127),(R (R (R Z7583 u83 83) u89 89) u118 118),Z378⟩,⟨(R u32 Z1431 32),Z5272,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2241 u75 75),(R Z6052 u83 83),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3339,(R Z6857 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z4779,(R (R Z7726 u89 89) u118 118),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u32 Z1628 32),Z5462,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2458 48),Z6222,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3618,(R Z6990 u89 89),Z3618,Z3618⟩⟩,⟨⟨Z992,Z4991,(R Z7842 u116 116),Z992⟩,⟨Z1900,Z5657,Z1900,Z1900⟩,⟨Z2829,(R Z6578 u116 116),Z2829,Z2829⟩,⟨Z3870,Z7151,Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3986,Z7172,(R u1 Z40 1)⟩,⟨Z1095,Z5057,Z1095,Z1095⟩,⟨(R u98 Z1957 98),(R Z5706 u127 127),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2936 113),Z6622,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z287,Z4270,(R (R Z7516 u89 89) u116 116),Z287⟩,⟨Z1314,Z5201,Z1314,Z1314⟩,⟨Z2116,(R Z5870 u127 127),Z2116,Z2116⟩,⟨(R Z3157 u127 127),Z6757,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨Z476,Z4546,(R Z7615 u83 83),Z476⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5310,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2287 112),Z6115,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3428,Z6887,Z3428,Z3428⟩⟩,⟨⟨(R u13 Z739 13),(R Z4875 u127 127),(R Z7785 u116 116),(R u13 Z739 13)⟩,⟨(R u98 Z1749 98),Z5526,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2517 113),Z6394,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3680,Z7050,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R (R Z7222 u83 83) u118 118),(R u65 Z118 65)⟩,⟨(R u21 Z1149 21),Z5083,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2010,Z5744,Z2010,Z2010⟩,⟨Z2999,(R Z6668 u116 116),Z2999,Z2999⟩⟩,⟨⟨(R Z322 u5 5),Z4334,(R Z7541 u118 118),(R Z322 u5 5)⟩,⟨(R Z1358 u89 89),Z5231,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u98 Z2170 98),Z5974,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3233,Z6804,Z3233,Z3233⟩⟩,⟨⟨(R Z507 u66 66),(R Z4670 u127 127),(R Z7697 u89 89),(R Z507 u66 66)⟩,⟨(R u32 Z1535 32),Z5357,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2345 u77 77) u110 110),Z6153,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3501,Z6914,Z3501,Z3501⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4925,(R Z7806 u116 116),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1800,Z5555,Z1800,Z1800⟩,⟨(R u50 Z2642 50),(R Z6433 u83 83),(R u50 Z2642 50),(R u50 Z2642 50)⟩,⟨Z3762,(R (R Z7101 u83 83) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z174,Z4122,Z7262,Z174⟩,⟨(R (R Z1200 u83 83) u85 85),Z5139,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2028,Z5794,Z2028,Z2028⟩,⟨Z3052,Z6708,Z3052,Z3052⟩⟩,⟨⟨Z347,Z4402,(R Z7558 u118 118),Z347⟩,⟨(R (R Z1409 u75 75) u89 89),Z5258,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2217,Z6024,Z2217,Z2217⟩,⟨Z3322,(R Z6835 u89 89),Z3322,Z3322⟩⟩,⟨⟨(R u11 Z567 11),Z4757,(R (R Z7713 u89 89) u118 118),(R u11 Z567 11)⟩,⟨(R u32 Z1578 32),Z5426,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),(R Z6192 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3555,(R (R Z6965 u83 83) u116 116),Z3555,Z3555⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4942,(R Z7825 u118 118),(R (R Z932 u66 66) u114 114)⟩,⟨Z1853,(R Z5583 u127 127),Z1853,Z1853⟩,⟨(R u50 Z2752 50),(R Z6518 u89 89),(R u50 Z2752 50),(R u50 Z2752 50)⟩,⟨Z3854,Z7138,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4202,Z7288,(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1238 96),Z5181,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),(R Z5837 u127 127),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3109,Z6730,Z3109,Z3109⟩⟩,⟨⟨Z383,Z4482,(R Z7598 u83 83),Z383⟩,⟨(R u96 Z1445 96),Z5281,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),Z6074,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3372,Z6861,Z3372,Z3372⟩⟩,⟨⟨Z671,Z4791,(R Z7730 u89 89),Z671⟩,⟨(R u96 Z1643 96),Z5476,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2467 48),Z6230,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3645,(R Z7016 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z1008,Z4998,Z7851,Z1008⟩,⟨Z1907,Z5661,Z1907,Z1907⟩,⟨Z2836,Z6586,Z2836,Z2836⟩,⟨Z3874,Z7156,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3879,(R Z7161 u116 116),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1037 u83 83) u116 116),(R Z5028 u127 127),(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R Z1920 u97 97),(R Z5671 u127 127),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2864,Z6600,Z2864,Z2864⟩⟩,⟨⟨Z262,Z4226,(R Z7493 u83 83),Z262⟩,⟨(R u96 Z1247 96),(R Z5186 u127 127),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),(R Z5856 u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6739,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z404,Z4502,(R Z7603 u83 83),Z404⟩,⟨(R u96 Z1456 96),(R Z5291 u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),(R Z6082 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3388,Z6866,Z3388,Z3388⟩⟩,⟨⟨Z690,Z4818,(R Z7771 u118 118),Z690⟩,⟨(R u96 Z1648 96),(R Z5487 u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2476 112),(R Z6359 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3656,(R Z7025 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4006,Z7208,(R u1 Z89 1)⟩,⟨Z1114,Z5062,Z1114,Z1114⟩,⟨Z1989,(R Z5724 u127 127),Z1989,Z1989⟩,⟨Z2965,Z6638,Z2965,Z2965⟩⟩,⟨⟨(R Z295 u66 66),Z4290,(R Z7521 u89 89),(R Z295 u66 66)⟩,⟨Z1328,Z5211,Z1328,Z1328⟩,⟨(R Z2134 u97 97),(R Z5934 u118 118),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3180,Z6762,Z3180,Z3180⟩⟩,⟨⟨Z486,Z4582,(R (R Z7620 u83 83) u116 116),Z486⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5325,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2312,(R Z6128 u89 89),Z2312,Z2312⟩,⟨Z3437,Z6897,Z3437,Z3437⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z4901,Z7792,(R (R Z772 u75 75) u77 77)⟩,⟨Z1765,Z5533,Z1765,Z1765⟩,⟨(R u50 (R u49 Z2526 49) 50),(R (R Z6408 u83 83) u89 89),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,⟨Z3703,Z7087,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z152,Z4078,(R Z7239 u89 89),Z152⟩,⟨(R u21 Z1162 21),Z5104,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2017,Z5750,Z2017,Z2017⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6682 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z332,Z4354,(R Z7546 u116 116),Z332⟩,⟨(R u11 Z1370 11),Z5237,(R u11 Z1370 11),(R u11 Z1370 11)⟩,⟨(R u98 Z2182 98),Z5994,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6812 u83 83) u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u11 Z518 11),(R Z4690 u127 127),(R Z7702 u89 89),(R u11 Z518 11)⟩,⟨(R u96 Z1556 96),Z5368,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),Z6162,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3515,Z6950,Z3515,Z3515⟩⟩,⟨⟨Z895,Z4930,(R Z7811 u118 118),Z895⟩,⟨(R Z1815 u97 97),Z5563,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2648,(R Z6442 u83 83),Z2648,Z2648⟩,⟨Z3823,(R Z7106 u83 83),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z185,Z4142,Z7268,Z185⟩,⟨(R u32 Z1210 32),Z5146,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),Z5811,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3078,Z6717,Z3078,Z3078⟩⟩,⟨⟨Z352,Z4426,Z7563,Z352⟩,⟨(R u32 Z1414 32),Z5264,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2229,Z6034,Z2229,Z2229⟩,⟨Z3327,Z6849,Z3327,Z3327⟩⟩,⟨⟨(R Z614 u75 75),Z4770,(R (R Z7719 u89 89) u116 116),(R Z614 u75 75)⟩,⟨(R u96 Z1599 96),Z5450,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2429 112),Z6206,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3564,(R Z6970 u83 83),Z3564,Z3564⟩⟩,⟨⟨(R Z957 u17 17),Z4962,(R (R Z7835 u116 116) u118 118),(R Z957 u17 17)⟩,⟨Z1873,(R Z5597 u127 127),Z1873,Z1873⟩,⟨Z2796,(R Z6525 u89 89),Z2796,Z2796⟩,⟨Z3861,Z7144,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R Z7165 u118 118),(R u65 Z28 65)⟩,⟨(R Z1041 u116 116),Z5043,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1927,(R Z5692 u127 127),Z1927,Z1927⟩,⟨(R Z2890 u118 118),(R Z6608 u116 116),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z270 u5 5),Z4242,(R Z7497 u83 83),(R Z270 u5 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5194,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z5862 u127 127),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3141,Z6745,Z3141,Z3141⟩⟩,⟨⟨Z459,Z4518,(R (R Z7607 u83 83) u118 118),Z459⟩,⟨Z1466,(R Z5302 u127 127),Z1466,Z1466⟩,⟨(R u112 Z2274 112),Z6090,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3395,(R Z6870 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z4838,Z7775,(R (R Z720 u77 77) u110 110)⟩,⟨(R u96 Z1652 96),(R Z5502 u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2484 112),(R Z6382 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3665,(R Z7040 u83 83),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z4026,Z7212,(R u11 (R u1 Z99 1) 11)⟩,⟨(R Z1142 u85 85),Z5066,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1999,(R Z5731 u127 127),Z1999,Z1999⟩,⟨Z2988,Z6648,Z2988,Z2988⟩⟩,⟨⟨Z300,Z4306,(R Z7534 u118 118),Z300⟩,⟨Z1350,Z5217,Z1350,Z1350⟩,⟨(R Z2158 u34 34),Z5954,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3191,Z6797,Z3191,Z3191⟩⟩,⟨⟨Z492,(R Z4618 u127 127),(R (R Z7624 u83 83) u118 118),Z492⟩,⟨(R u32 Z1522 32),Z5332,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2332,Z6140,Z2332,Z2332⟩,⟨Z3447,(R Z6906 u89 89),Z3447,Z3447⟩⟩,⟨⟨Z777,Z4910,(R Z7798 u118 118),Z777⟩,⟨(R (R Z1788 u33 33) u51 51),Z5539,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2612 113),(R Z6420 u83 83),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3710,Z7091,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z156,Z4094,(R (R Z7243 u89 89) u118 118),Z156⟩,⟨Z1173,(R Z5114 u127 127),Z1173,Z1173⟩,⟨Z2021,Z5775,Z2021,Z2021⟩,⟨Z3045,Z6692,Z3045,Z3045⟩⟩,⟨⟨Z336,Z4370,Z7551,Z336⟩,⟨Z1375,Z5247,Z1375,Z1375⟩,⟨(R u11 Z2198 11),(R Z6008 u116 116),(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6816 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u11 Z530 11),(R Z4726 u127 127),(R (R Z7706 u89 89) u116 116),(R u11 Z530 11)⟩,⟨(R u96 Z1560 96),(R Z5389 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),Z6178,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3524,(R Z6954 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u50 Z899 50),Z4934,Z7817,(R u50 Z899 50)⟩,⟨(R Z1840 u34 34),Z5574,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u50 Z2745 50),(R Z6498 u89 89),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3827,(R (R Z7122 u89 89) u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4162,Z7277,(R Z189 u66 66)⟩,⟨(R u32 Z1218 32),Z5163,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),(R Z5816 u127 127),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3094,Z6723,Z3094,Z3094⟩⟩,⟨⟨Z360,Z4446,(R (R Z7579 u83 83) u89 89),Z360⟩,⟨(R u32 Z1425 32),Z5268,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2238 u75 75),Z6046,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3335,Z6853,Z3335,Z3335⟩⟩,⟨⟨(R u13 Z622 13),Z4775,(R (R Z7723 u89 89) u118 118),(R u13 Z622 13)⟩,⟨(R u96 Z1604 96),Z5456,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2436 112),(R Z6214 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3615,(R (R Z6986 u89 89) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4974,(R Z7839 u116 116),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z5652 u127 127),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6570,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3866,Z7148,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3974,Z7169,(R u1 Z36 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z5053 u127 127),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1950 u34 34),Z5702,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2927 113),Z6616,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z281,Z4258,(R Z7513 u89 89),Z281⟩,⟨Z1311,Z5198,Z1311,Z1311⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5866,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3154 u127 127),(R Z6753 u89 89),(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨Z473,Z4534,(R (R Z7612 u83 83) u116 116),Z473⟩,⟨(R u21 Z1484 21),(R Z5306 u127 127),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2281 112),Z6100,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3417,Z6878,Z3417,Z3417⟩⟩,⟨⟨(R u13 (R u11 Z735 11) 13),Z4850,(R (R Z7782 u116 116) u118 118),(R u13 (R u11 Z735 11) 13)⟩,⟨(R u96 Z1656 96),(R Z5508 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2512 113),Z6390,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3672,(R Z7047 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),(R Z4046 u127 127),(R Z7218 u83 83),(R u11 (R u1 Z103 1) 11)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5070,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2006,Z5741,Z2006,Z2006⟩,⟨(R Z2996 u114 114),(R Z6660 u116 116),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z310,Z4322,Z7538,Z310⟩,⟨(R Z1355 u89 89),Z5225,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u98 Z2164 98),Z5960,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z6801 u118 118),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z501,Z4638,(R Z7628 u83 83),Z501⟩,⟨(R u32 Z1532 32),(R Z5339 u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2342 u110 110),(R Z6148 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3455,(R Z6911 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4922,(R (R Z7803 u116 116) u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1797,Z5547,Z1797,Z1797⟩,⟨(R u50 Z2639 50),(R (R Z6428 u83 83) u116 116),(R u50 Z2639 50),(R u50 Z2639 50)⟩,⟨Z3759,(R (R Z7096 u83 83) u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z161,Z4110,Z7257,Z161⟩,⟨(R (R Z1197 u83 83) u85 85),Z5127,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2025,(R Z5788 u127 127),Z2025,Z2025⟩,⟨Z3049,Z6700,Z3049,Z3049⟩⟩,⟨⟨Z344,Z4386,(R Z7555 u116 116),Z344⟩,⟨(R u11 Z1380 11),Z5254,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u11 Z2205 11),Z6018,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3319,(R Z6832 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R u11 (R Z536 u9 9) 11),Z4745,(R Z7710 u89 89),(R u11 (R Z536 u9 9) 11)⟩,⟨(R u32 Z1574 32),(R Z5417 u127 127),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2402 48),(R Z6184 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3531,Z6958,Z3531,Z3531⟩⟩,⟨⟨(R u50 Z903 50),Z4938,(R Z7821 u116 116),(R u50 Z903 50)⟩,⟨(R u98 Z1846 98),(R Z5580 u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2749,(R (R Z6510 u89 89) u116 116),Z2749,Z2749⟩,⟨Z3831,(R Z7126 u89 89),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4190,(R Z7282 u116 116),(R u65 Z221 65)⟩,⟨(R u96 Z1232 96),(R Z5171 u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),Z5833,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3104 u116 116),Z6727,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z379,Z4470,(R (R Z7584 u83 83) u89 89),Z379⟩,⟨(R u32 Z1432 32),Z5274,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2242,(R Z6058 u89 89),Z2242,Z2242⟩,⟨Z3341,(R Z6858 u118 118),Z3341,Z3341⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4784,(R Z7727 u89 89),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u32 Z1629 32),(R Z5463 u127 127),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2461 48),Z6224,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3619,(R Z6991 u89 89),Z3619,Z3619⟩⟩,⟨⟨Z993,Z4992,(R Z7844 u118 118),Z993⟩,⟨Z1901,Z5658,Z1901,Z1901⟩,⟨Z2832,(R Z6580 u116 116),Z2832,Z2832⟩,⟨Z3871,(R Z7152 u116 116),Z3871,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3990,(R Z7202 u83 83),(R u1 Z41 1)⟩,⟨(R u21 Z1096 21),Z5058,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u98 Z1963 98),(R Z5707 u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2946,Z6624,Z2946,Z2946⟩⟩,⟨⟨Z288,Z4274,(R (R Z7517 u89 89) u118 118),Z288⟩,⟨Z1315,Z5203,Z1315,Z1315⟩,⟨Z2122,(R Z5871 u127 127),Z2122,Z2122⟩,⟨Z3158,(R Z6758 u116 116),Z3158,Z3158⟩⟩,⟨⟨Z477,(R Z4550 u127 127),(R Z7616 u83 83),Z477⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5312 u127 127),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2295,Z6116,Z2295,Z2295⟩,⟨Z3430,(R Z6888 u83 83),Z3430,Z3430⟩⟩,⟨⟨(R u11 Z741 11),Z4879,(R Z7786 u116 116),(R u11 Z741 11)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5528,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2519 113),Z6396,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3684,Z7051,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R Z7223 u83 83),(R u65 Z127 65)⟩,⟨(R u21 Z1151 21),Z5091,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2013,Z5745,Z2013,Z2013⟩,⟨Z3005,(R Z6670 u116 116),Z3005,Z3005⟩⟩,⟨⟨(R Z323 u5 5),Z4338,Z7542,(R Z323 u5 5)⟩,⟨Z1359,Z5233,Z1359,Z1359⟩,⟨(R u98 Z2171 98),Z5976,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3234,Z6805,Z3234,Z3234⟩⟩,⟨⟨(R Z509 u66 66),Z4674,(R Z7698 u89 89),(R Z509 u66 66)⟩,⟨(R u96 Z1546 96),Z5359,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2346 u77 77) u110 110),Z6154,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3503,Z6915,Z3503,Z3503⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4926,(R Z7807 u116 116),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1809,Z5557,Z1809,Z1809⟩,⟨(R u50 Z2643 50),(R Z6434 u83 83),(R u50 Z2643 50),(R u50 Z2643 50)⟩,⟨Z3763,(R (R Z7102 u83 83) u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z175,Z4126,Z7264,Z175⟩,⟨Z1201,Z5141,Z1201,Z1201⟩,⟨Z2029,(R Z5801 u127 127),Z2029,Z2029⟩,⟨Z3054,Z6710,Z3054,Z3054⟩⟩,⟨⟨Z348,Z4406,(R Z7559 u118 118),Z348⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5259,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2218,Z6026,Z2218,Z2218⟩,⟨Z3323,(R Z6836 u89 89),Z3323,Z3323⟩⟩,⟨⟨(R u11 Z574 11),Z4760,(R Z7714 u89 89),(R u11 Z574 11)⟩,⟨(R u32 Z1579 32),Z5427,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2408 48),Z6198,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3557,(R (R Z6966 u83 83) u118 118),Z3557,Z3557⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4944,Z7827,(R (R Z933 u66 66) u114 114)⟩,⟨(R u98 Z1857 98),Z5584,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u50 Z2753 50),(R Z6520 u89 89),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3855,(R Z7139 u116 116),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z247,Z4206,Z7291,Z247⟩,⟨(R u96 Z1241 96),(R Z5182 u127 127),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),(R Z5849 u127 127),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3115,Z6731,Z3115,Z3115⟩⟩,⟨⟨Z386,Z4486,(R (R Z7599 u83 83) u116 116),Z386⟩,⟨(R u96 Z1446 96),Z5283,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2253 48),Z6076,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3375,Z6862,Z3375,Z3375⟩⟩,⟨⟨(R u13 Z676 13),Z4802,(R Z7731 u89 89),(R u13 Z676 13)⟩,⟨(R u96 Z1644 96),Z5477,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),Z6232,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3647,Z7018,Z3647,Z3647⟩⟩,⟨⟨Z1015,Z4999,Z1015,Z1015⟩,⟨Z1911,(R Z5662 u127 127),Z1911,Z1911⟩,⟨(R Z2837 u127 127),Z6588,(R Z2837 u127 127),(R Z2837 u127 127)⟩,⟨Z3875,Z7157,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R Z7162 u116 116),(R u65 Z24 65)⟩,⟨(R (R Z1038 u83 83) u116 116),Z5030,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨(R Z1922 u97 97),(R Z5679 u127 127),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2865,Z6602,Z2865,Z2865⟩⟩,⟨⟨Z263,Z4230,(R Z7494 u83 83),Z263⟩,⟨Z1255,(R Z5189 u127 127),Z1255,Z1255⟩,⟨Z2079,Z5857,Z2079,Z2079⟩,⟨Z3138,Z6740,Z3138,Z3138⟩⟩,⟨⟨Z405,Z4506,(R Z7604 u83 83),Z405⟩,⟨(R u96 Z1457 96),Z5293,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),(R Z6084 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3392,Z6867,Z3392,Z3392⟩⟩,⟨⟨Z697,Z4820,Z7772,Z697⟩,⟨(R u96 Z1649 96),Z5495,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2481 112),(R Z6378 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3658,(R Z7027 u118 118),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4010,(R Z7209 u116 116),(R u11 (R u1 Z90 1) 11)⟩,⟨Z1121,Z5063,Z1121,Z1121⟩,⟨Z1990,Z5727,Z1990,Z1990⟩,⟨Z2982,Z6640,Z2982,Z2982⟩⟩,⟨⟨(R Z296 u66 66),Z4294,Z7531,(R Z296 u66 66)⟩,⟨Z1333,Z5212,Z1333,Z1333⟩,⟨(R Z2135 u97 97),Z5942,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3181,Z6763,Z3181,Z3181⟩⟩,⟨⟨Z488,(R Z4586 u127 127),(R (R Z7621 u83 83) u116 116),Z488⟩,⟨Z1519,(R Z5326 u127 127),Z1519,Z1519⟩,⟨(R u13 Z2313 13),Z6134,(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3443,Z6898,Z3443,Z3443⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R Z4903 u127 127),Z7795,(R (R Z773 u75 75) u77 77)⟩,⟨Z1770,Z5534,Z1770,Z1770⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6414 u83 83),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3704,Z7088,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z153,Z4082,(R Z7240 u89 89),Z153⟩,⟨(R u21 Z1163 21),Z5107,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2018,(R Z5751 u127 127),Z2018,Z2018⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6684 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z333,Z4358,(R Z7547 u118 118),Z333⟩,⟨Z1371,Z5239,Z1371,Z1371⟩,⟨(R Z2185 u110 110),Z5998,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6813 u83 83) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u11 Z519 11),(R Z4706 u127 127),(R Z7703 u89 89),(R u11 Z519 11)⟩,⟨(R u96 Z1557 96),Z5379,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),Z6164,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3519,Z6951,Z3519,Z3519⟩⟩,⟨⟨(R u50 Z896 50),Z4931,Z7812,(R u50 Z896 50)⟩,⟨(R Z1817 u97 97),Z5564,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2718 113),(R Z6444 u83 83),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3824,(R Z7119 u89 89),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z186,Z4146,Z7269,Z186⟩,⟨(R u32 Z1212 32),(R Z5147 u127 127),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),(R Z5813 u127 127),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3081,(R Z6718 u83 83),Z3081,Z3081⟩⟩,⟨⟨Z353,Z4430,Z7564,Z353⟩,⟨(R u32 Z1418 32),Z5265,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2232,Z6035,Z2232,Z2232⟩,⟨Z3328,(R Z6850 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z616 u75 75),Z4772,(R (R Z7720 u89 89) u116 116),(R Z616 u75 75)⟩,⟨(R u96 Z1600 96),Z5451,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2431 112),Z6208,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3566,(R Z6983 u89 89),Z3566,Z3566⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4968,(R (R Z7836 u116 116) u118 118),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5603,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2797,(R Z6526 u89 89),Z2797,Z2797⟩,⟨Z3862,Z7145,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3884,(R Z7166 u118 118),(R u65 Z29 65)⟩,⟨(R u21 Z1044 21),(R Z5046 u127 127),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1932,Z5694,Z1932,Z1932⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z6610 u118 118),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨(R Z272 u5 5),Z4246,(R Z7498 u83 83),(R Z272 u5 5)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5195,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5863,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3151,Z6746,Z3151,Z3151⟩⟩,⟨⟨Z470,Z4522,(R Z7608 u83 83),Z470⟩,⟨(R u13 Z1472 13),Z5303,(R u13 Z1472 13),(R u13 Z1472 13)⟩,⟨(R u112 Z2275 112),Z6092,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3397,(R Z6871 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z4839,(R Z7776 u116 116),(R (R Z721 u77 77) u110 110)⟩,⟨(R u96 Z1653 96),Z5503,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2485 112),(R Z6384 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3666,(R Z7042 u89 89),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4034,Z7213,(R u1 Z100 1)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5067,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2001,Z5733,Z2001,Z2001⟩,⟨Z2991,Z6652,Z2991,Z2991⟩⟩,⟨⟨Z306,(R Z4310 u127 127),Z7535,Z306⟩,⟨Z1351,(R Z5221 u127 127),Z1351,Z1351⟩,⟨Z2159,Z5955,Z2159,Z2159⟩,⟨(R Z3206 u118 118),Z6798,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z495,Z4626,(R (R Z7625 u83 83) u118 118),Z495⟩,⟨(R u32 Z1523 32),Z5334,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,Z6142,Z2333,Z2333⟩,⟨Z3449,Z6908,Z3449,Z3449⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4915,Z7799,(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5540,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2613 113),(R Z6422 u83 83),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3715,Z7092,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z158,Z4098,(R Z7244 u89 89),Z158⟩,⟨Z1194,Z5116,Z1194,Z1194⟩,⟨Z2022,Z5776,Z2022,Z2022⟩,⟨(R Z3046 u127 127),Z6694,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z340,Z4374,(R (R Z7552 u116 116) u118 118),Z340⟩,⟨(R u11 Z1376 11),Z5250,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨(R u11 Z2202 11),(R Z6012 u118 118),(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6817 u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u11 Z531 11),(R Z4730 u127 127),(R (R Z7707 u89 89) u118 118),(R u11 Z531 11)⟩,⟨(R u96 Z1561 96),Z5404,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),Z6179,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3525,Z6955,Z3525,Z3525⟩⟩,⟨⟨Z900,Z4935,(R (R Z7818 u116 116) u118 118),Z900⟩,⟨Z1843,(R Z5576 u127 127),Z1843,Z1843⟩,⟨(R u50 Z2746 50),(R Z6502 u89 89),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3828,(R (R Z7123 u89 89) u118 118),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4166,(R (R Z7278 u116 116) u118 118),(R Z190 u66 66)⟩,⟨(R u32 Z1219 32),(R Z5164 u127 127),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),Z5825,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3099 u116 116),Z6724,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z374,Z4454,(R (R Z7581 u83 83) u89 89),Z374⟩,⟨(R u32 Z1426 32),Z5270,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2239 u75 75),Z6048,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3337,Z6854,Z3337,Z3337⟩⟩,⟨⟨(R u13 Z628 13),Z4776,(R (R Z7724 u89 89) u118 118),(R u13 Z628 13)⟩,⟨(R u96 Z1606 96),Z5459,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2453 u127 127),(R Z6216 u118 118),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3616,(R (R Z6987 u89 89) u118 118),Z3616,Z3616⟩⟩,⟨⟨Z989,Z4979,(R Z7840 u116 116),Z989⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5653,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6572,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3868,Z7149,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3978,Z7170,(R u1 Z37 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5054,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u98 Z1951 98),(R Z5704 u127 127),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2930 113),Z6618,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z282,Z4262,(R Z7514 u89 89),Z282⟩,⟨Z1312,Z5199,Z1312,Z1312⟩,⟨Z2110,(R Z5868 u127 127),Z2110,Z2110⟩,⟨(R Z3155 u127 127),Z6755,(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z474,Z4538,(R (R Z7613 u83 83) u118 118),Z474⟩,⟨(R u13 Z1485 13),Z5307,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R u112 Z2285 112),Z6102,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3424,Z6879,Z3424,Z3424⟩⟩,⟨⟨(R u13 (R u11 Z736 11) 13),Z4854,(R Z7783 u116 116),(R u13 (R u11 Z736 11) 13)⟩,⟨(R u96 Z1657 96),Z5521,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2514 113),Z6392,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3675,(R Z7048 u118 118),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4050,(R Z7220 u83 83),(R u1 Z104 1)⟩,⟨(R Z1147 u118 118),Z5071,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2007,(R Z5742 u127 127),Z2007,Z2007⟩,⟨(R Z2997 u114 114),(R Z6664 u116 116),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z317,Z4326,Z7539,Z317⟩,⟨(R Z1356 u89 89),Z5227,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2165,Z5962,Z2165,Z2165⟩,⟨Z3222,Z6802,Z3222,Z3222⟩⟩,⟨⟨Z504,(R Z4646 u127 127),(R Z7629 u83 83),Z504⟩,⟨(R u32 Z1533 32),Z5352,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2343 u77 77) u110 110),(R Z6150 u118 118),(R (R Z2343 u77 77) u110 110),(R (R Z2343 u77 77) u110 110)⟩,⟨Z3456,(R Z6912 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4923,(R Z7804 u116 116),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1798,Z5548,Z1798,Z1798⟩,⟨(R u50 Z2640 50),(R (R Z6430 u83 83) u118 118),(R u50 Z2640 50),(R u50 Z2640 50)⟩,⟨Z3760,(R Z7099 u83 83),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z165,Z4114,Z7258,Z165⟩,⟨(R Z1198 u85 85),Z5132,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2026,Z5791,Z2026,Z2026⟩,⟨(R Z3050 u127 127),Z6702,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z345,Z4390,(R Z7556 u116 116),Z345⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5255,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u11 Z2208 11),Z6020,(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3320,(R (R Z6833 u89 89) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u11 (R Z538 u9 9) 11),Z4751,(R Z7711 u89 89),(R u11 (R Z538 u9 9) 11)⟩,⟨(R u32 Z1575 32),Z5420,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2404 48),(R Z6190 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3533,(R (R Z6960 u83 83) u89 89),Z3533,Z3533⟩⟩,⟨⟨Z920,Z4940,(R Z7823 u118 118),Z920⟩,⟨(R u98 Z1848 98),Z5581,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2750,(R (R Z6512 u89 89) u116 116),Z2750,Z2750⟩,⟨Z3832,(R Z7127 u89 89),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4194,(R Z7284 u118 118),(R u65 Z227 65)⟩,⟨(R u96 Z1235 96),Z5173,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),(R Z5834 u127 127),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3105,Z6728,Z3105,Z3105⟩⟩,⟨⟨Z380,Z4474,(R (R Z7586 u83 83) u89 89),Z380⟩,⟨(R u96 Z1440 96),Z5275,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),(R Z6059 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3351,Z6859,Z3351,Z3351⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4785,(R Z7728 u89 89),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u32 Z1636 32),Z5470,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2463 48),Z6226,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3620,(R Z7003 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z999,Z4994,(R Z7847 u118 118),Z999⟩,⟨Z1905,Z5659,Z1905,Z1905⟩,⟨(R Z2834 u127 127),(R Z6582 u118 118),(R Z2834 u127 127),(R Z2834 u127 127)⟩,⟨Z3872,(R Z7153 u118 118),Z3872,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3994,(R Z7204 u89 89),(R u1 Z43 1)⟩,⟨(R u21 Z1101 21),Z5059,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5720,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2958,Z6628,Z2958,Z2958⟩⟩,⟨⟨Z289,Z4278,(R Z7518 u89 89),Z289⟩,⟨Z1316,Z5205,Z1316,Z1316⟩,⟨(R Z2130 u97 97),(R Z5872 u127 127),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3163,(R Z6759 u118 118),Z3163,Z3163⟩⟩,⟨⟨Z478,Z4558,(R Z7617 u83 83),Z478⟩,⟨(R (R Z1515 u77 77) u89 89),Z5313,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u13 Z2304 13),(R Z6118 u83 83),(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨Z3433,(R Z6890 u89 89),Z3433,Z3433⟩⟩,⟨⟨(R u11 Z742 11),Z4889,(R Z7787 u118 118),(R u11 Z742 11)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5529,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6398,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,⟨Z3688,(R Z7082 u83 83),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u83 83),Z4066,(R Z7224 u83 83),(R (R Z139 u75 75) u83 83)⟩,⟨(R u21 Z1159 21),Z5093,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2014,(R Z5746 u127 127),Z2014,Z2014⟩,⟨Z3006,(R Z6672 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R Z326 u5 5),Z4342,Z7543,(R Z326 u5 5)⟩,⟨Z1360,(R Z5234 u127 127),Z1360,Z1360⟩,⟨Z2172,(R Z5978 u83 83),Z2172,Z2172⟩,⟨Z3235,(R (R Z6807 u83 83) u89 89),Z3235,Z3235⟩⟩,⟨⟨(R Z510 u66 66),Z4678,(R (R Z7699 u89 89) u116 116),(R Z510 u66 66)⟩,⟨(R u96 Z1547 96),Z5360,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),Z6156,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3505,Z6916,Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4927,(R Z7808 u118 118),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1812 u97 97),Z5560,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2645,(R Z6436 u83 83),Z2645,Z2645⟩,⟨Z3764,(R Z7103 u83 83),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z176,Z4130,Z7265,Z176⟩,⟨(R u32 Z1203 32),Z5143,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2030,Z5807,Z2030,Z2030⟩,⟨Z3074,Z6712,Z3074,Z3074⟩⟩,⟨⟨Z349,Z4410,(R Z7560 u118 118),Z349⟩,⟨(R (R Z1411 u75 75) u83 83),Z5261,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2223,Z6028,Z2223,Z2223⟩,⟨Z3324,(R Z6837 u89 89),Z3324,Z3324⟩⟩,⟨⟨Z591,Z4763,(R Z7716 u89 89),Z591⟩,⟨(R u32 Z1580 32),Z5429,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2409 48),Z6200,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3559,(R Z6967 u83 83),Z3559,Z3559⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4945,Z7828,(R (R Z934 u66 66) u114 114)⟩,⟨(R u98 Z1859 98),(R Z5585 u127 127),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2754,(R Z6522 u89 89),Z2754,Z2754⟩,⟨Z3856,(R Z7140 u118 118),Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z258,Z4210,Z7292,Z258⟩,⟨(R u96 Z1242 96),Z5183,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),(R Z5852 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3121,Z6734,Z3121,Z3121⟩⟩,⟨⟨Z392,Z4490,(R (R Z7600 u83 83) u118 118),Z392⟩,⟨(R u96 Z1450 96),(R Z5284 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),(R Z6078 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3378,(R Z6863 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u13 Z677 13),(R Z4812 u127 127),(R Z7732 u89 89),(R u13 Z677 13)⟩,⟨(R u96 Z1645 96),Z5478,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2473 112),(R Z6350 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3649,(R (R Z7022 u116 116) u118 118),Z3649,Z3649⟩⟩,⟨⟨Z1027,(R Z5001 u127 127),Z1027,Z1027⟩,⟨Z1912,Z5666,Z1912,Z1912⟩,⟨(R Z2838 u127 127),Z6590,(R Z2838 u127 127),(R Z2838 u127 127)⟩,⟨Z3876,(R (R Z7158 u116 116) u118 118),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R Z7163 u118 118),(R u65 Z25 65)⟩,⟨(R (R Z1039 u83 83) u116 116),Z5031,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨(R Z1923 u97 97),Z5681,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2866,Z6604,Z2866,Z2866⟩⟩,⟨⟨Z265,Z4234,(R (R Z7495 u83 83) u116 116),Z265⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z5192 u127 127),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2083,(R Z5859 u127 127),Z2083,Z2083⟩,⟨Z3139,(R Z6742 u116 116),Z3139,Z3139⟩⟩,⟨⟨(R u65 Z441 65),(R Z4510 u127 127),(R Z7605 u83 83),(R u65 Z441 65)⟩,⟨(R u96 Z1458 96),Z5298,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),Z6086,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3393,Z6868,Z3393,Z3393⟩⟩,⟨⟨Z714,Z4822,Z7773,Z714⟩,⟨(R u96 Z1650 96),Z5499,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2482 112),(R Z6380 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3660,(R Z7029 u118 118),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4014,(R Z7210 u118 118),(R u1 Z91 1)⟩,⟨Z1133,Z5064,Z1133,Z1133⟩,⟨Z1993,Z5728,Z1993,Z1993⟩,⟨Z2984,Z6644,Z2984,Z2984⟩⟩,⟨⟨(R Z298 u66 66),Z4298,Z7532,(R Z298 u66 66)⟩,⟨Z1347,Z5213,Z1347,Z1347⟩,⟨Z2136,Z5946,Z2136,Z2136⟩,⟨Z3182,(R Z6793 u83 83),Z3182,Z3182⟩⟩,⟨⟨Z489,Z4590,(R (R Z7622 u83 83) u116 116),Z489⟩,⟨(R u32 Z1520 32),Z5329,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u13 Z2314 13),Z6136,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3445,Z6903,Z3445,Z3445⟩⟩,⟨⟨(R Z774 u77 77),Z4904,Z7796,(R Z774 u77 77)⟩,⟨Z1783,Z5537,Z1783,Z1783⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6416 u83 83),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3706,(R Z7089 u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z154,Z4086,(R Z7241 u89 89),Z154⟩,⟨(R u21 Z1164 21),Z5110,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2019,(R Z5752 u127 127),Z2019,Z2019⟩,⟨Z3035,(R Z6686 u118 118),Z3035,Z3035⟩⟩,⟨⟨Z334,Z4362,Z7548,Z334⟩,⟨(R u11 Z1372 11),Z5241,(R u11 Z1372 11),(R u11 Z1372 11)⟩,⟨Z2189,Z6002,Z2189,Z2189⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6814 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u11 Z522 11),Z4710,(R Z7704 u89 89),(R u11 Z522 11)⟩,⟨(R u96 Z1558 96),Z5380,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),Z6168,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3521,Z6952,Z3521,Z3521⟩⟩,⟨⟨Z897,Z4932,Z7813,Z897⟩,⟨Z1818,(R Z5565 u127 127),Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R Z6446 u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3825,(R Z7120 u89 89),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z187,Z4154,Z7270,Z187⟩,⟨(R u32 Z1215 32),Z5160,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z5814,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3082,(R Z6720 u89 89),Z3082,Z3082⟩⟩,⟨⟨Z354,Z4438,Z7565,Z354⟩,⟨(R u32 Z1419 32),Z5266,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2236,Z6036,Z2236,Z2236⟩,⟨Z3331,(R Z6851 u118 118),Z3331,Z3331⟩⟩,⟨⟨Z617,Z4773,(R (R Z7721 u89 89) u116 116),Z617⟩,⟨(R u96 Z1601 96),(R Z5453 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2432 112),(R Z6210 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3613,(R Z6984 u89 89),Z3613,Z3613⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4971,(R Z7837 u116 116),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z5624 u127 127),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2807,(R Z6528 u89 89),Z2807,Z2807⟩,⟨Z3863,(R Z7146 u116 116),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,Z7167,(R u65 Z31 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5048,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1934,Z5695,Z1934,Z1934⟩,⟨(R u113 Z2921 113),(R Z6612 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z276,(R Z4250 u127 127),(R Z7499 u83 83),Z276⟩,⟨Z1307,Z5196,Z1307,Z1307⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5864,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3152 u127 127),Z6750,(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨Z471,Z4526,(R Z7610 u83 83),Z471⟩,⟨(R u21 (R u13 Z1474 13) 21),Z5304,(R u21 (R u13 Z1474 13) 21),(R u21 (R u13 Z1474 13) 21)⟩,⟨(R u112 Z2279 112),Z6094,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3399,(R Z6872 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R Z723 u110 110),Z4843,Z7780,(R Z723 u110 110)⟩,⟨(R u96 Z1654 96),(R Z5505 u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6386,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3668,Z7044,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4038,Z7214,(R u1 Z101 1)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5068,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2002,Z5738,Z2002,Z2002⟩,⟨(R Z2993 u114 114),(R (R Z6656 u116 116) u118 118),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z308,Z4314,Z7536,Z308⟩,⟨Z1353,Z5223,Z1353,Z1353⟩,⟨(R Z2161 u34 34),Z5956,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R Z3207 u110 110),Z6799,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z497,Z4630,(R (R Z7626 u83 83) u118 118),Z497⟩,⟨(R u32 Z1530 32),Z5336,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2335,Z6144,Z2335,Z2335⟩,⟨Z3452,Z6909,Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4916,Z7800,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z5541 u127 127),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2615 113),(R Z6424 u83 83),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3756,Z7093,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z159,Z4102,(R Z7245 u89 89),Z159⟩,⟨(R (R Z1195 u83 83) u85 85),Z5122,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2023,(R Z5785 u127 127),Z2023,Z2023⟩,⟨(R Z3047 u127 127),Z6696,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z341,Z4378,(R Z7553 u116 116),Z341⟩,⟨(R u11 Z1377 11),Z5252,(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨Z2203,Z6014,Z2203,Z2203⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6830 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u11 (R Z533 u9 9) 11),Z4734,(R Z7708 u89 89),(R u11 (R Z533 u9 9) 11)⟩,⟨Z1572,(R Z5414 u127 127),Z1572,Z1572⟩,⟨(R u48 Z2364 48),Z6180,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3528,Z6956,Z3528,Z3528⟩⟩,⟨⟨(R u50 Z901 50),(R Z4936 u127 127),(R Z7819 u116 116),(R u50 Z901 50)⟩,⟨(R Z1844 u34 34),Z5577,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u50 Z2747 50),(R Z6504 u89 89),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3829,(R Z7124 u89 89),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4170,(R Z7279 u116 116),(R Z191 u66 66)⟩,⟨(R u32 Z1221 32),Z5167,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),(R Z5827 u127 127),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3101,(R Z6725 u116 116),Z3101,Z3101⟩⟩,⟨⟨Z377,Z4462,(R (R (R Z7582 u83 83) u89 89) u116 116),Z377⟩,⟨(R u32 Z1430 32),Z5271,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2240 u75 75),(R Z6050 u83 83),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3338,Z6856,Z3338,Z3338⟩⟩,⟨⟨(R u13 Z634 13),Z4778,(R (R Z7725 u89 89) u118 118),(R u13 Z634 13)⟩,⟨(R Z1624 u127 127),Z5460,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2457 48),Z6218,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3617,(R Z6988 u89 89),Z3617,Z3617⟩⟩,⟨⟨Z990,Z4985,(R Z7841 u116 116),Z990⟩,⟨Z1899,Z5656,Z1899,Z1899⟩,⟨Z2823,Z6574,Z2823,Z2823⟩,⟨Z3869,Z7150,Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3982,Z7171,(R u1 Z38 1)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z5056 u127 127),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1954,Z5705,Z1954,Z1954⟩,⟨(R u113 Z2933 113),Z6620,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z283,Z4266,(R Z7515 u89 89),Z283⟩,⟨Z1313,Z5200,Z1313,Z1313⟩,⟨Z2113,Z5869,Z2113,Z2113⟩,⟨Z3156,Z6756,Z3156,Z3156⟩⟩,⟨⟨Z475,Z4542,(R Z7614 u83 83),Z475⟩,⟨(R u21 (R u13 Z1486 13) 21),(R Z5309 u127 127),(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨(R u112 Z2286 112),Z6104,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3427,Z6884,Z3427,Z3427⟩⟩,⟨⟨(R u13 (R u11 Z737 11) 13),Z4871,(R Z7784 u116 116),(R u13 (R u11 Z737 11) 13)⟩,⟨(R u96 Z1658 96),Z5524,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2515 113),Z6393,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3677,Z7049,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4054,(R (R Z7221 u83 83) u116 116),(R u65 Z115 65)⟩,⟨Z1148,(R Z5072 u127 127),Z1148,Z1148⟩,⟨Z2009,Z5743,Z2009,Z2009⟩,⟨(R Z2998 u114 114),(R Z6666 u116 116),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z320,Z4330,(R Z7540 u116 116),Z320⟩,⟨(R Z1357 u89 89),Z5229,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2166,Z5964,Z2166,Z2166⟩,⟨Z3232,Z6803,Z3232,Z3232⟩⟩,⟨⟨(R Z506 u66 66),Z4650,(R Z7630 u83 83),(R Z506 u66 66)⟩,⟨(R u32 Z1534 32),Z5353,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z6152 u118 118),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3500,Z6913,Z3500,Z3500⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4924,(R Z7805 u116 116),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1799,(R Z5550 u127 127),Z1799,Z1799⟩,⟨(R u50 Z2641 50),(R (R Z6432 u83 83) u118 118),(R u50 Z2641 50),(R u50 Z2641 50)⟩,⟨Z3761,(R Z7100 u83 83),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z172,(R Z4118 u127 127),(R Z7259 u116 116),Z172⟩,⟨(R Z1199 u83 83),(R Z5137 u127 127),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2027,Z5792,Z2027,Z2027⟩,⟨(R Z3051 u127 127),Z6704,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z346,Z4398,(R Z7557 u118 118),Z346⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z5257 u127 127),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u11 Z2209 11),Z6022,(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3321,(R (R Z6834 u89 89) u118 118),Z3321,Z3321⟩⟩,⟨⟨Z565,Z4754,(R (R Z7712 u89 89) u116 116),Z565⟩,⟨(R u32 Z1576 32),Z5423,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),(R Z6191 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3543,(R Z6962 u83 83),Z3543,Z3543⟩⟩,⟨⟨(R Z930 u66 66),Z4941,(R Z7824 u118 118),(R Z930 u66 66)⟩,⟨Z1851,Z5582,Z1851,Z1851⟩,⟨(R u50 Z2751 50),(R (R Z6516 u89 89) u118 118),(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z3852,Z7137,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4198,(R Z7286 u118 118),(R u65 Z233 65)⟩,⟨(R u96 Z1236 96),Z5178,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),(R Z5836 u127 127),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3108,Z6729,Z3108,Z3108⟩⟩,⟨⟨Z382,Z4478,(R (R Z7587 u83 83) u89 89),Z382⟩,⟨(R u96 Z1444 96),Z5280,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),Z6066,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3352,Z6860,Z3352,Z3352⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4787,(R Z7729 u89 89),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u32 Z1642 32),Z5473,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2466 48),Z6228,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3644,(R Z7004 u118 118),Z3644,Z3644⟩⟩,⟨⟨Z1005,Z4996,Z7849,Z1005⟩,⟨Z1906,Z5660,Z1906,Z1906⟩,⟨(R Z2835 u127 127),(R Z6584 u118 118),(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨Z3873,Z7154,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R Z61 u34 34),Z3998,Z7206,(R Z61 u34 34)⟩,⟨(R u21 Z1102 21),Z5060,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1977,Z5721,Z1977,Z1977⟩,⟨Z2959,(R Z6632 u116 116),Z2959,Z2959⟩⟩,⟨⟨Z293,Z4282,(R Z7519 u89 89),Z293⟩,⟨Z1317,Z5206,Z1317,Z1317⟩,⟨(R Z2131 u97 97),Z5887,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3168,Z6760,Z3168,Z3168⟩⟩,⟨⟨Z479,Z4574,(R (R (R Z7618 u83 83) u116 116) u118 118),Z479⟩,⟨(R (R Z1516 u77 77) u85 85),Z5323,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2307,(R Z6120 u83 83),Z2307,Z2307⟩,⟨Z3434,(R Z6895 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u11 Z743 11),Z4898,(R Z7788 u118 118),(R u11 Z743 11)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z5531 u127 127),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2523 49) 50),Z6400,(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,⟨Z3699,(R Z7084 u89 89),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z141,Z4070,(R Z7225 u83 83),Z141⟩,⟨(R u21 Z1160 21),Z5097,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2015,Z5748,Z2015,Z2015⟩,⟨Z3009,(R Z6676 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z329,Z4346,Z7544,Z329⟩,⟨Z1362,Z5235,Z1362,Z1362⟩,⟨(R u98 Z2176 98),(R Z5980 u83 83),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3236,(R Z6809 u83 83),Z3236,Z3236⟩⟩,⟨⟨(R Z511 u66 66),Z4682,(R (R Z7700 u89 89) u118 118),(R Z511 u66 66)⟩,⟨(R u96 Z1548 96),(R Z5362 u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),Z6158,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3506,(R Z6946 u83 83),Z3506,Z3506⟩⟩,⟨⟨Z883,Z4928,(R Z7809 u118 118),Z883⟩,⟨(R Z1813 u97 97),Z5561,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2646,(R Z6440 u83 83),Z2646,Z2646⟩,⟨Z3820,(R Z7104 u83 83),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z177,Z4134,(R Z7266 u116 116),Z177⟩,⟨(R u32 Z1206 32),Z5144,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2032 48),Z5809,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3075,Z6713,Z3075,Z3075⟩⟩,⟨⟨Z350,(R Z4418 u127 127),Z7561,Z350⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5262,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z2226,Z6030,Z2226,Z2226⟩,⟨Z3325,(R Z6838 u89 89),Z3325,Z3325⟩⟩,⟨⟨(R Z612 u75 75),(R Z4767 u127 127),(R Z7717 u89 89),(R Z612 u75 75)⟩,⟨(R u32 Z1581 32),(R Z5430 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2411 48),Z6202,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3560,(R Z6968 u83 83),Z3560,Z3560⟩⟩,⟨⟨Z941,Z4947,(R (R Z7833 u116 116) u118 118),Z941⟩,⟨(R Z1869 u116 116),(R Z5586 u127 127),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2787,(R Z6523 u89 89),Z2787,Z2787⟩,⟨Z3859,Z7141,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z260,Z4214,(R (R Z7490 u83 83) u89 89),Z260⟩,⟨(R u96 Z1244 96),Z5184,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),Z5854,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6735 u83 83),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z401,Z4494,(R Z7601 u83 83),Z401⟩,⟨(R u96 Z1451 96),Z5286,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),(R Z6080 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3384,(R Z6864 u118 118),Z3384,Z3384⟩⟩,⟨⟨(R u13 Z679 13),Z4814,Z7769,(R u13 Z679 13)⟩,⟨(R u96 Z1646 96),(R Z5480 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2474 112),(R Z6352 u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3651,(R Z7023 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z1029,Z5004,Z1029,Z1029⟩,⟨(R Z1918 u97 97),Z5668,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2839 u127 127),Z6592,(R Z2839 u127 127),(R Z2839 u127 127)⟩,⟨Z3877,(R Z7159 u116 116),Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37305 ok37305)
