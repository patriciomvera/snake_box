import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s27348 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 6641584554839210524696) (lf 1204359) (lf 1204359)) (node (lf 7583703057) (lf 9150566962934502342742) (lf 7583703057) (lf 7583703057)) (node (lf 185823505596499) (lf 7305604284502109274124) (lf 185823505596499) (lf 185823505596499)) (lf 136905775554793)) (node (node (lf 927828394321764486) (lf 6862963501421172195358) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3825655833) (lf 1098966829294845966) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439179) (lf 11140382740) (lf 121510733439179) (lf 121510733439179)) (lf 2105593)) (node (node (lf 1270064576834273307) (lf 9371873823335123632168) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 17114325179) (lf 1157536166854606898) (lf 17114325179) (lf 17114325179)) (node (lf 2105565) (lf 137449289236506) (lf 2105565) (lf 2105565)) (lf 3375425)) (node (node (lf 1035923583082487942) (lf 9298086854736732602422) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270217) (lf 5682236760618164142088) (lf 14564270217) (lf 14564270217)) (lf 9445818463007429755056) (lf 3473785))) (node (node (node (lf 1630343) (lf 7822131141761518780444) (lf 1630343) (lf 1630343)) (node (lf 100617462112403) (lf 88520082333708) (lf 100617462112403) (lf 100617462112403)) (node (lf 14832804051) (lf 7748524300655548481548) (lf 14832804051) (lf 14832804051)) (lf 69827243630651)) (node (node (lf 7674638256168252850312) (lf 7379535385880762466334) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622809) (lf 141303082745876) (lf 16711622809) (lf 16711622809)) (node (lf 6241869853) (lf 1098989367538040852) (lf 6241869853) (lf 6241869853)) (lf 3408145)) (node (node (lf 33537051025421) (lf 7600869301964008489006) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105535) (lf 1157562556476244038) (lf 2105535) (lf 2105535)) (node (lf 15503777959) (lf 111061680865316) (lf 15503777959) (lf 15503777959)) (lf 3539273)) (node (node (lf 128105521160359) (lf 8043681238323460374586) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551710733) (lf 7305604282303086018568) (lf 59928551710733) (lf 59928551710733)) (lf 68727329169461) (lf 3408255))) (node (node (node (lf 900803498022609030) (lf 6862999529118679597084) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 64324987297813) (lf 945844441561317384) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650887) (lf 134149814779916) (lf 16577650887) (lf 16577650887)) (lf 2072701)) (node (node (lf 10671562899) (lf 9150512888952648220702) (lf 10671562899) (lf 10671562899)) (node (lf 16845856923) (lf 10805788698) (lf 16845856923) (lf 16845856923)) (node (lf 8523604059) (lf 6567779565245240213530) (lf 8523604059) (lf 8523604059)) (lf 3473693)) (node (node (lf 122608365592731) (lf 9298086850338686091310) (lf 122608365592731) (lf 122608365592731)) (node (lf 1630279) (lf 1157554862176436328) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465800) (lf 129753513033766) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3318163)) (node (node (lf 1523886) (lf 9372026955618059157562) (lf 1523886) (lf 1523886)) (node (lf 52232104501263) (lf 8707773004689676255240) (lf 52232104501263) (lf 52232104501263)) (lf 2023543) (lf 8855148803294062952464))) (node (node (node (lf 112161729937549) (lf 8043681221830785957916) (lf 112161729937549) (lf 112161729937549)) (node (lf 65425170161715) (lf 909804095509110796) (lf 65425170161715) (lf 65425170161715)) (node (lf 14564368537) (lf 10334978068) (lf 14564368537) (lf 14564368537)) (lf 14093889002893577470014)) (node (node (lf 963870386017157254) (lf 7379517376979811090472) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 12685058205) (lf 1107975679092113444) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 9002812833374113513498) (lf 17114587295) (lf 17114587295)) (lf 3391789)) (node (node (lf 11544101029) (lf 8855392017465150701620) (lf 11544101029) (lf 11544101029)) (node (lf 963883583378350214) (lf 1108019659557224564) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 139104396091565) (lf 135253218738246) (lf 139104396091565) (lf 139104396091565)) (lf 3408241)) (node (node (lf 1433647) (lf 8043744299713359953998) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 9224011624975863758860) (lf 5436416017) (lf 5436416017)) (lf 140204310421719) (lf 7896134284241535614992)))) (node (node (node (node (lf 303113) (lf 8043618169236979400728) (lf 303113) (lf 303113)) (node (lf 16174686383) (lf 9372026971011221946454) (lf 16174686383) (lf 16174686383)) (node (lf 120410819158163) (lf 9002704739286475030540) (lf 120410819158163) (lf 120410819158163)) (lf 136905641238713)) (node (node (lf 9346855575561) (lf 7895990176750040891422) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825541145) (lf 91270269943828) (lf 3825541145) (lf 3825541145)) (node (lf 122610245001371) (lf 11945787412) (lf 122610245001371) (lf 122610245001371)) (lf 3252619)) (node (node (lf 102815008776339) (lf 8855419032465845207080) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325151) (lf 1157554858552557618) (lf 17114325151) (lf 17114325151)) (node (lf 1777825) (lf 91270471270436) (lf 1777825) (lf 1777825)) (lf 3506497)) (node (node (lf 22542605918217) (lf 9150548930943806783542) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 747672307484491784) (lf 50033081294923) (lf 50033081294923)) (lf 16443662515) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 9150296715071022415900) (lf 22541666230281) (lf 22541666230281)) (node (lf 133603213631667) (lf 2105377) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098999269854716114) (lf 9224263826554996965388) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 13946297033705294348346)) (node (node (lf 1728659) (lf 7896044219945569435678) (lf 1728659) (lf 1728659)) (node (lf 34638576115739) (lf 135250735710228) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241755165) (lf 1062964968028782612) (lf 6241755165) (lf 6241755165)) (lf 3522833)) (node (node (lf 121506572230797) (lf 7600896323561772761134) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105533) (lf 17248632906) (lf 2105533) (lf 2105533)) (node (lf 66528037642281) (lf 9224317882944665042980) (lf 66528037642281) (lf 66528037642281)) (lf 3391821)) (node (node (lf 101716168319113) (lf 8043708259921224646714) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027432139) (lf 9002704737087451774984) (lf 14027432139) (lf 14027432139)) (lf 136905641320629) (lf 5829873768000938803216))) (node (node (node (lf 1155085) (lf 6863008536317934354460) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 17248092168) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401625) (lf 693632409685622798) (lf 5973401625) (lf 5973401625)) (lf 68727329366077)) (node (node (lf 14429708441) (lf 8855419026968287068190) (lf 14429708441) (lf 14429708441)) (node (lf 4094124061) (lf 1107974029354909722) (lf 4094124061) (lf 4094124061)) (node (lf 8523604047) (lf 8560027925209495666714) (lf 8523604047) (lf 8523604047)) (lf 3178789)) (node (node (lf 270365) (lf 9150548926545760272430) (lf 270365) (lf 270365)) (node (lf 179225630408775) (lf 1126027460996972648) (lf 179225630408775) (lf 179225630408775)) (node (lf 1117024664621220008) (lf 7748542335944778924082) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3473761)) (node (node (lf 11068532865974057410572) (lf 9150548940839411433544) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 122609439695047) (lf 9224281838754483224584) (lf 122609439695047) (lf 122609439695047)) (lf 69826975031351) (lf 9150341744470226436112))) (node (node (node (lf 1171471) (lf 8043735265026314502172) (lf 1171471) (lf 1171471)) (node (lf 11437512784544570728486) (lf 1157552656979132428) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1794139) (lf 747687700647411732) (lf 1794139) (lf 1794139)) (lf 140204578889951)) (node (node (lf 10330573028833030774804) (lf 9150404808059149271080) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4228341815) (lf 1157522971909570598) (lf 4228341815) (lf 4228341815)) (node (lf 761937) (lf 9224263834251578359834) (lf 761937) (lf 761937)) (lf 3195187)) (node (node (lf 30239724216359) (lf 9372026952319524274228) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 5682227753418909384712) (lf 1646665) (lf 1646665)) (node (lf 138554573168812) (lf 137452510462026) (lf 138554573168812) (lf 138554573168812)) (lf 3506545)) (node (node (lf 11879702671) (lf 9371909873022863589454) (lf 11879702671) (lf 11879702671)) (node (lf 16174948559) (lf 801717702841499660) (lf 16174948559) (lf 16174948559)) (lf 9372063017957968363734) (lf 9372026932528314974224)))) (node (node (node (node (lf 9597689991) (lf 6198817663272125448220) (lf 9597689991) (lf 9597689991)) (node (lf 11879653521) (lf 9150666044325327929434) (lf 11879653521) (lf 11879653521)) (node (lf 1089988771796639890) (lf 7748380185467472363532) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 2056315)) (node (node (lf 44531361882121) (lf 9371729702649489375262) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639145) (lf 108862456250388) (lf 12416639145) (lf 12416639145)) (node (lf 138003407790235) (lf 1062958370958917652) (lf 138003407790235) (lf 138003407790235)) (lf 3416479)) (node (node (lf 981871590655615122) (lf 9372080988917983051816) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 499761) (lf 945864784204152902) (lf 499761) (lf 499761)) (node (lf 2900074) (lf 7748434241857140441124) (lf 2900074) (lf 2900074)) (lf 3211591)) (node (node (lf 57727649128457) (lf 9150566945342316298294) (lf 57727649128457) (lf 57727649128457)) (node (lf 1486246156383649867) (lf 945830694041583624) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 16846315731) (lf 3391869))) (node (node (node (lf 92918464454791) (lf 6862945485923151052828) (lf 92918464454791) (lf 92918464454791)) (node (lf 1089971177462849682) (lf 1157502079175065608) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14564384967) (lf 9076707888363561631756) (lf 14564384967) (lf 14564384967)) (lf 139105067032763)) (node (node (lf 1946361877) (lf 9297996769550045495326) (lf 1946361877) (lf 1946361877)) (node (lf 12685107379) (lf 1157515274522755098) (lf 12685107379) (lf 12685107379)) (node (lf 16980353243) (lf 15838576660) (lf 16980353243) (lf 16980353243)) (lf 3424537)) (node (node (lf 1302559) (lf 8855337970971087274030) (lf 1302559) (lf 1302559)) (node (lf 1450145) (lf 1157552661676752978) (lf 1450145) (lf 1450145)) (node (lf 132506789404873) (lf 135250937036836) (lf 132506789404873) (lf 132506789404873)) (lf 3195219)) (node (node (lf 8560118009301034123428) (lf 8043744288718243676218) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130305886871693) (lf 7305649318299359805448) (lf 130305886871693) (lf 130305886871693)) (lf 139104933028021) (lf 6198817656675055681552))) (node (node (node (lf 42334217707533) (lf 7527109337371195686940) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702859460773) (lf 1157562552315494408) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901705) (lf 90169483231246) (lf 8120901705) (lf 8120901705)) (lf 114852675792889672121417788)) (node (node (lf 12282224787) (lf 9372026940224896368670) (lf 12282224787) (lf 12282224787)) (node (lf 4094009373) (lf 801730904430362660) (lf 4094009373) (lf 4094009373)) (node (lf 14967070927) (lf 9076536759274302636058) (lf 14967070927) (lf 14967070927)) (lf 3260711)) (node (node (lf 1319069) (lf 9298276001523035996206) (lf 1319069) (lf 1319069)) (node (lf 127007486189767) (lf 1157560360003092588) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941613) (lf 9224317890641246437426) (lf 1941613) (lf 1941613)) (lf 3162467)) (node (node (lf 12684992677) (lf 9372062992111659581512) (lf 12684992677) (lf 12684992677)) (node (lf 8191291231262545068174) (lf 9224434961141814099976) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905775538391) (lf 9297942718657935556624))) (node (node (node (lf 43433863667727) (lf 9371927859933582409756) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292339) (lf 1098966829160628236) (lf 12819292339) (lf 12819292339)) (node (lf 52232909905947) (lf 945846087204503572) (lf 52232909905947) (lf 52232909905947)) (lf 1153061708849987774)) (node (node (lf 14563877001) (lf 7896107275837910876200) (lf 14563877001) (lf 14563877001)) (node (lf 4228309023) (lf 1157552658723962918) (lf 4228309023) (lf 4228309023)) (node (lf 106390194915959185433296928) (lf 115459056353306) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391797)) (node (node (lf 100617059377319) (lf 9297996782744185028662) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399367) (lf 7305541231908302716936) (lf 14027399367) (lf 14027399367)) (node (lf 1974385) (lf 135255768875116) (lf 1974385) (lf 1974385)) (lf 3309941)) (node (node (lf 855780697969049742) (lf 9372026966613175435342) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432081) (lf 1062926485121302540) (lf 14027432081) (lf 14027432081)) (lf 9372058511608756486326) (lf 6862891440528599253016)))) (node (node (node (node (lf 1171591) (lf 6715326497336932417564) (lf 1171591) (lf 1171591)) (node (lf 168228903354419) (lf 9372081016405773746266) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327135158293) (lf 7305712370893166362636) (lf 64327135158293) (lf 64327135158293)) (lf 68727732002907)) (node (node (lf 82209907429036952849055752) (lf 6863008537417445982238) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622745) (lf 115459526115348) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029609626) (lf 1126008766681628692) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3547567)) (node (node (lf 1286173) (lf 9150548925446248644652) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 13288874054) (lf 1564861) (lf 1564861)) (node (lf 15638257863) (lf 7748524313849688014884) (lf 15638257863) (lf 15638257863)) (lf 3375433)) (node (node (lf 92919941079177) (lf 9372026953419035902006) (lf 92919941079177) (lf 92919941079177)) (node (lf 13826097355) (lf 1107960283042840584) (lf 13826097355) (lf 13826097355)) (lf 2007157) (lf 3506557))) (node (node (node (lf 110511187435657) (lf 8043555121041219354652) (lf 110511187435657) (lf 110511187435657)) (node (lf 29140480991253) (lf 738678858701897736) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134471) (lf 127552744914956) (lf 14430134471) (lf 14430134471)) (lf 1144052860663513274)) (node (node (lf 46732801155093) (lf 8043699237328807100446) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845889723) (lf 945844442769276954) (lf 16845889723) (lf 16845889723)) (node (lf 14832803997) (lf 16778215444) (lf 14832803997) (lf 14832803997)) (lf 3244315)) (node (node (lf 10551960966121102983182) (lf 7896134300734210031662) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 14295867593) (lf 1157559258746617938) (lf 14295867593) (lf 14295867593)) (node (lf 136905372803273) (lf 8707773021182350671910) (lf 136905372803273) (lf 136905372803273)) (lf 3342675)) (node (node (lf 12483674284) (lf 8855419042361449857082) (lf 12483674284) (lf 12483674284)) (node (lf 8707854109071898132620) (lf 7748380183268449107976) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1135043461982863540) (lf 6862900443329807499280))) (node (node (node (lf 112711552868493) (lf 8855274910680699322396) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098981675520925860) (lf 738678858970333196) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384969) (lf 891797393312530452) (lf 14564384969) (lf 14564384969)) (lf 9445872513900345000124)) (node (node (lf 14429905031) (lf 7895990182247599030312) (lf 14429905031) (lf 14429905031)) (node (lf 12685107373) (lf 1157554857613033508) (lf 12685107373) (lf 12685107373)) (node (lf 17114587351) (lf 7748434236359582302234) (lf 17114587351) (lf 17114587351)) (lf 3457321)) (node (node (lf 3557105701) (lf 7822257255745224917044) (lf 3557105701) (lf 3557105701)) (node (lf 127008023109831) (lf 17248977012) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722466349) (lf 111063962566726) (lf 62129722466349) (lf 62129722466349)) (lf 3309923)) (node (node (lf 15906349229) (lf 9371909871923351961676) (lf 15906349229) (lf 15906349229)) (node (lf 5436465169) (lf 5682236762817187397644) (lf 5436465169) (lf 5436465169)) (lf 140204444672183) (lf 8043618164838932889616))) (node (node (node (lf 96217938927759) (lf 9372080982320913285148) (lf 96217938927759) (lf 96217938927759)) (node (lf 16577388723) (lf 141296773791758) (lf 16577388723) (lf 16577388723)) (node (lf 50033349713947) (lf 909818389160312852) (lf 50033349713947) (lf 50033349713947)) (lf 1056889)) (node (node (lf 32437673631771) (lf 7896134297435675148328) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341855) (lf 1157559255793827878) (lf 8523341855) (lf 8523341855)) (node (lf 2105567) (lf 9003056027753991962650) (lf 2105567) (lf 2105567)) (lf 3359035)) (node (node (lf 127004935774343) (lf 9371864823832450269238) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595147913) (lf 9002641686692668473352) (lf 128106595147913) (lf 128106595147913)) (lf 111225898279994892218925104) (lf 3375481)) (node (node (lf 3288702993) (lf 9298140914424935563348) (lf 3288702993) (lf 3288702993)) (node (lf 50033618231379) (lf 1125976880844013580) (lf 50033618231379) (lf 50033618231379)) (lf 113643749955258445950943288) (lf 8043483061248158040088))))) (node (node (node (node (node (lf 1196166) (lf 7600842268271616311320) (lf 1196166) (lf 1196166)) (node (lf 11879702701) (lf 9298140915524447191126) (lf 11879702701) (lf 11879702701)) (node (lf 120410953392339) (lf 7748326142271943819276) (lf 120410953392339) (lf 120410953392339)) (lf 136905775554777)) (node (node (lf 927837190414786694) (lf 8043555122140730982430) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8120639543) (lf 141297579147284) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139083) (lf 1125991174495322132) (lf 138003542139083) (lf 138003542139083)) (lf 2105585)) (node (node (lf 102814874558611) (lf 8855401018067335692328) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292335) (lf 1157540564901183538) (lf 12819292335) (lf 12819292335)) (node (lf 1810593) (lf 7453232293481722200100) (lf 1810593) (lf 1810593)) (lf 3408193)) (node (node (lf 1035927981128999046) (lf 9371873831031705026614) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15638012041) (lf 6051171642093026263048) (lf 15638012041) (lf 15638012041)) (lf 16577896691) (lf 3506553))) (node (node (node (lf 13356032135) (lf 7895918118056491204636) (lf 13356032135) (lf 13356032135)) (node (lf 102816485367955) (lf 10805583892) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443416787) (lf 8707754992490189996044) (lf 16443416787) (lf 16443416787)) (lf 69827243499579)) (node (node (lf 7674638256168252833928) (lf 7527109338470707314718) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1531963) (lf 1318932) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 1107996566926999572) (lf 8389369941) (lf 8389369941)) (lf 3440913)) (node (node (lf 85837127663781805736280084) (lf 7600878309163263246382) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548473) (lf 1157540566511796298) (lf 1548473) (lf 1548473)) (node (lf 1108013067185733798) (lf 9076707901557701165092) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3195211)) (node (node (lf 128104447402121) (lf 8043699252721969889338) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249052440094493458444) (lf 7748326140072920563720) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1675407239156768820) (lf 3506559))) (node (node (node (lf 900812294115631238) (lf 7822230220953321111580) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 93091568025198314593337380) (lf 1157552656710696968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 135249326424076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 68727732084845)) (node (node (lf 12282175635) (lf 9371873817837565493278) (lf 12282175635) (lf 12282175635)) (node (lf 9224227824150620029082) (lf 17248239642) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087583) (lf 7305649328194964455450) (lf 6376087583) (lf 6376087583)) (lf 3490077)) (node (node (lf 8191210140627843104910) (lf 9371873826633658515502) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 17248878696) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621465768) (lf 9224434977634488516646) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3375457)) (node (node (lf 1417261) (lf 9372080998813587701818) (lf 1417261) (lf 1417261)) (node (lf 114912858300615) (lf 111059801817096) (lf 114912858300615) (lf 114912858300615)) (lf 69827109511255) (lf 9150296708473952649232))) (node (node (node (lf 918828892453732493) (lf 8043699236229295472668) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65424633258023) (lf 909804099200434188) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885001) (lf 1098962979258581012) (lf 16711885001) (lf 16711885001)) (lf 115457138711704186634616894)) (node (node (lf 963870386419859590) (lf 7896026211044618059816) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 16980091061) (lf 1157560355171254308) (lf 16980091061) (lf 16980091061)) (node (lf 778333) (lf 8707755000186771390490) (lf 778333) (lf 778333)) (lf 3457325)) (node (node (lf 12080971941) (lf 9150539922645040398388) (lf 12080971941) (lf 12080971941)) (node (lf 1035941177416278150) (lf 1157560360539963508) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132507057627309) (lf 115462277578826) (lf 132507057627309) (lf 132507057627309)) (lf 3441009)) (node (node (lf 26941189316623) (lf 8855401038958056620110) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965201) (lf 693631310173995020) (lf 7583965201) (lf 7583965201)) (lf 140204310323415) (lf 8855364976076177129488)))) (node (node (node (node (lf 172045) (lf 9371864807339775852568) (lf 172045) (lf 172045)) (node (lf 11879686313) (lf 9298276023513268551766) (lf 11879686313) (lf 11879686313)) (node (lf 133605361377491) (lf 90169349013516) (lf 133605361377491) (lf 133605361377491)) (lf 9445854497302812229816)) (node (node (lf 26939175854093) (lf 8855220868584682405918) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639529) (lf 141298384551956) (lf 8120639529) (lf 8120639529)) (node (lf 138003407855819) (lf 1125997771565187092) (lf 138003407855819) (lf 138003407855819)) (lf 3285391)) (node (node (lf 120409073901723) (lf 9150566937645734903848) (lf 120409073901723) (lf 120409073901723)) (node (lf 516153) (lf 17248436274) (lf 516153) (lf 516153)) (node (lf 2105553) (lf 9224119724561060380708) (lf 2105553) (lf 2105553)) (lf 3522881)) (node (node (lf 57727112241189) (lf 9298122883533751631926) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979623499) (lf 801715503818244104) (lf 58829979623499) (lf 58829979623499)) (lf 16846348531) (lf 3244411))) (node (node (node (lf 40133852274697) (lf 9297870667660967264284) (lf 40133852274697) (lf 40133852274697)) (node (lf 133603213598867) (lf 134151224172660) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761367) (lf 8707773006888699510796) (lf 1761367) (lf 1761367)) (lf 13946306040904549089338)) (node (node (lf 12013756563) (lf 8043618172535514284062) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949019) (lf 141303753916436) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369885) (lf 14093533204) (lf 8389369885) (lf 8389369885)) (lf 3277077)) (node (node (lf 990895282853224602) (lf 8043618181331607306286) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1515697) (lf 1098989370558283850) (lf 1515697) (lf 1515697)) (node (lf 62129453998121) (lf 127554355527716) (lf 62129453998121) (lf 62129453998121)) (lf 3457357)) (node (node (lf 128105521160357) (lf 9298086856935755857978) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832738507) (lf 9076491713382424199176) (lf 14832738507) (lf 14832738507)) (lf 139104664576213) (lf 6862891436130552741904))) (node (node (node (lf 3020038157) (lf 8043600157037493141532) (lf 3020038157) (lf 3020038157)) (node (lf 103915996995749) (lf 1098966828892192776) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973385289) (lf 738668406630416398) (lf 5973385289) (lf 5973385289)) (lf 114852675792889672658419804)) (node (node (lf 12282175623) (lf 9150566932148176764958) (lf 12282175623) (lf 12282175623)) (node (lf 8389107771) (lf 1157560354500165658) (lf 8389107771) (lf 8389107771)) (node (lf 6375989279) (lf 8707601877799440515098) (lf 6375989279) (lf 6375989279)) (lf 3162407)) (node (node (lf 270361) (lf 9371909855430677545006) (lf 270361) (lf 270361)) (node (lf 179226167279687) (lf 1157562558757945448) (lf 179226167279687) (lf 179226167279687)) (node (lf 8255283307) (lf 111062620389426) (lf 8255283307) (lf 8255283307)) (lf 3490145)) (node (node (lf 90673421238059478307602444) (lf 8855419050058031251528) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 113813078204559) (lf 115457848393736) (lf 113813078204559) (lf 113813078204559)) (lf 1684412239320891446) (lf 7379481334988652527632))) (node (node (node (lf 25840603766799) (lf 8855419025868775440412) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107957927) (lf 1157554856002420748) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 801730896981164052) (lf 51133398278219) (lf 51133398278219)) (lf 140204578889919)) (node (node (lf 10330573028833030774792) (lf 9371765736944066543656) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341791) (lf 1157533967026012198) (lf 4228341791) (lf 4228341791)) (node (lf 1056857) (lf 111061009776666) (lf 1056857) (lf 1056857)) (lf 3277107)) (node (node (lf 161631296618535) (lf 9298276004821570879540) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259986953) (lf 6051162634893771505672) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957301805228) (lf 129756465823826) (lf 131957301805228) (lf 131957301805228)) (lf 3539313)) (node (node (lf 12819226791) (lf 9150566958536455831630) (lf 12819226791) (lf 12819226791)) (node (lf 14027448465) (lf 891789696731086860) (lf 14027448465) (lf 14027448465)) (lf 9372063017957968363702) (lf 9372062961325334003728)))) (node (node (node (node (lf 1122439) (lf 6346391615862070296604) (lf 1122439) (lf 1122439)) (node (lf 16174686377) (lf 9298239996915272777818) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970819895442) (lf 8707610877302113878028) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 69827377979499)) (node (node (lf 82208726765350394861289480) (lf 6862999530218191224862) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639129) (lf 141300532297748) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675210) (lf 13288128532) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3449251)) (node (node (lf 981886983952629915) (lf 9371765739143089799212) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 466993) (lf 1157552660871446598) (lf 466993) (lf 466993)) (node (lf 1990887) (lf 8707664933691781955620) (lf 1990887) (lf 1990887)) (lf 3260743)) (node (node (lf 89464347826477860678565896) (lf 9298140897932261146678) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1486246157188956235) (lf 1044909887320129544) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 16846315699) (lf 3416479))) (node (node (node (lf 110510650499207) (lf 8043537106642709839900) (lf 110510650499207) (lf 110510650499207)) (node (lf 1089973376486105234) (lf 725157614459142152) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 135804653068499) (lf 9224281840953506480140) (lf 135804653068499) (lf 135804653068499)) (lf 140204578660539)) (node (node (lf 29139004497941) (lf 9371783745845017919518) (lf 29139004497941) (lf 29139004497941)) (node (lf 16845873339) (lf 1157516374034399258) (lf 16845873339) (lf 16845873339)) (node (lf 14832853149) (lf 1099008059235991572) (lf 14832853149) (lf 14832853149)) (lf 3473689)) (node (node (lf 34636696870927) (lf 9150485876150976970798) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105521) (lf 1157554860700041298) (lf 2105521) (lf 2105521)) (node (lf 132506789404841) (lf 137449960325156) (lf 132506789404841) (lf 132506789404841)) (lf 3227987)) (node (node (lf 8560118009301034123400) (lf 9150548933142830039098) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906513101) (lf 7453223270889304653832) (lf 15906513101) (lf 15906513101)) (lf 136905641074869) (lf 6420178585559972954128))) (node (node (node (lf 42334217805837) (lf 7600896313666168111132) (lf 42334217805837) (lf 42334217805837)) (node (lf 846777897163571364) (lf 88520081440780) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5973286937) (lf 738675003700232212) (lf 5973286937) (lf 5973286937)) (lf 114852675792886373586534460)) (node (node (lf 14429708435) (lf 9372080983420424912926) (lf 14429708435) (lf 14429708435)) (node (lf 8389107757) (lf 909817295487451172) (lf 8389107757) (lf 8389107757)) (node (lf 17114587355) (lf 9224110711864247484442) (lf 17114587355) (lf 17114587355)) (lf 3309863)) (node (node (lf 1319065) (lf 9372062977818008420398) (lf 1319065) (lf 1319065)) (node (lf 113812943986823) (lf 1126029660020228204) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930667) (lf 129754318340146) (lf 68727060930667) (lf 68727060930667)) (lf 3195235)) (node (node (lf 11611185293) (lf 9372081006510169096264) (lf 11611185293) (lf 11611185293)) (node (lf 999913480378728590) (lf 135249057988616) (lf 999913480378728590) (lf 999913480378728590)) (lf 136905775538359) (lf 9371729694952907980816))) (node (node (node (lf 1216014783430770703) (lf 9372026939125384740892) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 135802505322675) (lf 1157559254048997388) (lf 135802505322675) (lf 135802505322675)) (node (lf 52232909840411) (lf 1044925280483049492) (lf 52232909840411) (lf 52232909840411)) (lf 2105473)) (node (node (lf 14564139161) (lf 9298059825442386935848) (lf 14564139161) (lf 14564139161)) (node (lf 8523341879) (lf 1157554857747251238) (lf 8523341879) (lf 8523341879)) (node (lf 1827037) (lf 9002956948562189631514) (lf 1827037) (lf 1827037)) (lf 3424565)) (node (node (lf 96218610196615) (lf 8855337975369133785142) (lf 96218610196615) (lf 96218610196615)) (node (lf 14564270279) (lf 7453115184498247565320) (lf 14564270279) (lf 14564270279)) (node (lf 62129722695729) (lf 137454792163436) (lf 62129722695729) (lf 62129722695729)) (lf 3211639)) (node (node (lf 3288719405) (lf 9372062995410194464846) (lf 3288719405) (lf 3288719405)) (node (lf 16174948553) (lf 9395404812) (lf 16174948553) (lf 16174948553)) (lf 66528440393833) (lf 7600761203478323494936)))) (node (node (node (node (lf 11208351879) (lf 6862900449926877265948) (lf 11208351879) (lf 11208351879)) (node (lf 168229171789875) (lf 9372063014101892137072) (lf 168229171789875) (lf 168229171789875)) (node (lf 102762974726248130400632852) (lf 7748434228663000907788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727732002875)) (node (node (lf 79724190736521) (lf 8043600158137004769310) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622837) (lf 141301337702420) (lf 16711622837) (lf 16711622837)) (node (lf 6241869909) (lf 945866977925742612) (lf 6241869909) (lf 6241869909)) (lf 3383707)) (node (node (lf 15944730714125) (lf 9298140892434703007788) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564857) (lf 17248600134) (lf 1564857) (lf 1564857)) (node (lf 15638257831) (lf 108862657576996) (lf 15638257831) (lf 15638257831)) (lf 3424585)) (node (node (lf 128104447402149) (lf 9298276005921082507318) (lf 128104447402149) (lf 128104447402149)) (node (lf 14631403723) (lf 1125974681820758024) (lf 14631403723) (lf 14631403723)) (lf 68727597867093) (lf 3539325))) (node (node (node (lf 110512261177481) (lf 9297933718055750565916) (lf 110512261177481) (lf 110512261177481)) (node (lf 64324987412517) (lf 1157516372826439688) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577650899) (lf 129751768203276) (lf 16577650899) (lf 16577650899)) (lf 1144052860663316666)) (node (node (lf 46732801187861) (lf 9371864810638310735902) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824091) (lf 1157540563290570778) (lf 12550824091) (lf 12550824091)) (node (lf 16980353229) (lf 1126034055449444372) (lf 16980353229) (lf 16980353229)) (lf 3293467)) (node (node (lf 10551960982613844549658) (lf 8043708253324154880046) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1671368) (lf 1157560358258262098) (lf 1671368) (lf 1671368)) (node (lf 136905372803241) (lf 111061815083046) (lf 136905372803241) (lf 136905372803241)) (lf 3391829)) (node (node (lf 12483674284) (lf 9150566947541339553850) (lf 12483674284) (lf 12483674284)) (node (lf 1695823) (lf 9224119709167897591816) (lf 1695823) (lf 1695823)) (lf 1117027414004367540) (lf 7379409277394614468624))) (node (node (node (lf 112711552966797) (lf 9150422815860589019164) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 1157515273583230988) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 909811792090447892) (lf 16711885015) (lf 16711885015)) (lf 9445872513899808129212)) (node (node (lf 819742003801768070) (lf 8855220874082240544808) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 12685107357) (lf 17248321572) (lf 12685107357) (lf 12685107357)) (node (lf 14967038111) (lf 8560090975604278968346) (lf 14967038111) (lf 14967038111)) (lf 3506473)) (node (node (lf 1315079681447624741) (lf 8043618184630142189620) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127007486173319) (lf 17248993398) (lf 127007486173319) (lf 127007486173319)) (node (lf 68726792233005) (lf 9224281872839343685702) (lf 68726792233005) (lf 68726792233005)) (lf 3342691)) (node (node (lf 15906218125) (lf 9372026965513663807564) (lf 15906218125) (lf 15906218125)) (node (lf 7583965261) (lf 8707502790911056789516) (lf 7583965261) (lf 7583965261)) (lf 136905775440087) (lf 7600959357463881646096))) (node (node (node (lf 113811198713999) (lf 6862945487022662680606) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819292327) (lf 1157552657113350158) (lf 12819292327) (lf 12819292327)) (node (lf 67626072694811) (lf 945847186716147732) (lf 67626072694811) (lf 67626072694811)) (lf 1056881)) (node (node (lf 50029859676187) (lf 8043708250025619996712) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325111) (lf 1157560355305472038) (lf 12819325111) (lf 12819325111)) (node (lf 1826977) (lf 129752707727386) (lf 1826977) (lf 1826977)) (lf 3506491)) (node (node (lf 100617059360903) (lf 7822347328837284118582) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638077641) (lf 9076428662987640897544) (lf 15638077641) (lf 15638077641)) (lf 1153054011597586640) (lf 3408249)) (node (node (lf 7583703085) (lf 9372026969911710318676) (lf 7583703085) (lf 7583703085)) (node (lf 1522266157846528083) (lf 6051225687487578062860) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 113643749955258445950812216) (lf 9371648634557661675544))))) (node (node (node (node (node (lf 106505) (lf 7822230218754297856024) (lf 106505) (lf 106505)) (node (lf 11879702697) (lf 9371927891819419615318) (lf 11879702697) (lf 11879702697)) (node (lf 118211795902611) (lf 8559982881516640485388) (lf 118211795902611) (lf 118211795902611)) (lf 136905775554745)) (node (node (lf 927837191354310790) (lf 6862972508620426952734) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3825639449) (lf 90170758299668) (lf 3825639449) (lf 3825639449)) (node (lf 122610245066955) (lf 891810587452260372) (lf 122610245066955) (lf 122610245066955)) (lf 3187075)) (node (node (lf 120407060603027) (lf 9150548923247225389096) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819226783) (lf 1044932980890206258) (lf 12819226783) (lf 12819226783)) (node (lf 1777873) (lf 7748380198661611896868) (lf 1777873) (lf 1777873)) (lf 3440961)) (node (node (lf 1035927981531652230) (lf 9371900852629469298742) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262142083443769480) (lf 693629111150739464) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846332147) (lf 3539321))) (node (node (node (lf 1122313) (lf 8043492070646436053020) (lf 1122313) (lf 1122313)) (node (lf 133602810945683) (lf 141302814277665) (lf 133602810945683) (lf 133602810945683)) (node (lf 16443449557) (lf 108861046964236) (lf 16443449557) (lf 16443449557)) (lf 67627146502203)) (node (node (lf 1269907) (lf 7600896314765679738910) (lf 1269907) (lf 1269907)) (node (lf 33539064487963) (lf 2105364) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241820701) (lf 1126010965704917012) (lf 6241820701) (lf 6241820701)) (lf 3457297)) (node (node (lf 85837127663781805736280076) (lf 7896026214343152943150) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548465) (lf 1157552661139882058) (lf 1548465) (lf 1548465)) (node (lf 1908841) (lf 9224281854147646013476) (lf 1908841) (lf 1908841)) (lf 3244363)) (node (node (lf 97318121808009) (lf 9371864826031473524794) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947084) (lf 8707556831907562078216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1675405039931916340) (lf 3539327))) (node (node (node (lf 900812294652502150) (lf 8043591149838238384156) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 93091568025198314593337364) (lf 1157554855733985288) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401685) (lf 137448349712396) (lf 5973401685) (lf 5973401685)) (lf 68727732084797)) (node (node (lf 14429659283) (lf 8043735266125826129950) (lf 14429659283) (lf 14429659283)) (node (lf 4094124085) (lf 1098966830100152346) (lf 4094124085) (lf 4094124085)) (node (lf 8523604055) (lf 7453223280784909303834) (lf 8523604055) (lf 8523604055)) (lf 3359007)) (node (node (lf 1318945) (lf 9371900848231422787630) (lf 1318945) (lf 1318945)) (node (lf 1468220762757857351) (lf 1157559260223012968) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1080992019110232232) (lf 137450094542886) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3408225)) (node (node (lf 59926403915789) (lf 9371864833728054919240) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300559) (lf 9002920909869565952008) (lf 114912858300559) (lf 114912858300559)) (lf 69827109511223) (lf 9297870661063897497616))) (node (node (node (lf 112161730035853) (lf 9371864809538799108124) (lf 112161730035853) (lf 112161730035853)) (node (lf 65425170161703) (lf 945844441829752844) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564270233) (lf 1107970178647539732) (lf 14564270233) (lf 14564270233)) (lf 14093889002893577273406)) (node (node (lf 963870386419810438) (lf 8043600163634562908200) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 12684992669) (lf 1125990077601628196) (lf 12684992669) (lf 12684992669)) (node (lf 778329) (lf 108861986488346) (lf 778329) (lf 778329)) (lf 3506477)) (node (node (lf 12081004709) (lf 9298113875234985246772) (lf 12081004709) (lf 12081004709)) (node (lf 1035945575462789254) (lf 1157562559563251828) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104127393965) (lf 129755928952906) (lf 139104127393965) (lf 139104127393965)) (lf 3457393)) (node (node (lf 34637770711055) (lf 9150548944137946316878) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448525) (lf 738667307118788620) (lf 14027448525) (lf 14027448525)) (lf 140204310323383) (lf 9150512881256066826256)))) (node (node (node (node (lf 303117) (lf 9372026936926361485336) (lf 303117) (lf 303117)) (node (lf 11879686289) (lf 9372062999808240975958) (lf 11879686289) (lf 11879686289)) (node (lf 133605361344659) (lf 7305658327697637818380) (lf 133605361344659) (lf 133605361344659)) (lf 9445854497302006923448)) (node (node (lf 44531361898509) (lf 9150368773764572102686) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639513) (lf 97867339808788) (lf 8120639513) (lf 8120639513)) (node (lf 120410684874907) (lf 909835981346619412) (lf 120410684874907) (lf 120410684874907)) (lf 3318163)) (node (node (lf 120409073868947) (lf 9372026945722454507560) (lf 120409073868947) (lf 120409073868947)) (node (lf 516145) (lf 1157559256599134258) (lf 516145) (lf 516145)) (node (lf 1712289) (lf 7305712384087305895972) (lf 1712289) (lf 1712289)) (lf 3547567)) (node (node (lf 57727112241161) (lf 9371909859828724056118) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328519692063703115) (lf 891787497707831304) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 16577880275) (lf 3277179))) (node (node (node (lf 40134926016521) (lf 9371657643955939688476) (lf 40134926016521) (lf 40134926016521)) (node (lf 837769598330101906) (lf 137449759055994) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 65427317907539) (lf 111060070252556) (lf 65427317907539) (lf 65427317907539)) (lf 140204713140467)) (node (node (lf 14161240211) (lf 8855274911780210950174) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751533025091634) (lf 137449758998548) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832853205) (lf 1108000964973576212) (lf 14832853205) (lf 14832853205)) (lf 3375385)) (node (node (lf 8117414157133615939724) (lf 7600959373956556062766) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515681) (lf 1107996569813041226) (lf 1515681) (lf 1515681)) (node (lf 66527500509225) (lf 129753378816036) (lf 66527500509225) (lf 66527500509225)) (lf 3490125)) (node (node (lf 128104447385737) (lf 9371873833230728282170) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906480331) (lf 9224065665972369047560) (lf 15906480331) (lf 15906480331)) (lf 139104664576181) (lf 8043483056850111528976))) (node (node (node (lf 24740957921293) (lf 9371765730346996776988) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322573477) (lf 1157559253780561928) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901717) (lf 9529622542) (lf 8120901717) (lf 8120901717)) (lf 114852675792889672658419772)) (node (node (lf 14429659271) (lf 9298140884738121613342) (lf 14429659271) (lf 14429659271)) (node (lf 4094074909) (lf 1157562553523453978) (lf 4094074909) (lf 4094074909)) (node (lf 8523603999) (lf 90170288537626) (lf 8523603999) (lf 8523603999)) (lf 3211559)) (node (node (lf 270353) (lf 9150666020136072118318) (lf 270353) (lf 270353)) (node (lf 179226167328839) (lf 17248911468) (lf 179226167328839) (lf 179226167328839)) (node (lf 7315742795) (lf 9224281861844227407922) (lf 7315742795) (lf 7315742795)) (lf 3514795)) (node (node (lf 11879686309) (lf 9150566955237920948296) (lf 11879686309) (lf 11879686309)) (node (lf 122609439694991) (lf 129751499767816) (lf 122609439694991) (lf 122609439694991)) (lf 1684415537855774774) (lf 7895990169053459496976))) (node (node (node (lf 43432789811215) (lf 9150566931048665137180) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639155) (lf 10805673996) (lf 12416639155) (lf 12416639155)) (node (lf 67626206978075) (lf 891802890870751252) (lf 67626206978075) (lf 67626206978075)) (lf 9445881521099733975230)) (node (node (lf 84628054252200188107194376) (lf 8043618178033072422952) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341883) (lf 909818394999078950) (lf 8523341883) (lf 8523341883)) (node (lf 729121) (lf 8560235090792355086362) (lf 729121) (lf 729121)) (lf 3309875)) (node (node (lf 161631833489447) (lf 9372080995515052818484) (lf 161631833489447) (lf 161631833489447)) (node (lf 99135754527527676485877768) (lf 6124949611188743929864) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 138554371571884) (lf 135254024044626) (lf 138554371571884) (lf 138554371571884)) (lf 3178869)) (node (node (lf 11745419407) (lf 9298140911126400680014) (lf 11745419407) (lf 11745419407)) (node (lf 14027432137) (lf 909804095509004300) (lf 14027432137) (lf 14027432137)) (lf 9372063017957968232630) (lf 9372080975723843518480)))) (node (node (node (node (lf 11208302727) (lf 6420178592157042720796) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 9372026973210245202010) (lf 1466419) (lf 1466419)) (node (lf 1089990970954113170) (lf 91268860657676) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 69827377979483)) (node (node (lf 82209907429036952849072140) (lf 7822230222052832739358) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 111061479538708) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 1098987168514752532) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3482023)) (node (node (lf 981886983818403986) (lf 8043618180232095678508) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1056825) (lf 1062958374515998790) (lf 1056825) (lf 1056825)) (node (lf 1982694) (lf 97867541135396) (lf 1982694) (lf 1982694)) (lf 3293511)) (node (node (lf 97318121824421) (lf 9371927874227233570870) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486246157188972619) (lf 1062924286098046984) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 16309182643) (lf 3441021))) (node (node (node (lf 110512261111943) (lf 9371702679952213475356) (lf 110512261111943) (lf 110512261111943)) (node (lf 1089973376620322962) (lf 88519813005320) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14967038163) (lf 115458116829196) (lf 14967038163) (lf 14967038163)) (lf 138005018534075)) (node (node (lf 46731190542357) (lf 7600959365160463040542) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325107) (lf 1157522971104264218) (lf 12819325107) (lf 12819325107)) (node (lf 14832804045) (lf 16375513108) (lf 14832804045) (lf 14832804045)) (lf 3490073)) (node (node (lf 52228882915343) (lf 9371864819434403758126) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105505) (lf 14094180434) (lf 2105505) (lf 2105505)) (node (lf 136904835915977) (lf 7305712385186817523750) (lf 136904835915977) (lf 136904835915977)) (lf 3277139)) (node (node (lf 8560118009301034107016) (lf 9298122885732774887482) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027432077) (lf 7748371176069194350600) (lf 14027432077) (lf 14027432077)) (lf 139104664330421) (lf 6641539514444890226704))) (node (node (node (lf 95118293082253) (lf 7822257242551085383708) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002857885867424759972) (lf 141296639574028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901657) (lf 747682203089190932) (lf 8120901657) (lf 8120901657)) (lf 139105067245805)) (node (node (lf 14429905043) (lf 7379481348182792060968) (lf 14429905043) (lf 14429905043)) (node (lf 8389107741) (lf 945846092506480676) (lf 8389107741) (lf 8389107741)) (node (lf 14967070879) (lf 7305658335394219212826) (lf 14967070879) (lf 14967070879)) (lf 3326247)) (node (node (lf 1319057) (lf 9372080992216517935150) (lf 1319057) (lf 1319057)) (node (lf 127008023060679) (lf 1157562559026380908) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930637) (lf 137450899849266) (lf 68727060930637) (lf 68727060930637)) (lf 3228003)) (node (node (lf 15906218149) (lf 9371873843126332932172) (lf 15906218149) (lf 15906218149)) (node (lf 999913480378695822) (lf 137448081276936) (lf 999913480378695822) (lf 999913480378695822)) (lf 140204444672231) (lf 9150404794865009737744))) (node (node (node (lf 96216999387271) (lf 9298275991627431346204) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282388647) (lf 1125988426924900364) (lf 12282388647) (lf 12282388647)) (node (lf 67626341195803) (lf 11006148628) (lf 67626341195803) (lf 67626341195803)) (lf 1056895)) (node (node (lf 972878685320454280) (lf 9371846801737359360040) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228243487) (lf 11141390374) (lf 4228243487) (lf 4228243487)) (node (lf 1827033) (lf 9224317877447106904090) (lf 1827033) (lf 1827033)) (lf 3359031)) (node (node (lf 127005338443943) (lf 9150485880549023481910) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012103) (lf 8707493781512778776584) (lf 15638012103) (lf 15638012103)) (lf 13577380161132188794928) (lf 3252619)) (node (node (lf 3288719401) (lf 9372081009808703979598) (lf 3288719401) (lf 3288719401)) (node (lf 14027399313) (lf 1098955282677137420) (lf 14027399313) (lf 14027399313)) (lf 66528440393785) (lf 7822122132363240767512)))) (node (node (node (node (lf 13355835527) (lf 7379409283991684235292) (lf 13355835527) (lf 13355835527)) (node (lf 168229171806259) (lf 9372081028500401651824) (lf 168229171806259) (lf 168229171806259)) (node (lf 12544308438262711230484) (lf 97865930522636) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 68727731871803)) (node (node (lf 114908697059465) (lf 9150404802561591132190) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416524441) (lf 127554154201108) (lf 12416524441) (lf 12416524441)) (node (lf 6241869901) (lf 1062960569982205972) (lf 6241869901) (lf 6241869901)) (lf 3244303)) (node (node (lf 33537051025429) (lf 9372026947921477763116) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564849) (lf 1098987171535028294) (lf 1564849) (lf 1564849)) (node (lf 16577781959) (lf 7748542328248197529636) (lf 16577781959) (lf 16577781959)) (lf 3457353)) (node (node (lf 97318121824393) (lf 9372062982216054931510) (lf 97318121824393) (lf 97318121824393)) (node (lf 14631420107) (lf 6051225685288554807304) (lf 14631420107) (lf 14631420107)) (lf 68727597867061) (lf 3359103))) (node (node (node (lf 110512261243017) (lf 6862972507520915324956) (lf 110512261243017) (lf 110512261243017)) (node (lf 64324987412501) (lf 891801246032773128) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804653068487) (lf 9003074034455920082956) (lf 135804653068487) (lf 135804653068487)) (lf 1135045111048782010)) (node (node (lf 5704687637) (lf 7896134291938117009438) (lf 5704687637) (lf 5704687637)) (node (lf 16845856947) (lf 1157552657918656538) (lf 16845856947) (lf 16845856947)) (node (lf 14832738461) (lf 1126035154961088532) (lf 14832738461) (lf 14832738461)) (lf 3391773)) (node (node (lf 10551960982613844549646) (lf 8855364992568851546158) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1736904) (lf 1126015366369067090) (lf 1736904) (lf 1736904)) (node (lf 132506789159081) (lf 9224281855247157641254) (lf 132506789159081) (lf 132506789159081)) (lf 3539285)) (node (node (lf 1425580) (lf 9298140900131284402234) (lf 1425580) (lf 1425580)) (node (lf 44535523106831) (lf 7453286321284087955464) (lf 44535523106831) (lf 44535523106831)) (lf 1135041812513849524) (lf 7895918111459421437968))) (node (node (node (lf 94568470151309) (lf 9297996768450533867548) (lf 94568470151309) (lf 94568470151309)) (node (lf 65424767508519) (lf 801729253753634828) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564368585) (lf 945840589646282772) (lf 14564368585) (lf 14564368585)) (lf 9445872510601273245884)) (node (node (lf 963857191877623942) (lf 9150368779262130241576) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 16980091067) (lf 1098968479837356068) (lf 16980091067) (lf 16980091067)) (node (lf 17114587343) (lf 8707664928194223816730) (lf 17114587343) (lf 17114587343)) (lf 3522857)) (node (node (lf 99517413531813) (lf 9371864822732938641460) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044231) (lf 16778535034) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788191944845393964) (lf 129755660517446) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3178861)) (node (node (lf 130304007577765) (lf 9372062994310682837068) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436448785) (lf 78074720927756) (lf 5436448785) (lf 5436448785)) (lf 136905775440055) (lf 8043681215233716191248))) (node (node (node (lf 113811198828687) (lf 8043537107742221467678) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577388711) (lf 10805690382) (lf 16577388711) (lf 16577388711)) (node (lf 67626072629275) (lf 1044926379994693652) (lf 67626072629275) (lf 67626072629275)) (lf 2105599)) (node (node (lf 50031738724379) (lf 8855364989270316662824) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 1157562554328760358) (lf 12819325103) (lf 12819325103)) (node (lf 1810649) (lf 9003074042152501477402) (lf 1810649) (lf 1810649)) (lf 3522875)) (node (node (lf 127005875364007) (lf 7896134305132256542774) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399305) (lf 9224002615577585745928) (lf 14027399305) (lf 14027399305)) (lf 1153054011597390000) (lf 3424633)) (node (node (lf 3288670225) (lf 9298276022413756923988) (lf 3288670225) (lf 3288670225)) (node (lf 185823237144659) (lf 6125012663782550487052) (lf 185823237144659) (lf 185823237144659)) (lf 113643749955258445145505848) (lf 6862900447727854010392))))) (node (node (node (node (node (lf 172041) (lf 9371765728147973521432) (lf 172041) (lf 172041)) (node (lf 11879702673) (lf 9150666042126304673878) (lf 11879702673) (lf 11879702673)) (node (lf 133605361361107) (lf 84671790792716) (lf 133605361361107) (lf 133605361361107)) (lf 136905775456473)) (node (node (lf 1187857) (lf 7379481342685233922078) (lf 1187857) (lf 1187857)) (node (lf 8120639541) (lf 141298250317844) (lf 8120639541) (lf 8120639541)) (node (lf 138003676356811) (lf 909824986230177812) (lf 138003676356811) (lf 138003676356811)) (lf 3219847)) (node (node (lf 120409073885339) (lf 9371909852132142661672) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325167) (lf 1157552659529269298) (lf 17114325167) (lf 17114325167)) (node (lf 2105561) (lf 8707610890496253411364) (lf 2105561) (lf 2105561)) (lf 3473729)) (node (node (lf 1384489) (lf 8855401025763917086774) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 738665108095533064) (lf 1663051) (lf 1663051)) (lf 16443662547) (lf 3187075))) (node (node (node (lf 1677860873) (lf 8855148809891132719132) (lf 1677860873) (lf 1677860873)) (node (lf 102816619585683) (lf 141303082745889) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443482325) (lf 9002902897670079692812) (lf 16443482325) (lf 16443482325)) (lf 13946306041455445884986)) (node (node (lf 1466515) (lf 7822257243650597011486) (lf 1466515) (lf 1466515)) (node (lf 67624059232283) (lf 141303619682324) (lf 67624059232283) (lf 67624059232283)) (node (lf 8389369933) (lf 1044950569250865172) (lf 8389369933) (lf 8389369933)) (lf 3490065)) (node (node (lf 85837127663781805736230924) (lf 9150404811357684154414) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548449) (lf 13557309514) (lf 1548449) (lf 1548449)) (node (lf 66528037642313) (lf 115459727441956) (lf 66528037642313) (lf 66528037642313)) (lf 3293515)) (node (node (lf 128104984289445) (lf 7896134307331279798330) (lf 128104984289445) (lf 128104984289445)) (node (lf 12249124504285802504204) (lf 84671522357256) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 1675407238955171892) (lf 5756068777307456864272))) (node (node (node (lf 900812294652559497) (lf 9371756723147742019612) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 93091568025198314593222676) (lf 10805641224) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120901719) (lf 9224470992137856385036) (lf 8120901719) (lf 8120901719)) (lf 68727329366109)) (node (node (lf 12282224793) (lf 8043744273325080887326) (lf 12282224793) (lf 12282224793)) (node (lf 4094124077) (lf 1157559254988521498) (lf 4094124077) (lf 4094124077)) (node (lf 6376054815) (lf 7748371185964799000602) (lf 6376054815) (lf 6376054815)) (lf 3408159)) (node (node (lf 270367) (lf 8855401021365870575662) (lf 270367) (lf 270367)) (node (lf 1468220762757857351) (lf 1157560359734657128) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1117020816129196200) (lf 7453376416366379712562) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3440993)) (node (node (lf 11068316686594672459788) (lf 8855401035659521736776) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858267791) (lf 9076707886164538376200) (lf 114912858267791) (lf 114912858267791)) (lf 66528440148023) (lf 9371657637358869921808))) (node (node (node (lf 918828892453732493) (lf 8043708243428550230044) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11437512781245968695334) (lf 1157540562351046668) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 16711884953) (lf 1125984577425457172) (lf 16711884953) (lf 16711884953)) (lf 14093889002893308837950)) (node (node (lf 10330428900450345582600) (lf 8855256902879259574312) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16980091053) (lf 1157562554194542628) (lf 16980091053) (lf 16980091053)) (node (lf 761945) (lf 9002902905366661087258) (lf 761945) (lf 761945)) (lf 3162419)) (node (node (lf 1368103) (lf 9150566944242804670516) (lf 1368103) (lf 1368103)) (node (lf 1035945575865442438) (lf 1157562559697469558) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 138554573168844) (lf 135253487173706) (lf 138554573168844) (lf 138554573168844)) (lf 3482023)) (node (node (lf 11879702695) (lf 9298122896727891165262) (lf 11879702695) (lf 11879702695)) (node (lf 14027448521) (lf 747674506507747340) (lf 14027448521) (lf 14027448521)) (lf 135805189939383) (lf 9371873810140984098832)))) (node (node (node (node (lf 303125) (lf 9372080980121890029592) (lf 303125) (lf 303125)) (node (lf 16174686381) (lf 9372081014206750490710) (lf 16174686381) (lf 16174686381)) (node (lf 1089990970954121427) (lf 7453232280287582666764) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 9445854496202495295672)) (node (node (lf 26939175854089) (lf 9297942726354516951070) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639157) (lf 141299189956628) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855771) (lf 945864778902454292) (lf 138003407855771) (lf 138003407855771)) (lf 3350935)) (node (node (lf 837756402579759250) (lf 9372062974519473537064) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 499769) (lf 1157560356110778418) (lf 499769) (lf 499769)) (node (lf 9445732885817342951584) (lf 7453286336677250744356) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162439)) (node (node (lf 57727112224777) (lf 8855419040162426601526) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486237360290627659) (lf 909801896485748744) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16577880243) (lf 3375485))) (node (node (node (lf 40134926082057) (lf 6641584557038233780252) (lf 40134926082057) (lf 40134926082057)) (node (lf 1089973376620331187) (lf 725156514947497992) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 65426781003847) (lf 9002920912068589207564) (lf 65426781003847) (lf 65426781003847)) (lf 139105067229371)) (node (node (lf 14161436819) (lf 9150422816960100646942) (lf 14161436819) (lf 14161436819)) (node (lf 11585104751533025091610) (lf 141304022384660) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832853197) (lf 15570108436) (lf 14832853197) (lf 14832853197)) (lf 3408153)) (node (node (lf 990895282853224588) (lf 7896107279136445759534) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105529) (lf 1044950573076250706) (lf 2105529) (lf 2105529)) (node (lf 136905372803303) (lf 134151425392676) (lf 136905372803303) (lf 136905372803303)) (lf 3162451)) (node (node (lf 6789194545579406164104) (lf 8043735281518988918842) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758980237) (lf 6567779555349635563528) (lf 13758980237) (lf 13758980237)) (lf 139104933028053) (lf 9371648630159615164432))) (node (node (node (lf 42333143965709) (lf 7379535384781250838556) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025317) (lf 1125988426656464904) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385241) (lf 84671925010446) (lf 5973385241) (lf 5973385241)) (lf 114852675792889672658288700)) (node (node (lf 14429905049) (lf 9371927861033094037534) (lf 14429905049) (lf 14429905049)) (node (lf 8389107765) (lf 1157516374705487908) (lf 8389107765) (lf 8389107765)) (node (lf 14967070935) (lf 9002749782979330211866) (lf 14967070935) (lf 14967070935)) (lf 3227943)) (node (node (lf 1319071) (lf 9372026949020989390894) (lf 1319071) (lf 1319071)) (node (lf 118211393167559) (lf 1157559260491448428) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255266891) (lf 115460666966066) (lf 8255266891) (lf 8255266891)) (lf 3539297)) (node (node (lf 15906250925) (lf 9372026963314640552008) (lf 15906250925) (lf 15906250925)) (node (lf 999913480378728646) (lf 9076861008551869251592) (lf 999913480378728646) (lf 999913480378728646)) (lf 140204444672243) (lf 9150368766067990708240))) (node (node (node (lf 43433863553039) (lf 9298140883638609985564) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639143) (lf 17248124940) (lf 12416639143) (lf 12416639143)) (node (lf 52232909905995) (lf 909817289648668692) (lf 52232909905995) (lf 52232909905995)) (lf 1153061709118423230)) (node (node (lf 12416393353) (lf 7600959370658021179432) (lf 12416393353) (lf 12416393353)) (node (lf 4228309039) (lf 1157540564095877158) (lf 4228309039) (lf 4228309039)) (node (lf 1056849) (lf 8707809043382299934746) (lf 1056849) (lf 1056849)) (lf 3326259)) (node (node (lf 161631833538599) (lf 8043618185729653817398) (lf 161631833538599) (lf 161631833538599)) (node (lf 12101532535098593320968) (lf 6567671468958578475016) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1135039063399170220) (lf 137453047332946) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3277173)) (node (node (lf 12819226767) (lf 9371927887421373104206) (lf 12819226767) (lf 12819226767)) (node (lf 16174948557) (lf 945832893064839180) (lf 16174948557) (lf 16174948557)) (lf 9372063017957162926262) (lf 5829873772398985314328)))) (node (node (node (node (lf 13355786375) (lf 6641539521041959993372) (lf 13355786375) (lf 13355786375)) (node (lf 32439284441139) (lf 9298276025712291807322) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 9224119711366920847372) (lf 1744981) (lf 1744981)) (lf 69827377979451)) (node (node (lf 82209907429036952849072136) (lf 8043591150937750011934) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622761) (lf 141300800765972) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675162) (lf 1107994367903711252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3514795)) (node (node (lf 981886983952621714) (lf 9371864818334892130348) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 96718788214909369626001440) (lf 1157554859894734918) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16577798375) (lf 7453376408669798318116) (lf 16577798375) (lf 16577798375)) (lf 3342663)) (node (node (lf 101716168335525) (lf 9150666024534118629430) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410416455883) (lf 9126969352) (lf 120410416455883) (lf 120410416455883)) (lf 9224480056519836713138) (lf 3473789))) (node (node (node (lf 92919001391241) (lf 6862963500321660567580) (lf 92919001391241) (lf 92919001391241)) (node (lf 1482805) (lf 141296371138568) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 9002956940865608237068) (lf 135804116164807) (lf 135804116164807)) (lf 1144052860663513306)) (node (node (lf 3556974613) (lf 8043681222930297585694) (lf 3556974613) (lf 3556974613)) (node (lf 12819325083) (lf 1157536165243994138) (lf 12819325083) (lf 12819325083)) (node (lf 16980353237) (lf 16509747220) (lf 16980353237) (lf 16980353237)) (lf 3522841)) (node (node (lf 52231030431771) (lf 7822347324439237607470) (lf 52231030431771) (lf 52231030431771)) (node (lf 9445588753034933305504) (lf 17248698450) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 128108608430249) (lf 97867675353126) (lf 128108608430249) (lf 128108608430249)) (lf 3293523)) (node (node (lf 12550791341) (lf 9371909862027747311674) (lf 12550791341) (lf 12550791341)) (node (lf 15906480269) (lf 90169080578056) (lf 15906480269) (lf 15906480269)) (lf 1135043461982863572) (lf 6715326490739862650896))) (node (node (node (lf 112710479126669) (lf 8043618171436002656284) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098981675520925874) (lf 1157509776025010188) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14564384981) (lf 801725399422943252) (lf 14564384981) (lf 14564384981)) (lf 9445872513900345131196)) (node (node (lf 14429708423) (lf 7600842277067709333544) (lf 14429708423) (lf 14429708423)) (node (lf 12685107381) (lf 1157552658589745188) (lf 12685107381) (lf 12685107381)) (node (lf 14967038159) (lf 7305712378589747757082) (lf 14967038159) (lf 14967038159)) (lf 3424553)) (node (node (lf 1351717) (lf 9371765743541136310324) (lf 1351717) (lf 1351717)) (node (lf 127007083520135) (lf 16375881844) (lf 127007083520135) (lf 127007083520135)) (node (lf 68727060930605) (lf 8707773038774536716358) (lf 68727060930605) (lf 68727060930605)) (lf 3260771)) (node (node (lf 12684992653) (lf 9371900864724097204300) (lf 12684992653) (lf 12684992653)) (node (lf 7583965263) (lf 639588114242846732) (lf 7583965263) (lf 7583965263)) (lf 140204444672215) (lf 9371765723749927010320))) (node (node (node (lf 113809185431687) (lf 9372062967922403770396) (lf 113809185431687) (lf 113809185431687)) (node (lf 135801968418983) (lf 88520215658510) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626072694859) (lf 891803990382395412) (lf 67626072694859) (lf 67626072694859)) (lf 1056893)) (node (node (lf 1269787) (lf 9371864816135868874792) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 17248337958) (lf 8523341871) (lf 8523341871)) (node (lf 1827025) (lf 8707908122574102265882) (lf 1827025) (lf 1827025)) (lf 3522871)) (node (node (lf 127005875314855) (lf 9371846809433940754486) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512009) (lf 76974940848136) (lf 13490512009) (lf 13490512009)) (lf 13577380161131920359472) (lf 3277175)) (node (node (lf 7583703087) (lf 9150566961834990714964) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 1107962482066096140) (lf 1728595) (lf 1728595)) (lf 113643749955258445950943320) (lf 7895909108658213191704)))) (node (node (node (node (lf 1368199) (lf 7526983236581629083676) (lf 1368199) (lf 1368199)) (node (lf 102816619602099) (lf 9372081032898448162936) (lf 102816619602099) (lf 102816619602099)) (node (lf 14564368595) (lf 7453376395475658784780) (lf 14564368595) (lf 14564368595)) (lf 69827243630683)) (node (node (lf 7674638256168252850316) (lf 9371765731446508404766) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622825) (lf 141302814277652) (lf 16711622825) (lf 16711622825)) (node (lf 8389369947) (lf 13556596756) (lf 8389369947) (lf 8389369947)) (lf 3375377)) (node (node (lf 51129237069845) (lf 9372080991117006307372) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564833) (lf 1126008769299300422) (lf 1564833) (lf 1564833)) (node (lf 16577781927) (lf 8560199067492894195748) (lf 16577781927) (lf 16577781927)) (lf 3490121)) (node (node (lf 101716168335497) (lf 9372080996614564446262) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 6567734519353361776648) (lf 1679437) (lf 1679437)) (lf 66528305913909) (lf 3383707))) (node (node (node (lf 756688309946753158) (lf 8043564128240474112028) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 33538661720085) (lf 909815644542287880) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038151) (lf 9224434963340837355532) (lf 14967038151) (lf 14967038151)) (lf 1144052310303523002)) (node (node (lf 10182981059645553180693) (lf 8855364983772758523934) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 138001260109979) (lf 1157554856941944858) (lf 138001260109979) (lf 138001260109979)) (node (lf 6376087639) (lf 6125057707475405668378) (lf 6376087639) (lf 6376087639)) (lf 3440925)) (node (node (lf 10671579279) (lf 9150512897748741242926) (lf 10671579279) (lf 10671579279)) (node (lf 1736908) (lf 1157562557281550418) (lf 1736908) (lf 1736908)) (node (lf 136904835670185) (lf 115459861659686) (lf 136904835670185) (lf 136904835670185)) (lf 3391835)) (node (node (lf 1523884) (lf 9371927876426256826426) (lf 1523884) (lf 1523884)) (node (lf 43435743043599) (lf 97865662087176) (lf 43435743043599) (lf 43435743043599)) (lf 1135043461982617780) (lf 8043492064049366286352))) (node (node (node (lf 112160656195725) (lf 9371783744745506291740) (lf 112160656195725) (lf 112160656195725)) (node (lf 34638307680295) (lf 1157522970164740108) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885013) (lf 1044919782924828692) (lf 16711885013) (lf 16711885013)) (lf 2089087)) (node (node (lf 963870386419859602) (lf 7822230227550390878248) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 12685058221) (lf 1157559255659610148) (lf 12685058221) (lf 12685058221)) (node (lf 14966972575) (lf 97866870046746) (lf 14966972575) (lf 14966972575)) (lf 3375405)) (node (node (lf 98967590600869) (lf 8043708256622689763380) (lf 98967590600869) (lf 98967590600869)) (node (lf 1035945575865450695) (lf 17249026170) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 139104396091597) (lf 9224434995226674561094) (lf 139104396091597) (lf 139104396091597)) (lf 3285391)) (node (node (lf 8707709976289488437388) (lf 9372081008709192351820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965257) (lf 9002650696090946486284) (lf 7583965257) (lf 7583965257)) (lf 136905775308983) (lf 9371864802941729341456))) (node (node (node (lf 783713206245908614) (lf 9150341752166807830558) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9076653869361651925158) (lf 17248141326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 1062940778772611092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105597)) (node (node (lf 50031738740763) (lf 9150512894450206359592) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 909824992068845618) (lf 12819325087) (lf 12819325087)) (node (lf 1810641) (lf 135250265948186) (lf 1810641) (lf 1810641)) (lf 3350935)) (node (node (lf 819750800968704134) (lf 9150512902146787754038) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15638143177) (lf 639585915219591176) (lf 15638143177) (lf 15638143177)) (lf 1153054011328954544) (lf 3449251)) (node (node (lf 7583703081) (lf 9372081013107238862932) (lf 7583703081) (lf 7583703081)) (node (lf 185823505580115) (lf 6567734521552385032204) (lf 185823505580115) (lf 185823505580115)) (lf 113643749955257345633878072) (lf 8043492068447412797464))))))
set_option maxRecDepth 524288 in
private def p27348 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2664340899d0a4e25dc33f8e870ace0edc19c8e858cfe19f44cf8681133a26142cd8e849d1f057412c4e8d8d321ada745c05b1d013a26340867f06660cbc28a85b90a4205740d84e878d0619fc2b385690cfa2664340899d0a4e25dc29488eb065e0ca419c85b70b7e16240ae825295572c945a5867d0a0213e42498b3108ee26524c1caab0be62a7a265c9830996227a742caa7001629ca741c507066a0cbc00980f49d03140419a8329025d39fe097884c9cfb0ca41908685058539ee11c8aa69cef164473b42bf8b260afc05582349b3316246cc4e799ba205ba73bc67f0cfa18dc24786849c131b54704834a9ceb02b40014e738d0619fc2b34e718cfa13742874e6f8a76183a729c20b02ba394a736c20b02ba06ba41dce6d05960b1c41d4e6d906e0b4c42e4e6b8cf2111c25f84f09cd3111c33c828305de171c18b85fd1c861c12733c4f907a9399619084f90285040e08180029cc705440954e618b1e08d272fc4f10cc61e743a142e185c20544082812a9cbb05c40f84e5b88ba10a2725c45d067d377e1f38dde8b031a0c2c04ddf89a239647258ddf08ba143a72cc4ad095e0cfa72bc703062d392e1f38e4b0a1d395672a806f00da221a72ac8b500d624b2729c1af036a146c0c24e379c6e0c5a728c17303e1393e0ae81b49c9b160c2f54e4b86e60f42724c3530005391e10281b88bdb17b428985ee9c8b1a643a74e438d261df2720c317038e1c0c71fc7930dc138f60a884bd00b604b271dc7930e751d2e34b874b09e138e6169872d894e156c0e583a70dca1d343964e378e021e763cf879c9a5334a423c8d249c6b1e4c3784e338366008c1c24ae78eea1ae252dc53f0c1d296610582df02ba296c52c833695cb2b9457383369c63049c12386bf0de71dfc3794e2f8b161452716c5850a2938ae0ae82df04a938a628d85149c4f0b7c105833695132a2454583369c4b008c0014c6f800e31ba711c5210a291b3e34387328d3b00140038be880e701cc36787750d391be63cf86f89c430af40e046678cea199a70fc67709560c5c09387031c3b1e4c35e4e1b8cf615dc70cc3170eca1d9c383477183a60172346c3ff0e6e169c34687708ebb1e1c3ae4e17875e017a70acdd102d5384e3a985109b8b1a0c33f867d12aa253c2aa89348c4b140427c80af0156125a310c47b1bf9186e28583350666016404f46198cfe19f430c861b0c42189450c461f8b1a371230cc67f0cfa187c4df86191385187e30f86131379384605780029c07380c1a44e0f8e821c52365c6c90d95383600180110365281e3418681140d1a3e34786d49c171b541a68e098d1e1c5a703c71106991c961df87249b7b36f40b74e058d061a042a0854306d2061c1a4816b1c071c543a086d29c030da419d49978d061a04295852d132d281e295852d140d37fe05480029bfb10bc6fdc34d080237e638887890e611c962a68d908d0f1dd439246858cfe19f4342863b0c6e144c2c2858b0b22164c151868696032c0423c8ab49b4f10a44c2468782ce0c84197827f0d022c2c59b8b5916b6098c10e86e90dda1a1c34687730e6e37e4215842f163600841b383651b4e0dd46c08b430be626426fccb3716b61a0c340867f0a0e13e42e583fd0be6166c5a1898b0a8237de1ba84429b4f141c27c8335065e0c84215842f16360f2c010814306ca038c1bb80f48d0b1a146d385150b262c2a6fac5930a29369e33f867d0a2618e415e8da69baf0ebc19f4da78d0a2c2a368c6830cfe375a342cda708d219fc33e86d10a2618e415186851be9040608d81009beb1a0433f8b3716b216dc2dc8df3882e08dc6f1468588d21a126f8c2631bd710bc6e5468585462cdc6f58de70d0937be1c28ded8026000a342c3ff0e5e1a143b68de90b4937ae6f28de707fe1cbc342876d0b4e37a611e8aa49bcf10645524de58b3a166c6f1c21b1b920ffa6f0c7410e6d377e1cb833e9bb7376c2884ddd8a220ffc6edc7571bb31d7c39a4dd783aa15a26eac42906791b466d385150b0a162c31a86d1166d374e0f881c09b9b0dd42a046d196b2373c0b3821506420cbc13f86d09b7f1a0c33f8dcc8da311a46df868b0da207040f0816e9b7f1a0433f86eb0e6a08646df83fe9ba3144436687890ea5373e1318b5a9b9b0eb42b34dcb880208746e4c7370e821bb26e3c2631b4714446d1821c9b8b1a0433e8dc3887617a26d3c67f0cfa164431c848b057a369a6e0c409000536fe2cf85a1133536f636686870dd208726ddc0b9154d36a61d08da89b73095c0b14db7843236d637486870d9a05b26d9c263043936c63ab85108d931e1c3644daf9b5636b66d185109b5708ec10d4da785461a0c33f8b2916162a946d38b4d0ad207540078ada9b5315346cb4d7b9af61c926d3c54d0d0219fc6d28b59084616da6d2c23d0a22086c6d1c7571b431d7c3754d9f806602826cec39f1b2d366e28b8b5a92a717244a949f38b8e27ca6ccc6810cfe09342dc4d919b220e52393c7410e4d365e6c883929b2b1a1c366816a9b2700740014d918d121c926c7cd830e4510de340867d086e17a26c6c0a71b1700640014d898022000a6c3c511069a36163a98d838f121c426c0cac3165211e459b46898d1235fe3aa85109afb1a0433f8921127e16744a04d7b8eea1d526bcc7890d9935de10f85b89aeb0f7c0ff852b0aed) (q (ReplayFast.packedGroup 6 0x1a0c4cc8681133a01ec4bb852708a20f7c33f899f0ce6141c2808335065e16644c685410a2616e444f891303f6155c16985790ec21d8c34886930f221df432985ff0956127c146884d132a201c1708ded01e9227e4c686810cfe1a0c03d85410a2616e428d85490b321b2c33e8333065e0ca4736815d004a077c44f88071d0a094a44fc0490cfa1a0c4cc8681133a01ec4bb852708a20f7c339828d0bfe1df4349889f02961a8c42680550fae080404c489f809219f434189990d02267403d89770a4e114433f899f0ce63a5c44f85550fae01644bc4e859d062aae0538002931b19f434189990cfe267c3658681133a01ec4bb8527168215544bc8557122616644c284510a0e0cd419783290846263402483af00b2016c55587d7109a161444f85b905160a34475880702ba03d41298e7b814e37b24c6c67d0d062664340899d00f625dc2938a9f0cfe267c3658b410aae244c2838501066a0ccc197832903be29a4097884d02362af44c6880701ea2c5e0528dec931b055c33e868313321a044ce807b12ee149c2288673051a02cc2ff89570f02057434a88eb0db207fc0178192930b0cf403dc50b1d0a0094283807b070a149433e8683133226144bc83db0cfe267c2aa84a70d022674339832f0652263402483a70e521cac34886950ec21e5c2bc831103f607fc329891311d616642ce8e9280f71b2c33e8683133219fc4cf898512f2155451383db094e3a140128681133a19cc199832f06ea00845a0852911d606d40d98521030a263402483a71cf61ca4348874509e201ec265c1d300c101ee33e850b066a0ccc050807b00f2132a4c6c67d130a25e474280250a160cd419980a31d461f5a4c2c3390cfa1a0c4cc8b1711d63a14012867f133e141c19a832f130a155c74a8912930b19fc33e899f0d0226744c2859b0d06266458b88eb0a521b2c5a0898d169d2c5e74280250d9619f428585070a020cd4199832f06523a6458b8525070a06cc19c8023130a2a8407a8807016a213474ec12b166702940014b179d321b2c74e8b4f16820ce44c6c6cb0cfa1a0433f850709f216dc2c1858716a22ccc1ba8b17088610bc4c64e9d8cfa1a044ce867f133e166c19c89849cf73a14012867d0d0226742838335065e115473d489f8cfe19f44cf82d509561a0c4cc83e304020534340899d0ce60cd42ff877b0efa1a4434986bd0d461d1c092809509e203dc09a80691cca227a74cc67d0d06266433f899f0aae244c7528e85004a1a044ce86730a0e140419a832f06520ce44c2859b089a128c74e85250bfe1dec348873b083a03d440380b51d313a7633f867d133e0ce44c28681133a166c34189991d0a00942ab891306660cbc0da815d0b7e2d62742c6cb0cfa1a044ce8683133219fc4cf8333065e3a74292852911d63a1452281b50aae1554489897902ba0ce44ab85bf0b3a2932742c67d0d062664340899d1d3a14a4475867f133e3a8401e803b100e1f5c0a583e31d0a25e425385551d46012404c86a10d221ca41d34ea38cfa1a0c4cc867f133e15543658a6b009e3aba742c67d0d062664340899d1d3a14a4475803b0fae00f44038ea31d423aac19c8ead1d0a244c0268eaf9d022132742c67d0d062664340899d0a5223ac365867f06660ca40ef8e8502ba16fa756c67f0cfa267c340899d130a166c365868313320ccc1948a6b14e6155c2df891302ba077a755c67d0d0626641f18681133a11540a580491d530264753c6a30d263a7e35880ea9d3b3a9474f8e9c9d4b19f4340899d0a0e0cd4197828d1d4639ea74ec67d0d0226744c2844d0cfe267c2cd868313323a742aa89790aae244c365867306660ca42ff877d0d261a8c7528a43151229343eb82010b7e16dc74d851303be05742a14ea58cfa1a044ce8985089a19fc4cf859b0ce617fc3c086950db21df434986a30d06266474e855512f2155c48986cb06660ca47508e9b03be0e0c0ab8b45032616fc0ae88ea9d37012402c87d7029a3a6a74ec6cb1d393a8e145828d11d600f44034ea183fe0804475803b0fad3a7e365867d0d06266433f899f067225e42aa8e9d948a0e0c5a04e9b87c60262365c67d0d022674341867f0ace1b2c2268451130a0ce44bb4b2388fa2c8a743c20107c615e26d3c2cf0ca51b2e36586830cfe159c2b4867d0a020cd41948da71d0e3a66426805b025d3a1e74385510cfa1a044ce8683133219fc4cf86730a0e0cd419784ab05aa194c74b879106260a2c146869111d6201c3b080f50af200f41ef89769b4f19f4340899d0cfe267c28385010b32166c6d34e9785aa12ac2ff86530ef639fe3c987908d971a0c33f85670ad23a1c2a8867d0d0226744cc899f0ce6140419a83290d9623ac14581ff1d2e3a642ff877b0efa1a4434987910ec615e427483e30ca61f5c16a80591cfd3a6633e8681133a111c2268455131a261440384051d06000a74bc67f0cfa1a044ce899f065e0ca42cc859d12ae1b4412c4e9595121f5c0148e7b81ea201a544c50b066a0ccc02c80a28d971a0c33f856903863a1c3408333065e0ca419081871cf6161c2dc8515046e057474a851b15b6003c544815b0d9605b274acad7001e2a7a73dc67d0d0619fc2b4832f065239ec749ce8f12ad3a46234842b082939ee33e8681133a19fc4cf859d16b12b7e2ce8b0d1cf62b7a743c67d0d06) (ReplayFast.packedGroup 6 0x142c19a8333065e00c43eb81ae9477167416782450bfe1bc43c9877a81971a0433e89dd051a0a0c40580cb00f5289e33e867f13be015434089dd065e0ca412a8adf12b9271600f8002933b0cbc1948252931b39cc02a8ad9001e2a82371c3830675046602a8e730d0619f44ed867f13be0ca419981df122e1b8c3ef81191d022192371c3330a160cd4051809f0022000c33e8e8110ca39cc34189db0cfe277c194833300aa077c48b855714d62b641978aa102362afc05586e31611227e34c86a884871a0433e89dd0d06276c12188f70a52227c02a8ad70006004c00f8a4303122bc244fc0a7113d22ee0148a42913f1a0433e89dd0d06276c12188f70a522c1c02a8ad7065e0ca454f86e384a6227a121c05504860ccc33e868113ba1a0c4ed832f036a06c400a80030dc6271429388bb014e2c1a45dc055065e0ca410a825300aa0ccc121832f036a1a0433e89dd0d06276c37189c50a4e2b5c4ae8239153d227e11c895c8dc739cc194833300aa077c33e8049004a1a044ee868313b600ec01e87df1016053410083e3013211541468ea684870154739867d0d02277433f89df0d06276c199832f122e155c5a085270a52271447b81b500761f7c08c886500c23a0202ac05502c2074c1214345868a132e6c2851080ab0cec33e80550076132c3ef4055848619f434089dd0cfe277c28585070a020cd4199832f065201542cc859d0b3625744eb815d0852095c057806100061b7e00c80a080ab090c02481570d0219f44ee867f13be141c19a832f09961f7c02a886500ca12ac16a815d12ba0a1c36f80b3113d1b7e0a48e3080ab142c1998335014201a4121804902ae39cc33e867f13be1a0c4ed86730a020ca402a891703f6155c1698a2703961b7c371869b0d2a1b143cb812b0ca603dc2718139027e22ea265c0870996090e0ab86810cfa277433f89df0d06276c2838501066a0cbc19482430a4e14a44e288f7131a1f7c51d814d133a05744ae82cf025e219452680f5101602cc5524a4d850e009401e880b08aa02cc07682471c6a1aba522c50b0a0e0ccc19780351c65267633e868113ba1a0c4ed82430a4e271429488f7131a1f7c739867f13be140419a8329122e155c535804d133928ee33e868113ba1a0c4ed82430a4e271429488f7131a1f7c739867f13be140419a83290b3a25740ae8917023226724c6c50b066a0ccc01d80a2848719f4280833506522634121899d825e21924c6ca4d133a275433e8e730d02277433f89df0d06142c2838501066a0ccc19788f70a9226342cd89d708520e0c05180f50fbe202c0148a3b148a39dc3218a5095130b04342498d933a1a0c340867d13ba23dc145854902ae2632526c99d0cfa055c34089dd0d06140419a83290b3204bc432824311ee1524145898d8cfa0cd4283832f149a1f7c544802513192a26341867d13b60f8c0ff867303261b5c34987630aed2936341867d13b607fc34089dd0ce6142c19a83330146009401c819310161b6422a86950f0217fa121c67d048625744ce8e730cfe277c34189db0a160cd4199815d035a245c05181190fbd275634186810a36066c2a14243933a39cc340867d13ba19fc4ef8683065e0c8411b859d04862d3c6cc85b91612144c2c1854316a2066c4d2ca8915e5090e340867d0cfe277c11b899d0d06276c285833506660cbc1908553048636642dc85130b06161c2a18541035a066c051827f0fbe01ec0a682010a2208dc33f86810b7e19f434189db13be155c48b82cf13ba141c27c87570d161cd44ea8217134a06dc6e28e691bee27624eac417161e275458142438cfa19fc4ef868113ba0a1c167859d046e26740ab867316c6090c37886910ef617fc22889c502c614dc5264b63933a1a0433e89dd0cfe277c2ce8a4d042a0cbc190851b0a2e2be45b18a8984fe098c03d4a4d8d0219f44ee867f13be1674539899d0d06150c0d68005149927562e383fc933b29a40058a9e8ea31d4428849998a2235ec1c8498d8052227a4bbc0ad0851255e35e87930d5d244e49a806f13a923ae34a8764913f03d44054847865e0ca4403c59904b11f5e00d80a0823304640e18557009a019c535471d8bfe0dbc3c087670e391d8605c80b5108d01e603c89548d97006c00142e186660cbc706407b8d061a0433f867d0ce6267c4cc899d00f625dc1ef84510a4e23ac48981fb0aae15e43b186930e360dbc17080490cfa227c403807b12ee142c19a8333004a00ac05187d685c319f4341899900f625dc1ef8681133a149c33f899f11d6244c2ab867303f615e43b086910dc20b843658b4f0b3a255c169832f0652072c4bcc15704b123ae33e82e10d062664340899d00f625dc29386cb0cfe267c1978329131a16744ab88eb12f215545a08259130b1a0c340815d0a9123ae33e8681133a227c403828d029601ec4bb84510d0626644c288eb00b21f5c1008ea71d3523ae4c2867d0d02267433f899f131a16744ab889f100e0a34341899900f625dc293845107be1b2c199832903be055c0ae836f11d61c840ff8193132b1a6436e498d8cfa1a044ce889f100e0a341708683133201ec4bb852708a20f7c365867f133e19cc5a785ff0aaa1e044bc86950e3a0dbc4c2c67d113e201c03d8977004a00ac54487d6913f0b844c285070a0210a47418dfe909b06b40b042e18cfa))) (q (ReplayFast.packedGroup 6 0x23e33e86830d02286c1348451139e111c50484e50d5e040c40682870e061b1c33f8a1d05aa052404986730192033c468807b05e20c5c09e81fd011e243401e8a3084d319f4341868114361abc081880d050e19fc50e859d0ef619cc2fd8e830322000a09cc0370072090a046c7450d8e19fc33e8683143a12ac0a480930d02286c339850b066a0ccc2e3807b018e234426384f1027201a4046809f0fd1064633e86810d06286c06280c31412171c03d41058cfa1a0c02a833b009e00e43f44103850e052422a80b301d1024e33f867d0d0628743408a1b00921bdc406814b08aa0a340c889690ec219f4341826911a2024c37b880d0296140419a8329025603dc0818b41000627043c7810505d61a6c50a86c5098604ea5a0c67f0cfa1a0c50e8681143606444b4859d059e024c3398103000627040828a15093e18743274b09829612ac0598912832306440498aaa9307260c55346d98d0219f428f82770b1e17aa169c7670db106460c8832f0652094c0f9c1d302c1064633e868304d2064404986f70a16140419a8333065e0ca4129825702ae06640ae891d03e60b4c0c280db014a04ac02e81ed01412bce340867d1c992b8e340867f0846253e2c385b685a709a437b819101261a0433f850709f2144c290851f0b6e108c22180e283e719fc33e8683143a0b4c13488d103221a0450d86f7101a0a340a580490ce605c44a782f503e6390256fc0d5000527c618b80eb0e0a255e3bf86b084d3024c555809304d20344001426980f6024c13480028ec321cc25580b31226255c07446f58e0a0c5a134c67d0d021a0c50d82690b8e034c5044269814a06440b3867d0d021a0c50d86f7101a0a3422a867f143a19cc280833506520c843b0812b0b3221cc2fd84ab05aa1de43bd869b0d221bd43c882690c9e0ba430882c31381064604986830cfa1a0450d8003014e02940c888d101a2034c03d8a090bda171c5658afb161e1a1473e8b67122f0aac4e041918cfe19f43418a1d0652024c00180a50a020cd4095887305aa1bdc40687610b32029c3408a1b051a11540a5867306660cbc19089f10d221abc381877b01d617fc2fd80250a4a17040d9827f121a01ec0c8891693e319fc33e8683143a0ca40498003014a140419a812b10e60b5425586f7101a1d842cc80a90296012433984f90d7a1e44092864f01f6184424b8a148ec319fc33e8683143a1a0450d85070a020cd41978329014e02a40528257085204ac4b489fb0ec216745534693815e095a049c0930032142c19a833300260282049c0190042142c73380930cfa1a0c3f489f10d26253c4ecc06f14fd1a4e19983211ca1024e33e86830fd2000437b880d02960124486802903fa004c0b98adf0d261a8c04c809307b201a44f88e4913b12b7e014867d0d021a0c50d828d08aa052c74f4ad9867227ea4eec14b01da02644edc6b10efe1a8a4ecc67d0d06142c199833501421fa427c83d907ba27c402a89d7875e0f4237bce8300061a66341867d0cfe28743408a1b0ce603044eb80c50186029c05480a511a221cc504807b0bda111c2e3828305e22b2c59d8b0f01f603e46f289c10bf639f43c282690d321bda4ebc501066a0ca4052812a934b0a342fd80ed131b1e0c4aec74d0d6900b6295802c926b12ac278491785e20c5a489c2d5024d099e2ce8da684871a0c33e82430a4e099a121c6830cfa090c4e748f786660cbc72748bb8a5222ea47ac6830cfe15a2432c4f110171ac43bf87468d2b1a5435247df8f3e1b123ebc7890ee51a5e1558da28ab70ff46e4821884430ccc194805f03bd032e341867f0cfa032c1108a1c8ab32c245a8832f06422692133c52d1219090e29488f4805b00b452142218ab2247a065c6830cfa032a0b9c6830d02152433e8a1b101a24344e7852d005e290a065c5550ab6247202ac0cb13ae166408c80490486149402a86810cfa277434189db0ce6142c27c8333065e0884741880b029611542ff877d0d261a8c13387d70fbe08041f18099012a009403481af004605cc1ea891284cf088412189d700aa1a0c33f832906661a0419783210a86144c28d85b904a6099c10f80191ba5099e194832f00aa275c34082430cfe1a0c2a185130b72094c33e89db11ee07fc4ee85250b32032c33982211d06202c22a85ff0efa1a4c382814b0002277c4c68557122e140419a807b046a06dc15d893502560bbc43282d5062d088612189d700aa1a0c33f8681065e0ca400182210a86144c2dc80a704a5088602a867d0d06276c33f89df131a155c48b80030486275c194833302321a042858501066a0cbc1338589015616e4095822100be0cec1c180a1035e07b472942678196090c4eb859900aa19f433f83290666149434089dd0ce6141c27c8335065e094c4ae85b90b0616142c3833b06ea0e0c22181af01ea27640b3880b088e052c2ff87790f061a6c34b86f50d6a293403d85c701d22b8c11c8266949b0ca4190817114770294513c2c30381032e02a867d0d0227741978329050e0a0c4ae807b0196000c110825293af28ec51380550cfa19fc4ef868113ba141c280832f06520964742842912ba202c4eb859d1b7528ee513821500aa19f433f89df0652090c292868113ba19cc2808335065e165405780031d060964405895d0466115414682bb147604ac05988648faf) (q (ReplayFast.packedGroup 6 0x24c566810503aa023443c88710c3a217a049c09310e2217c07f882c838f0cd4732807d06ce04e60698002820b295c0068ab0811b131c20e808d0cfa142c2808335077209a47328ac3012704e445980fb137d02362808329066a04b402986830cfe19f402a839b0ace04140e3855501260232082c0530cfe19f443c887110be18742aa8b54811f131c20e850106520cd409680530d0219fc33e850b06660c840df81c10b7216dc28a851d0a4214640f88e8904d2023c6cc81d50772156402a8555011a21e4049ca1901fa270a047c50106520cd4096850b0666023c19c899d1d0a01140518093020a090c22344c78cfe19f42c28638883b140427c84970b0e1a0433f841c888f29a455e811b153d10766e085b685df1894001426987960e720e3cabf14d6046c55041919c3215e209cc0fd01f2233a047c3330652023a08ccaf1168e098c583410580a61a0433e89d10fd600b4487409380a61a0433e8877106a1ebc45d87fa80a71a0c33e8501066a0ca40498053025e21ca064c56f019629aa060c33306520574047ce7303bd023655b83a114ad022e14182ef062d014e33f867d0d06287416a84ab0d02286c339832f0652022c34887910182014c2a882670ca6201c4b4405380a6022c34886830cfa03240828ded011a023c4fd8339139d041633f867d0d06287404586910d7a030419783290d32029c4068253161225a2064c0c90cfa1a0c0498329066603040ef891d0a160cd402681c50fd2027c0518ded037a06fc05280a703da39f456740c98cfa1a0c060808b0d221e4433f8a1d05aa12ac3408a1b0ce6099c329884712d1014e06080930d0619f4199832900aa39cc0ef891d0196014c53540c18192030404586910e7619fc33e8683143a12ac3408a1b020a0ce44fd859b089a107405a880d0d3237b2082c08b0d22030408c86830cfa19fc50e86811436141c280832f065204142cc859d12d210a412b80af1bd9041606080c90706022c348811900aa00943c886bd0cfe19f43418a1d05aa12ac0a48681143619cc28084f90c9e194c30881910742041440684550272048c4d280f70b82260c54b8423092e0e6a0c8c6110cfe19f43418a1d05aa12ac0a4809306520c840928a7301ee3664161891714bd04e633f867d0d06287402a82d501161a443c884ab0ce6194c327854b0192105c060811b009e0e843f48033000614443ab868b0e6a04e41cd846908120ffc59b4139814a2ada08cc67f0cfa1a0c50e8681143627ec2cd844d02321cec255841c82331a0c33e80b50321032619e867d0d06032409c811912d202cc0c8c6f7101904e606080930d0619f43408a1b04861524534801302362ccc55e41198182055c04586910f221b8433f867d0d06287416a84ab0ce60ca4190815d033206b448e8119002204e42cc8d990c9e184400181bf02e7029416141398a0e1404197832904ae10a405782e0823319fc33e8683143a0b54049850b066a0ccc04f87e9009a07e40e340cd84f217b2064c0c10a160ccc19a80930cfa1a0c33f8a1d0956052404586910d7a244c3408a1b05aa1bc40ab80cd12d203243f4809f023226140ae8243153d046633f867d0d06287416a808b0d2212ac060801102921af409180f702c2000c0cc8a8b014e39f40df40c98d0619f4043804d01922472066c59d050e091a064c15d00863a0c02340c181161a4433f867d0d0628743408a1b019216744b480cd0182024c33e86830a160ccc19a80a30fd219fc50e84ab0292022c34886bd01921a0450d859d12d20334489804f0232023456c40cd8d0619f404689fb0a160ccc19a809301461fa4394867f143a12ac283832f019a03d4406833900aa013c1ee8139074d0326341867d01161a4404689fb0a160ccc19a809301461fa43c886bd0cfe287416a84ab0ce6141c1978653019203d440680b312d2033419c8055009e04e60658a3102ba00a448640cd8cfa1a0c19a832f0a0e03d440680b312d2142c199809301461fa44e78173011e0574026891c819319f4341850b06660cd404980a30fd219fc50e84ab0292244c0278119067203064e7867d0d06142c19983350126028c3f48507065e03d451b802b1019023633e86830e7619fc50e84ab0d02286c2cd844d083a1a0c33e8507066a0cbc05a808c811f19f4341850b06660cd404980a30fd2141c1978a310056023607a880c811719fc33e8683143a0b540a480930d02286c285833506661abc3bd808b12d202344068455051a03ac0748025016a028c4fd87e9005200ac48689cf011e055c0ae891d009a07e419c805507ba1cb2047c67306660cbc1948259036a166429285fe811b1dec049867d0d021a0c50d86730a160cd4199808f1412111c06087e9014604e401b8039121a15241458a69153e17f408d808c818319f434086831436023c50480c90516030448640c98cfa1a0c0458969011e28243bd8e83065e19f434086831436111c339832900063a140c882570b3217ea060c335065e141c07a8e830cfa1a043418a1b088e1d1433f8a1d09560524339803d139e0f8427884c711a20304001408f818a0334001408b8e061b1c357867f0cfa1a0c50e82d50292024c3408a1b0ce6142c19a8333050e040c406826909ca111c50480c9019e234403d82f1062e04f4034809f0fd2023c341867d061a022c09e80c911a1) (ReplayFast.packedGroup 6 0x804488803b0fd900de012867f0cfa1a0450f80530ce6274c1ef845100f2203c1b7871f0e9a1da42bb8d750402244401b87ec80ef142c27c8333064201da03cc67f0cfa1a0450f89d308a2014c1ef802502960a3407586b70e1a1c841b740578026015a03bc3d50181015e01080530cfe19f43408a1f00ae274c293850b09f201e453d8b1300ee2c941e883bf13e901e633e867f0a160ccc19a80a10fda015c341868109f20c842a483d51ca201e203bc67d0cfe142c199833501421fb40298681143e015c4e9852714f6290c044833b075e29a202bc0770cfa19fc02b87ed06660c8400f80c183e201e633f867d13ea27644aa40758e9a1a9a02bc3350a160ccc6cf40398cfe19f43408a1f00a619cc2cc80390a4a015c741880f051a11542ff877d0efe1d8c03a80330fda080406040778a1613e41a983d480671a0c34083350a160ccc05080330062152203ac079009219fc33e8681143e166402b8e83101e0a3401c85250ce611542ff877d0efe1d8c351814b00a601a406387ed00ea01dc4aa89f503ee0f5c2bb40c784020f8c04a407980a619f433f805700f21fb410086730d02287c2cc8e83101e0a3401c852508aa17fc3be877f0ec603061f185768117052c0754079866a142c19980a30022027a02bc03900ae0e0c194832f0072015c34186810a9206b433f85410a2616e4129867d00f23a14407407980ae1a0433f867d13a600942cc8a1f00a619cc14682a880af19fc33e8681143e0cd4197850701ea203c22a828d0b3200e429286730bfe1e0c3a686b5029603ac02b877d0efe1d1c3bd87930e52142c280833306522b8c03c833913be022c09780a310f21fb40818029009e25b448880c100a9022e02983db0cfe19f433983350a0213e41948049166604ac43c84a909e20e8c1c38495143211bc2398aba80f319fc33e86730b3200e42928335065e141c07a880f0d02287c1118501065227fc05a8e9d10f1017e340867d0a2e17a202bc67f0cfa1a0450f8599066a0cbc28380f5101e0a3401c85250ce611542ff87830e9a1ad43be877f0e0a1a0c199832113a615242a085130a2e146428d85b9035e39b46cc891f11ea09fc2ac80cb13be19fc33e899f00a607ec3408a1f101e1154146814b0ce60cd4285850709f20ccc075802b0fda028c0508057000621e405482d10886022c03c80e28073017c1948501066a3a7401c405f802619f433f8e83101e1a0450f8053066a142c28383330246274c52283851222007445d80a10fd900e633f867d0d02287c02983350a160ccc0638e83101e00e4091805f13a6028c52287ed027722ec48840398cfe19f43408a1f018e3a0c407828d10f216640298673004a00e415489d280bf19f433f80c71d06203c43c83350a16141c199812313a60e14110801d0142017a091c67d0cfe3a0c4078681143e0a342cc80530ce60cd42858333055200ac36f87ec818f19f433f812312da21e40a485990d02287c029867315c611c44e983df0a4e114454f8b310ae60094154836f06160c4c141828b051a1c6438f871b133e2444407879f0e9a1dfc01b86c50f061a8c3f680cf018e17dc04c8a0f11a6046c216813a8ae7014c33f867d0d02287c2938b31066a142c283850109f20ccc19780f51486203c017802b12221fb447b80a300ca000c1d780a5164a125455e8479143111c6571867d0cfe048c4b68879029216643408a1f00a619cc19a850b0a0e140427c832f007203d41c2880f011a0a3422a80490442277c03283db095223dc4888529166217fc3bd877d0f261dfc00187290e8e02941d184f1157a0e1c23884951431088657186810cfe19f428084f906720ebc4ff85b7016a161454d8aaf152e124c23b8a18807319fc33e8681143e00e4145828d122200f4407403986ee009457185990cfe19f43408a1f00a619cc01c880f08aa15cc294891100761fb410083e30bf217ec31389df067227fc05a8a9b04422a4a313c149009e3aa22fcc05307c6080433f867d0d02287c22a81490efa1e0c3bf874d0d461ad404c80ed009e02d44ef833913fd15ce33f867d0d02287c01c880f08aa00940a485990ce617fc3c1874d0d6a03aa01cc377004a2b8c0a485990cfe19f43408a1f00a619cc01c803d0fda244410083e30a522cc45898221168e17e42c1877d0b6e1dfc19c86a313be013c04c42218cfe19f428384f90b8210bc2218a0e824719fc33e88790b321a0450f80530ce60cd4283832f046e0a1c2df8123101e03d401282a913a60ce4739822085530f7c29384510e39088619a832f0a0e03d433f86810b7e19f443c8339007200f44ef87ed02c6013c110806700a9048e340867f046e16e42c285890b7e0b3433e8a1f050e0524029867308aa02cc54f8a8f155e149c4e9833913be39cc2548aa10ae6152c07485110d6a1ac43aa874d0efe1dd438486bf0f160c5c09182a90c4d1a662c186918a2e1452345c5370a2900b601689d2838f12ac48981c70ca50236599808c819310e406e40558d0619fc06480548c4b02ac00144c786ee0cea20ec2bb0469088e0a5828d08aa03a44c685fe838f1e64096c74d0d8504162c18514811f1a0c34085190a850236340867f06520c84046808f058616242dc82230005023e34285850a2a148457b408d8a020ca419a812d0cfe19f4263841d011e144c0df81c1038e)))) (q (q (ReplayFast.packedGroup 6 0x15663418681127e24f4293892c844308842ac85c50b8624922acc67d0d02088403d85c7129512be00c813f010911ce705816e88e3149c482446f84c62c0a223ca030c2e281221bc75b0a2110b633f807b12de18544b844098c4618740164405827e045a1f6c3ed13de185c4f643ed8cfe19f44d489ad0c2a26aa1efc9150c2e246a1edcac308fa2d7a1ebcaf7033229221d1c47d0a9e365a1b6ce550fb50d4e0a480b5051203b2154c02b03f201344ee428b8b561452141c20d013d090626986708443249c4a9894883f70fb4257850e83ef19ec2bb413b87ea027a097c5b5096e1962095c67f053616c4305412382a204ba081c0e501be004c14c80f481d702bc20a40cb85aa1942060c58b0d21023e27984f70771022622c84d707ce143a043c01900fd01e60a6804f0952049a03bc14905a201340934055829219dc49a403d851a1154278880b01d100e600c8b32806f162c31c402d805a362c01b80390cfe19f43408a1f065e0ca4553803d13fe167c4b680a704ad00de00080370cfe19f419a8507065e01541c180f5101e00f44ff80b5020621e201ec0390a0e140401e40558072141c280833d007b02a42144037805a01a401c867f0cfa1a0450f8053066a142c2838501065e0ca402a803713fe113403b85270a52274c4888385006a00ec01e802500f2000c3f6880f029a0f8c04b828d0d4a1d9c35980ed017202d44b6887904ae02ac0954077953e19f433f803713fe1a0450f8039168a167c4b68055005a142c283832f0652106412b8b31067a02bc0018011070900de01680771b162a7c01c8b450cfe19f42838501065e0ca421480af006d01de02a802d00d200e433f867d0d02287c029850b0a0e1404293852913a624441c28339006a00ec012807913be000c3f683db029a025c354870d0e9e10a42028409141e286424e8e6a80ab00b400e800300ee015401c85070a0202bc6ea407780aa00b400e80390a0e140419e800312ee014c33f867d0d02287c4e98527005a007403b8e7d15e214840f6836501aa061203bcabd160e00b433f867d13860aac5a5868515e2017e0f681c080ab00b400e867f0cfa1a0450f805306ee0154294891100be000c05280390cfe19f419a85070a020cbc19480f5011204ac12b80c1101d017e33e867f0d02287c02980550a5224441bb8039066a141c280832900be02bc0558e8508520224095880f13fe02d443c405f9b2600b202ac02d003a00e45a2867f0cfa0cbc1948a9f155600de12b8b07047a25b2016c03700aa0dd402a802d006e19fc33e8681143e014c199832f00be14a4488837703690156016867f0cfa1a0450f805313a6149c02a805f80722d1456b867f0cfa0cbc19480ca80ab1a0401b868300a9015e2c6805e80870a2c0c9402d806e015c01c867f0cfa0cd428585070a020ccc1978329005a1fb4050809f06ee010a02ac5190a81010e19e833b08520164001869302c900b601b802d06ee19fc33e83290a020cd40168055025e21e4029808700ae1a0450f89d30086149c0d68b33088d0156012805307c608040a68037068219fc33e8681143e012404c86a90e1a1c8402a89d30a4e11441b6405586ee00da016c0370cfe19f419a8507065e03d4407802d009201544e98077146e00a44888375011300e4553867f0cfa1a0450f85070a020ccc1978329130606cc28e86d904ae25b42cf89ff0852163421b40778cfe19f4024805513a60cd4197850701ea203c043803700ae1a0450f805302060dd4091813a80ab19f433f8335065e141c07a880f0d02287c0fd8052805b19f433f8335065e141c07a880f02ae00dc0298501065204bc1108879016a02cc4ff896d00aa0134027891f13be057419c8911011e00b202ac67f0cfa1a0450f8053065e0c8451881fb0052274c488833914b2015201bc67f0cfa0cd4285850706660cbc01b80a10fda07dc07a880f044203ac0448077070902260fb867d0cfe142c1998335006e02843f68681143e014c4e98527048229ec521808914d1090633e867f0a160ccc19a803701421fb403bc9d500ed088652a8a37011229e20fbc67f0cfa07dc024850b06660cd401b80a10fda1a0450f80530a0e0cbc07a880f03f6274c11080291222048c5524221806e29220fdc45507c608040a68527005602641b786a90e1a1c820fbc057066a14041948e9c820700e433f867d066a141c280832f065203d4095880f000602b40558e5b04ae27fc05c896c806f19fc33e8681143e014c01280370a4e14a44e9891100f200f401d880f0fda052c146845507c6040c7544123807219fc33e832f065221e405a80b313fe25b419c825902ba019a081c67d0cfe014c3408a1f006e149c4e98529122200ec3f68103033201da081c04900a619f433f8681143e00dc29389d30a52244401e880f0a4a0ccc19781b101d600e433f867d0d02287c197832913062a9c12c8a870db225b411d8a8e81d700e433f867d066a14041978329025e0964060c879016625b201bc037070600dc03c80530cfe19f433983350a1613e419980c10aee0f8c1eb83db0fda27d44ef89d7013d030601b8039168a01e4012867f0cfa1a0450f832f06521d943b587670e1a1b74060880f007a2444145819302ae032e54f8259048225b2060c6b3144a19fc33e8681143e0a3422a80ea80f3014c33f867d03fe) (q (ReplayFast.packedGroup 6 0x27942948b42838b14641a883590fd22d0a066c50709f2033428f84430d1201a4289867f0cfa0cd428086b10c7218dc16084951cca1ef427c850b0d1201a41ea83990a3e146c341867f0c4205f40ba81b70ad22d0c2fb86c3075e05843408b5b169a29bc56d85c5038a2462310c68900d206f4310861b0e321f8645e806b0fc11ac6066851f0f7a033435881c102ea05f428384f90a3e110c28d8501105a125c05286dd0dbd20b627c850b0d1201a41ea86810cfa0e74223869716ce1bc637889e88d631ac4066880d86520c84161880b803e2cca3dec57316b51dd6310871980de01c43de46b1819a144c38c81c102fa1ac238cc7eb09f2033428f850b0d1201a41ea85010576125c1ce869709f2140424b850708861a0433e87190eea1df44f589ef0b862d6a38cc71916bd1b1e2f6825b1b790336344806906420ccc0f880cd0382202c344806906420ccc0f881c1019a0ca416180a5101a145c066867d0d021b1c21585ed04b61a240348321066607c40e082a315ee2c2c5a1821d0dd21e24366816d101f06346f68a488d8f1a240348321066607c40e080cd10161a240348321066620340f881c1019a145c19482c3014a1b743c8880f16861a04363480f8d1201a4190833303e207040de851715ee1ec45a185e70fd11ec627c850b0d1201a41ea851716861a4c0b485c70d2e01bc0388399073a186c08587b08b8f1a0c34085c6901b03343fd868900d20c8419981f103820334405c2c1100f39f457b47fb89f2141c221871d163517de34186810bed1fb60c38e148eeb2c843ba8b668f9b1fb457d479186660cbc6f681b28dbb142c2838dee8c4f13e4285868900d20f5433f867d073a1a5c4a18941127635f430a8b648c4301a43418681066a142c1998939128e2524444806d16861f3435b8527014200ec49740cd8d1201a419083330c4207c427c850b07aa145c28087eb03820aec24b839d0d2e03342f386270dba1e42066c0cd0c411a5e34b8b1a8f2313e428084970d061a0449e893f1276235c3be852916951b7627c8501092e2bdc27c850b00d20f5458d8b431b022ca43c883bf02d223ea363c6c70dba237429388d48c4318845ad47198cfe19f428084f913d2279c38c8617092e0aec4d347ed95d610bc57747e98d0211c43f447eb8a2619fc33e87af857a18e2310c68900d20ccc19081f10c411dd62178b3e8e6f13e4285806907aa2d7c58d8b290ae60efc38c4573963610bc59b44718d0215cc50384708c4313e42808e2103820aec24b868900d2142c1ea8b5f16360e743108697877e2ca2344ca7f0d2e006c34480028d732d6c58d8b0b1bd62cda344c0a90d2e07b40de867d0a2619fc3d7863708d218e416082bd0546147c2908b5b16362c2c59b842f08021cdc39987410eea1bb435c821b0d122a940e9823915b51ebe34b8a7f0036000c3d7869706520c840f68a3a8fd315cc4e4852911e11ebe53f86970ec7006c55546978a2619fc33e87630d2d1e7e28084f906660c8424b82bb0382362c0f8477d8efa2c8c55d477d88f611dc55b46978efa1a5c6c98a7e8f231a0c3408991131e14a4472477d8d2e029c53f877d0152140427c878b814a125a3bec2690ef910b621684090f151df628e877c8f1719fc03d842d0c2e264a3bec321065e09fc1948b5f15ee2d6c5858b2904c61df459b80ad05862b0c155842c8efb01ec340867f08ee264c4c886170b86372a3bdc6830cfe014c509861713711d96283850108521a045ad8d8116862a9459b8b59083217cc4fb46978a2619fc33e86970ec718e4160868515ed1d8623484008eab29440048ae48d2f29fc6c686968e8f1b440ed872d95b6003453740cd8d0219f406647198cfe19f44f389e90c2a2782223c67f0cfa111c20489b70c2a26d2310cb370c422b0a295c72d139a14ac485468995862a940808a6e888f19fc33e8447136118ae31586890f151a5e53f871900322ccc34b473b966e2d34200854b1bb51a5e34d85170d0219f428084f906520c8416184970382078434b825b0bda10ac5af8af70c321d1c55a873b16051d1e39a8b428e7711ec35247358d061a045618b37055611ec20089b913761cc42948d948e5b1a0c34089cb142214b4484469786520c8416181c103c213e4280849716be186473c8ae90d2e2aca363c6830d021b1a390c2ab15791c6653f850709f20cbc190827f0d36110c38c813f803204fa38ec321065e09fc33f8b5f15ee2d6c5858b3704c610bc03d898b0c2e18546e5471986520c8416181c103c22d7c57b8b5b16162b0c13182ab1b791c1621d85ec8e07185c4cd46f783c236f2378c97d0b8a27922b9c6830ae51b86707834c8ae7240c50389c684871a0433e8053048615cc29589d08dbf1a0458d8b4316b62cdc349842f0d8617144828a0713911ade34186810d6d1b76294852b12651b1e4a688db0a5a24c2362c513091a105209fc0a5027e0392361c6810cfa014c5068529120d1af61cb8566880b029420246b79292236429489468d6b001c52846b1814e08d2354c25b1b451a9e2158d868d4b376c20046938d061a04349899712e614a44ba469b803237fa08ccaf1023236f458346938d061a0447388e90a4e2382313c333065e39ec0d945f99ba205b22fbc98711c614a44c445c791fa23fc29388ee8ae71a0433e8243121d0886340867d0441) (ReplayFast.packedGroup 6 0x156344806906420ccc0f88af7005a061c0b586d50dfe1d6c33f867d0b82148c292853700aa01b43e987d116be184c28840558d02078c341867f0cfa19cc3d988911116223c443881507c60804264845100aa15dc475874883c7223403687ce819f01bc344806906420ccc0f881bd09f2142c1ea80cf1b361a240348321066607c406680af005a0cbc0d881b31b3205746be8003168a00d42ac40cf80de1fac344806906420ccc0f885c10872033a037c3350d1201a4190833303e2070415d8e65037a13e428583d5005a1a0c340867f0cfa0cbc19482230d2e2bdc0378071073207940f18a291636186c71e83bd0f8a1ea43e087c70f860b5410f8d9b036236640ae8b590b3a1ed210fc5c10b8a148c3db8525043e386c14387b484470cd4344806906420ccc0f881c1057639940de84f90a160f5406680af005a1a0c340832f04462d6c28b81b10366074c04f80030b8e00d41abcb4306ae01ac3ed85270fc50d5e45f85271169088e19a868900d20c8419981f103820aec73281bd0fd613e428583d5019a02bc340867d0a020d5c24c83990c36088c2e385c90b8614ac3f045c9918601ac3f345c7918201ac3f24357819a02bc28984150a56088e344806906420ccc0f881bd019a02bc0168513065e08c473d8e6c838b1a0433e81c513e601ea0e2c5c30b9225fa067c4f90a161a2403483d50d0224fc06685130cfe19cc0ff8357038a171c49c821f019e16e43138d7d1242200c2018223017224da2e3c67f0cfa250c4a08929038a185c57e8473164110e62928522805b00b41edc9c501520332121c3af0731088600a8002805b1a240348333064207c401641198e4204620b4c5f30b9500b601681690a3a2d6a0b4caf7044200b40e080cd0d1201a428584f902d239f41ea825d0d2e090c6cd8b4284cb10ac12d85ec82d300b46cd816884432bdc01681c1037a033434480690a1613e46cd81691cfa02b429183d5168608842f386dd0d8a1a5c40785c6844303342918e7d015a1b743d8416982d209e42914169819a1a0433e87050a4500b60b4802d04421704197832104fe03340108e108443033421c8220805b2bdc0b485c10382033434480690a1613e41978321005a09fc73e83d503fe1a5c12ec48d073900b60668e770d1205a40e080690a261a0c340867f0a16140427c82bb015e1dd4292854907aa0da4016821f0b72189c24c83990a5603342898339082107fe1ab8922805b088421584f90a161a2403483d5019a39dc28986810cfe19f45148b1b16be0d2c38887150f121d0439186d307b605bc0b5839d04ca097420185b716b20d5c1de81ff0b8a00b42cd894483ff1a0c340867f129a25440ff864486af1a0433e89430b8a24fa0b4c1c106ae05a457b85c106420cbc13f86810d0615241b48519054639f458d8b0b04c617d421586c3069517d603d80cd015a13e4285868900d20f5434086c50d2e25f42e1897e82d32bdc19a868900d2070415d8e65019a02bc3f586810d060d5c2a483690a3213e428583d50a4a06f4289867f14522c6c5af869308560d2c38887890e460f6c1cc839d0c36100c2db8b590a56078c0f286830d0219fc31085f502d201bc03883bd0f8a1f04322c6451c3505a633f867d02d226042cd897a82d305a42e2890087b72d7c34b8b2907b6153c1ca46938d1201a406680af0fd613e428583d50a26140420a841109320ce41cc435783821dd43c68af70b820c84197827f019a39f45a18b0b015a098c349835700051e3606680af0eea1dde01080028eeb170429147658cfe19f438cc48b0c6d1b0e38887890dd236ca35bc34d0b961c4c3af87768d631d7c3c646218c4205a444e806b0fa9188643f806b0f9114ae06c800284871a0c34088d7127e14a449e41c58d0219f44a185c3127d03360e2842b019a14841998519065e14ac12181b3002e0ddc1b04243819a090c1ab868900d21484190833303e2070457b8621166639f2310c0cd038a1474295868900d21484190833303e2070421585190a261a0433f83350576029c3108e65073a03946bb87648a571a2403480cd0a420c8419981f1038206f428c83350a160cbc1a8835b048606c40d981d30006027c0208e85014a201a121c68900d203342908321066607c40e081c50a3a1464340832f16b62cdc5a182430b861724349827f0fd60aec3108b5f158611ec29545f7866a13e419080a502850d765998496838b1a2403480cd0a420c8419981f10a320cd4285832f037a07040e2835d036206cc0e98017013e000c2fb86b107761dd22fbc33509f20c84084814286bb0d742fb4621819a14843f580a70f3d0d7606683550a3a148428c832f06422d6c57b8b4306ba09fc58582630d250d76066835d155517de0e2868900d203342908321066607c428e8519065e2d6c57b8b430d6e01c4310827f1616098c2fb4621819a2cdc34480690a420c8419981f103820cd428084f90fd60aec5af84971cca2b0c23d88c6838b1a2403480cd0a420c8419981f1038206f428e85190a260cd4285832f038a06c40d98e890da2074c00b8003013e1884358c355018a0102310c6810cfe2d6c57b8b4316b22d342f98a0b0c862a245af41c5819a14640e2862106aa1a24034852106420ccc0f8851d0a320cbc57b8b430b8e15640b4818d0d26292473d827e8c431a0c34088f913c6))) (q (q (ReplayFast.packedGroup 6 0x2ba46e58aee8217079427c850b02160f540b48b5f166e29fc206842b08e212bc234839c895f36fc39d44718d2e2ca421cc4771bf51036340867d04fa17b2085c169005a042c1ebc27d07b5042e1eb816900aa01cc01c810a87af05a402a850b09f20ca419083cf03ca07b400d81c1010a0b0c1c8c10900050156016805482d319fc33e843902d20e442c88718872305a42578439072201cc28584f906520c842068afc82d310e40398169073a0e64234850709f2110c5a18b370f7a100439887890e220d2c1b4847106d60ebc1eb872c83cb01cc57b4169895e13e428583d50776079420481ed038200b41ed825b054619fc33e8b4316b62c2c3de86b908d2087431b86e90b0a1e245ac877302d10796257807315e2079457444af872200cc5af443980e60e4457b802d16be07fc1f6c5910a2907fe5ad80330cfe19f42b98b3707da29fc34b8dfb08d207fc6c043ed8a1613e41e7802d03da0f6c1f681c104b6360415186b8838b0714340867d0de1103621c82c3038207b41ea839d081a00b428585070006005428a8385080e0cf2206c02d081a1452237c1db037d0e460398af70722111e00f8dfe8873142c27c825d08120f52216c27504690d761ae839c881300b40f6801b07b60604202ca4d00050e566c7839487db07b425743918722141c27c84430c2201cc57b87bd101a111c0df84690e8e1cea1edc1ed003606121c8c50709f2110c5a18b5b0f7a0e442f98b590b1203321c8c6110d0219fc33e850109f2282c50686170c2a26cc50083438576125a111c68516bd087e2a78b2880f7362c53f407380e600b428a858b16be2c6c039802d00f614542c581670c3e140427c83330642088c0e081f1043e0e74132c039092d087e0e081e10776087c3c487530a221a0c33f86190d7a0d5a111c16700e600b41ed861f1cfa029403d85150b0619fc285850706660cbc5a18b5904460eec1ce84691b7e2d346f6873b0c8606cc1c28a4906860634479422380e600b403d83db0c3e2cdc5858e7d05461a0433e8223073a11a46fd842b0bda096c6d18dbf06ad088e052850b09f20e4203dc07b00e6088c5af80378cfe19f401b422380f60f6c73e82c116bd01ee03983db168600b430f8b37165211dc585850109f21844249850b079e099403d869714fe07040f084050d0219f456187350556088a132c02d0c3e2cdc59484771616140427c86110926142c1e786830d0219fc33e832906420a8c16183ed0d2e29fc25781e1036e36f42b4825b04ca1cea1f6c02d0d0219fc4f689eb0a2a37942c18b5887b700b403980558b1e1a0433e805480f719fc33e83ec80e701cc1ed80ad0a1613e403d825d0723362c1ea407b80e639dc5af816700e600b428a859506420cbc13f85870d0219fc5a18b5b16b2102421685f30e0601ea1a4c3491c020e7c1c8442d8b2a2c2c5ad8b290a9e371a1edc3db1cfa059c19080730666070434d81f08813373c58543db80e60b8601681e38b2a1452039c50709f2110c0b38333065e0c8417083db04fe01cc09fc13f038101ce0b3850709f2110c3428b1b038207840398b5f09f21404342849702ce0c84197827f0d061a0430c8447085a078c5658b3b161e0aac23d89bb137214a470a43db82ce0b840e08321066636340f842e185c20f6a09fc13f03e10f6e0b38e7d05821fea170c2e116350d5e2a58b4c85c313e428080330576125c0168515045208ac2c482e10f121c441ab839d07761ef41a6435789f2140424b850708861a045af877d16b62d0c2b98b590be62802170c4f90a0200cc24b850b0e620d5c1ce8e6702ce0b8428384f90886142c0018011070a1b7a1abcb5f0efa2d6c59b857308010cd66c186e884cb10ac2f7422388561b1a10fc6810cfa1c44366834d04ca05ba0ffc2c10c75079657d8aeb0cfe19f428384f908862bbc3e6834d0e221e24374873108020ff423481e504360a8c204863b15f9079620b86810cfe08dc2df8af90be6168450541e3885e11ba06cc02d0d0219f42f585e901b22b7a0bcc2ab08f626ec6f289bc82b700b4702411988d20a8c6e5410b805a187c5748aef15662bc4340867f0a0213e4194832105862bf424b82ab08f60e6c3bd89bb137a149c6f289a115f20ce42c185b6819f08ec0ad40cd805a1452039cb4b02322c1a037c07302dd015613c85ea806b00b434186810a8500ce33f867d0b261eba016c0330a421464016403387b600ca016c02d019a02a43c8403380aa033434480690a1613e4199832107aa07c40e080330d2e2bdc12e8e7c80671a240348321066607c40e084f90a160f540668513006a01bc0568b1b1b3600cc085841501ae000a019c32100aa0cbc28b827f038a0d3438a87410da60c8402a832f0a2e09fc3448069066607c40ff802d030e1a0433e80330b92171c2e2816d15ed00ce34480690066000a037c32100aa1a24034833303e2201c0e040358d1201a4190833303e207040de84f90a160f5402a802d019a0cd419781b1036601bc0e9809f15ee39f40568003006a033c2ac8b42819f1a0c34083570b8d01be016868900d217dc3c84055805a0334057805502f2000a02ac0cd015e00b4199832f00aa14640d980170005015627c850b0d1201a41ea8321066607c419a83290fd606f40e082bb1cca01bc06786970732186c71e80551b36033405787910059) (ReplayFast.packedGroup 6 0x1002352c4770d491e266d682188f0f0b040e0477f857607023a3c67f0d061d1c2b4477d87620e623bdc29504b91dd601181848ee70c140a1435f88ba115c1af476f885e0d3219ac33504311db630787679cfe395a3afc26302d91d7624780ad0e0d1d6e0af8759864a0cac12b475785c6095a101c2df04060cda3aac19902c11d4e5338a65066d17ce13182188b4717cc2d1474f841e0e423a6c23702c51d266d88da11c2635e4381c26302da061c38147459afe14443438e0f069119c621786708e071c0c0b147418a361d023a1c42f06951d060cd81808c3f38dc30f473f852e06ca39dc24d04611cde12781628e6b0fc4141472d815e08d2395c63f0c6e0b741ab472983460112391c29504a91c86057823286930efc1a4471f976e001c63a471d88460cf238dc00f17111c6614f82548e2b003c6494711801e2dfa386c37506750c6631e835706320b82385c75d0ea11c26211833e8e0f164420a47058a361c12370c3bf0dc11c160d0826f03051c0e11b82188e030fbc1c846cf87d20e4232fc6cf07fd173632f85cc8dff003c0048b8c825304440a881290a1d1bf620c83fc8de30e0c19e46ef882e0ffa375c37706791b7e1b883628ce3132c338833d082e197236ec4cb06951b5e19e833b08ae12d428746d584760862368c369082e0cf2366c5cb0a5a05b2355c3690d560cf2363c3ff0d8b0e7c20b833e8d8717cc2d2465d8cba144235ec33b067e0da435dc41706961ae66fc83fc8d57105c1fe46a788f2365a34bc24f032e058a349c23d04311a261f880a08ce718b428a467186d20d2a337c00f195d156e20c823d0ab510b62c980a7085919b660a866580163202331c74b0f45198605582328cbb37841fe465b86ee005c020465988f2100232bc0211665194e1df834c855323ac29541c7801e32020a5c3e1055100f60a5803c829305240e346518cee3a5a327c1491c3d0d4e2278352819719dc06542678cf2099a326c1491225192e3408e6e8c8b0a5c71346278d02296a2ffc6790bfd17f633c85fc824b052409241278292049a310c6750cc5187e33a86648c3319d433045fb8cf217ea0a6c6770c9902660a68098812b053404a45798cf615e2076c14b01d903a60a580e881cf052c073460f8cee193a306c6770ca5182e33b864a8beb19dc32845758cf615d22f7c70d0df917ae3a6871e8b931bfc37745c78e821aea2dfc7670e5515fe3bf871a8afb1e4c39f457b8f261ca22bbc75f0edd15ce3af86aa8ab31e1c3b645118eb21442278c74f09e114ae3a484f089931d1427844af8e8613c218bc709062d051e3838316812f053404b413d828e04f2120c67d048104be33f812e85070554141413b82aa04ea063c14d018d11c633d8e8688730a5c736440d852e38aa051c155014502860aa80a0813f055404f44098d0615fa1c8c6830af90d76341857a81eb054c07a43578cfe19721a1c6810c1d0b8633e867084bb1a0430642558d02182a0a1c14f0285089e33e866e844719f4336421f8cfe196a0ffc67f0cb1079633f8656838b1dfc36b4179862e13c4722870a82d31c0418b405584c60152085c3170e1a1c2a06cc2630137062c2fc40578136018202ac5110ea61d5c3c4875f0d9a1bac0b68159043100de2178438806b015401a80370876015a02ac035005a0fb402a84470069015658d80350a1613e419983290642042c02a80d907aa07c412e8a2682b707840e0413f84ae0592085c50b09f20f3c06c805514fe1a5c5af821f06420cbc13f86a7021504362c38514821707145ad40d98d3600d202ac2e1006b00d402a858b01b1015602a8b1a80f70eb41d781de80ab01ec01a8033006e01544ea86830d02142c27c8b0b166e1ef456d810b07aa0e7423484010e621e24388834b06d200242a481a31491042e01683db00be096c1518dcb043a11a4374839d0f120eec703407b80aa07fc01a4055806a00cc190832f04fe141c27c84430c220ccc57b8223058204fa01acb1b0a16140427c807b006a042c1ea81e500f600d401b89d5005a0ccc1978329064209f400f818303461d54016803700f600d413e89d515e6140427c84930a16042c1ea805506520cbc12a8b0b166e2ca453f8b5915b611dc1df823b12bd042e01b89d500aa142c27c833306520c840f6801b00be06f4161810b079e36fc0ef83af000604341cd410b80360e44039403596be01ec085850b0a0213e4199832102b60f540f8839d0382125c151810d006e015401a869906660cbc5858b591bda06bc36883571b4a2a920adc019166601ec02a810b02d20eec01b86990d0219fc28084f906520c8424b82c3038207840ad8aef15d22be40bc8ab282d3006428084f906b9042e5af807b006e087c57b8b37165211dc085842b0d49042e01686830d0219f42f6825b0a86061c2fc407b8a16140427c810b07aa01ec0b481e5873a202c24b41698a0213e4249850708862d6c39b8a7e80f713e428384430e3a042c190833303e213e428583d50a0201ec1ce8343038101ee28084f90926141c2218b5b0e6e01ea085c02d0216006c1ed805f0812089c001410b8a0e13e42218d8d0e3901ee053807a806f00dc58d4085875a0e6201bc02d0d0219f40b480370b1a370a039c1ed0036021201bc16900e600b4340867f0cfa0154085858b006e18dc2f585e9054611a412d842b04fa)) (q (ReplayFast.packedGroup 6 0xfd4050487189a20f5242fc18306060a3c016413b802a04ec14c81628f7b074c0df413b807e04ec3de41e583ca0d5c27984b105c218fa423c30909c2050a3a3c1b70e8d20d60df81c103a207340f580728407074c101482f83aa15aa101c1bd037e080c3e0482d8a2e00d2319c4d30c66088a40ac30706020702409c46308be0cf22cbc3030b2d1b5e18386d6901f18ec406c63f0b0a0d5a400c8010731202e267808d08b2115c19e48038112135c19e84570119200619f839b0676117426884ad07ce02321b3c399073a0d8c1b38173899e05ca3b9c1d50ad9136e26d87728f83074c0f987750f8205923fdc6430b4d1f963c8860e8fc306fc0de816102ca1ebc16b87e08f830b5c3e047e3837e06f43f0c2fd0f83081403947b7897a048a3d9c4b902451ebe0b2829702c11e2e0d481608ef706a40b1477583a607cc14b81648a0f008c283476d87e610223b2c19902c20b7c0b1474783360582397c02306cd1c2e0e881be8db30f941e946d789ba0b8235ac29d01b51a9e00a819f02fd1a1629087748d0714fc0da468183820b640de417388b205ca33fc77b0ba614520ecc1d9020f0acc0df406383b611bc03182db020e398a33ec521004607040c081bd05f61916148861a8c4f07040de861b84160b6403945f782fe165e17d81c08a1f006c287455382aa054c00a8199007d14c60aa814f0a1f07b403f450b8ad215ac17184bb03fd08261f482090811141e29083628a0315b427cc56909db0fbc204445b89ae0232202c24d045d0e36051835d840e06f21a3c7230ba6177428a433788b60972199c4e709d613b430b82ed0ed90cbe054843b0b1a1042194c29f0c4d072671f81c8864307040de82d9041a077a177c2e70aca087a132c5150a621022071c80111be02d441740df81be0004071422b89160e6a114c3b70675080e0de82fd037d00b6016820283f700b436b4129805a04a20b9c02d03f50226016808881ab00b46ef40cd805a1912046c02d0a1d01ce016833680a710bc1a3403588120d741048033839e06f2016c033006a1d9459b802d006a1454029858b16b5014e01a802d0a2a16145ac80530fc62c2a029cde70cfe00d433e8073054618ec23483ff1bb21d1c5a68db11bd20ffc39c85c90e5e156410c868d0b4a154c2e2805280e700cc01a8747169a00b428a85850fc61d94341867f0a0e140419783291bd2086c6d08db108522a9412b841912c2154c4b2403580660334199832100e600d406a81f10a0202342ca84f90efe125c0e0822b073a392428385891ba903560468033006a0f2c00e82ef073902360198035019a00b428084f9011a0f2c00e839d0f5e0992046c073006a0ccc194832103e2070432b82c280e700d4066802d004601cc0e08185030208a42024073806a008c00180cd06520c84039822b02e501ce03983f70a0213e43c58073006606fc04681ed0bee2d7c33f839b1d16044c561847b01a71f6c466408d814e01cc1fb850109f21e2c194832102e60334019839b00e6034c1fb859703da17dc01a802316be06fc30d8e8b0226035404686170c2a29bc42b8ac302362a9206ace170065034e3db80cd0b06034c5af864316b1034e06685830db201cc06980a5161a0fdc5af867f0a0213e4194832105862b1c24b847b055626f2069c0cd0b061b64039832f0652095c58585070a020fdc214867f0e162a9205dc0fb10b901ce0548b368077061c0b1403396521f9401a838d0f6e1534019803b073e195c0018acd01521a9c59f403b8d6a00ce3f080330e8e142c28083b9005a141c05485150b0a1fea019c0350fca2ca4016867f0cfa142c28084f906660ca401980a9014a029c24a86851cc6145431d858505461a041b1836701aa034c3d980bb00e606140c181b7007601723d9cb290f6e15343d94681814e02a40528b290f6e153434087b3951e2c0c5868b010d5310646ee46818a0202a405284f9092a2ca43db854d01761aa43e040bb8a0e1404214867f15de2be45598a8b08f210646f289f8806702ec01685150b0a1ecc0198b290f6e153433f867d0a0e140427c832f0652029424a8e630852095c31d82a310061a0454d8b031b4a2ce2340c32f0652095c594868108f22c045418ac7083208f44b148038d0227dc43689670b42200a05dcb29005a1a0433f85070a0213e4197832900661ecc28a8585014a1254731842904ae285c43a89fd12d602ec54184791535201e26682f91cbd200e05d8aa68ff710a419f47c18fca00b43e081848fd7218c45c80f9134502b6056848f02211fa6409888301fa22023f3c40309291c2e11e841912c91ad61c68aaf006a131c35a438d871a02a43f0416b831a05aa1c6c70b071a2cda385c70b16510e36594854f006a1f94594802d1b6235fc6ee8dd90d0e1004215836707761b141c647e5804200d23f1c0a70fc31ddc01a47db937a03e443747d58156045a3e9c54d1c291f4623e8d968f9f008c0c147cd8c2a22ca3e4c54d13310d162e183448f8f008c1b240c5818a000a3e2cadf03091f0e2e086208f83142c27c81ed07a51ef600a819900891ede3a38b4c8e1711dc59b455d8e1615723dac5590ea111ce13184728f67164406647b1858211ba3a6c1870e991ae635c834c8ecb16443b247af86ce102c1ce479f802e0d923c9c1db037900ee01d80a08f2339fc264478d88ee) (ReplayFast.packedGroup 6 0x13ec1938503063e087c1ab82e10bca38b23c0c2e1044e1be62c5863c844705d407c8155029e1efc286833104460804156c3911191088e0ba80f9048e05540a787bf05920f7c1a78509028a042c37a83170f36255c03a8647116e088c44b82ad11960ca42cc85b1088a1bce30788cc855b05d407c814f0446225c1ef81550f7e051412382c90dea255c18b80750c8e22dc34188c902d21be4085879b064e140c15683570b6a10344624223828a05d407c824705921bd44ab83df0166088c076440d816a009c07642ad82ea0b2407c834f029e054422288cd0196183c2ce85570b32225c3f4840d042a0ab2341c50d066214f42c0464780560f8430fc0ed0c33046c04c4247829e19ec33c88c911f6232a111c175029e03e41ef8155004e1efa0bac3df065a05540a7814502a20c9c2818331104a1eb4175822310de0d5c2cc81750b6216bc4228869058a0a1405c844f1446128c41988fb10d6080437a89570de603b412380250056055c3418860894700a40fe88bb01d905d6281832702a2088c437821f06ae16142cc814f104a0bac0aa87ad07be1434198886d051a1154251858110d608041f186190c3e0b1c16282a51072211428a8175106600a429485ff160a1e04126869503be012404c4175865a0cc40ae81b102ea070230fc15102aa1eb41008455051a19e42cc84fb028a0c7c08587850c3d18660a8822310de140c19385fd901a087a251c503064e087c1ab85850c7e109e27d831f0d320b82111c14f02a2209417581550f5a0f7c28682cb094621b41468455044617f429286190c8218ec22a828d0cee13ec0a2831f02161e1421345fd8c820a3422a82230c7619dc0a881550f5a13ec0a2850d06620c7c2c0886b0402042c18b878500ea25743238427884e17f2323c79b02a20cc4286858110d6190431d834f029e149c4308647029a17d42cd84a710d20ce43f5464782a20cc4286858110d61e140aa87ad07c611541468677029e20940a2864709e204d4063800b01d1191e22a84fb063e191c30fc883084f170417042238cee05440aa87ad029e20941a784fb028a1434198831f16a6109c1118093099a23f4292858110d6080430f48fd829e054441284cd0cee05543d681450f4221ac10083e3021605e43c286470bfd1e8628683310721109e33b815102aa1eb40a2850d0b82109c29285fd0f0a042c30cc1f9040220e43a7886a884f17041a78b530cee05440aa87ad029e051428683310b022d2443582010a4e155408588610fd61e14213833910d1128e16586770c82053c0a8882505d605543d683df069e142419681450a1a0cc43ff863b012623f42c0825d068621ac2e08599040218643d087a51cfe042c30782850946211447fc5b310d123f61a7815102aa1eb447e8a4f005600a4430853f106523f60aa8153002623f429f803e91fb05540a980408fff13ec18f82e1029e054c2ec85d701bd0d3e27d831f0c22089c1a747f182aa053c3dc82011159199e0a78151115e03ec42d40bb829e054405d4663829e05440a987f101f61ff2309c0c7023603a22e1c86d01f2232a222c0f9095623321efc14f02a2054c3ff80f90ff10d3e28183270c22087c0aa814f02a2143404988f911ee1f641a781f904020f7c3a789b8869f054442b8503064e184410f89bd09560b540a788ab099a0be40a9880902aa1f6433a81450a1a0cc4222831702161e943c286670b82198c4dc85810a4a0d3c4dd853913420f842298178869f054442b8503064e184410f89bd0956184c0a788ab099a054c40481550fb219d40a285c308aa26c43a585ff07c20f6432189a1068a26a41a78b148cc70514085876b02a620240aa87d90a120cb41f1888d02f2149422a825d137511160a788ab099a0be40a9880902aa1f6433a8509065a05141448281051a0a14476896f1376256c47d89b907c623f412e820d0b82177c4d786671362111433148fd8a4a14fc0fb89a10ed2114c3a548fb8a1a0cc429d8580827b1f7c09e48f9829e0544311861701a523de0a781510c2a02ee05d88b090ef0ebc121839b10ee035419d46fd885e1bf247ac30703e2147c17044b38966398a479c29908c203d2226c1ed0301109e226859b0bf5016e02d87b6841b0a6c2d98342814708340514425884a109c04648f1875a0e6a477c58b0c7d23a61cd83e50739239e2c286550c790fa61f484088f3f0ddc3cf48e5857606fa471c24d0b1216f2470c1ef03d201ca46fc0ab04660a3c11a464585f60594322816291bb107c19e48db810a13441cd48d98a320dd42a248d7849a058a46ac0db01be008422148d380320202468c14f02a6007c052827d01b5230e520836b165d23060aa8153007d22fe0aa814f003a0f2c04040ad829e05442a78b5d015a2b02064c14f02a602a406448bd8c86157245dc9570de922d616a860e916718042a3489d82aa054c0c38029008e28ba149c2930305224614b828f03051f9e25684cf0fcd048e08784b30245223e1bc801706c516a62a1854508c60a6c2d482550b1e095a446c20107c607da445c28d08aa022c4ed809688b31164221488980d60bd409e4887852208140b881b291070a342fd48818026039221ac2ff028610d426a841490ff11ec1ff4879875e0cea097c2e3025d21de1e5839890eb0d3c401833b096a0cf2439c51f1c5d0fd610681608143))))) (q (q (q (ReplayFast.packedGroup 6 0x3f43d487a1104e0f8c100867b02a61fbc1a781450b320714415849f0596183c3cc874b089e112422a8821104620a42d984a3102e024c1428332838b140c1938e2d043d04f609b804901fe05440a780fd09f60c7c25f84c110460714049404982aa053c2868331027a1ee402483e3072222b2024c50d06620e4409b86630092199c22a8145029e054409e881b094207dc111809309820b4a111c1370cc601243338455051a07dc0a78151027a206c25081550f7205142868331044613c41c882ce85a713c414681550f720b3e3f8802705173a3444f861e844704dc0a7813d097e22a427d831f038b0b842f185e10a2901260fb814f027a04dc0a88223038a012425f84c11152128c04941f7829e04f40a883270a1a140c198867b0cea19dc4568093116216042138356838b053c09e8151103604dc3318509065a113c2248453114e22a445084a3012607143f8828b03ee09741a1820d0bbe16bc449889901760b3c059828505e6193a0fbc1c50fe2053c456822302aa1ee4292853f10f600a404c80750ed207da145c14f02aa1ee40a8881b009e0ce445141c58a1a0cc40e24223829e05543dc850d06620f8c1f088ad1142071629c8580809304dc0a78151027a206c25081550f72198c0a2850d06621d2c26484f10f321b6c70e889f1d1a0124456858111f614e443d88a103fa0a243234049826e053c0a8813d103612840aa87b90cc60d3c284832d064e140c2b88201038a16641ab834304aa02ec2928517019615542ab88a30fd2088c453804911260a143238339114101260a781550f720cb4193828b00920264014825902ba21ea145c3270662077c0ae83390a89088e0a781550f72054440d8327066202d42d0864d112601240ef815702ba21ec0148289032507160a781550f72054440d83270a0622d445883570b5e16c44538893050a103209ec13d0a060c9c2fe813d069e18ec5ae413d82a204dc07d850d066204f41c8885882eb009c04b413d826e03ec0a8813d107a05543d584c30cc613ec1938503063e0b8411387ff0b82162c33384550446127c42e83570b32220c3bc87df111104f60ba8137098603ec33184fb02a20c9c2818331063e0b8411385c10b161ffc33384550446127c42e83570b32071444188f50ef201a409e4223826e198c22a828d02aa054407d87ab07c619ec2618145064e140c3a587830bf616641ab863c838b05441938503093e126c42e885505160d5a0bac15502a204dc07d87ab0cc6053c18682f902660bc404988490f42176442c866707c6009c445413782ea1434198822302a605d440481c51376115414682d302a2215c0aa87d9029e22ac1968145064e140c198820107c6031c3ed821f06ae161409b811f059a0b4408e812112b624544ee8025005223b40ae84391c5206d209bc153101205543ec814f1156054417c813305ea0bc4049888b125625bc21380250052221c476411f826e0f8c1008179062e047c4ae80e8826f080409b40c78402115414682d5018e04de09b8135062e01d44ae8612818f0b5425583e304021154146817909e204cc44f80c7023600f20e2c2d302ea054c404815110ae05543ec814f11560d3c284832d028a0c9c28187a3038a0a24140828511da25bc4ad88fb0bb226e404983e3099a1bcc1ab825506521f6c2e089a10956114c40346f382a620240a88857029e22ac0a285990b6616c44d787db094a113c3f242d382ea1434198867b04470e444dc41c582ea1e943d1822302a620240a8885702aa1f640a788ab069e14241968145064e140c19883171cae1bd403a895d0d0639fc0e289a10de623b40148353135e0b4c1ab83430fb6149429c84ab0196064c4dc815707c6155c04c89150092077a379c1750f4a1e8c111834f0de51e960a788ab02a20be417880930bb225ba3d1c15102ea215c0a788ab064e140c16682d512b621bc3ed46f382a620240a8885702aa1f640a788ab0a12051418b8e5712ba39fc34189a106520b4c4d7844f016a03a2341c95d00ea114c32342d38b3216bc3ed84ab0c1d088e0aa87d903fa080447688fb137105d61a78155029e05140a883df02ea03e416487bf0446139427584e7089e11242298455118a231c45b88cb05a6128c04985d70c32042c0fe820110fa1a0c46446198a12053c144828510fa225c2d983288baf1424196814f0f4a1e6c31085c104aa16642d786f2894713ec18f85d705c10b4e0a7815105d20bb444d82478bb2024a111c14f02ea03e40aa87bf05920f7c196814502a20c9c111887d005207f4144824701261e84464867b07c60ab4174889b0bb2232c29482d313ba026405986a3112e390c0e285ff008616644bc42d3851207f4014814f02a20c9c1988049009a046c3f480ed03be1acc0ab82d300850ab614481fd00520c5c25180750c31091e1ef828902aa053c07c87bf03fa00a416481450a1a0cc433a82ed09460c5c08d807501320f8c1564223829e05d407c81550f7e0f7c1a7814502a20c9c281824704460c2c140828d050a226c465889711f623241f185d9012620342e085df118e131431087a30e961114437c5b106ad20360a780f902aa1efc1648509065a04ac12e8723088a233429285990c1e1e5c475888c8bb313ec18f85d905c1088e0ba80f9029e054411182e905da226c049880d10db13ec18f8780901b) (q (ReplayFast.packedGroup 6 0x109c0a28151064e140c09089b9018e08041f1811f137a0be409982f505e207fc049888b125615c43168025005200ac47689a10d16221a090c14f1156109c27d81510a1a0cc418f812105f2024c204822701820b82090c153101202542c0845500f201dc08e81550fb201240a2850d066202d605a80e98a4a102205ac6790aa219442ff89bd0f0a158408581f91229025603c8077023a05543ec81531012109c02485510a120cb40a287a5012a28ac1a18525032226e4325853911da011c0148a4a812b109c3d2807900ee04740aa87d902a620240a788ab009215440a2815111ce0d3c04986750bf626e4100811f0216139c227879b135e18342d789bc80f301dc08e81550fb2054c404814f1156109c0248551028a054418a8281051a0a142b8858112b6176404984cd00f216c42d980d3135e12ac22780b50c1a05243cc804d009e1d2c48a87eb07c6158c4dc407982a620241468581050215c4284834680ef054c40485090b3201dc140828d0ae20d1c2c04077864e140c2cc8095137a07fc0a988090a1213ec196831f00ee02d405989af12b610a412b80af0b221cb438385150c7e179c170407782aa1f6403c891503f204740a98809084e051407484eb09ce115403b8581025a1e9418b40e982aa1f6403c891502a62024213814f02a2052c4d080e9095212943f58339135d03a60aa87d902a6202403c891500ee1afc4ab80e8812b04842c0859b135e16744ad815310120a3404a81550fb201e448a804d03f2166408e842700921544196832704b2055c19c81cb13421a0c37241218b3205543ec8079122a07e410689b90cee04740a98809084e1424196814506861e94325853911da26841448683062d02562cc81550fb201e448a81f9041a26e402681531012142419681511346019c04a85810686192c29c889d11d902560aa87d907ba01e448a804d03f2166419683270b3a256c12c81571c7101e62cc81550fb214241968327024e034c03c81fd040223b44dc864b0b021674747895a80f3049c06984ab02aa1f640a788ab0092154427d850d041a26e42b189a307ba013c03c86950b7e02541d2806900da048203cc1550fb2012409380d3041a26e42b189a3009e04740a988090a120cb4193850d0a060cc43608079161202d44ad8257135e10a419d859504c908362558677023a05543ec81531012053c455842700921544284832d028a054406383e30b020d0c3d2852508e21da43b588eb00ea042c2fe828111da15c419485d91342024c22984cd0a55049e08e81550fb2054c40480490ac215944dc89a3009e12a410686c1024e0b34059895a859b0124196832703aa0962106c1550fb20f8c10080490aa223ac2ba4121870e0f4c4d4411d884e0124187831105a20484166811d05aa24544ad89bd0ac226e430581550fb20f8c0a9880900921544284809913ba01d422784550ed226bc2c085790a4a0832305c1550fb2054c01388088bdf18341ee8790832308041f181908b5b05440aa87ad10ae109c02481f9040220e42b0860e8b57054c0a887f90b1216ac2d68869108a02e4546457b8abe23da154c3e3055211c220dc3dd009e13242bd83a48123053c0a884270092239c30980ed01f60d3c04984c10cea05543dc84a10cc616640a285af0b62229c449844f016a0a1404840ed884e184c331804911ce16642a88155029e05140a887ab10360d3c26180930cea17bc2d785b110aa210424d844f050a02e4048caad08fa11ec54a841b081a1cf471d8a531d1a132404880ec8bdf053c0a8881b05f2130c0aa87ab0cc614241968153017623dc24f860b0f1e1e5c3ce88eb0c42170412e852508e2216429d85390bde20c2309c04911ce166421385510a120cb40aa814f02a2054c07e80ff0f521fbc1a780930c461304176861310560b2c0a6878f0f2e1e7447586210b8209742928471104e14ec29c85ef1021184e0a7815302a21fbc2d785b11042205c05c8aac848b053c0a884270092239c1a78093104a0bac1ef8599028a0a9c47c82ab0b5e16c44348845050a02e472b8e350489183e0a7815110d603e4464402f884e1424196825d07be05540a9853b0a72011c3008a47005200bc3ee4601829e054441980f910f917ee2e185fa8bfb00a414480990242042a2fdc509065a09740aa87d902a6202429d853911da17be0238029148d170e28683310c0210222c0c4270b0226ea069c427029e054406945a18a120cb41938503016a02cc12b842912b106ee0ea81ba8b03053c0a885c28ae3109c0a7815112de226407d88488aaf1d442aac5590b4d150e28f8514895f17bc3cd4473863e0cc46e94427829e05440898ac0881b0ec41cd434f89f60c7c113433388460d5a186c15502a20172169c6010a85088e131878883ef11dc6cb4049829e05440898049158107162a588bc827b10bc2394137826e187430b88ce826f1f344554049829e054c27d831f009204dc17085e30bca037a09bc34f064e140c4078b5c809304f40a88137009203fc0aa814f01fa1ea43d0882707c6080433d81530fde0d3c1938503038a0d5c415849f059607dc049863b05da2d4c2aa881f0446113c2298821059f0ce440e4223829e054c0a887ef0a12051425781790f3a0a041468621103220a42e0872283ef140c193835710d9071609e8151026e012407f8155029e) (ReplayFast.packedGroup 6 0x1d60aa81510f5620c401481fd00ea025a035c15502a21eac418802903fa0a240a7881b065a14241a185250aa20514193806900d601b4099883d10a6047442c867b08e206443b4876b12ba2654073819302ae08fc12c8840823b145c27d850d06620c7c29c81f107aa11043e3407582aa05443d58831005207f419685090686149435180750afe1da42bc88590a72213c229836e81a70cb4284802f01da0d0c292842702aa053c0a8815301fe1ea43f788110052034c4138539008e291a069c14f02a60544213802f01fe1fbc0aa87a9005207f414480490aa20f8c23887690ed601d44ca8099001a064a03bc427005e02d4196850901da0d0c29280490aa201dc194811d02aa054433187ab10b2034c427411d865a142401780ed0686149421380490aa205540a7815102a603fc3d487ef104e2074069c3e308e2114c01587690bd60dba05ac14f02a2199c07f882880f300bc284832d01da095203bc02f0a120cb40a8807710b603b43254077805e109c284832d029e054407f88290c26192a017c4270a120cb40aa8151005e215c3d6807903fa0804419860f00ee1604325853b0b86097203bc02f00f2109c0a8885702aa1eb4100860f016a0c4c0a987f908aa022c01780790b5a034c0a881550f5a07e441c8049084e215c100860f0ac6218c25383110aa21abc73f80770be9031e09a8865011502d60a881550f5a07f441981530ff21434198802b016a218203cc14f02a200bc41281530ff205543d68857084e0cb41938331023a0484034806b107e052408f830f058e0a941628839108a031c2c0845500f2022c0128029005620cc430815d036a09642d5868a80f301240a8802f023a0484034814f104a05543d6806b107e052442b811f058a21140638581084e0b1c41c85610c1e024c095813500f20bac2a886ad0d661e7447581370af214a4300411f829e0544213802f023a0484034882502aa1eb4035883f0292024c33a812b026a215c17581530ff214241968145028e052c2c0811f02d21bd43ce89570c42022c2e0844f04aa16bc434414b88aa0a344f8414989f60cc418f88f50ce6089a0a3c151005e05543d68153004e1fe209bc15106620c7c31085c51cba212a095c15102aa00bc3d6814f104a109c08e885705d6054c3fc8145064e140c30882a703fe0d3c0498675048a160422a828d0dea255c093c0270115048608e807902a200bc42b8427029e209417581530ff205543d68145064e140c0908611054e07fc1a780930cea09142c0828d028e1a540ba412182a200bc0a987f902aa1eb4013811d00f205440178857029e209417581550f5a0124284832d028a025c03a8121024e160412a811f0256239c4228a2d058a0c5a093c15102aa00bc3d6807902a6222c3fc412182a2055401787ad00f2025c03a81530ff204844458580824304740a8802f10ae053c41282eb028a047c0938317058a211406385cf0241049e0a88427029e19d451680930c5a04862ea8514823f054c0a8802f0ff20a04142884b108a1764063411d80f205440178857084e053c41282eb02aa1eb408e84e300ee21b4049811f024e025c34f81210f3a1f0a093c15302a21fe40aa80270f59048603b8151005e215c06982cb0cee053c41282eb02a61fe402485510a120cb40a286a100ea39fc18b814d051a166412a8580823f053c0a88427023a00bc06984a70fd620940aa87ad009213ec286806900da219c1d683d2823b034c08e80778c2213ec18f814f02a2109c069802f00ee215a08ec151005e215c165867700f2053c41282eb02a61fe421380490aa2142419681450bea1e3c3cc879b0f3a042c140828d050a212c2c088450bb2024c26686210e96170422788ff04a901e60a8802f10ae053c41282eb02a61fe40aa87ad084e01242a88145066213bc27483dd07c60f643f5860f10ce158c2af80d3107601e42fa879b02160a2414688330b0214ec1f44079884e13ec0a78151063e184403bc617009f089c049402f884e01dc07c8079009e00bc0a7815105da024c174889b00cf13ec18f822705c21794717404f82aa053c213807701f21efc02481510cf619dc30788cd0abe158445c8067009e288203cc155029e109c03b80f90f7e012427d8151063e07e410087e90c1e15843c08155029e109c03b80f90f7e0804307804902a207e43f485631172013c2b080d30c7604dc2378a74805f053c213807701f20b241ef814502a20c9c281802f09ca139c224844f08aa114c46388c50b0222dc25186190126042c2eb861111f216bc0ff402f829e109c03b80f907be01242a8815100f20a0414682851136160444b85d90126031c069844511f2032c3cc878f0f3a047426288c70bbe00bc406860e823b05540a7842700ee03e43df81450e960f8c310860f0b8200ba063c509064e140c09585b111de07fa03cc155029e109c03b80f90f7e0b241ef8145028e395c18b88eb0d0601e4156842700ee03e40a7887d116e01242a8850d066215d430780b58a7a102204ac6730c7901e60aa814f084e01dc07c87bf059201242a8815107ba0f8c3f5860f0ac61fa402681c880ef109c0248155029e05140a8850d0662054c45588090fb2047403b8079012a160433c8455018e239c1a7809305f2047c05a89b8818f054c40480950b02115433c8079023a05543ec814f1156))) (q (q (ReplayFast.packedGroup 6 0x158c40f402b80d6109c017802701fa053c0a9815101fe1fbc146845502aa1ea433c80490aa2051431184c105da00ac415849f059617d43cc879b0e96042c1ee83e303f2207c41385630fd100ae01382ed005e01ac21380fd029e054c0a880ff0fde0a340aa87a90cf201242a881450056127424d881f1042157c2b288270fd20b1c01ec1910a4e0b3a015c049084e00bc01380fd01fe00a4260806b029e054c0a887ef051a115433c814509e23a340a7815302a21fbc0aa81270f5100a60a88155029e1ea41ee83e3103e157c413402780d619e40178427009215440aa814f028a05443318455051a00a42cc88e7007a03ec25087b9069e024c260802700560f8405a804b0e960c440fc87990c1a1fa42b080ba804f00bc0a78151084e012401488e7007a03ec1a78093098205543dc84a10b3201ac33184550cf215440a288a1004e0f7420d874b08fa11e41c4838b0f062cf445288830b0e0d1428a8351163d009e0178427007a03ec0a78151009200a4473834f01261304250859900d6198c14684550cf2154428683311146009c025855f017603a4328404b829e05543dc8145115a1fc41f18078804f053c0aa80270f7100f6213802f0cc605540a887ab004e053c0a88427009200a4473834f012600bc40d84c302aa1eac2cc806b0cc60a3422a86790aa2051401e804b10b2013418881f9106e158c2b088510bde02ea026c151028a198c0aa87ab029e206c261804b10b20be403b83dd009a15ec428404b84020f8c03b403d82a2109c024802911ce00bc331849f093611b405d88550b6a210405b8aac805301ac213802f0cc60a3422a8679009205540a28151007a130c07d87ab0052216410083e3009620dc0278077093e127405d856510a1013e0a8802f084e00f407d81550f56009c331404b805e109c01e80fb0cc6013c213802f007a03ec0a881550f5600a442c83e3040201ac331828d08aa022c359869500960262027c15102aa009c3d5402982a200bc213803d01f6130c035866308aa19e4024855109f6053c0a2831f016600a441880750a561d2c2df8799018e20dc02888510abe025c02780ba818f02cc0a88551065a0c9c2b080bb04ce3a3c420405182aa05443d58051074d025e059855102a2158c2af883b0bea02ea03ac02f084e00f407d8151005220c40aa87ab07c2213c29e807480530124213802f01f602cc0aa81510f56130c0358663051a115433c84fb029e051418f809707ba21442af80bb0052013e3088615009d00a607d815102aa1eac0a28663098602cc04b83dd10a2157c05d8563107600a42a885f50f2a255c04540b382a2127c24e80bb0abe214204bc02903fa01de06384f1113e025a026c15502a21eac2a8814509d20f7442885630abe20ec05d810b0f3617d201ec427005e01240aa814f02a21ee440d8077012600f406983dd07c6228c45685630abe1fa431d804d076e29d203bc14f00ee21ec0aa87b900d600bc213804909f60c7c05983dd07c6228c45682e1044e157c37c40b38cc6053c0aa87b9005207f40a8881b09420a3422a86790aa213ec0a283270a060c7c145879b0ed613c423a80cb017607fc3168095115a01d428a851705c10256294847080ef053c0aa87b9084e01240a8850d066201dc3f881f90fd2158c45183dd007a02542044077805e053c0a8881b094205543dc806b084e198c14684550cf201242a8814500ee024c26080b5114202cc069803d07ba0f8c1ec88a3115a22942b1855f04121fa405d888505a217d417b8766807b109c017814f02a2024c06984c110361284035866308aa19e40248551028a0c9c281874b0f32032c05d81ff0c7e164c2c885a10079034e19385030c2207fc47b40b3829e05543dc81450a4a14f405940b580560f8403cc28b09e101de017814f02a2206c25081550f7201ac2138663051a115433c80490aa2051403b80790a4a0254059c2a91159025627d831f0a660b84717822680f3053c0a8881b02aa1ee4286833100f21024456407989f60cb40a28331063e0f8c278828b05c2089c012858b0a8606ca03bc14f005e13ec18f84bf11520b8411385e10bc6025203ac50d06621022035c02f084e01242a88509065a05540a7814502a2054c03580fb094203f43dc87fd115e01dc03c83290686192c450852500ea22b43f884530cf611c43b486830e960a0426082470ae101e603b802f084e01ac07d814f01fa22bc286833100f21fc4048c53b081101e62cc806b084e00bc07e80fb029e22bc04880bb05aa128402485510c1a1e5c475878f0f3a0544473834f012623dc260807702aa1ee4284832d00f20c2c31085c104ba149429d80750af222b203cc59900d6109c01780fd01f6053c457809101760b5425080490aa218343cd879902a2239c1a780930cea01dc0a2810b00f20bcc2b84079829e054c3fe81550f7214241968683114214fc12e85dd0cfd01de017842700d603ec0a780fd115e054c3fe81550f721284024855102a221ec01480770b32239c1a78091012602ec47b82d50c1a1e544ab8353114e16cc44980b3155901de213802f00d603f40a9814f01f622bc284832d04aa0d0c28b85150ba6174406f407587c60f844568539114101ae017842700921544284832d02aa054405a80ed00f20d0c03b80d30cc61eac035807507c60f8442c8539109d) (ReplayFast.packedGroup 6 0x6120ffc2e303fd12a64a78256894f004c06d447f899215f423f44a5932a1e12251c29102c512860e981b8893f07340d28160889f1624126844e83f30a3c0fc41fd851e09940fe8e20893b1f5c6bc8d83085e098c3668742892f162411944918a32145223ac47519a6331c23b8cc488eb34a423e847b1a3909b62ca80af0825064e0a4819284d709340af4191910223cc06f404984d6029c00f8191009209b414c80da88e30744125816488a70654229414b8b2a052a236c01b02fd0126289804888b712e47314453839a0582227c645046511362c38001059e1042218c587082503d6010843101ea036a224c587084610420c9c457032511162568457099e0232167c2cf067911064748e710739109e14782950b7105ce0b983ab01120e72167c33f02e6104a099c133059d041628e810487e7190c2aa4201802a080207ec32b01f905d60098174826f146409b43dd83aa05941ee816081cf008c07341a387e61d3a0bcc51b034605e20d0c51b03410bde00e82f6868f19542b6406b814e0004035419b814e351a035c3470336146c035832702c638b412b441b83aa103632a8568854f31441538c0a880b1c4c38b8da107d71a3c381403b885e00ea0d0c53103da017c06581bd0572068430d421784de1a9a100c7650aa606643aa81cd07d500ee10083fd0e621ce46bc85c90be608dc10b803a840310bc1008db287d703a403943e98a8e0e46109839087cf029462c43e3885e0ff21a3c51b068d0d166d086b104360d14314406380c61032099c1330f0d0f862a78d0087bf153c6aa427384e602d2120c5130caa239c31c8501063a09021eec237030e36da090c1211b650f660528cbe87a719542de43b18c5e15b21d3c2ab10fe37246d9413f81760754193832d027d0e966b2854f1ae50e5623c865f02b5047618f8503064e0b0c08e439384ae01421c6c2631ad90e2e0548cac8713148469d437984b6037a1b7c0a719110d4e0528b8486a3029c645434f83a60592027c5bb009e16e21a3c7410336058c42f8160807700ec0b6430d912200b2180c30105c1080e10181d30619039e29881ed01cd0cde2de85b705360cda1a2c641046e16f21a1c51d1c5d0ca60548c8e862f003c66143158dce1564361417584de05d2189c0a919550c4616b825685f31e4c17c846e861f08f43c4430b8a9a34ea099c6d7092204ca17cc2a30ded0bde1e588bf06cd0bd62a6865c85e70a541a142f1877e0e5432942ef815231ea176c0a9194d0bae0548ca885d312bc15742db81520b6a173c0a518b50b960078bee85b7029462e42d581522fba169c0a717d104ae36986ed02550b460528c54859f12441ce42cd83c21e1a164c4691bc50b1e38b873902890b160528c60807b07b401e42ad814a3332154c181030a0a440da42a783da1e4a152c2390f110a2e155854b1b5d0a26636800717610a1600482668503003c0048b8e84cf003c5c84265857a06fa123c0071769017602e8061097a398a04bc42b012d091602e868900c908fe14d834280c70ec4031877c844f15dc2d3420d8c86152c2ab406389a2018c27f83d4841317cc100cdc907f907f6181802c83f30bec03941d7802a1ca20e5c2db1cc5072631882dd03fd064e1ce88e908b5064600f826f0d6a060a0bcc015030505d60cf818282d328cc0038a7680c7134403183eb07a9057615181be82b711e41c9414d84ea01220a5c0af0461052625684b50735051e11d85f2828b0d341dd8761073904ee15e8066826f005c1bc8364826b0aec3304133858218fa095c1210439049e23b854f1bb904860b782a302b5047e0eb8106823b125c013410b8a2616a207ec199027503b617e87c080970f9402540eb875a236a074c1eb0bed028e051838c81cf19f434240d38a2e0b4a065c01b089903262ca80ea818f0dfc46e40bb83aa1f8205ac589080902ce15d87d4807b007c01e402f814e00ba02dc2e500b5026601080c8812f148439740958a32223a049c5210f8d01e6180863280ef12ec17740758b2a1cb2035c01f0e09019e2ca872080a307540b2404f85ce013625b821e80970f9c19d4049814e08c201ec51f04fa0612017c58f04f208c2015c5890b7500a61d4833b07ce0e62013c4fb029e054418f84270056024c3c0814f02a2109c0158093005e009c07f80fd007a00a425f8823009219cc1a7404989f60c7c2f182e0807b18441a74029884e00bc01380fd01fe053c0a880290056024c1748067103100a60a78151084e01ac017802701fa054c07f87ef051a11540aa87a90cf201242a88145009601343f482c70052127c24e849b1056207c410855f007a209a014c79b0aa2053c0a2815109e217d4014882a809b05440aa814f0f52051402684f107ba0f8c40f8563104d01360a78151009d012e0358427005e009c07e814f02a6054407f87ef051a05543d486790092051402687e90096013e24f849d1056159440f404b884e05440a7802f004e03fc0a2806b0cf203f40aa87a902a61fbc146804d0fd200ac04984550092154427d832d06620c7c025882b005214ac4758561104e0804154809502f2149440882c5044e0b8440b862d02ba145428f81b0809b0b1c0fc810a809701ac213802f004e03f40a7815302a203fc3f7828d08aa05543d48679009215440a282cb0bea042c3cc820103f21d2c41387e907ba)) (q (ReplayFast.packedGroup 6 0xfc0548215065a053c1938503063e054c13f80df01b6006403d802711e20b0c19e859106660db203dc403067901c6523800514d901b6223803e80d7085401f814f02a202a4088848d065a000c00f8013013213ec286803907a20c7c0a9833d080e100c06f827f0d220462029c32d02aa0544193850d0a060cec19e877108460e4c1dc403f807e0cb40aa8151064e0cc418f8a9900a61dc4005875280a700fc54c800f15a900fe03d801300a600fc038806d068201ac0438a3500122a140aa815101f5021e11e80b080d70854284850d0a0601ac28b83851ba901ee0298071042a142419683270a06000c052842904ae2a8c20c823d01f22b02035ce2f0239014e0388b56807f01b41a08215036e00fc1a084fb02aa053c286850f07a900fe28180710a1210a401f805315321bc42784053842a01b41a081b7007e146c0a9814f0a1213ec22180df0252029408e805300d60e641ce85150c6a01ec0df4053842a01b41a08153029e142427d844301be04a40db801f02aa020428180710852029412d8495004e0a8c10e86e90dda360c6f08087067a0da407f8053159211e459640538682014c37e84e714ed00fe10a806d068206dc00f815502a6053c28484fb0886037c094850300e210a4052825b0a1a02dc01382a3043a0e7437686e71bc21b2419e83850aa600fc0c38171037a070c59a80cf01ff2d845628b2b085e1962067c0cf150a1bf457040b7842a01b41a08153029e142427d844301be04a4052825b036e01c42818469092a0e6405b82a3038206fc0b884c900f502de0aa81511c2e0cb41938331063e087437685c71bc2021c55c875302022a62043c40107fe10bc5b08419155101c60368341042a142427d814f02a6021c05282c9010e02940a78151021e0b040a78151010e029405b811108d2043c15180130032234403684fb0a06124c19683310d3206cc28483410a1a0e142c1831f0a2a0d6c0f88071073206f4461807b067a37cc0b140b7810e160c052814f02a6036c06e85e70a29021e0368215023a02dc0a9814f010e037c2158177036238b42ed858502aa03fc0208b3506961af438983391b4237642dd8401046e11a4260821a81ff38b428b83410a12143407f83850d760cf20d8ce2d0a2e05540a9836900820d620bbc0b7042a01b41a0850909f6143400f8176810f02dc10a806d0682142427d850d04fa021c0bbc019002608641ea838502330d64038c331063e07c40384087816e09f4196815502a20cc40a98087007e01041c181b10ee21332043c0b7042a01b41a0850902aa053c2868219070a0464262808703c20eec13e825b068213ec28683cf06760e5c01382a3043a1ba41bc8af48233085405b8219016e09f4198850900da0d04286838509f60c7c0f883d500e20d6403640b7842a04742c2806d0682142427d8155029e054c22181b701be007c05b811902ee05f4460807f05e20d541acca4706d6001c54e43558a1a0d0427d83d500e10b2609488d480e301c453e42198a2e02da0dbc50909f60cb40a7831f02a6110c13f80de8233146c71640ff89de2902036c21500da03fc052811d1632046408dc51d1c59046658c852701fe02940368215065a053c18f8153023209fc06f8aa3023210ac10a8001065a05540a78331063e054c32d80b706aa0d6428c833d010206cc20b81f107fa1ce42e4811b04360a8c0e0411b846e08e40b180071471046610a8521016d03fe0a781530eee2a4408d8777152201b42938215029e054c12d81290232037421585e701fe02da094c50909f60cb40a7831f02a6110c13f801f01b9046e25384e28233004c27140ff829e05440878119022102de716811c80db01b454880b702aa05440a9865b146a03ee3b884c2816f05540a980b7150902e61ba833c816f196c0048a3480db01b405b823d0cae2c7205bc0a50a4e142427d8155029e14340a980b1163a008406d80dd04b610ac10c86ed1bc2100423481290cb629c40028a4a816302940a781510832043c08882a3059101b610a8327065a095c28185090852149c0a8815300da2b1411e8419108602c4402406d8a4e05540a880fb047208f456e8b1d00da046c3b88a7080db08f411c8add0a061424214821502a2054c03680b70fe901b6193832d04ae140c284842909f605540a781510662054c05c87a70fde0cfc19e81630972059407f87f9092a0e5c45f87f300da2a0207fc52102a605440a787ef004203fc33183f9036e1f143fb40fb842a0c9c19682570a061424214815502a603e420c8b1d0cb6001c52540f9829e0544421889501f603e46f1452796222a640a981550a4d047627d811c8a4f196c278c007148113be0038a9889d72bfc54a823d165513a60038a3e89cf2c641df8b2689cb2a44271c00714790de60a781531b0635e41a6816f08560de2266caa3001629b2264c32d064e029c6dc42f18a121434711851b070902b653b8a95152202b4178407b864e0cc403d44c582aa053c46944c3800a294a1adc4fb0a1a0d6c1ea436d873a13ec286831f0a2a18dc170851d07a901c60aa814f1caa0db43e580710f750db60aa814f06d913061518026897f082c0d944bd8b121cea25cc37706ea06ca25bc4b5085112be0cb824902c50fd6409825c839712e40e5402b849a00aa0d2c1a507ea011a256c1630c360592255c183040a) (ReplayFast.packedGroup 6 0x16439a429185220a5c0a5414984860f146eb88790486052422e83cd879a0232090c26302410f4e0538d148797001c5d743c3800e2e721d9c00f19090e5e004800d16dd0a4e14e8292872b0e546a8847d1a910e5623c847b1a99088e11d822286f300245cb436384c636d436a4359873e0e521a5c3e90a810a1e240808c81eb0a1c11a40e5804203d407242e98c3a0ba42fa43478046148409bc79f06ee0c5409b8362862b012c36f430d83a20d62180c419062907de2a781f681f30f2c07c429b85360592116c0ab04590bc6010834a85bf02ac20e403f870e00fa0d0c01b0341072625881c8816f029c05b429b82c20cfc19d812f061a15ba13fc3970675094e00081fb8a3207ea120c23d047234ba0e7c37d07660cea0d9c4d90601063e31e84d30c710636243839c80f309fc0c7818c805b161432a82f10b6e0a6c03c82df039e01cc15c863903820c1c01640918ad20fbc1bc40798b0a145432a85690b0a16dc29780910c7a18e42ea807881230af417885850caa16dc16b829b04a60d1c2c286550b6e15a41f7809102c101e603c82408277134424183c3011904a61c0833d08c2010208ec10f07520eac094811d0739014e02981b30275081e15d877f040e06fa043c3ad1c96021a1e8c001026e0d921e7c58d082903b623780ed0f2508b615d822c872f01b4186882e816306b41c180b0872714641ba854108be02e20fdc37503f5038e32a833b068e038c2b3418f8312063c63e437b81be0384052814284ff2e4c13f8b8686f3084c204434d878e00741b88360866b0ea404642f18b0a0f4a075c423086102160758179078a0212143c4ab030a2244178420f8a2616ea0fdc36506c6083c09b41838a9e07ea0c0c42f0d6e0d3435c859f0669010e2968451050e1294021417b8a26060c0b1818102f605821b6c4cf09310066057801886d30bc40b24367849200b21aece0f0e4e0d22119c59304650d6e00f817e833f067c42341b185ae06c21acc1cd102a01ca1aac20506560c740a9413789ae040a04ac1370de2131c04a8457096a135c107808c85f70bec0b281630522053a1a5c43f07920d8218ac23d062a17ca061c3830186088219cc3b70dc508ce15e81dd846608d414781c1037e165c016417d814e09c415a822c82f705ec0be81dc82ab14843e740938a0e024c1f2815481af035c08b4333877e1f220c9c7b50b490326064819304d90cc611680cd037d0afe13a8684840f02ac11988df005904d62c982bf036604d2050c20701410cb614880728123084c048432785ba01ca00cc01909790b6616c831f857201ca186c2130a7a1db2143c2870bfd0c2626a81428543119c150825485e30b5c17e807283bb0c0c0ee40d5810a23c406a8086859f107c04642c981aa0e6a141c3af021d06de21181b680fb01f40e0868105850636634818d18e509fe0c58b8884fb0edc19f4257999e08f46294219801e319a0cfc4e1061200f41704071885e1ba43768d831bc201c20cec19d033e01ca107c3e506f60cea0fec457088507ee23b8d9083f307e420840838002020a00cc019089d07e600c82ce83bb006418641938032064a0ebc019088106de00c844c836700640fe41b1803207e20d7c019095905ce00c817282f300642124177803221da0b8c019106902ee00c80ba82d300644704155803221d20a9c0190c4d054600c87e2829f006430d41298032202a076c01901d9047600c8802823300643f0411180320d9a087c019100100b600c802c820700640fd40898032022207fc0190205035600c80d4819b0064066408d80320232039c01900e503ee1b883a9067503e600c801d06c211141ce40e3841e1db206ec3cb0109030e0bc80c303ad033e2e6863e816f09e473040b182c2058c19d833d0ac615142a4851708be16cc14d8254815b077410981608133027c141835c80f71b441fd40718d561d0a036c1d502c101ae2c982bd0469014e15e8074807f15341d240198032001c55140198032004c523401995560062013ce0902dd006600c815502a200fc52e8771004e2b4201fc01900162a32013c00f1519006600c80131bfe00fa00cc03f0132139401f80a9042a0cb40a7831f02a6006400984a701ba10ec110827e803300fc054805301320854284832d029e143418f8153070a00640138403080e037c06e801f0d2209fa013c027042a0c9c01f80a9065a0064211825700a6142404c850d070a0c7c03582c30b22145429b8163016d01ae0a781510221006601f80a9042a053c0a88327063e006401384130b220444161401980d611a410a803f065e142404c850d00a60e1400c8169065a053c193831f02a601b413f833f01be0e7c215840b00e20b0c24585150c6214dc29a84a90b6e01ec0b180b080e30e7c23480f7091a01ec27480ac80d700640368472803300fc0548215065a05540a7831f02a6006406e80db0876143c13f4053807e02a410a814f02a601c403584a700a602de05b8a35001e28e205bc009000e2a12058c331065a06bc193825302a2054c5768a9515a628fc275818901c501ee1df86531b1e0e3a035c07100d601b401f80990152085427d832d029e1434281831f02a609fc21d858d082a037424c801900260f44060811880e300fc054814f02a601ec21d80dd002601c2043c3ad067501c60a881551c2e01c203dc06b00da)))) (q (q (ReplayFast.packedGroup 6 0x2c64940e1801a0b9206cc3b701c5011e06c8ccc8023004407083d7199a011c075817519d5038607880e101d600446758047199a05b40bac00f02ea153c63341758a2231241ae8c5882db047c666800f02ea3192078c4470021038600880eb030203c407080c319d60f847098d7f1b061a1c0b6834903c506060c3801081e3038400880c301d633ac07881d7199a003c0bacc5d088a319a078c0110036030c00183f701e2003c16d40e181c200420a3c2930369047e01180cb03da04dc154831d064a082c15f82c3037103ae0088873008e333400883ed003e33ac0c480eb1c5a0cdc08f854d028e33c467f81530476313c67283bf07de37f40c0870f0e2611ac13085591b42168c10d82cb05d1047e67583b1031238b40a983370476384c6c1844f02ea1e24006825b030a12ac0f58073023e300c5ec83ef1801054e06583db03da09bc13d815283c700245c041899bea337a0a3ccf70a2a051c0c44047808e333202bc3b700ad061e06180f081eb007c05380f4821b1b8428840eb8186113a070c02303f5025e0c180970f19016602c8ddc818f003c1684011802233ac06380e11999016620b8d9d067d01160bc85b6802301640228011021a031c054858d065e10ec210841f082a03ac24c416d80122e82086c01108460cba075c4d305b9031e7178010808b01140088ceb1c5e031c070c07b043103660078c60818f011467580111c5e0fdc66984750a9e1a6417a401d803a07ea022c011008a031c2184045808a331a063c58d0d21026e6ec86ef068901662188cc6808b163428a4011802232fc0078c548023101404d8011041233ac1f08047008a11dc02c407b83ee1b1409340599b62376402c842f00f61b72023c137089d01163388ce88023082404d8011008a011c67584411c2610dc6bc85c906d6098c0b6818b18be1a4c67c40478412002473d804680b3003c62c4047801e2e12022c09b041200446758045008e33d46768cd90a9e0362023c09b0412004412b4045886202bc075401199d6078c086801119ea33cc66c854f04450046675801107060382008c21907d21a3c07086e3018e0dac131816d030e151c1508255008a011c18d832300220164161816f03c206e2086cceb021a33d466c854f05490386203854f01c22e7c5d48b8504c60c3a070c54f01c2098c1b54337801e318a0f1c1e30861082604d8ceb19a608242a783370886330a19bc13701e10bd666786a918a509de46c8dcd07261c62104c09b19a633ac2a78cc70412078c6608263087a331c12bc0a901d7108c22480eb066e0db2104ccc719d6026c669854f03c63304131843d198e108c37880f18786314a04dc257076203c412b8ceb1c5a026c12b80f11c5a14542c981470312062c22b8363089906260068c04813737d404d818903160d8c1b5418999ee09dc66d409b99f233f404d8ce0826f005c09b40f184ae03c41d84147876e0d92078c25719d6109407883391c5a062437884171bea0bd4104854d081636840a3867119ad08266718cdd085e082217acce719fa10bc17a4339812a06267168df5031200245d28277173d062667e8ba919c215340c440f187ee38b46fa844f07060ce4228845706c6061c0784457801a3022228c3390899113e0048ba6889b00345ff442599d60fb40048ba3084a33bc7168cf3081636846fa814719b110961c18229001a300a12bccd104ae0fb46638cc91c5a333c6fa84251981095e6688ceb07da331c6fa8cc104c6095c661842f1bea33047168ccf0ab6314a12bcdf51982098c2268ccb0a9a1e247168256889b02545ce8375045200145fd444598b2153c221c42f0d4911062a78218887b10f466742a584c60a9462e443d861e314a218c00f18b9082611d820884ef098c13b840a884b0c04629440599a20ec60078c648137098c2a6809a86cb076c1d8846e84ef368436a41898312098c2fc40e1831217e206dc0db09b60382049c093067503d62c7827701e9025e1dd8096862b14741bb8017062903c60a880f107f10c561b28315087a040a01dc405007610763688742882700840fd41b7836e37fa208c1b71c21052e0a582fb00cd102e2a68db086fb0e041be41d797560024668404188c2117402041398b220ee4211841f03ae1caa040c1390101101e0048bac86d7003c62b416b86d6380c0b542f383aa06fa14dc1d505350b762f482f30be1013616e804c879b0aac10d43c5878a0f32201c4f309ea10a2171c2c907310a1e143839a859f12d4167420f8a26083c17185b683bb165405781dc87fb107c143407780ee0ff410f43b5992232643218c9485c70b8c10f43118846161c207429182ca1ebc1884151802601120a7c59503ba0a4415882b5029e054219bc587066e12ec3844319876a0cea0d9c72b03660c621bec37d011905ce38481730e390cd61d5833482770e6409d839a87fb0b8c0b243fb893611fa16bc419047a1a32146c00b001a00145c34231846a0b5c1184287890a0a1a0cac00b1821021e0ca819700e502161d6808711e20cfc72c80850851022e146808a87f30cf425b833a816f13dc27983b9043e121c31f402f805e02dc12482b500e504ae131812a87df10bc32943a58a9a30b201fc03f074a152c6b443e98a9e10da1f2c00916e10f560078bea806f0efc01b42c7885e0b1a07ac0f504610c9e17e832680b3) (q (ReplayFast.packedGroup 6 0x85403c8246812b00241c3821500f20b241334079812a01e400b8b3318c2080c0058c06812b01e458b804681270e840fb408182d2070203cc08100f2352a040c079062a359c08182c900f2024c04a80c50102362418a8377067a105c07b8027074e0b8a07bcd231a3e0e9c02b8d24818b0c54081809506ee01e404981af067a105c16080c5064a00fc028812f0121031603c809301ee0ddc08181af026e0cf420b82c1098e12d428980171a42080c06280bb0592023c36c849503660d82160c027007e08a46b38027074e0b920d7c07906ee024c19e8417058201e4049810306ee0cf420b832f035d031604a84c7093e13b41018377067a12d400b841b0772012c1f88361018a196a0d7c377067a105c09b8513098e005c21b865d1bba1724215846906c21b6426e863f05460ae46e3821b1a4608dc3bd81ae865f009c160cddd08f635a2081c079071204da067cc330016329204ecc2f00163282049c0790592358a03cc09300f2027409c83df06b2009c05d8d14813b0d1c69b409380f211e41bb80f7002e027418a8137067a04e42638513082e15341cf83ff0e621ccc39c87d70d0e17241c783bb06c210ac3f380cf039e024a067c03f1ae2098c0678db2813b0d1c23c8377002e0cf409c84c7082e0cbc1cf83ff039e1ccc343838f07760d84049c43f020501e616480791a9d02061bb833d067612d400b80bb04060ee41e3834d013a020203cc2c900f20ddc049831505820d1419b42c185920ddc04983151a7e0ce41604079868e0ddc164807906760e7c1d18d6e80f30b2403c8d3e86b315346a943578016305a1a4c5c907d50d1669f83dd06730e3469f43378a9a35aa197c54d1a810c960918d20864735042a58d44863b002c5ee43199856002c64e42f7981e002c63c42f59866152c61542ed874a30aa175cc6f17650ba6290813705010b960068c32819f0a8c06742e3801e329216ec23907990b6e165800705af002c5bb42d186e20c62166c2cd1716002463542cd801e0f2a165cbf3000a2e5a13bc27717cd0b260548776858317e43a68788854b0a943888b82854b00240038c4a851b1a745b7800b17150a1e002800717f109fe5dd8005182d09ee13d8b7b00162e6213dc005000e2fda13bc0051711095e0b184bf02c902460ea827f012201b2091c54f1a65019e229807304960ac403340b3857602cc23881228483107c143422f85c60cea10cc51904ed081e1d4833e80ef12ec03b408b88aa022a0a7c0af029d07661d5833e81eb147c07a402782ae009a06cc2df040e0c0c3bf405780ae075c0138d2080af009c63a81d900ae01e4013815908f208ec10c81370a26036202bc02718ea009c03c81d9055a015c156822f0b1634c2117c4790476086406cc4790a4a078c69680d904520edc697824107020cfc20c82d70852378c3208e59054618f210cc007176d015e0ec807900ae127421787310cb1076601383d280f3009c69340579a36009e0138d8b015200240078057004e04f46c48b9080af01e40ac8219004e11e4007800d00122e5c5f9805900ae00b20c2c47900b1015e0ed805682b3011c0008b32827b003c18941318016307a08bc54d1799034e0ec81a301a5035e2a68d5c80f3362c013406f80122efa016c54d1961009e0168047014a00b4023800f0012009c58b8b7e804f009c0eb802d008e01bc10487870f62078458b8009001e059c03c87d3172901be004800d162e2dda013c25703ae00b40238117004e003c03780d7018232b2037c00f04f6035c03740278012009c09882a5162e1ec4060822f179d04c60ac81310309009e004800d004e0efc09e80c10006004c5bd413d8ede04c6707828c804f00343088a6314c21e1c06081e118620564131842f027a0f8c2008027077a0f0422583fa822f0024007802d008e2c5c2098b8c80df0b341df826302de01bc36981310e4e0b0408b8469071e0e7c00486e317210a960608009162e2f1a146c2630da60b340b7427b9936035e160848f01ae1d7212bc02d008e095c004800f162e2e2a12bc02d026a011a12ac4cb07dd035e06b8002831700245de402d84ae075c104802d0542003c0c583130012003c006847904aa1c9465b8b97196238bc0e7882d17e609861db81db0ad5062e007836e805b003c00681d704ae0984104827b005a0bb416a832903160d0c1c582630bf20be4146402d8cde062c23c800f19260d0c65b815904c60d8c1ff85f9196a105c2a6802d196109ee007836f04ad098612b81d704c209ec150c00f18990a4e03885f284f7003c104827b06250a362a682ea84f70efc00784791bfa030465b426184ae094c38a42578012003c6f68b9682431a3c2e4812084ab10bc0ac86588477153402c422f8a9a1d12115c00f1731056639c85c90e6235e43af81590be5088e31c84b106ad08660eb8209801e327a0ecc517116504e626386eb082e0d62044c591091608ac1ce81390756103c044833c83af075c0a4816d03af061c0f1403383b201cc0b48032827700940eb40f181e204ea0f1cc0b001631d20ebc28d16d6001c5f241458a223784707842f0289062628c82f6830f00340078bf2825704ac7078de1030b10741f14139875212d41d6848b027104ee19a813a830305b40bac00d07a905ce2f2822e82db21e41d782c9048503c61e4818c81d705cc18840e3984a) (ReplayFast.packedGroup 6 0x145f740f1980e00e45ee40eb875a043a073c6cf0e020e6206dc0471799035e0e68e4702c10336285840909da13fc0ff8772818736245bc408185b20202060c58b057219ac059c2230c7d02861a482c6812f13d40c640958b1613cc24386690e5501be037854d0a9e357a03ac1cd034e1d6a037cd570a96356a033c5170241018e1648074808b13d40224061895e019a02cc0ab016501560ab8054800303f400040578036341201ec03d0001012e1c380788037006c00040438086015c6934043800234240348d1b00ae010c024c1d7008200ca021c0430e3e01bc0f14043808631d4690800b02ee302a021c1230e3e005c09c862519990106075822b046500ce03c871e8027004c02084b6805b05a402140238a9e018a000c00100d2008c1a38d1a80471c7c000c0010092008c0168e7b000100b614282a5000203d4016804b00120034019800917a6002412a8bc2809700b4004800d06820164025814516f500b604a800080471c5401181fb005900ce01f806116ed00b6011852100020afc05380c104ea079c06d8155068e051a000c00100d20a8401980c30142003c0008187005a073c04b402d819a00b464f40cd8e8a327a03fc07f1875028600083410096061a04bc3b703b603da031c3bf021a3a446c84059808e2ddc0318bcc8067003c1bc40018002346c019805900df05dc03c405980021c7a019c1e300031c54000803300f20004037403382ee0d1c1cb400180b2028400080790012003401980970a9e2df40308bd080672f0403080328143016400080090aa201e401f8097178501662908137001a002402c407f8a96311202cc17716ed011e2a58bd4806b01e40c540018002011c08180018002346c1a3871e800301fc06680c30142000402c81cf006a0034007826117d5016606b85110e4e378400783e700b20ca2066c07f00021bfa050c181000321cc02a852105d2000407d811101e20dcc1e8407f80fe389407c407f9c4a088437f407d800e2dca023c3b31a1900f634d801b81ce006a019c00d00122dca00dc6cb003604f401b401b806607b400d8793007a011c038c1751a3500ce03e8033003602840f687931a3600341f2403380fa006c01980a103da01a43c98e21072d00ce03e81ed00be0ae401982a300e21a9c12d811e80e307b4034879300be0a8c03f800d001201c46d58b7880ff07b402f82b9006604ec0a985130d02068432a84270b720334236401b807a006c6b0803d008f01a40078cb680371b2c03e81ed0f0e006c68d807f008e053406bc0d71ab10536288800f0e4e378402cc0cb1919006e03e81ed1c42017c15c82a30f0e1a0400d806900fe011c0a6819d02fe096c08f8d4b08f20d6402c414d801219c409ac1171785047e038821c821301a468d40cb82b611e4363407d81ce01f401b813d0d9501f603e85210d96006c1a3825303da032c08f82a90422082c28781090371040e1a382cc80fb1b2c053807d0e2a04d203ec07d029a040c1ca8d4b07be0162081c14d02d611ec081814d02d604d403e8c9f08f60b74376803d1bc210042178d6682d7052409a414d826a01f4365814d00f60294680414d801e0b9a03ec7630d96021403e4149801e32e203ec14900f901d603a8d10806f00dc68c413b853e0a542364135806e346a090c5050c0e0dfc1a5410188b609b2066c297036a033412c8213081903e6110828881d7164c24840c1857602ac13a82bf02aa07ac1984095857a10b2046c0a9036501d604a8d1c80d70ddc37580fb01f101260578595029a09d403a82df046210d4024841104b101a601b8057815237b438f40438846161c07581d9067a081c28a8485011a118c1074037806e010c10a83d2808734540358d211a4e00dc1568479008631441df81f71bfa048c69880c110e634ac02b8d08808701ac6908d27006e010c698803d1a1207dc09180570481010e69082ad18ea10bc32c87311b0635e43eb80691a121d0c1318293000e1d7c2ad816f0b9607d402140699a4219643998ae700d211e40f681c1054608ec08082a71a5901ae035822f075e078a035cc75029206ba01bcd27024204ec6908d8d18a200dc698827900d6060a01bc42f006e0fbc6998713026a376432c8ccc8277362c6f68bb702da04ea090c1d71a4e362c6908c511bda2edc0908ccd08f200143928c0b00c234b2090cded176e34841df8d15138a34240908d3103061e1c2c581e10d2205ac69541839a420efc0c18d3282430fbc09087168143017c0f682b9042e00ca041c615013501fe0a4800103da06f4190868100fe077c1aa80d106b501f600081ed00be0c8403f808302120bfc03e4061876e08a40ed879301420182022c5830c060112025c3af04860e6c025887084830304695422b80ae34aa0fbc185055906ce21d83ce831b0f140c641af8016302a0b4c3ad0e1104be23d86a8818b0eb40e78241067d025e0048055012a0d0c6d88dd9070e085403c800f012e2e6a02ac0c5004e01542a7812f001e32f2097c54d0a9e00241318027070e085403c8bd105f200345be405580aa0024097405580aa0312097c387042a01e411540c580120e1c10a8079018a008c38d41038a9e0162062c0c503f600341c3821500f22ddc08b8229076e076c1b880f7806a15aa062c00f012a0e1c10a80790006016423c8352812b0b2404a8c71070e))) (q (q (ReplayFast.packedGroup 6 0xe465a80eb007232c404883f7021e04640e183a9073e00e40e2809d00ea00ec65c808b013203ac0878013196e025407e408b823207340e8810f0756025c0458080813b00e4165409181d600e4658810f073e04640e181c5007232ac01c8089197101661d482cf01f901360268059007202746468039003202bc0488c90815f153401c8185162e316204ec04d00b2027400c8039015e024465840af807215340c28745011b0b146c58c4c809b00e40268beb00720064646808d027e3242046c039191e0064642854d1b5211a40468749192d0136026809d8072327a045c0ef015d013602c801900ea0134045809183aa014405880910f5e1d5a045c0391961013601c854d08161d1421b8da1009a1a3c6d484690e0632dc0468caa80eb00e4035c0191911016601c8059019200e4037803917e601ac01c8019000a04fc5ca406b8a9a06143a2800501ed0166035801900b101ae0ea8039006200e40648039193e00e42a68745172e0014026cbd705aa362a01cc203007200640b380b3009a07540de81bf00d607a4134818903921402026c09d0166013401c801900ea039c023406b837a06fc17e81f1040a1d6a026c08b016600e40878119073e070c026800b00d60d0c61c83011885013601c80b30592005c02640478592011c10c40b38016310405d801901163074612812b188600e408783ab02320e7c0e1806b039a074404a80c1066a01cc07982db015f06a41be815081170274061803901d6043c08c8089073e070c005806b988a071461d40398406027c045803900160064613804b026100e6045806b003204fc0058c37187a15343a2818517be00e460440ab851a002c03c8c188117006409f80ab00d6002c00380c318761064093823d0a9a1aa4205830f1b4a06140c9846b0ae615dc12f85a70c920abc37d895d025a022c09280be815701ac00c828d0016306c09f8359030a2c5c5ff406b840601ac04fc00b185901ae101806a813b002c620406b80d60b24071406b803204fc035854d011f002c61d406b8e8a1a6c18e4023962e008a033c0190016307202cc291037d013600c828c808f019c1ba83f880571cfc195875904ad006600c802b057a0bca018c09d17e100ae00c82bd08e200ac05a8e210606035c19688d6805700642c98471057a02cc018802b05c207940c7402b803200ac6fa4031860e3882015c2bd0b2611c41328e21016603041b38172803302ec00c8031014e04041268589097a125c15a82b100e6109c304804d005500c600c8031049a1624028849f017205940e8804f00e601ac15a827304b900c600c824d0b1201440b3816502c6095c14f804e803302ec73d8018805f30d40058caa80330164018847102ce04640e68019015e01cc05380f502f9006600c820300fe0014023809c8033006408e8167005e0c6c2cb8815060a095c04f85ed01fe029c072402f83c204641b387ed02c5006608c81cd08e200640e082b500e609240b182fb053a046408e80a71b1600bc06f830909be0e7202cc20308e20164472877f039a0c140398367094608b2018c0d904060064018811102ca00fc047824b005202ac086402f839a0744053802f0006363401081430216037a086c0ad021a06145c78bc5025e2f22088c0190062023c0e880290156044401f80ad800e00140568bec82230064018808f03a200a4055810d026a06145c7800b16e504366758bad174a024c5b4410b88b207f419e40ff8a461454112819101fe037c232833c81570aec055811481eb092c05781cd087201cc15a8271046a042c38081a30675036600c8203019f03d45e540c9971a00145f5409f902608fa035c4fd08be087c4714017802e03ec1bb806b0dd60fe40948461034a027a061c00b186902e6124877a815f09240d58162803b146400e837501721c341fc84030db20d7a056c18517c501be0378bec80fb002c03e409d801600145ca408f9cb2124a037c005171d00c6201808f067d00a63d987b7067d00662ca80d900a60062011c00b000e2dc200cc023029608dc00c8031059202b406182c90052165405781f9082e01bc04e8110818732540058c26813b1d442ac800b0b4e30a43218c228047014c011814b046e006401880ad013a030a014c595015e00a40fc409d8b2a02bc0fc84170139030e631800b18110276680820d19f5008e0298595015e07e40118029819200a41fe4023803200c405680cf026e1654057809d0a9e008c5fa8cb307421f42011c00b00462f7c00380c2819f02b40a582370062043465c80af019e02b40058c3f0a9a04846c4874517c102b60a580190b2a075428a829b00da142c056853309d904362ca80af03f2105c106811f0632165405781f9082e0434658411f8b2a02bc0fc8417001604e461582f5023d04e62ca80af03f2105c005854f021a04e46c4874517b504e60058751000e15643fd8b74826f32ec0058c468263002c0038b788243002c1438b7c820307340d3826a8063165401882bb08e21dd416f84a101ae0c0c0394031815e052c12582490202074c0f980030ee200c41088073048a0ad40f784a0823f0fcc3a8410189660402086c6430219044664a8c8d19220ed4086c2270815040e1788178817b0f3405e887e81fb0cfc19e83810669026e23d809a81a706b4069884c81f304c464640f7970a00e45bf40f5800e) (ReplayFast.packedGroup 6 0xe2c18002802b00541e6403384fa0edc23781db03960192017c00b17f90006101800104060b6a011c7271bc200ca00fc01f005d000e00180228067000c065402d80060612014c0031b5d00960018db0802b000c6d6400585ee31e400782031a05000e014854f002a000c0128005007a03b40ea8c450f5e114c03a803e804b00e40018025000e09dc0168039002a03b402c402d80060024014854f00720054012827f01da342a014c003006600ec01680391a06080c014402d807a080c01d802d000500fe2298073037500ee07580148073000c0048013002a010c01c80dd0026042201cc0450082004c091402d800a30b200fc02500590056024803f007a011c00a8039003e00ea024c03f007a011c01c819703da09bc236403f807e020400a4047807e0c8c01e80030406001403f403f8026075c00a40338012000a014c005181d005600a80290066000c0f98046802b00cc00a805108a600a401f8003032e01d43de8047800a0bb2014c03f006600a402381bd037e041c17e808702c1011e019854d0006074c0028c3a805300cc1018003002a15340144033802a000c01e8009009d005601f8013004e005401980270083004c6378002802b004c013805300820422001c04700060054024805d0a9634f4009806e80bb012400a806d008e020c69c4049800601b4023854f0a9a020c6a14047802a00f402381d50eaa0172023c015000600fa00ac015040601da00ac015010601240238b888093011c00a808300f9011e0338083002a000c024854b008d005600a80030036017c0428001833208040b18001051e07b4236405f88a607540de81bf0e8e017c193819702be093c066405f83aa13e43b9401580c2020c001807700da0c8c0428199002a1d941008e750002017c07482c2810b000c06d406d817601da030c083000607740a782b500ee018403683228107004c03bc1d7000601be19280030412153c0a4405d80062f0c2a78bd48007020c01e80830072065c036800301061dd401c40038106000c00a82d7172d000e041800300b900e622980768007114c08c810f0752000c03780a3007200ec16c8170807721cc08e831b032e1a5c0bd816302660a3c14c80df06f6067c01d403988a600e40f6850f032e03440bf406f833201bc100816303da0a3c353408380ba01ac040c2830cd901f60058b6c80d7004c0eb406781aa0314042405d80ba01ac033407780ea05c2035c05d00d601bc03b819700da04d203bc05d00d601bc229807500ee06ec09a407788a601ce0f5870b00e501d6159831e80df0804101800080d70174035845303da017c0de81d5007204d435381b10ef501ae02e8067802602ec028405d80ba00f402cc0591a11017601381090592010403c8bb680b7002c6064059804e0072028c30b1a8100ce2a680331a25013e683854d1a050126609800b18fd011e1ab8c82808b004c01381090026009c1648048806701140098027042a0e1c0198108808b004c2a78cb90a9e003c699403b89e6121c3954031840630340058c76805f2db40058b88805b001c13b402b85060062014c005182500760ab803d038d00660068c14802f01a4009c2030176005c0098019008e011200cc01d002e00bc009802b002e00646498c891956028465b401d805e007465840238556026a00ec045002e004c01d81d1003a127c0398597061a070c069802f0b06006408e810f005a008c01485ed073e180c19a8031191232e46558c610a9636c42ae847b0556020c3154045859600be00b802f0026011c16d402f8016005c009802b005e019c6128c350256310a017c00b0026005c2c1802f05b600b608c81d1039a043c1d4801d061a0b6431c80b7005900be00b810f0026160c348802b0232019c61a83a902ce016c0e881cd005e01dc00e804500e60cd4018807f0a2236c46f08da1188a02f4603404781f61bac1bb8102806312240a082b7022500be08783a900ee011408c81d1039a04740178385049e0cf418680730b66165c2f6402d82f203f2015c0890059008e00e85870e12108c044805900ee12142db831108660fd200bc0bb0046327c1018019002e01e40238023006200ac2a682c9002600140678093086e2e6c08d804e805715340098437069204145fb4017804632c400b854d004600ac6478beb030a31640028b17171900ae0118017005632ac1d0854d06660614046402b80562fba023c06b0047080c00c8023008e01e403e40478046104c05d80470032008c03c801302ce195c0264047800e008c00c8079022e008c00c8079008e004c0828437009f0d2413d404d83a60d3c0f982510e7e084402e4047840600640118341015500be2c18165005e095a011c203004500be302804e8047008c05d808e8047008c01780f88047011c017800b0a9a06140118c00808f004c017800b036e3082017c02f013d00e60e88080805f002c00b802f005715340c2874501e100760d48736802f06dc009c203002600741648039002e0b2a00ec203003900860e980ed03e60b440b283910eb2011c39f401d8042004c01c801900f2059c00e8030804300e4009801900f201bc01c80130056006403c854d0042000c0c28353014a02b2015c0130592006403c80ce803b075403c82c9003a014401581608027080c01c8c930026013201dc49f037a06fc3c583688027)) (q (ReplayFast.packedGroup 4 0x80c6084007801e000c1894005800a00440018013014e001a008c00301520014009817701c2349a003c063000602a4053807905090016001800101520bbc003800502ee0652003c0a900060004053804b1772001c17740038006104c00080a5014e00640bb80790036005400880011a11006e0268020803300440008c150022000433240158022000c00080a70032003c004817700f22e22008c06b014a029c0088015005a337a00ac0110026000c05380351a1d0046053800300f2004c008828105d500460528003005a004c0088ccd0a3a0152001c00300020054002802d003500560018015000200aa00ac01500d2000c10180010cd90036101801e800700540098069003600b401180150036009c052800d00660a0c0078ca5193a11ec155828b1be200940018ca0801b003c00640038006328a006c027025600345fc82ab005200340128bf700062fd2011c0a70046003c6438283001a0b4a011c027001e01ec1a8401b8036004c0ac401b8002029462a801b07b2080c017401b8002031a00ac001014a005466a83e700260c5a00ac001002a004c0184015802a0a0c03840158002006c0168d17000a066c6468027047200546ad401b8002029c00980051a6a31dc01186ed0036059411b815d0435006e00981d300b5000605480010035) (ReplayFast.packedGroup 2 0x3000a004c02180070002000c00280131a35001e00b80048007003c002801318ea00240018b96800b001c00240018002364a003c001138900160008ded001a007468440039bda000600280030152001c0008013006d00060038003000202a417780570016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27348 : (runProg 6 (evenMask 217) (s27348,get4 s27348 0) p27348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h55 h57 h69 h74 h75 h85 h98 h114 h117 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s27348 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z4939,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1221 32),Z5854,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6937,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3080⟩,⟨⟨(R Z348 u69 69),Z5211,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1419 32),Z6158,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2326,(R (R (R Z7223 u55 55) u74 74) u119 119),Z2326,Z2326⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5396,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),Z6504,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2479 112),(R (R Z7485 u55 55) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3614⟩,⟨⟨(R Z985 u81 81),Z5685,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u98 Z1859 98),Z6733,(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2892,Z3862⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z5066,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1283,Z5879,Z1283,Z1283⟩,⟨(R u98 Z2167 98),Z7002,(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3120⟩,⟨⟨Z404,Z5258,Z404,Z404⟩,⟨(R u96 Z1458 96),(R Z6216 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2352 48),(R Z7269 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3393⟩,⟨⟨Z679,Z5513,Z679,Z679⟩,⟨(R u96 Z1647 96),Z6600,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2617 113),(R (R Z7542 u55 55) u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3660⟩,⟨⟨Z1024,Z5712,Z1024,Z1024⟩,⟨Z1934,Z6784,Z1934,Z1934⟩,Z2965,Z3882⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5116,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1327,Z6002,Z1327,Z1327⟩,⟨(R u75 Z2235 75),(R (R Z7031 u55 55) u119 119),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3158⟩,⟨⟨(R u75 Z539 75),Z5289,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u85 Z1512 85),(R (R Z6334 u55 55) u119 119),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2404 48),Z7400,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3455⟩,⟨⟨Z766,Z5564,Z766,Z766⟩,⟨Z1765,Z6656,Z1765,Z1765⟩,⟨(R Z2675 u114 114),(R (R Z7623 u55 55) u119 119),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3756⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5749,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1995,Z6858,Z1995,Z1995⟩,Z2999,Z4780⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5152,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1373,Z6069,Z1373,Z1373⟩,⟨(R u112 Z2281 112),(R (R (R Z7198 u55 55) u74 74) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3233 u55 55)⟩,⟨⟨(R u75 Z562 75),Z5353,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u96 Z1557 96),Z6394,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2437 112),Z7441,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3528⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5634,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1813 u97 97),Z6702,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2775,(R (R Z7792 u55 55) u119 119),Z2775,Z2775⟩,Z3827⟩,⟨⟨Z1148,Z5823,Z1148,Z1148⟩,⟨(R u48 Z2048 48),Z6900,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3037,Z4877⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5007,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u96 Z1236 96),Z5859,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2116,Z6943,Z2116,Z2116⟩,Z3093⟩,⟨⟨Z354,Z5229,Z354,Z354⟩,⟨(R u32 Z1430 32),(R Z6182 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2336,(R (R (R Z7244 u55 55) u74 74) u119 119),Z2336,Z2336⟩,Z3322⟩,⟨⟨Z656,Z5408,Z656,Z656⟩,⟨(R u96 Z1608 96),Z6516,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2483 112),(R (R Z7497 u55 55) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3618⟩,⟨⟨Z992,Z5695,Z992,Z992⟩,⟨Z1873,(R Z6751 u74 74),Z1873,Z1873⟩,(R u113 Z2928 113),Z3868⟩⟩,⟨⟨⟨Z158,Z5070,Z158,Z158⟩,⟨Z1293,(R (R Z5938 u55 55) u119 119),Z1293,Z1293⟩,⟨(R Z2185 u74 74),Z7008,(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R Z3130 u57 57)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z5262,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1478,(R Z6226 u74 74),Z1478,Z1478⟩,⟨(R u48 Z2363 48),(R Z7273 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3399⟩,⟨⟨Z706,Z5534,Z706,Z706⟩,⟨(R u96 Z1651 96),(R (R Z6616 u55 55) u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2646,Z7551,Z2646,Z2646⟩,Z3672⟩,⟨⟨Z1029,Z5727,Z1029,Z1029⟩,⟨(R u98 Z1951 98),Z6790,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2976,Z4751⟩⟩,⟨⟨⟨Z247,Z5127,Z247,Z247⟩,⟨Z1335,(R (R Z6016 u55 55) u119 119),Z1335,Z1335⟩,⟨(R u48 Z2249 48),(R Z7038 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3176⟩,⟨⟨(R u75 Z545 75),Z5303,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1522 32),Z6342,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2409 48),Z7405,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3488⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5574,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6670,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z2680 u114 114),Z7705,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3761⟩,⟨⟨(R Z1119 u21 21),Z5776,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2014,Z6862,Z2014,Z2014⟩,Z3018,Z4796⟩⟩,⟨⟨⟨Z300,Z5173,Z300,Z300⟩,⟨(R Z1385 u11 11),Z6080,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2295,(R Z7202 u74 74),Z2295,Z2295⟩,Z3249⟩,⟨⟨(R Z588 u11 11),Z5360,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1573 32),Z6408,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2462 48),Z7460,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3555⟩,⟨⟨Z941,Z5649,Z941,Z941⟩,⟨Z1818,Z6716,Z1818,Z1818⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7814 u55 55) u119 119),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3831⟩,⟨⟨(R u85 Z1177 85),Z5827,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2064 112),(R Z6906 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3046,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5057,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1244 96),Z5863,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2133 u97 97),Z6964,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3105⟩,⟨⟨Z366,Z5234,Z366,Z366⟩,⟨(R u96 Z1444 96),(R Z6198 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2341,(R Z7260 u74 74),Z2341,Z2341⟩,Z3331⟩,⟨⟨(R Z666 u69 69),Z5417,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1633 32),Z6574,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7515,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3644⟩,⟨⟨Z1008,Z5699,Z1008,Z1008⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6757 u74 74),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u113 Z2936 113),Z3874⟩⟩,⟨⟨⟨Z173,Z5077,Z173,Z173⟩,⟨(R Z1304 u81 81),Z5956,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u75 Z2224 75),Z7014,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3141⟩,⟨⟨(R u2 Z470 2),Z5266,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u85 Z1497 85),Z6296,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2377 112),(R (R (R Z7283 u55 55) u74 74) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3434⟩,⟨⟨Z724,Z5547,Z724,Z724⟩,⟨(R u96 Z1655 96),Z6632,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2660,(R (R Z7562 u55 55) u119 119),Z2660,Z2660⟩,Z3699⟩,⟨⟨Z1037,Z5738,Z1037,Z1037⟩,⟨Z1960,Z6797,Z1960,Z1960⟩,Z2985,Z4768⟩⟩,⟨⟨⟨Z263,Z5139,Z263,Z263⟩,⟨Z1351,Z6028,Z1351,Z1351⟩,⟨(R u48 Z2259 48),(R (R Z7091 u55 55) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3182⟩,⟨⟨(R u75 Z550 75),Z5309,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u32 Z1533 32),Z6358,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2429 112),Z7409,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3503⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5584,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1797,Z6684,Z1797,Z1797⟩,⟨Z2734,Z7717,Z2734,Z2734⟩,Z3765⟩,⟨⟨(R u85 Z1126 85),Z5787,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2025,Z6877,Z2025,Z2025⟩,Z3028,Z4824⟩⟩,⟨⟨⟨Z320,Z5186,Z320,Z320⟩,⟨(R u75 Z1398 75),Z6090,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2308,(R Z7208 u74 74),Z2308,Z2308⟩,(R Z3262 u119 119)⟩,⟨⟨(R u75 Z600 75),Z5376,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1578 32),Z6428,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2471 48),(R (R Z7470 u55 55) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3564⟩,⟨⟨Z967,Z5661,Z967,Z967⟩,⟨(R u98 Z1845 98),Z6722,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2840,(R (R Z7844 u55 55) u119 119),Z2840,Z2840⟩,Z3848⟩,⟨⟨(R Z1199 u119 119),Z5834,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2071 112),(R Z6912 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3051,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z5061,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5868,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2146,Z6983,Z2146,Z2146⟩,Z3113⟩,⟨⟨Z379,Z5247,Z379,Z379⟩,⟨(R u96 Z1451 96),(R Z6206 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2345,(R Z7264 u74 74),Z2345,Z2345⟩,Z3339⟩,⟨⟨Z671,Z5496,Z671,Z671⟩,⟨(R u96 Z1643 96),(R (R Z6586 u55 55) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2604 113),Z7532,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3652⟩,⟨⟨Z1018,Z5704,Z1018,Z1018⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6762 u74 74),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z2946,Z3878⟩⟩,⟨⟨⟨Z185,Z5097,Z185,Z185⟩,⟨Z1315,Z5974,Z1315,Z1315⟩,⟨(R u75 Z2230 75),(R (R Z7023 u55 55) u119 119),(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R Z3153 u117 117)⟩,⟨⟨Z475,Z5280,Z475,Z475⟩,⟨(R u85 Z1507 85),Z6322,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2387 112),(R (R (R Z7289 u55 55) u74 74) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3445⟩,⟨⟨(R Z746 u11 11),Z5560,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u98 Z1749 98),Z6644,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2671,Z7607,Z2671,Z2671⟩,Z3706⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5743,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1974,Z6811,Z1974,Z1974⟩,(R Z2994 u114 114),Z4773⟩⟩,⟨⟨⟨Z289,Z5144,Z289,Z289⟩,⟨(R Z1359 u74 74),Z6046,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2273 112),(R Z7193 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3207⟩,⟨⟨(R u75 Z558 75),Z5334,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1547 96),Z6384,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2433 112),Z7437,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3512⟩,⟨⟨(R u2 Z897 2),Z5601,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1808,(R (R Z6692 u55 55) u119 119),Z1808,Z1808⟩,⟨Z2750,(R (R Z7772 u55 55) u119 119),Z2750,Z2750⟩,Z3773⟩,⟨⟨(R u85 Z1130 85),Z5806,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u48 Z2039 48),Z6886,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3032,Z4854⟩⟩,⟨⟨⟨Z334,Z5192,Z334,Z334⟩,⟨(R u75 Z1402 75),(R Z6104 u74 74),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2313,(R Z7219 u74 74),Z2313,Z2313⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z621,Z5391,Z621,Z621⟩,⟨(R u32 Z1582 32),Z6440,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2475 112),Z7476,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3589⟩,⟨⟨Z972,Z5679,Z972,Z972⟩,⟨Z1854,Z6728,Z1854,Z1854⟩,Z2866,Z3858⟩,⟨⟨(R u32 Z1215 32),Z5845,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2084,(R Z6916 u74 74),Z2084,Z2084⟩,Z3074,Z4916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z4971,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨(R u96 Z1229 96),Z5855,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2110,Z6939,Z2110,Z2110⟩,Z3081⟩,⟨⟨(R Z349 u69 69),Z5217,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1420 32),(R Z6176 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2329,(R Z7226 u74 74),Z2329,Z2329⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z650,Z5404,Z650,Z650⟩,⟨(R u96 Z1603 96),Z6508,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2480 112),Z7493,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3615⟩,⟨⟨(R Z986 u81 81),Z5686,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u98 Z1860 98),Z6734,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u113 Z2921 113),Z3863⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5067,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1286,(R Z5887 u74 74),Z1286,Z1286⟩,⟨(R u98 Z2170 98),Z7004,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3121⟩,⟨⟨Z405,Z5259,Z405,Z405⟩,⟨Z1466,(R (R (R Z6218 u55 55) u74 74) u119 119),Z1466,Z1466⟩,⟨(R u48 Z2360 48),(R Z7270 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3394⟩,⟨⟨Z694,Z5524,Z694,Z694⟩,⟨(R u96 Z1648 96),Z6604,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2626 u119 119),Z7544,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3663⟩,⟨⟨Z1025,Z5720,Z1025,Z1025⟩,⟨(R Z1946 u34 34),Z6786,(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R (R Z2968 u50 50) u57 57),Z3885⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5120,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1329,Z6008,Z1329,Z1329⟩,⟨Z2236,(R (R Z7032 u55 55) u119 119),Z2236,Z2236⟩,Z3163⟩,⟨⟨(R u75 Z541 75),Z5291,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨Z1515,(R (R Z6336 u55 55) u119 119),Z1515,Z1515⟩,⟨(R u48 Z2405 48),Z7402,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3456⟩,⟨⟨Z774,Z5565,Z774,Z774⟩,⟨Z1770,(R (R Z6660 u55 55) u119 119),Z1770,Z1770⟩,⟨(R Z2676 u114 114),Z7626,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3758⟩,⟨⟨Z1095,Z5752,Z1095,Z1095⟩,⟨Z2004,(R (R Z6859 u55 55) u119 119),Z2004,Z2004⟩,Z3005,Z4781⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5160,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1375,Z6071,Z1375,Z1375⟩,⟨(R u112 Z2285 112),(R Z7199 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3234⟩,⟨⟨(R u75 Z563 75),Z5357,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u96 Z1558 96),Z6396,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2456 48),Z7456,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3531⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5635,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1814 u97 97),Z6704,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2776,(R (R Z7799 u55 55) u119 119),Z2776,Z2776⟩,Z3828⟩,⟨⟨Z1154,Z5824,Z1154,Z1154⟩,⟨(R u48 Z2050 48),(R Z6902 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3042,Z4879⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5028,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u96 Z1238 96),Z5860,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2121,(R (R Z6955 u55 55) u119 119),Z2121,Z2121⟩,Z3101⟩,⟨⟨Z356,Z5231,Z356,Z356⟩,⟨(R u32 Z1431 32),(R Z6184 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2338,(R Z7247 u74 74),Z2338,Z2338⟩,Z3324⟩,⟨⟨Z660,Z5409,Z660,Z660⟩,⟨(R u32 Z1628 32),(R (R Z6520 u55 55) u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2484 112),Z7500,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3619⟩,⟨⟨Z993,Z5696,Z993,Z993⟩,⟨Z1879,(R Z6753 u74 74),Z1879,Z1879⟩,(R u113 Z2930 113),Z3869⟩⟩,⟨⟨⟨Z159,Z5071,Z159,Z159⟩,⟨Z1299,Z5943,Z1299,Z1299⟩,⟨Z2189,Z7011,Z2189,Z2189⟩,(R Z3131 u57 57)⟩,⟨⟨(R u65 Z449 65),Z5263,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1485,(R Z6228 u74 74),Z1485,Z1485⟩,⟨(R u48 Z2364 48),(R (R (R Z7274 u55 55) u74 74) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3417⟩,⟨⟨(R Z720 u74 74),Z5537,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1652 96),Z6618,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2647,(R (R Z7553 u55 55) u119 119),Z2647,Z2647⟩,Z3675⟩,⟨⟨Z1030,Z5730,Z1030,Z1030⟩,⟨(R u98 Z1955 98),Z6791,(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z2978,Z4757⟩⟩,⟨⟨⟨(R u2 Z259 2),Z5133,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨Z1338,Z6018,Z1338,Z1338⟩,⟨(R u48 Z2253 48),(R Z7039 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3179⟩,⟨⟨(R u75 Z546 75),Z5304,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u32 Z1523 32),Z6344,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2410 48),Z7406,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3498⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5576,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6672,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2686 49),(R (R Z7708 u55 55) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3762⟩,⟨⟨Z1121,Z5779,Z1121,Z1121⟩,⟨Z2016,(R (R Z6865 u55 55) u119 119),Z2016,Z2016⟩,(R (R Z3023 u51 51) u57 57),Z4816⟩⟩,⟨⟨⟨Z308,Z5183,Z308,Z308⟩,⟨Z1388,Z6084,Z1388,Z1388⟩,⟨Z2300,(R Z7204 u74 74),Z2300,Z2300⟩,Z3250⟩,⟨⟨(R Z590 u11 11),Z5362,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1575 32),Z6416,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2466 48),(R (R Z7464 u55 55) u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3559⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5650,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z6717,Z1828,Z1828⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7823 u55 55) u119 119),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3832⟩,⟨⟨(R u85 Z1185 85),Z5829,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2065 112),(R Z6908 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3047,Z4902⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z5058,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u96 Z1245 96),Z5864,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2134 u97 97),Z6966,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3107⟩,⟨⟨Z374,Z5236,Z374,Z374⟩,⟨(R u96 Z1445 96),(R Z6200 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2342,(R (R (R Z7261 u55 55) u74 74) u119 119),Z2342,Z2342⟩,Z3333⟩,⟨⟨(R Z668 u69 69),Z5453,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1636 32),Z6580,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2512 113),Z7517,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3647⟩,⟨⟨Z1015,Z5700,Z1015,Z1015⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6758 u74 74),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u113 Z2937 113),Z3875⟩⟩,⟨⟨⟨Z174,Z5083,Z174,Z174⟩,⟨(R Z1305 u81 81),Z5958,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2227,Z7015,Z2227,Z2227⟩,Z3147⟩,⟨⟨Z471,Z5267,Z471,Z471⟩,⟨(R u85 Z1501 85),Z6300,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2378 112),(R Z7284 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3436⟩,⟨⟨Z738,Z5548,Z738,Z738⟩,⟨(R u96 Z1656 96),Z6636,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2661,(R (R Z7563 u55 55) u119 119),Z2661,Z2661⟩,Z3701⟩,⟨⟨Z1040,Z5740,Z1040,Z1040⟩,⟨(R u98 Z1962 98),Z6798,(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z2988,Z4770⟩⟩,⟨⟨⟨Z267,Z5140,Z267,Z267⟩,⟨(R Z1354 u74 74),(R Z6034 u74 74),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u48 Z2260 48),(R Z7188 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3184⟩,⟨⟨(R u75 Z551 75),Z5312,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u32 Z1534 32),Z6370,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2430 112),Z7410,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3505⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5585,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1798,Z6686,Z1798,Z1798⟩,⟨Z2736,(R (R Z7723 u55 55) u119 119),Z2736,Z2736⟩,Z3767⟩,⟨⟨(R u85 Z1127 85),Z5788,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2027 u119 119),(R (R Z6879 u55 55) u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3029,Z4825⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5189,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1399,Z6092,Z1399,Z1399⟩,⟨Z2310,(R Z7209 u74 74),Z2310,Z2310⟩,Z3264⟩,⟨⟨(R u75 Z601 75),Z5380,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1579 32),Z6432,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2472 112),Z7471,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3566⟩,⟨⟨Z968,Z5668,Z968,Z968⟩,⟨(R u98 Z1846 98),Z6723,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2853,(R (R Z7845 u55 55) u119 119),Z2853,Z2853⟩,Z3852⟩,⟨⟨(R u32 Z1203 32),Z5836,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2073 112),(R (R (R Z6913 u55 55) u74 74) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3054,Z4913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5062,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5870,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2159,Z6985,Z2159,Z2159⟩,Z3114⟩,⟨⟨Z380,Z5253,Z380,Z380⟩,⟨(R u96 Z1452 96),(R Z6208 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2349 48),(R Z7265 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3341⟩,⟨⟨Z676,Z5501,Z676,Z676⟩,⟨(R u96 Z1644 96),(R (R Z6588 u55 55) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2605 113),(R (R Z7535 u55 55) u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3654⟩,⟨⟨Z1019,Z5705,Z1019,Z1019⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6763 u74 74),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z2958,Z3879⟩⟩,⟨⟨⟨Z186,Z5100,Z186,Z186⟩,⟨Z1316,Z5980,Z1316,Z1316⟩,⟨(R u75 Z2231 75),(R (R Z7027 u55 55) u119 119),(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R Z3155 u117 117)⟩,⟨⟨Z478,Z5284,Z478,Z478⟩,⟨(R u85 Z1509 85),Z6324,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u112 Z2388 112),(R Z7291 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3447⟩,⟨⟨(R Z747 u11 11),Z5561,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6648,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨Z2672,(R (R Z7608 u55 55) u119 119),Z2672,Z2672⟩,Z3708⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5744,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1977,Z6817,Z1977,Z1977⟩,(R Z2996 u114 114),Z4774⟩⟩,⟨⟨⟨Z293,Z5145,Z293,Z293⟩,⟨Z1360,Z6048,Z1360,Z1360⟩,⟨(R u112 Z2274 112),(R Z7194 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3208⟩,⟨⟨(R u75 Z559 75),Z5336,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u96 Z1548 96),(R (R Z6388 u55 55) u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2434 112),Z7438,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3514⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5603,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1810,(R (R Z6696 u55 55) u119 119),Z1810,Z1810⟩,⟨Z2754,Z7775,Z2754,Z2754⟩,Z3774⟩,⟨⟨(R u85 Z1131 85),Z5813,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u48 Z2044 48),Z6896,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3033,Z4860⟩⟩,⟨⟨⟨Z336,Z5197,Z336,Z336⟩,⟨(R u75 Z1403 75),Z6148,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2314,(R Z7220 u74 74),Z2314,Z2314⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z622,Z5392,Z622,Z622⟩,⟨(R u96 Z1599 96),Z6444,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2476 112),(R (R Z7479 u55 55) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3595⟩,⟨⟨Z979,Z5680,Z979,Z979⟩,⟨(R u98 Z1856 98),Z6729,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R Z2887 u119 119),Z3859⟩,⟨⟨(R u32 Z1216 32),Z5849,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6932,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3075,Z4920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4984,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u96 Z1232 96),Z5856,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2113,Z6940,Z2113,Z2113⟩,Z3082⟩,⟨⟨(R Z352 u69 69),Z5224,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1425 32),(R Z6178 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2332,(R Z7239 u74 74),Z2332,Z2332⟩,Z3318⟩,⟨⟨Z651,Z5405,Z651,Z651⟩,⟨(R u96 Z1606 96),Z6510,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2481 112),Z7494,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3616⟩,⟨⟨(R Z988 u81 81),Z5692,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1869,(R Z6749 u74 74),Z1869,Z1869⟩,(R u113 Z2924 113),Z3864⟩⟩,⟨⟨⟨Z141,Z5068,Z141,Z141⟩,⟨Z1290,Z5930,Z1290,Z1290⟩,⟨(R u98 Z2176 98),(R (R Z7005 u55 55) u119 119),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3125⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z5260,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨Z1472,(R (R (R Z6220 u55 55) u74 74) u119 119),Z1472,Z1472⟩,⟨(R u48 Z2361 48),(R Z7271 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3395⟩,⟨⟨Z695,Z5526,Z695,Z695⟩,⟨(R u96 Z1649 96),Z6608,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2628,Z7545,Z2628,Z2628⟩,Z3665⟩,⟨⟨Z1027,Z5724,Z1027,Z1027⟩,⟨Z1948,Z6788,Z1948,Z1948⟩,(R (R Z2970 u50 50) u57 57),Z3886⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5122,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1330,Z6012,Z1330,Z1330⟩,⟨(R u48 Z2243 48),(R (R Z7033 u55 55) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3165⟩,⟨⟨(R u75 Z542 75),Z5293,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u32 Z1520 32),Z6338,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2407 48),Z7403,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3460⟩,⟨⟨Z777,Z5571,Z777,Z777⟩,⟨(R (R Z1786 u33 33) u51 51),Z6664,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R Z2677 u114 114),(R (R Z7629 u55 55) u119 119),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3759⟩,⟨⟨Z1114,Z5760,Z1114,Z1114⟩,⟨Z2007,Z6860,Z2007,Z2007⟩,Z3006,Z4782⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5164,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1378,Z6074,Z1378,Z1378⟩,⟨(R u112 Z2286 112),(R Z7200 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R Z3235 u55 55)⟩,⟨⟨(R u75 Z564 75),Z5358,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u96 Z1559 96),Z6398,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2457 48),(R (R Z7457 u55 55) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3533⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5636,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z1815 u97 97),Z6708,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2780,(R (R Z7808 u55 55) u119 119),Z2780,Z2780⟩,Z3829⟩,⟨⟨Z1165,Z5825,Z1165,Z1165⟩,⟨(R u112 Z2058 112),(R Z6903 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3043,Z4880⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5053,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u96 Z1241 96),Z5861,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2128,Z6962,Z2128,Z2128⟩,Z3103⟩,⟨⟨Z357,Z5232,Z357,Z357⟩,⟨(R u32 Z1432 32),(R Z6190 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2339,(R Z7257 u74 74),Z2339,Z2339⟩,Z3326⟩,⟨⟨Z663,Z5414,Z663,Z663⟩,⟨(R u32 Z1629 32),Z6524,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2485 112),Z7513,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3620⟩,⟨⟨Z999,Z5697,Z999,Z999⟩,⟨(R Z1892 u33 33),(R Z6755 u74 74),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R u113 Z2933 113),Z3870⟩⟩,⟨⟨⟨Z160,Z5072,Z160,Z160⟩,⟨(R Z1301 u81 81),Z5951,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2201,(R (R Z7012 u55 55) u119 119),Z2201,Z2201⟩,Z3132⟩,⟨⟨(R u65 Z450 65),Z5264,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1488 u21 21),(R Z6230 u74 74),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2375 112),(R Z7276 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3432⟩,⟨⟨Z721,Z5543,Z721,Z721⟩,⟨(R u96 Z1653 96),Z6622,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2648,(R (R Z7557 u55 55) u119 119),Z2648,Z2648⟩,Z3677⟩,⟨⟨Z1031,Z5731,Z1031,Z1031⟩,⟨(R u98 Z1956 98),Z6792,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2979,Z4763⟩⟩,⟨⟨⟨Z261,Z5137,Z261,Z261⟩,⟨Z1342,Z6020,Z1342,Z1342⟩,⟨(R u48 Z2254 48),(R (R (R Z7049 u55 55) u74 74) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3180⟩,⟨⟨(R u75 Z547 75),Z5305,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1531 32),Z6348,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2411 48),(R (R Z7407 u55 55) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3500⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5581,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6676 u55 55) u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2687 49),Z7711,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3763⟩,⟨⟨(R u85 Z1122 85),Z5780,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2018,(R (R Z6874 u55 55) u119 119),Z2018,Z2018⟩,(R (R Z3025 u51 51) u57 57),Z4820⟩⟩,⟨⟨⟨Z309,Z5184,Z309,Z309⟩,⟨(R u75 Z1389 75),(R (R Z6086 u55 55) u119 119),(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2305,(R Z7206 u74 74),Z2305,Z2305⟩,Z3260⟩,⟨⟨Z591,Z5368,Z591,Z591⟩,⟨(R u32 Z1576 32),Z6418,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2467 48),Z7468,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3560⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5652,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1843,Z6718,Z1843,Z1843⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7828 u55 55) u119 119),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3842⟩,⟨⟨(R u85 Z1186 85),Z5830,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2067 112),(R Z6909 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3048,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5059,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,Z5865,Z1254,Z1254⟩,⟨(R Z2135 u97 97),(R (R Z6967 u55 55) u119 119),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3108⟩,⟨⟨Z377,Z5240,Z377,Z377⟩,⟨(R u96 Z1446 96),(R Z6202 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2343,(R Z7262 u74 74),Z2343,Z2343⟩,Z3335⟩,⟨⟨(R Z669 u69 69),Z5459,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1638 32),Z6582,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R Z7518 u55 55) u119 119),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,Z3649⟩,⟨⟨Z1016,Z5701,Z1016,Z1016⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6759 u74 74),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u113 Z2939 113),Z3876⟩⟩,⟨⟨⟨Z177,Z5087,Z177,Z177⟩,⟨(R Z1306 u81 81),(R Z5962 u74 74),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u75 Z2228 75),(R (R Z7018 u55 55) u119 119),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3150⟩,⟨⟨Z472,Z5269,Z472,Z472⟩,⟨(R u85 Z1503 85),Z6308,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2385 112),(R (R (R Z7287 u55 55) u74 74) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3437⟩,⟨⟨Z739,Z5558,Z739,Z739⟩,⟨(R u96 Z1657 96),(R (R Z6638 u55 55) u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2662,Z7579,Z2662,Z2662⟩,Z3703⟩,⟨⟨Z1041,Z5741,Z1041,Z1041⟩,⟨(R u98 Z1963 98),Z6799,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z2991,Z4771⟩⟩,⟨⟨⟨Z287,Z5141,Z287,Z287⟩,⟨Z1355,(R Z6036 u74 74),Z1355,Z1355⟩,⟨(R u48 Z2261 48),(R Z7189 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3189⟩,⟨⟨(R u75 Z554 75),Z5330,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u32 Z1535 32),Z6374,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2431 112),Z7414,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3506⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5586,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1799,Z6688,Z1799,Z1799⟩,⟨Z2748,(R (R Z7729 u55 55) u119 119),Z2748,Z2748⟩,Z3769⟩,⟨⟨(R u85 Z1128 85),Z5795,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z2028 u119 119),(R (R Z6880 u55 55) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3030,Z4846⟩⟩,⟨⟨⟨Z332,Z5190,Z332,Z332⟩,⟨(R u75 Z1400 75),Z6098,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2311,(R (R (R Z7211 u55 55) u74 74) u119 119),Z2311,Z2311⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z617 u74 74),Z5381,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1580 32),(R (R Z6434 u55 55) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2473 112),Z7473,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3572⟩,⟨⟨Z969,Z5669,Z969,Z969⟩,⟨(R u98 Z1847 98),Z6726,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R Z2864 u55 55),Z3854⟩,⟨⟨(R u32 Z1206 32),Z5837,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2074 112),(R Z6914 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3056,Z4914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5063,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5871,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2162 u34 34),(R (R Z6988 u55 55) u119 119),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3115⟩,⟨⟨Z386,Z5255,Z386,Z386⟩,⟨(R u96 Z1456 96),(R Z6210 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2350 48),(R Z7267 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3385⟩,⟨⟨Z677,Z5505,Z677,Z677⟩,⟨(R u96 Z1645 96),Z6590,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2615 113),Z7539,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3656⟩,⟨⟨Z1021,Z5706,Z1021,Z1021⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6779,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z2959,Z3880⟩⟩,⟨⟨⟨Z187,Z5104,Z187,Z187⟩,⟨Z1317,Z5994,Z1317,Z1317⟩,⟨Z2232,Z7028,Z2232,Z2232⟩,(R Z3156 u117 117)⟩,⟨⟨(R u2 Z479 2),Z5286,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u85 Z1510 85),Z6328,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2389 112),(R Z7292 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3452⟩,⟨⟨(R Z749 u11 11),Z5562,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6650,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨Z2673,Z7611,Z2673,Z2673⟩,Z3715⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5745,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1984,Z6831,Z1984,Z1984⟩,(R Z2997 u114 114),Z4778⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5146,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1369,Z6058,Z1369,Z1369⟩,⟨(R u112 Z2279 112),(R Z7195 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3210⟩,⟨⟨(R u75 Z560 75),Z5337,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u96 Z1549 96),Z6390,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2435 112),Z7439,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3515⟩,⟨⟨Z920,Z5624,Z920,Z920⟩,⟨Z1811,(R (R Z6698 u55 55) u119 119),Z1811,Z1811⟩,⟨(R Z2759 u50 50),(R (R Z7787 u55 55) u119 119),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3810⟩,⟨⟨Z1134,Z5815,Z1134,Z1134⟩,⟨(R u48 Z2045 48),(R (R Z6897 u55 55) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3034,Z4863⟩⟩,⟨⟨⟨Z346,Z5203,Z346,Z346⟩,⟨(R u75 Z1406 75),(R (R Z6154 u55 55) u119 119),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2315,(R Z7221 u74 74),Z2315,Z2315⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z628,Z5393,Z628,Z628⟩,⟨(R u96 Z1600 96),Z6448,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2477 112),Z7480,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3596⟩,⟨⟨Z980,Z5681,Z980,Z980⟩,⟨(R u98 Z1857 98),Z6730,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R Z2890 u119 119),Z3860⟩,⟨⟨(R u32 Z1218 32),Z5850,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6933,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3077,Z4926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z5001,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u96 Z1235 96),Z5857,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2115,(R (R Z6942 u55 55) u119 119),Z2115,Z2115⟩,Z3086⟩,⟨⟨Z353,Z5225,Z353,Z353⟩,⟨(R u32 Z1426 32),(R Z6180 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2335,(R Z7240 u74 74),Z2335,Z2335⟩,Z3320⟩,⟨⟨Z654,Z5407,Z654,Z654⟩,⟨(R u96 Z1607 96),Z6512,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2482 112),Z7496,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3617⟩,⟨⟨Z989,Z5694,Z989,Z989⟩,⟨Z1871,(R Z6750 u74 74),Z1871,Z1871⟩,(R u113 Z2927 113),Z3866⟩⟩,⟨⟨⟨(R u2 Z152 2),Z5069,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1292,Z5934,Z1292,Z1292⟩,⟨(R u98 Z2179 98),Z7006,(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R Z3127 u57 57)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z5261,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1476,(R Z6224 u74 74),Z1476,Z1476⟩,⟨(R u48 Z2362 48),(R Z7272 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3397⟩,⟨⟨Z697,Z5529,Z697,Z697⟩,⟨(R u96 Z1650 96),(R (R Z6614 u55 55) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2645,(R (R Z7548 u55 55) u119 119),Z2645,Z2645⟩,Z3668⟩,⟨⟨Z1028,Z5726,Z1028,Z1028⟩,⟨(R Z1950 u34 34),(R (R Z6789 u55 55) u119 119),(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R (R Z2971 u50 50) u57 57),Z4733⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5126,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1333,(R (R Z6014 u55 55) u119 119),Z1333,Z1333⟩,⟨(R u48 Z2248 48),Z7035,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3175⟩,⟨⟨(R u75 Z544 75),Z5298,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1521 32),Z6340,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2408 48),Z7404,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3462⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5573,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6668,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R Z2678 u114 114),Z7697,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3760⟩,⟨⟨(R Z1116 u21 21),Z5775,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2010,Z6861,Z2010,Z2010⟩,Z3009,Z4783⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5167,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1384 u11 11),Z6076,(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨(R u112 Z2287 112),(R Z7201 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3236 u55 55)⟩,⟨⟨(R Z586 u11 11),Z5359,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u96 Z1560 96),Z6400,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2461 48),Z7458,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3553⟩,⟨⟨Z936,Z5644,Z936,Z936⟩,⟨(R Z1817 u97 97),Z6712,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7813 u55 55) u119 119),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3830⟩,⟨⟨(R u85 Z1175 85),Z5826,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2061 112),(R Z6904 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3045,Z4882⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5056,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u96 Z1242 96),Z5862,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2130 u97 97),Z6963,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3104⟩,⟨⟨Z359,Z5233,Z359,Z359⟩,⟨(R u96 Z1440 96),(R Z6192 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2340,(R Z7258 u74 74),Z2340,Z2340⟩,Z3328⟩,⟨⟨(R Z665 u69 69),Z5416,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1632 32),Z6528,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2487 112),Z7514,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3642⟩,⟨⟨Z1005,Z5698,Z1005,Z1005⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6756 u74 74),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R u113 Z2934 113),Z3873⟩⟩,⟨⟨⟨Z161,Z5075,Z161,Z161⟩,⟨(R Z1302 u81 81),Z5954,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2203,Z7013,Z2203,Z2203⟩,Z3138⟩,⟨⟨(R u65 Z452 65),Z5265,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1490 u21 21),(R Z6232 u74 74),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2376 112),(R (R (R Z7279 u55 55) u74 74) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3433⟩,⟨⟨(R Z723 u74 74),Z5545,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1654 96),Z6630,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2659,(R (R Z7561 u55 55) u119 119),Z2659,Z2659⟩,Z3697⟩,⟨⟨Z1036,Z5733,Z1036,Z1036⟩,⟨(R u98 Z1957 98),Z6795,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2984,Z4767⟩⟩,⟨⟨⟨Z262,Z5138,Z262,Z262⟩,⟨Z1348,Z6026,Z1348,Z1348⟩,⟨(R u48 Z2255 48),(R (R Z7078 u55 55) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3181⟩,⟨⟨(R u75 Z548 75),Z5306,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1532 32),Z6352,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2428 112),Z7408,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3501⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5583,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1796,Z6680,Z1796,Z1796⟩,⟨(R u49 Z2698 49),(R (R Z7714 u55 55) u119 119),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3764⟩,⟨⟨(R u85 Z1125 85),Z5785,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2024 u119 119),Z6876,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3026,Z4823⟩⟩,⟨⟨⟨Z310,Z5185,Z310,Z310⟩,⟨(R u75 Z1394 75),(R (R Z6088 u55 55) u119 119),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2306,(R Z7207 u74 74),Z2306,Z2306⟩,(R Z3261 u119 119)⟩,⟨⟨(R u75 Z599 75),Z5374,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1577 32),Z6424,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2468 48),Z7469,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3561⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5658,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1844 u34 34),Z6720,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R Z2786 u114 114),(R (R Z7829 u55 55) u119 119),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3847⟩,⟨⟨(R u85 Z1188 85),Z5831,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2070 112),(R Z6910 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3050,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5060,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1255,Z5866,Z1255,Z1255⟩,⟨Z2136,Z6970,Z2136,Z2136⟩,Z3109⟩,⟨⟨Z378,Z5242,Z378,Z378⟩,⟨(R u96 Z1450 96),(R Z6204 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2344,(R Z7263 u74 74),Z2344,Z2344⟩,Z3337⟩,⟨⟨(R Z670 u69 69),Z5480,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1642 32),Z6584,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2603 113),Z7531,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3651⟩,⟨⟨Z1017,Z5702,Z1017,Z1017⟩,⟨Z1899,(R (R (R Z6760 u55 55) u74 74) u119 119),Z1899,Z1899⟩,Z2942,Z3877⟩⟩,⟨⟨⟨Z184,Z5091,Z184,Z184⟩,⟨Z1307,(R Z5964 u74 74),Z1307,Z1307⟩,⟨Z2229,Z7019,Z2229,Z2229⟩,(R Z3152 u117 117)⟩,⟨⟨(R u2 Z473 2),Z5272,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u85 Z1506 85),Z6320,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2386 112),(R (R (R Z7288 u55 55) u74 74) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3439⟩,⟨⟨Z740,Z5559,Z740,Z740⟩,⟨(R u96 Z1658 96),(R (R Z6640 u55 55) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2664,(R (R Z7584 u55 55) u119 119),Z2664,Z2664⟩,Z3704⟩,⟨⟨(R u85 Z1070 85),Z5742,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u98 Z1969 98),(R (R Z6802 u55 55) u119 119),(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R Z2993 u114 114),Z4772⟩⟩,⟨⟨⟨Z288,Z5143,Z288,Z288⟩,⟨(R Z1356 u74 74),Z6044,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u112 Z2269 112),(R Z7191 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3206⟩,⟨⟨(R u75 Z556 75),Z5332,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1546 96),Z6380,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2432 112),Z7435,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3510⟩,⟨⟨Z883,Z5597,Z883,Z883⟩,⟨Z1801,(R (R Z6690 u55 55) u119 119),Z1801,Z1801⟩,⟨Z2749,Z7771,Z2749,Z2749⟩,Z3771⟩,⟨⟨(R u85 Z1129 85),Z5801,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2038 48),(R Z6884 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3031,Z4848⟩⟩,⟨⟨⟨Z333,Z5191,Z333,Z333⟩,⟨Z1401,(R Z6102 u74 74),Z1401,Z1401⟩,⟨Z2312,(R Z7218 u74 74),Z2312,Z2312⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z618,Z5389,Z618,Z618⟩,⟨(R u32 Z1581 32),(R (R Z6436 u55 55) u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2474 112),Z7474,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3579⟩,⟨⟨Z971,Z5671,Z971,Z971⟩,⟨(R u98 Z1848 98),(R (R Z6727 u55 55) u119 119),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z2865 u55 55),Z3855⟩,⟨⟨(R u32 Z1210 32),Z5844,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2083,(R Z6915 u74 74),Z2083,Z2083⟩,Z3073,Z4915⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z5064,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1281,Z5872,Z1281,Z1281⟩,⟨(R u98 Z2164 98),Z7001,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3119⟩,⟨⟨Z403,Z5257,Z403,Z403⟩,⟨(R u96 Z1457 96),(R Z6212 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z7268 u55 55) u74 74) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3392⟩,⟨⟨Z678,Z5508,Z678,Z678⟩,⟨(R u96 Z1646 96),Z6598,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2616 113),Z7540,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3658⟩,⟨⟨Z1023,Z5707,Z1023,Z1023⟩,⟨Z1924,Z6782,Z1924,Z1924⟩,Z2962,Z3881⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5110,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1324,Z5998,Z1324,Z1324⟩,⟨(R u75 Z2233 75),Z7030,(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R Z3157 u117 117)⟩,⟨⟨(R Z482 u9 9),Z5288,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1511,Z6332,Z1511,Z1511⟩,⟨(R u48 Z2402 48),Z7398,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3454⟩,⟨⟨(R u75 Z761 75),Z5563,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6652,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨Z2674,(R (R Z7614 u55 55) u119 119),Z2674,Z2674⟩,Z3735⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5746,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1990,(R (R Z6835 u55 55) u119 119),Z1990,Z1990⟩,(R Z2998 u114 114),Z4779⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5147,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1371,Z6060,Z1371,Z1371⟩,⟨(R u112 Z2280 112),(R Z7196 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3211⟩,⟨⟨(R u75 Z561 75),Z5345,(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u96 Z1556 96),Z6392,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2436 112),(R (R Z7440 u55 55) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3527⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5627,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1812 u97 97),(R (R Z6700 u55 55) u119 119),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2774,Z7790,Z2774,Z2774⟩,Z3823⟩,⟨⟨Z1147,Z5816,Z1147,Z1147⟩,⟨(R u48 Z2047 48),Z6898,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3035,Z4875⟩⟩,⟨⟨⟨(R Z347 u69 69),Z5205,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1408,(R (R Z6156 u55 55) u119 119),Z1408,Z1408⟩,⟨Z2319,(R Z7222 u74 74),Z2319,Z2319⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z634,Z5394,Z634,Z634⟩,⟨(R u96 Z1601 96),Z6502,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2478 112),(R (R Z7484 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3613⟩,⟨⟨(R Z983 u81 81),Z5684,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u98 Z1858 98),(R Z6731 u74 74),(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R Z2891 u119 119),Z3861⟩,⟨⟨(R u32 Z1219 32),Z5852,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6935,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3078,Z4932⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27348 ok27348)
