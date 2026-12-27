import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s29615 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3277139) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 7600878300367170224158) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 17248911468) (lf 121509793800333) (lf 121509793800333)) (node (lf 8255266891) (lf 1107967979624251412) (lf 8255266891) (lf 8255266891))) (node (node (lf 96217938927759) (lf 3539327) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802102669479) (lf 9371783754641110941742) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 1098962979258581000) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827109511255) (lf 7231817313704694988822) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118757994471574) (lf 6198817656675055681552) (lf 118757994471574) (lf 118757994471574)) (node (lf 4228341815) (lf 9372062984415078187066) (lf 4228341815) (lf 4228341815)) (node (lf 51133398278219) (lf 693631310173995020) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792886373586534460) (lf 7748515301152875118618) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191210140627843104918) (lf 9371864807339775852568) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 118211393151111) (lf 17248141326) (lf 118211393151111) (lf 118211393151111)) (node (lf 17114587343) (lf 9224470992137856385036) (lf 17114587343) (lf 17114587343)) (node (lf 3391773) (lf 9076707919149887209540) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 104465417232526) (lf 7895990182247599030312) (lf 104465417232526) (lf 104465417232526)) (node (lf 122609439695047) (lf 76969169485832) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057873069) (lf 1044926379994693652) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361882121) (lf 963877533110681628) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639529) (lf 9298122879135705120814) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003847) (lf 115454224252936) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 909809593067388950) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 102814874558603) (lf 9297978747454954586128) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819226783) (lf 9372062994310682837068) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356819) (lf 7453160222693544607756) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578693311) (lf 9224434971037418749978) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1368103) (lf 7600815248872875294748) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 17248206870) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810641) (lf 8559964868217642598414) (lf 1810641) (lf 1810641)) (node (lf 3326251) (lf 9224480030123436720196) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13624270987) (lf 3375473) (lf 13624270987) (lf 13624270987)) (node (lf 16174686383) (lf 9298059825442386935848) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 1098956382188716040) (lf 7583965257) (lf 7583965257)) (node (lf 1153054011597390000) (lf 891820483057057812) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 46731190542357) (lf 927848738104918074) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624193450035) (lf 9371846809433940754486) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804116164759) (lf 1126008766681628680) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812360920) (lf 8560199059796312801302) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15944730714125) (lf 9298239956233342550032) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548465) (lf 9372063014101892137072) (lf 1548465) (lf 1548465)) (node (lf 8389369941) (lf 91268860657676) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 129753513033766) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981531660455) (lf 8043618171436002656284) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120410416455883) (lf 1157559255793827878) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257863) (lf 9529868302) (lf 15638257863) (lf 15638257863)) (node (lf 3522871) (lf 9076843030437243453514) (lf 3522871) (lf 3522871)))) (node (node (node (lf 112711552966797) (lf 3506553) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363716799950966136882) (lf 7527109346167288709164) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 185823505580115) (lf 882787994900283400) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675405039931916340) (lf 1062964968028782612) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 118207768879239) (lf 5756068777307456864272) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094124061) (lf 9371846811632964010042) (lf 4094124061) (lf 4094124061)) (node (lf 8120901717) (lf 1099008059235991560) (lf 8120901717) (lf 8120901717)) (node (lf 139105067229403) (lf 7231871359099246788634) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 52231030431767) (lf 8855193843688383250456) (lf 52231030431767) (lf 52231030431767)) (node (lf 954875284611965122) (lf 141296639574028) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6376087639) (lf 9224254819355742208012) (lf 6376087639) (lf 6376087639)) (node (lf 3522833) (lf 13556596786) (lf 3522833) (lf 3522833))) (node (node (lf 128105521160359) (lf 9298239962830412316700) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388872717) (lf 1157559257807093828) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915977) (lf 9224434964440348983310) (lf 136904835915977) (lf 136904835915977)) (lf 3342663)))) (node (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 130304812884109) (lf 9150422816960100646942) (lf 130304812884109) (lf 130304812884109)) (node (lf 8117504253868195217548) (lf 16375513121) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 882790193923571732) (lf 15906726091) (lf 15906726091))) (node (node (lf 113811198697611) (lf 878294295977984016) (lf 113811198697611) (lf 113811198697611)) (node (lf 135801968320663) (lf 9150485876150976970798) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330785989) (lf 882796790993436680) (lf 121510330785989) (lf 121510330785989)) (node (lf 1684415537923154006) (lf 8707556839604143472662) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1269787) (lf 7600815242275805528080) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 8855365006862502707272) (lf 4228309039) (lf 4228309039)) (node (lf 67626072694859) (lf 891789696731086860) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067180253) (lf 7748524308352129875994) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270365) (lf 8855392002071987912728) (lf 270365) (lf 270365)) (node (lf 8486466154191170060422) (lf 141302814277652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 778333) (lf 78068681179150) (lf 778333) (lf 778333)) (node (lf 3490079) (lf 9076743947946906239044) (lf 3490079) (lf 3490079)))) (node (node (node (lf 891803995751956615) (lf 3162467) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 3288719405) (lf 6863008542915004121128) (lf 3288719405) (lf 3288719405)) (node (lf 999913480378728646) (lf 9395339272) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1135039063399416012) (lf 1107976775717404692) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 82209907429036952849055752) (lf 963877533244899358) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 9372026949020989390894) (lf 12416639129) (lf 12416639129)) (node (lf 65426780905495) (lf 135247849472008) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393833) (lf 10066739222) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120407194820755) (lf 7600959357463881646096) (lf 120407194820755) (lf 120407194820755)) (node (lf 516145) (lf 9150548944137946316878) (lf 516145) (lf 516145)) (node (lf 138003676356763) (lf 9076473701182937939980) (lf 138003676356763) (lf 138003676356763)) (node (lf 1153061708849987774) (lf 9224480007033692536858) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 161631833489447) (lf 6862963500321660567580) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107668906183) (lf 1157536165243994138) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777825) (lf 7231817309306648477710) (lf 1777825) (lf 1777825)) (node (lf 3506477) (lf 9076707920249398837318) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1946296333) (lf 3482023) (lf 1946296333) (lf 1946296333)) (node (lf 11879653521) (lf 8855364989270316662824) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 91262015406088) (lf 14027448521) (lf 14027448521)) (node (lf 16443662547) (lf 13153894420) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704491029) (lf 963880284506996808) (lf 5704491029) (lf 5704491029)) (node (lf 67623924949019) (lf 9371873831031705026614) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804116066455) (lf 1098989367538040840) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 8707809041183276679190) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230797) (lf 7822122132363240767512) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105529) (lf 141296639508488) (lf 2105529) (lf 2105529)) (node (lf 8389369885) (lf 891789696731332620) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 891820483057057842) (lf 3449251) (lf 3449251))) (node (node (lf 1384489) (lf 8855337961075482624028) (lf 1384489) (lf 1384489)) (node (lf 129206375243915) (lf 409633) (lf 129206375243915) (lf 129206375243915)) (node (lf 15503777959) (lf 8560172033800502018062) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 135253487173706) (lf 3375425) (lf 3375425)))) (node (node (node (lf 918828892453707914) (lf 3375485) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134153036562613) (lf 9371864818334892130348) (lf 134153036562613) (lf 134153036562613)) (node (lf 133605361361107) (lf 1044917583901540360) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664576181) (lf 1062977062656868372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782210711) (lf 6715299469142098378768) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107741) (lf 9371864826031473524794) (lf 8389107741) (lf 8389107741)) (node (lf 8120901657) (lf 16778215432) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034555501134042) (lf 9002758790178584969242) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 86441664369572614550765582) (lf 9297942723055982067736) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1630279) (lf 1157540562351046668) (lf 1630279) (lf 1630279)) (node (lf 8523604055) (lf 8560199054298754662412) (lf 8523604055) (lf 8523604055)) (node (lf 3326231) (lf 14093533234) (lf 3326231) (lf 3326231))) (node (node (lf 3959808045) (lf 6715371534432717832222) (lf 3959808045) (lf 3959808045)) (node (lf 130306155323595) (lf 13288611910) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803241) (lf 9224480000436622770190) (lf 136905372803241) (lf 136905372803241)) (lf 3539273)))) (node (node (node (node (lf 172041) (lf 3539285) (lf 172041) (lf 172041)) (node (lf 4228243495) (lf 9298059819944828796958) (lf 4228243495) (lf 4228243495)) (node (lf 44535523139655) (lf 1157560360539963508) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930637) (lf 10334978068) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198828687) (lf 963877532305375248) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107986675685179542) (lf 7822347324439237607470) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 134705007206597) (lf 1044926379994693640) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672215) (lf 9224065673668950442006) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50031738740763) (lf 6862963493724590800912) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 8855392028460266979400) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357961242) (lf 1098955282677137420) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513899808129212) (lf 9076689881661633511450) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319069) (lf 9298239960631389061144) (lf 1319069) (lf 1319069)) (node (lf 40136939708425) (lf 2105364) (lf 40136939708425) (lf 40136939708425)) (node (lf 761937) (lf 1044913185855012878) (lf 761937) (lf 761937)) (node (lf 3326247) (lf 9076843027138708570180) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666230281) (lf 3309923) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288702993) (lf 9150404808059149271080) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 78066667864072) (lf 1712209) (lf 1712209)) (node (lf 1135039063399170220) (lf 111055640870932) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 7674638256168252850316) (lf 963877534318641198) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622837) (lf 9372026952319524274228) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415303) (lf 1044942872669356040) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445145505848) (lf 7748515298953851863062) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120409073868947) (lf 9298059812248247402512) (lf 120409073868947) (lf 120409073868947)) (node (lf 1056817) (lf 9372026966613175435342) (lf 1056817) (lf 1056817)) (node (lf 138003407790235) (lf 7748326142271943819276) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056889) (lf 11140481062) (lf 1056889) (lf 1056889))) (node (node (lf 127005338443943) (lf 9297942725255005323292) (lf 127005338443943) (lf 127005338443943)) (node (lf 972891882211819716) (lf 10335821850) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2900074) (lf 747675606824828942) (lf 2900074) (lf 2900074)) (node (lf 3195187) (lf 129755660517446) (lf 3195187) (lf 3195187)))) (node (node (node (lf 42334217805837) (lf 3211639) (lf 42334217805837) (lf 42334217805837)) (node (lf 1378133375436881971) (lf 9298113868637915480104) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948557) (lf 127550328307720) (lf 16174948557) (lf 16174948557)) (node (lf 1126035163149394130) (lf 909835981346619412) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 47830836387863) (lf 1144026468625399884) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001528610971) (lf 9371909859828724056118) (lf 138001528610971) (lf 138001528610971)) (node (lf 9076770979996205891734) (lf 14093533192) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727732002875) (lf 9076843001849941131286) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 990895282853224602) (lf 6420178589958019465240) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1614019) (lf 141300532297736) (lf 1614019) (lf 1614019)) (node (lf 14832853149) (lf 9395650572) (lf 14832853149) (lf 14832853149)) (node (lf 3383707) (lf 1107993268392067122) (lf 3383707) (lf 3383707))) (node (node (lf 57727112241161) (lf 9371864809538799108124) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 141303753916466) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642281) (lf 9076689875064563744782) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 129756465823826) (lf 3506497) (lf 3506497)))) (node (node (node (lf 43432789811215) (lf 3473789) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424767508503) (lf 6863008546213539004462) (lf 65424767508503) (lf 65424767508503)) (node (lf 8929188018558074372242) (lf 1125982378402168840) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641074869) (lf 15838576660) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7896026202252887867526) (lf 7895891089861657165840) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091067) (lf 9150548933142830039098) (lf 16980091067) (lf 16980091067)) (node (lf 14564384921) (lf 639588114242846732) (lf 14564384921) (lf 14564384921)) (node (lf 9298289549712696230074) (lf 891797393312727066) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 122606218076303) (lf 8855256894083166552088) (lf 122606218076303) (lf 122606218076303)) (node (lf 179226167279687) (lf 10805673996) (lf 179226167279687) (lf 179226167279687)) (node (lf 8523603999) (lf 115458116829196) (lf 8523603999) (lf 8523603999)) (node (lf 3473689) (lf 1108013059601662002) (lf 3473689) (lf 3473689))) (node (node (lf 163834346553390) (lf 7895963155152276619294) (lf 163834346553390) (lf 163834346553390)) (node (lf 112713566560397) (lf 14094180434) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664621465768) (lf 882787994900283412) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3293515)))) (node (node (node (node (lf 565269) (lf 3318163) (lf 565269) (lf 565269)) (node (lf 105015105872015) (lf 9298239963929923944478) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322848423588720623630) (lf 76967156219912) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 13429788193594314408012) (lf 882796790993436692) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 7600842271574581174410) (lf 963877532842246168) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3825655833) (lf 8855392014166615818286) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269854716100) (lf 1125991174495322120) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 135805189939383) (lf 91269531746326) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 102815008792731) (lf 8855220860888101011472) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 9372026963314640552008) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439131) (lf 6124994649384040972300) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093889002893577273406) (lf 9224317877447106904090) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 12081004712) (lf 7822131141761518780444) (lf 12081004712) (lf 12081004712)) (node (lf 57730333745221) (lf 141297310908438) (lf 57730333745221) (lf 57730333745221)) (node (lf 1827033) (lf 675618012786769934) (lf 1827033) (lf 1827033)) (node (lf 3195179) (lf 9224434994127162933316) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9597722763) (lf 3260777) (lf 9597722763) (lf 9597722763)) (node (lf 7583703057) (lf 9371783751342576058408) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 78068681129992) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161131920359472) (lf 409620) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14161207443) (lf 1135014320695902262) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 9150422830154240180278) (lf 1531963) (lf 1531963)) (node (lf 135804653068499) (lf 1126007667169984520) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775554745) (lf 9224254824853300346902) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8043618172539944263818) (lf 8855391997673941401616) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564849) (lf 9298239994716249522262) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029609626) (lf 9224065668171392303116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105593) (lf 111061815083046) (lf 2105593) (lf 2105593))) (node (node (lf 100617059360903) (lf 8855256896282189807644) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033081294923) (lf 141298384650278) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990891) (lf 9224119712466432475150) (lf 1990891) (lf 1990891)) (node (lf 3326259) (lf 9224480031222948347974) (lf 3326259) (lf 3326259)))) (node (node (node (lf 112710479093899) (lf 3408249) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 9372026945722454507560) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 137447140917256) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 13556596756) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1252047979033067543) (lf 1135024766928781398) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1126004373065261210) (lf 9298276005921082507318) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401685) (lf 15570108424) (lf 5973401685) (lf 5973401685)) (node (lf 69827243499579) (lf 134150485868566) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 17044242358287) (lf 9297870665461944008728) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 270344) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 7748515293456293724172) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 13288128562) (lf 3408145) (lf 3408145))) (node (node (lf 10920940896786848227336) (lf 8855392004271011168284) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 59928820162635) (lf 1157554859760517188) (lf 59928820162635) (lf 59928820162635)) (node (lf 1621361844068098088) (lf 115458251046926) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3211591) (lf 9224480049914646020200) (lf 3211591) (lf 3211591)))) (node (node (node (lf 113809185431691) (lf 3383707) (lf 113809185431691) (lf 113809185431691)) (node (lf 65425170161703) (lf 9150404811357684154414) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972369429) (lf 909811792090447880) (lf 48933972369429) (lf 48933972369429)) (node (lf 1117027414004367540) (lf 1126034055449444372) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 84628054252200188107210772) (lf 7822122127965194256400) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12684992669) (lf 9371927876426256826426) (lf 12684992669) (lf 12684992669)) (node (lf 16711885001) (lf 8707502790911056789516) (lf 16711885001) (lf 16711885001)) (node (lf 68727732019261) (lf 10335174682) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 122608365592727) (lf 7822320290746845429784) (lf 122608365592727) (lf 122608365592727)) (node (lf 113812943986823) (lf 1157507577135939598) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967070879) (lf 134149814779916) (lf 14967070879) (lf 14967070879)) (node (lf 3277083) (lf 16778215474) (lf 3277083) (lf 3277083))) (node (node (lf 7315234829) (lf 7527046288075924013086) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323589) (lf 17248878696) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925227) (lf 1044917583901540372) (lf 1925227) (lf 1925227)) (lf 3490125))))) (node (node (node (node (node (lf 1204359) (lf 3293523) (lf 1204359) (lf 1204359)) (node (lf 12684992653) (lf 9297978755151535980574) (lf 12684992653) (lf 12684992653)) (node (lf 130305886822541) (lf 1157559260491448428) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007723) (lf 1125982378402168852) (lf 1007723) (lf 1007723))) (node (node (lf 113811198713999) (lf 878285499884830736) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015642742935) (lf 7600959373956556062766) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400518164) (lf 1107970178647539720) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827109511223) (lf 7305604289999667413014) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 972878685320454294) (lf 7379409277394614468624) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228341807) (lf 9372080998813587701818) (lf 4228341807) (lf 4228341807)) (node (lf 51133398212635) (lf 747674506507747340) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245805) (lf 107762474844186) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8191210140627843104910) (lf 7822347312344609701912) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486466157489772093634) (lf 1157562552718147598) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 14966972575) (lf 675618010907705358) (lf 14966972575) (lf 14966972575)) (node (lf 3440925) (lf 8560235113882099269700) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 855780697969049742) (lf 8855220874082240544808) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 113813078204559) (lf 882782497342062600) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307900154029) (lf 1062940778772611092) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 82208726765350394861289480) (lf 1135014318951071772) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639513) (lf 9371909855430677545006) (lf 8120639513) (lf 8120639513)) (node (lf 47834326425623) (lf 127550328553480) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957162926262) (lf 945838390623223830) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 120407060603019) (lf 9371765723749927010320) (lf 120407060603019) (lf 120407060603019)) (node (lf 17114325167) (lf 9372081008709192351820) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066907) (lf 7748308127873434304524) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204310257855) (lf 134150754304026) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 30239724216359) (lf 7822176177757792567324) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 1157559254720086038) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105565) (lf 82472901722126) (lf 2105565) (lf 2105565)) (node (lf 3375405) (lf 8560199086184591867974) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13624369291) (lf 3408241) (lf 13624369291) (lf 13624369291)) (node (lf 11879686313) (lf 9371864816135868874792) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 1107963581577674760) (lf 5436416017) (lf 5436416017)) (node (lf 1153054011328954544) (lf 909834881834975252) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 3556974613) (lf 963877535123947578) (lf 3556974613) (lf 3556974613)) (node (lf 4228341787) (lf 9371864823832450269238) (lf 4228341787) (lf 4228341787)) (node (lf 135804653068487) (lf 945866977925742600) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302812229816) (lf 111060741341206) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736280084) (lf 9372026932528314974224) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105533) (lf 9372081028500401651824) (lf 2105533) (lf 2105533)) (node (lf 6241820701) (lf 9076545758776975998988) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 134151559610406) (lf 3350935) (lf 3350935))) (node (node (lf 1035923583082487942) (lf 7600959364060951412764) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 113813212455051) (lf 1157560355305472038) (lf 113813212455051) (lf 113813212455051)) (node (lf 15638257831) (lf 1107963581577969678) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 129755928952906) (lf 3359035) (lf 3359035)))) (node (node (node (lf 774704907479523466) (lf 3187075) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11363716799950966136852) (lf 8043618180232095678508) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 185823505596499) (lf 891795194289242120) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675407238955171892) (lf 14093533204) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 100615985488019) (lf 5829855753602429288464) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107771) (lf 8043699252721969889338) (lf 8389107771) (lf 8389107771)) (node (lf 5973385241) (lf 1126029657402867720) (lf 5973385241) (lf 5973385241)) (node (lf 139105067163867) (lf 7305658335394219212826) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 86441664234464075638292494) (lf 9297915701458217795608) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 112163609419970) (lf 1157507577001721868) (lf 112163609419970) (lf 112163609419970)) (node (lf 6376087631) (lf 7748524300655548481548) (lf 6376087631) (lf 6376087631)) (node (lf 3211543) (lf 1098989367538040882) (lf 3211543) (lf 3211543))) (node (node (lf 15637815465) (lf 9372026939125384740892) (lf 15637815465) (lf 15637815465)) (node (lf 100344237589254090412032012) (lf 1157552660871446598) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915945) (lf 134149948997646) (lf 136904835915945) (lf 136904835915945)) (lf 3424585)))) (node (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 1062952877965025420) (lf 7600959365160463040542) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8707854109071898132620) (lf 17248977012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846250187) (lf 891797393312530452) (lf 16846250187) (lf 16846250187))) (node (node (lf 96217938911367) (lf 878301992559493136) (lf 96217938911367) (lf 96217938911367)) (node (lf 855785096552431766) (lf 9298059828740921819182) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 134705007206611) (lf 891803990382395400) (lf 134705007206611) (lf 134705007206611)) (node (lf 1684415537923153974) (lf 84672461881366) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 32437673631771) (lf 7895963147455695224848) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309023) (lf 9150512912042392404040) (lf 4228309023) (lf 4228309023)) (node (lf 50033349713947) (lf 945832893064839180) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067180221) (lf 8560181047596826542106) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270361) (lf 9298113859841822457880) (lf 270361) (lf 270361)) (node (lf 8486466157489704943750) (lf 141303082745876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 778329) (lf 882783596853755918) (lf 778329) (lf 778329)) (node (lf 3522847) (lf 9224317900536851087428) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4899086345) (lf 3195235) (lf 4899086345) (lf 4899086345)) (node (lf 3288719401) (lf 7379517376979811090472) (lf 3288719401) (lf 3288719401)) (node (lf 8191291231262545068174) (lf 1098955282677071880) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399415980) (lf 1125991174495322132) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 97316511015053) (lf 878297596123529256) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622839) (lf 9372062977818008420398) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 137447141163016) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440295513) (lf 1098960780235522070) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 102815008776331) (lf 7822320286348798918672) (lf 102815008776331) (lf 102815008776331)) (node (lf 499761) (lf 9371909873022863589454) (lf 499761) (lf 499761)) (node (lf 138003407855819) (lf 6125012663782550487052) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105473) (lf 882796790993535014) (lf 2105473) (lf 2105473))) (node (node (lf 161631833538599) (lf 9371720694350722990108) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107132035269) (lf 1157554856941944858) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105553) (lf 84671925010446) (lf 2105553) (lf 2105553)) (node (lf 3457327) (lf 9224281872839343685702) (lf 3457327) (lf 3457327)))) (node (node (node (lf 24740957921293) (lf 3506545) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686377) (lf 9150512894450206359592) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 3355607048) (lf 16174948559) (lf 16174948559)) (node (lf 16846348531) (lf 1098986069003108372) (lf 16846348531) (lf 16846348531))) (node (node (lf 5704687637) (lf 1135017070347386952) (lf 5704687637) (lf 5704687637)) (node (lf 8254873627) (lf 8855392018564662329398) (lf 8254873627) (lf 8254873627)) (node (lf 9076798002144061571270) (lf 1107996566926999560) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979499) (lf 115458787917846) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 121508719730843) (lf 7895909108658213191704) (lf 121508719730843) (lf 121508719730843)) (node (lf 2105521) (lf 141296773742600) (lf 2105521) (lf 2105521)) (node (lf 14832853205) (lf 909804095509250060) (lf 14832853205) (lf 14832853205)) (node (lf 3482023) (lf 909834881834975282) (lf 3482023) (lf 3482023))) (node (node (lf 26940786663433) (lf 9298059818845317169180) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314800843) (lf 1056818) (lf 129207314800843) (lf 129207314800843)) (node (lf 1108013067185733798) (lf 107761669537806) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3408193) (lf 137452510462026) (lf 3408193) (lf 3408193)))) (node (node (node (lf 918828892453732493) (lf 3391869) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1499191) (lf 9298140892434703007788) (lf 1499191) (lf 1499191)) (node (lf 120410953375891) (lf 10066509832) (lf 120410953375891) (lf 120410953375891)) (node (lf 134706483601589) (lf 15570108436) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 6715326495144419672198) (lf 7379382255796850196496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685107381) (lf 8043708259921224646714) (lf 12685107381) (lf 12685107381)) (node (lf 14564384981) (lf 1108019656671526920) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034555501134010) (lf 9076545766473557393434) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 87421577519247) (lf 7379517368183718068248) (lf 87421577519247) (lf 87421577519247)) (node (lf 47834058006599) (lf 1157552656979132428) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054815) (lf 111060070252556) (lf 6376054815) (lf 6376054815)) (node (lf 3375385) (lf 1098993765584617522) (lf 3375385) (lf 3375385))) (node (node (lf 1342130966965370924) (lf 6862945487022662680606) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 114912724082829) (lf 17248600134) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789159081) (lf 693636807732150292) (lf 132506789159081) (lf 132506789159081)) (lf 3195211)))) (node (node (node (node (lf 565257) (lf 3359067) (lf 565257) (lf 565257)) (node (lf 3154436111) (lf 9371864810638310735902) (lf 3154436111) (lf 3154436111)) (node (lf 52232104534087) (lf 1157562559563251828) (lf 52232104534087) (lf 52232104534087)) (node (lf 68727060930605) (lf 1107970178647539732) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6420178585566483398790) (lf 1135014318145765392) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653869361651826838) (lf 9150512897748741242926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 11140382728) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672183) (lf 747680004871340054) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1270064576834273307) (lf 9371720687753653223440) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325111) (lf 9298113886230101524552) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357895706) (lf 1107962482066096140) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872510601273245884) (lf 8707809043382299934746) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319065) (lf 9372026936926361485336) (lf 1319065) (lf 1319065)) (node (lf 57729796874311) (lf 141303619682324) (lf 57729796874311) (lf 57729796874311)) (node (lf 1056857) (lf 9529622542) (lf 1056857) (lf 1056857)) (node (lf 3424553) (lf 9224416979728653418564) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40133852274697) (lf 3342691) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703085) (lf 9297978760649094119464) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 675618010907656200) (lf 5436465229) (lf 5436465229)) (node (lf 62129722695761) (lf 115454224252948) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936845490254913678) (lf 1135014320159031342) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12416524441) (lf 7379535399074901999670) (lf 12416524441) (lf 12416524441)) (node (lf 119311441649815) (lf 13153894408) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955257345633878072) (lf 8560172038198548529174) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6862900449933387776138) (lf 9371864802941729341456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96718788214909369626001440) (lf 8855401042256591503444) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956933029675210) (lf 8707556834106585333772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056881) (lf 1125991174495420454) (lf 1056881) (lf 1056881))) (node (node (lf 100616656707719) (lf 9371756723147742019612) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044953874766045382) (lf 17248239642) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1925351) (lf 8707610878401625505806) (lf 1925351) (lf 1925351)) (node (lf 3227955) (lf 134153707094086) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9887797121271134814221) (lf 3252619) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 168228903354419) (lf 8855401018067335692328) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027432081) (lf 163848) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 13288128532) (lf 2007157) (lf 2007157))) (node (node (lf 47832447000599) (lf 963883583041880142) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466222637210) (lf 9150666024534118629430) (lf 104466222637210) (lf 104466222637210)) (node (lf 9076798002144061472918) (lf 1108000964973576200) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727731871803) (lf 129752439291926) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8117414157133615939724) (lf 7379409281792660979736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630403) (lf 141301337702408) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 1098955282677383180) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 1126007667169984562) (lf 3244301) (lf 3244301))) (node (node (lf 57727649128457) (lf 7822347314543632957468) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634058123378647646346) (lf 141304022384690) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129453998121) (lf 8707773007988211138574) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 135254024044626) (lf 3522881) (lf 3522881)))) (node (node (node (lf 43433863553039) (lf 3506557) (lf 43433863553039) (lf 43433863553039)) (node (lf 30239992635415) (lf 7379517380278345973806) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929206032956583854226) (lf 747682203089190920) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664330421) (lf 16375513108) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7896026205551489900678) (lf 9297843639466133225488) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058221) (lf 9371909862027747311674) (lf 12685058221) (lf 12685058221)) (node (lf 14564368585) (lf 6124958620587021942796) (lf 14564368585) (lf 14564368585)) (node (lf 9372076526007534436538) (lf 909811792090644506) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 122608365592731) (lf 9297978751853001097240) (lf 122608365592731) (lf 122608365592731)) (node (lf 179226167328839) (lf 17248124940) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967070935) (lf 127552744914956) (lf 14967070935) (lf 14967070935)) (node (lf 3490073) (lf 15838576690) (lf 3490073) (lf 3490073))) (node (node (lf 1417261) (lf 8855193846986918133790) (lf 1417261) (lf 1417261)) (node (lf 130306960629963) (lf 17248698450) (lf 130306960629963) (lf 130306960629963)) (node (lf 1080992019110232232) (lf 891795194289242132) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3342667)))) (node (node (node (node (lf 1170973287853948936) (lf 3375457) (lf 1170973287853948936) (lf 1170973287853948936)) (node (lf 855780697969049742) (lf 9372026940224896368670) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858300615) (lf 675616911396012040) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788193594314407980) (lf 891803990382395412) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7600842271574581174406) (lf 1135014318682636312) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3825639449) (lf 9298113871936450363438) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 107756703334408) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968363734) (lf 9224119716864478986262) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 120407194837147) (lf 9297942718657935556624) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 9298113888429124780108) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139083) (lf 675616913275142156) (lf 138003542139083) (lf 138003542139083)) (node (lf 14093889002893308837950) (lf 127553684439066) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1409192) (lf 7895918118056491204636) (lf 1409192) (lf 1409192)) (node (lf 57729259970569) (lf 1157554856673509398) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827025) (lf 7231799294908138962958) (lf 1827025) (lf 1827025)) (node (lf 3244331) (lf 134153572876356) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10403029131) (lf 3309929) (lf 10403029131) (lf 10403029131)) (node (lf 11879702701) (lf 7600959370658021179432) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 909805195020582920) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279994892218925104) (lf 134148203626516) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14161240211) (lf 1144021519950659638) (lf 14161240211) (lf 14161240211)) (node (lf 4094124083) (lf 9371783759039157452854) (lf 4094124083) (lf 4094124083)) (node (lf 122609976631447) (lf 909835981346619400) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775456473) (lf 7748524306153106620438) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8043618171440365453450) (lf 9298113855443775946768) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564833) (lf 9372026971011221946454) (lf 1564833) (lf 1564833)) (node (lf 8389369947) (lf 747674507313201164) (lf 8389369947) (lf 8389369947)) (node (lf 2105585) (lf 9076707902657212792870) (lf 2105585) (lf 2105585))) (node (node (lf 127005875364007) (lf 9297978754052024352796) (lf 127005875364007) (lf 127005875364007)) (node (lf 1486246156383649867) (lf 1157554857747251238) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1925315) (lf 882783596854001678) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 115462277578826) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112711552835723) (lf 3424633) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864371) (lf 9372080988917983051816) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728595) (lf 693636807732150280) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 1098989367538040852) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1252047979033116695) (lf 1144031966183538774) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 137451571470490) (lf 9372062982216054931510) (lf 137451571470490) (lf 137451571470490)) (node (lf 5973401673) (lf 1108013059601661960) (lf 5973401673) (lf 5973401673)) (node (lf 67627146502203) (lf 135249997512726) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 52228882915351) (lf 9371657641756916432920) (lf 52228882915351) (lf 52228882915351)) (node (lf 46734412161093) (lf 1318920) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 107761535320076) (lf 14832738461) (lf 14832738461)) (node (lf 3440913) (lf 1126008766681628722) (lf 3440913) (lf 3440913))) (node (node (lf 11879653543) (lf 9298113862040845713436) (lf 11879653543) (lf 11879653543)) (node (lf 59928551710789) (lf 13153894433) (lf 59928551710789) (lf 59928551710789)) (node (lf 1621357445551554600) (lf 9076743918260092289038) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3227975) (lf 137454792163436) (lf 3227975) (lf 3227975)))) (node (node (node (lf 87420906365063) (lf 3408255) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424633159703) (lf 7600896323561772761134) (lf 65424633159703) (lf 65424633159703)) (node (lf 51132995625029) (lf 945840589646282760) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135041812513849524) (lf 1126035154961088532) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 84628054252200188107210760) (lf 8855139796094808195088) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091053) (lf 9150666026733141884986) (lf 16980091053) (lf 16980091053)) (node (lf 14564270233) (lf 78074720927756) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658419804) (lf 1098962979258777626) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122608365592719) (lf 7896107267041817853976) (lf 122608365592719) (lf 122608365592719)) (node (lf 127008023060679) (lf 1157509776159227918) (lf 127008023060679) (lf 127008023060679)) (node (lf 14967038159) (lf 135249326424076) (lf 14967038159) (lf 14967038159)) (node (lf 3293467) (lf 8560181070686570725444) (lf 3293467) (lf 3293467))) (node (node (lf 11068532865974057410572) (lf 7379481342685233922078) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114912724033677) (lf 1157559260223012968) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255283307) (lf 1062931982679457812) (lf 8255283307) (lf 8255283307)) (lf 3359055))))) (node (node (node (node (node (lf 1597575) (lf 3342675) (lf 1597575) (lf 1597575)) (node (lf 15906349229) (lf 9371765731446508404766) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629901) (lf 1157560360003092588) (lf 130306960629901) (lf 130306960629901)) (node (lf 876619) (lf 747682203089190932) (lf 876619) (lf 876619))) (node (node (lf 96217938911371) (lf 878287698908119056) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802505322663) (lf 7822320302841473335342) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530437) (lf 1125984577425457160) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440148023) (lf 7748326147769501958166) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 972878685320454294) (lf 7822131135164449013776) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228341791) (lf 9371864833728054919240) (lf 4228341791) (lf 4228341791)) (node (lf 52232909905995) (lf 76969169551372) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067245789) (lf 9076680874462378754074) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8191210140627843072142) (lf 8855364980474223640600) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7896134315035445444742) (lf 141297579147284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17114587295) (lf 693632409685622798) (lf 17114587295) (lf 17114587295)) (node (lf 3490077) (lf 115461874925636) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 104465350049934) (lf 9150368779262130241576) (lf 104465350049934) (lf 104465350049934)) (node (lf 122609439694991) (lf 945832893064773640) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507057627309) (lf 11140382740) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 82209907429036952849072140) (lf 878294296917508126) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 9150666020136072118318) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 409608) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372058511608756486326) (lf 1044917583901769750) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 120409073885339) (lf 7527109330774125920272) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325151) (lf 8855392031758801862734) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356811) (lf 8707538819708075819020) (lf 138003676356811) (lf 138003676356811)) (node (lf 1153061709118619870) (lf 135250265948186) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1324087980348211239) (lf 7895963154052764991516) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128106595147973) (lf 1157560354231730198) (lf 128106595147973) (lf 128106595147973)) (node (lf 1777873) (lf 9076473702282449567758) (lf 1777873) (lf 1777873)) (node (lf 3391789) (lf 111063962566726) (lf 3391789) (lf 3391789)))) (node (node (node (lf 909811796654784651) (lf 3441009) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 11879686289) (lf 7822347321140702724136) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 82464848642056) (lf 7583965201) (lf 7583965201)) (node (lf 16577896691) (lf 945863679390810132) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704458261) (lf 1135014320964337722) (lf 5704458261) (lf 5704458261)) (node (lf 3959840795) (lf 7896134305132256542774) (lf 3959840795) (lf 3959840795)) (node (lf 122609976533143) (lf 1044946171204288520) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302006923448) (lf 9076707893861119770646) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 85837127663781805736280076) (lf 5829873772398985314328) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 141303082745889) (lf 1515697) (lf 1515697)) (node (lf 8389369933) (lf 9224119711366920847372) (lf 8389369933) (lf 8389369933)) (node (lf 3391749) (lf 135251071254566) (lf 3391749) (lf 3391749))) (node (node (lf 1035927981128999046) (lf 7822320292945868685340) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 129207314784459) (lf 141302814277682) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781959) (lf 7305793436785970806798) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 9224434997425697816650) (lf 3391803) (lf 3391803)))) (node (node (node (lf 918820095555379338) (lf 3219847) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16443187381) (lf 7600977387255553949740) (lf 16443187381) (lf 16443187381)) (node (lf 120410953392339) (lf 909809593067159560) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641320629) (lf 1108000964973576212) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118208171532435) (lf 6198790635077291409424) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107765) (lf 8855355991966666555450) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 16375513096) (lf 8120901705) (lf 8120901705)) (node (lf 140204578791643) (lf 8707610884998695272474) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 86441664369572614550798358) (lf 7600842268271616311320) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 116561655931074) (lf 1157509776025010188) (lf 116561655931074) (lf 116561655931074)) (node (lf 6376087583) (lf 108861046964236) (lf 6376087583) (lf 6376087583)) (node (lf 3277079) (lf 1107996566926999602) (lf 3277079) (lf 3277079))) (node (node (lf 15637881001) (lf 9372080982320913285148) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114897932) (lf 1157554859894734918) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108608430249) (lf 135249460641806) (lf 128108608430249) (lf 128108608430249)) (lf 3457353)))) (node (node (node (node (lf 106662426919046) (lf 3473749) (lf 106662426919046) (lf 106662426919046)) (node (lf 1433647) (lf 7822320294045380313118) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 17248993398) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 137454793089226) (lf 909811792090447892) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 113810124955783) (lf 900827137522073616) (lf 113810124955783) (lf 113810124955783)) (node (lf 1107989974287311014) (lf 9298077843139431333934) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134704470319301) (lf 909818389160312840) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684412239320891446) (lf 9002704744784033169430) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 50029859676187) (lf 8855193839290336739344) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341879) (lf 9298086864632337252424) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694811) (lf 1044912086343385100) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345131228) (lf 108861986488346) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270353) (lf 8855401009271242670104) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 270356) (lf 1646665) (lf 1646665)) (node (lf 778321) (lf 909805195020632078) (lf 778321) (lf 778321)) (node (lf 3211559) (lf 8707908145663846449220) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4899151881) (lf 3228003) (lf 4899151881) (lf 4899151881)) (node (lf 3288719377) (lf 7896026211044618059816) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378728590) (lf 1107962482066030600) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1080994218401956012) (lf 107756703334420) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 114908697059469) (lf 900827139132686376) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622761) (lf 9371765743541136310324) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415315) (lf 909834881834975240) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440295481) (lf 1107967979624480790) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 120407194820747) (lf 7896107262643771342864) (lf 120407194820747) (lf 120407194820747)) (node (lf 466993) (lf 9150666037728258162766) (lf 466993) (lf 466993)) (node (lf 120410684874907) (lf 693631311784656908) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056895) (lf 909818389160411174) (lf 1056895) (lf 1056895))) (node (node (lf 100617059377319) (lf 7822203199355556839452) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906181) (lf 10335035418) (lf 128107668906181) (lf 128107668906181)) (node (lf 1712289) (lf 9076491716680959082510) (lf 1712289) (lf 1712289)) (node (lf 3522863) (lf 115462009143366) (lf 3522863) (lf 3522863)))) (node (node (node (lf 42333143965709) (lf 3539313) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686353) (lf 9298086847040151207976) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 107756703088648) (lf 14027448465) (lf 14027448465)) (node (lf 16577880275) (lf 1107993268392067092) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 963882483530252364) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 9298113876334496874550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191327264458147414166) (lf 1126010965704917000) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827377979451) (lf 9002956946363166375958) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 121508719730829) (lf 8855139800492854706200) (lf 121508719730829) (lf 121508719730829)) (node (lf 2105505) (lf 17247141896) (lf 2105505) (lf 2105505)) (node (lf 14832853197) (lf 945832893065084940) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 1044942872669356082) (lf 3514795) (lf 3514795))) (node (node (lf 57727649128487) (lf 7822338307344378200092) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634058124478226456770) (lf 2105394) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1908841) (lf 9224254820455253835790) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 9224471026222716846154) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 65424767508531) (lf 9372026947921477763116) (lf 65424767508531) (lf 65424767508531)) (node (lf 8929206034056162730178) (lf 1098960780235292680) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 1108013059601661972) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7895918115861830975622) (lf 7600743184681767469072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685107373) (lf 9150512904345811009594) (lf 12685107373) (lf 12685107373)) (node (lf 14564384969) (lf 1126034055449444360) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034555501002938) (lf 9224119719063502241818) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 105014032031895) (lf 7600878297068635340824) (lf 105014032031895) (lf 105014032031895)) (node (lf 1468220762757857351) (lf 1157554856002420748) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523604047) (lf 9002920912068589207564) (lf 8523604047) (lf 8523604047)) (node (lf 3408153) (lf 1126015363751493682) (lf 3408153) (lf 3408153))) (node (node (lf 163834346455084) (lf 7379454321087469649950) (lf 163834346455084) (lf 163834346455084)) (node (lf 121509793849541) (lf 17248632906) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835670185) (lf 747680004065902612) (lf 136904835670185) (lf 136904835670185)) (lf 3244363)))) (node (node (node (node (lf 172045) (lf 3473755) (lf 172045) (lf 172045)) (node (lf 11142112670088899641358) (lf 7822347315643144585246) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 43435743043599) (lf 1157562559697469558) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722466349) (lf 1125984577425457172) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7600770206283894702214) (lf 878304192119652376) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1107989974220062870) (lf 9298086850338686091310) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 990910679573217476) (lf 1098969576328445960) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775308983) (lf 7231871356900223533078) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1270064576834289691) (lf 7379481334988652527632) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819325103) (lf 8855401035659521736776) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 1125976880844013580) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089087) (lf 115459056353306) (lf 2089087) (lf 2089087))) (node (node (lf 1319057) (lf 9372080980121890029592) (lf 1319057) (lf 1319057)) (node (lf 57729259986953) (lf 141304022384660) (lf 57729259986953) (lf 57729259986953)) (node (lf 106390194915959185433296928) (lf 1098956382188765198) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457321) (lf 129755526299716) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40134926016521) (lf 3178857) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288670225) (lf 9371765736944066543656) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 693632409685573640) (lf 5436465225) (lf 5436465225)) (node (lf 62129722695729) (lf 127550328553492) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 936845490254913676) (lf 900827140072210486) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16711622825) (lf 7896044233139708969014) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415255) (lf 1098986069003108360) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775554793) (lf 107762206408726) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8043492070650799079562) (lf 7822347307946563190800) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564861) (lf 9298239993616737894484) (lf 1564861) (lf 1564861)) (node (lf 8191345281055680184474) (lf 84671790792716) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105599) (lf 107763280150566) (lf 2105599) (lf 2105599))) (node (node (lf 127005875314855) (lf 7822239228152575868956) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044953874766045380) (lf 1157560354500165658) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1990887) (lf 91268994875406) (lf 1990887) (lf 1990887)) (node (lf 3277107) (lf 135253218738246) (lf 3277107) (lf 3277107)))) (node (node (node (lf 95117487743115) (lf 3277175) (lf 95117487743115) (lf 95117487743115)) (node (lf 168229171789875) (lf 9298122875837170237480) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948553) (lf 134148203380744) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867093) (lf 945866977925742612) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47832447049751) (lf 963886881576763476) (lf 47832447049751) (lf 47832447049751)) (node (lf 137451705696443) (lf 9298239977124063477814) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076798001593970114710) (lf 1126015363751493640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827243630683) (lf 9003074039953478221846) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 990895282853224588) (lf 7600770210677578252312) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1663171) (lf 141302814277640) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 1125976880844259340) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 909835981346619442) (lf 3293453) (lf 3293453))) (node (node (lf 10920724719606218145800) (lf 8855364982673246896156) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8634058124478159274122) (lf 1157533969039278148) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500509225) (lf 111060204470286) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 137453047332946) (lf 3547567) (lf 3547567)))) (node (node (node (lf 43433863667727) (lf 3539325) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633258023) (lf 7600878309163263246382) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929206034056095482002) (lf 84665750994952) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863572) (lf 16509747220) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7896026205551422750854) (lf 6198808649475800924176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058205) (lf 8855419042361449857082) (lf 12685058205) (lf 12685058205)) (node (lf 16711885013) (lf 639588116256112652) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 945840589646479386) (lf 2072701) (lf 2072701))) (node (node (lf 105014031999119) (lf 9371765728147973521432) (lf 105014031999119) (lf 105014031999119)) (node (lf 118211393167559) (lf 1157559254048997388) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070927) (lf 9076842996352382992396) (lf 14967070927) (lf 14967070927)) (node (lf 3522841) (lf 16375513138) (lf 3522841) (lf 3522841))) (node (node (lf 7315267629) (lf 9297915704756752678942) (lf 7315267629) (lf 7315267629)) (node (lf 121509793849485) (lf 1157559258746617938) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117020816129196200) (lf 909809593067159572) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3391821)))) (node (node (node (node (lf 10134610055) (lf 3408225) (lf 10134610055) (lf 10134610055)) (node (lf 104465417232550) (lf 7379481348182792060968) (lf 104465417232550) (lf 104465417232550)) (node (lf 114912858300559) (lf 693631310173929480) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429734148749316948012) (lf 909818389160312852) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 7600842271574514024582) (lf 878304192388087836) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639541) (lf 8855401021365870575662) (lf 8120639541) (lf 8120639541)) (node (lf 65426915254355) (lf 108856349179912) (lf 65426915254355) (lf 65426915254355)) (node (lf 9372063017957968363702) (lf 882787994900512790) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 102814874558611) (lf 7379517363785671557136) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292319) (lf 9371927886321861476428) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139035) (lf 7231799293808627335180) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578889951) (lf 9076843004048964386842) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1474728) (lf 8855148809891132719132) (lf 1474728) (lf 1474728)) (node (lf 99135754527527676485877768) (lf 10066599958) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105567) (lf 7305586271203111387150) (lf 2105567) (lf 2105567)) (node (lf 3260715) (lf 135253084520516) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13624254603) (lf 3244397) (lf 13624254603) (lf 13624254603)) (node (lf 11879702697) (lf 7896107275837910876200) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 945833992576417800) (lf 7583965261) (lf 7583965261)) (node (lf 132507057856721) (lf 135247849472020) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 115459056910483) (lf 900827140340645946) (lf 115459056910483) (lf 115459056910483)) (node (lf 4094124059) (lf 8855337975369133785142) (lf 4094124059) (lf 4094124059)) (node (lf 135804116164807) (lf 13288128520) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456441) (lf 108861718052886) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8043618172539877081226) (lf 9371900831738748370960) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2105535) (lf 9372026973210245202010) (lf 2105535) (lf 2105535)) (node (lf 6241869853) (lf 7231871351402665394188) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 115459861659686) (lf 3219847) (lf 3219847))) (node (node (lf 127005875298439) (lf 9371765730346996776988) (lf 127005875298439) (lf 127005875298439)) (node (lf 1486246157188956235) (lf 11140382753) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 133056612319426) (lf 945833992576712718) (lf 133056612319426) (lf 133056612319426)) (node (lf 3424565) (lf 9224317903835385970762) (lf 3424565) (lf 3424565)))) (node (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325524299827) (lf 7527055302971760164908) (lf 64325524299827) (lf 64325524299827)) (node (lf 1522266157846528083) (lf 747680004065902600) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675407239156768852) (lf 1107996566926999572) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 87421443301511) (lf 1144046259834699888) (lf 87421443301511) (lf 87421443301511)) (node (lf 137451705688218) (lf 9372080996614564446262) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973401625) (lf 1126027458379579400) (lf 5973401625) (lf 5973401625)) (node (lf 13946297033705294348346) (lf 137449020801046) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 52228882915343) (lf 6715371531134182948888) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459212463857270853) (lf 2105352) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353181) (lf 9002893890470824935436) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 945866977925742642) (lf 3457297) (lf 3457297))) (node (node (lf 12416524455) (lf 9371900838335818137628) (lf 12416524455) (lf 12416524455)) (node (lf 59929625469003) (lf 13154394180) (lf 59929625469003) (lf 59929625469003)) (node (lf 1621361843598065704) (lf 127552879132686) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3260743) (lf 137455463252086) (lf 3260743) (lf 3260743)))) (node (node (node (lf 96216999387271) (lf 3441023) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104730989123407757334) (lf 8043618181331607306286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 46734814781461) (lf 1044919782924828680) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982617780) (lf 6125012669280108625942) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 84628054252200188107194376) (lf 9297861653864642740240) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091037) (lf 9372026955618059157562) (lf 16980091037) (lf 16980091037)) (node (lf 16711884953) (lf 9076437672385918910476) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658288700) (lf 1107970178647736346) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7010483411371519295630) (lf 8855337958876459368472) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 118210990497927) (lf 1157516373229092878) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587351) (lf 137448349712396) (lf 17114587351) (lf 17114587351)) (node (lf 3326235) (lf 108864805060676) (lf 3326235) (lf 3326235))) (node (node (lf 11879686285) (lf 7822203200455068467230) (lf 11879686285) (lf 11879686285)) (node (lf 130306155323533) (lf 1157560359734657128) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742795) (lf 10066509844) (lf 7315742795) (lf 7315742795)) (lf 3195219))))) (node (node (node (node (node (lf 1204363) (lf 3375445) (lf 1204363) (lf 1204363)) (node (lf 15906218125) (lf 8043618172535514284062) (lf 15906218125) (lf 15906218125)) (node (lf 8707854109071898132676) (lf 1157562559026380908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846266603) (lf 84665750994964) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124955787) (lf 878288798419763216) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802505322647) (lf 8855337970971087274030) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704738771155) (lf 91262820859912) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826975031351) (lf 8559982887014198624278) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118759605141657) (lf 7379454313390888255504) (lf 118759605141657) (lf 118759605141657)) (node (lf 8523341883) (lf 7822347338732888768584) (lf 8523341883) (lf 8523341883)) (node (lf 52232909905947) (lf 882782497342128140) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067245757) (lf 9224254827052323602458) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270367) (lf 7896161310237346398232) (lf 270367) (lf 270367)) (node (lf 8486430125394151096454) (lf 17247387668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9371950412022486253726) (lf 747675606019375118) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3359007) (lf 9002956971651933814852) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 1450033) (lf 9297942731852075089960) (lf 1450033) (lf 1450033)) (node (lf 122609439662223) (lf 1044912086343319560) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104127393965) (lf 1098969576328445972) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 82209907429036952849072136) (lf 927848736225869854) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 9298239972726016966702) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907479) (lf 134148203626504) (lf 65427317907479) (lf 65427317907479)) (node (lf 2039929) (lf 1062931982679687190) (lf 2039929) (lf 2039929))) (node (node (lf 102815008776339) (lf 8043618164838932889616) (lf 102815008776339) (lf 102815008776339)) (node (lf 9371806279240076607646) (lf 8855401038958056620110) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245001371) (lf 82472767504396) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061709118423230) (lf 137449289236506) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 161631296618535) (lf 9297915703657241051164) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107132035271) (lf 141297579343898) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105561) (lf 693632411296284686) (lf 2105561) (lf 2105561)) (node (lf 3457325) (lf 9002920943954426413126) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 7896134297435675148328) (lf 16174686381) (lf 16174686381)) (node (lf 14027448525) (lf 84664140333064) (lf 14027448525) (lf 14027448525)) (node (lf 16846332147) (lf 1044942872669356052) (lf 16846332147) (lf 16846332147))) (node (node (lf 46732801155093) (lf 954873085252239432) (lf 46732801155093) (lf 46732801155093)) (node (lf 8254873651) (lf 9298086854736732602422) (lf 8254873651) (lf 8254873651)) (node (lf 135804653068439) (lf 13556596744) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445854496202495295672) (lf 9224281846451064619030) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85837127663781805736230924) (lf 6715317487938654404632) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515681) (lf 2105377) (lf 1515681) (lf 1515681)) (node (lf 6241755165) (lf 882782497342373900) (lf 6241755165) (lf 6241755165)) (node (lf 3416479) (lf 137450094542886) (lf 3416479) (lf 3416479))) (node (node (lf 1035927981531652230) (lf 7896107269240841109532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410282221707) (lf 141303082745906) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577781927) (lf 7748515294555805351950) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 134153975529546) (lf 3350935) (lf 3350935)))) (node (node (node (lf 918828891648401546) (lf 3277179) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16443220149) (lf 8043699245025388494892) (lf 16443220149) (lf 16443220149)) (node (lf 118211795902611) (lf 945838390622994440) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664576213) (lf 1126015363751493652) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782145171) (lf 6420151563962208682000) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 9298077849736501100602) (lf 8389107757) (lf 8389107757)) (node (lf 5973286937) (lf 16509747208) (lf 5973286937) (lf 5973286937)) (node (lf 140204578660539) (lf 91269800181786) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 86441664369572614550798350) (lf 8855220865286147522584) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 116561924366530) (lf 1157516373094875148) (lf 116561924366530) (lf 116561924366530)) (node (lf 6376054863) (lf 7748542315054057996300) (lf 6376054863) (lf 6376054863)) (node (lf 3293463) (lf 1126010965704917042) (lf 3293463) (lf 3293463))) (node (node (lf 1044936280432255142) (lf 6420223629252828135454) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 114912724082885) (lf 13288128545) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803273) (lf 137448483930126) (lf 136905372803273) (lf 136905372803273)) (lf 3490121)))) (node (node (node (node (lf 106505) (lf 3490133) (lf 106505) (lf 106505)) (node (lf 3288719399) (lf 8855337962174994251806) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 17249026170) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 945840589646282772) (lf 1941613) (lf 1941613))) (node (node (lf 113811198697607) (lf 954870333050617872) (lf 113811198697607) (lf 113811198697607)) (node (lf 1107989974287310998) (lf 9371864819434403758126) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 134704738771141) (lf 945847186716147720) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684415537855774774) (lf 9076491721079005593622) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 50031738724379) (lf 9297915697060171284496) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 7896161336625625464904) (lf 4228243487) (lf 4228243487)) (node (lf 67626072629275) (lf 9395404812) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345000124) (lf 9002902905366661087258) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319071) (lf 9298122867041077215256) (lf 1319071) (lf 1319071)) (node (lf 57729259987013) (lf 1318932) (lf 57729259987013) (lf 57729259987013)) (node (lf 778273) (lf 945833992576466958) (lf 778273) (lf 778273)) (node (lf 3309863) (lf 9003056050843736145988) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4899282953) (lf 3260771) (lf 4899282953) (lf 4899282953)) (node (lf 7583703087) (lf 8855256902879259574312) (lf 7583703087) (lf 7583703087)) (node (lf 999913480378695822) (lf 1125976880843948040) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1135037413930401964) (lf 108856349179924) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 936836693155233932) (lf 1135014319756378152) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12416622745) (lf 9371864822732938641460) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748119) (lf 945863679390810120) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950812216) (lf 1125982378402398230) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120409073901723) (lf 8855337954478412857360) (lf 120409073901723) (lf 120409073901723)) (node (lf 1056825) (lf 9298239990318203011150) (lf 1056825) (lf 1056825)) (node (lf 138003407855771) (lf 7231817308207136849932) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056893) (lf 1062940778772709414) (lf 1056893) (lf 1056893))) (node (node (lf 96218610196615) (lf 8855220867485170778140) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560262142083443769540) (lf 10805788698) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9445732885817342951584) (lf 9224065669270903930894) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162419) (lf 127556637229126) (lf 3162419) (lf 3162419)))) (node (node (node (lf 42334217707533) (lf 3178869) (lf 42334217707533) (lf 42334217707533)) (node (lf 32439284441139) (lf 8855392010868080934952) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432137) (lf 115454224007176) (lf 14027432137) (lf 14027432137)) (node (lf 16846315731) (lf 1126007667169984532) (lf 16846315731) (lf 16846315731))) (node (node (lf 30238650343447) (lf 1135019269370642508) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001394393243) (lf 9371900852629469298742) (lf 138001394393243) (lf 138001394393243)) (node (lf 9076798002144061571222) (lf 1044950569250865160) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732002907) (lf 127553416003606) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 846764701413228684) (lf 6198817661073102192664) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445588753034933305504) (lf 141300398063624) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353243) (lf 1044912086343630860) (lf 16980353243) (lf 16980353243)) (node (lf 3547567) (lf 13153894450) (lf 3547567) (lf 3547567))) (node (node (lf 31338833174537) (lf 9298077833243826683932) (lf 31338833174537) (lf 31338833174537)) (node (lf 8043708269824413548682) (lf 141303619682354) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642313) (lf 108861181181966) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 127557442535506) (lf 3473729) (lf 3473729)))) (node (node (node (lf 25840603766799) (lf 3441021) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508519) (lf 9372080991117006307372) (lf 65424767508519) (lf 65424767508519)) (node (lf 8043744303020015894674) (lf 1107967979624251400) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028021) (lf 1126027458379579412) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7896026205551489900690) (lf 7822104113566684741648) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12685107357) (lf 8043735281518988918842) (lf 12685107357) (lf 12685107357)) (node (lf 16711885015) (lf 1126035154961088520) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034554964132026) (lf 882790193923768346) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 105014032031887) (lf 7896026202248525037592) (lf 105014032031887) (lf 105014032031887)) (node (lf 179225630408775) (lf 9395511308) (lf 179225630408775) (lf 179225630408775)) (node (lf 6375989279) (lf 9076707888363561631756) (lf 6375989279) (lf 6375989279)) (node (lf 3424537) (lf 15570108466) (lf 3424537) (lf 3424537))) (node (node (lf 163834346553388) (lf 7822176178857304195102) (lf 163834346553388) (lf 163834346553388)) (node (lf 130305886871749) (lf 1157554860700041298) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117024664621465800) (lf 82466727706644) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3260747)))) (node (node (node (node (lf 565261) (lf 3490139) (lf 565261) (lf 565261)) (node (lf 97318524477583) (lf 8855392005370522796062) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104501263) (lf 639588113840177160) (lf 52232104501263) (lf 52232104501263)) (node (lf 68726792233005) (lf 91262820859924) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7600842263877932630150) (lf 900827138058944536) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655849) (lf 9371873826633658515502) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269854716114) (lf 1107976775717404680) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 135805995245751) (lf 8707610882799672016918) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 87421711769747) (lf 7822203192758487072784) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325087) (lf 9298239987019668127816) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139091) (lf 5682272791614206427148) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243728959) (lf 9002956948562189631514) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 12148121769) (lf 6715326497336932417564) (lf 12148121769) (lf 12148121769)) (node (lf 57729796874309) (lf 1157516373765963798) (lf 57729796874309) (lf 57729796874309)) (node (lf 1827037) (lf 1107963581577723918) (lf 1827037) (lf 1827037)) (node (lf 3522857) (lf 9003074065242245660740) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134926082057) (lf 3211625) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703081) (lf 7600896320263237877800) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 747675606019325960) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132188794928) (lf 129749620244500) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10403111059) (lf 963877534855512118) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 8855274924974350483510) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 1107993268392067080) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775554777) (lf 9076680872263355498518) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8043618172539944263826) (lf 9298086833846011674640) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1564857) (lf 9372026969911710318676) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 9076491715581447454732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105597) (lf 108862791794726) (lf 2105597) (lf 2105597))) (node (node (lf 127004935774343) (lf 7896026204447548293148) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663051) (lf 1157562553523453978) (lf 1663051) (lf 1663051)) (node (lf 1892547) (lf 9076545759876487626766) (lf 1892547) (lf 1892547)) (node (lf 3309875) (lf 137452242026566) (lf 3309875) (lf 3309875)))) (node (node (node (lf 112709673787531) (lf 3375481) (lf 112709673787531) (lf 112709673787531)) (node (lf 168229171806259) (lf 9298239969427482083368) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027399313) (lf 135247849226248) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 1044946171204288532) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252030385236410391) (lf 1135023667417153620) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1126004373065261210) (lf 9372026953419035902006) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1777753) (lf 1062977062656868360) (lf 1777753) (lf 1777753)) (node (lf 69827243630651) (lf 9224434968838395494422) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1302559) (lf 7895918115857467949080) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 141303082745864) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 7305793435686459179020) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 945864778902454322) (lf 3293455) (lf 3293455))) (node (node (lf 89464347826477860678582280) (lf 7896161312436369653788) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1679437) (lf 1157552660737228868) (lf 1679437) (lf 1679437)) (node (lf 1621361844068098120) (lf 9224281842053018107918) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3293509) (lf 9224435013918372233320) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1216014783430770703) (lf 3359103) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 65424633258007) (lf 7896026214343152943150) (lf 65424633258007) (lf 65424633258007)) (node (lf 1744981) (lf 882790193923571720) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863540) (lf 16778215444) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 13745439023113) (lf 7379400270195359711248) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091061) (lf 9298140900131284402234) (lf 16980091061) (lf 16980091061)) (node (lf 14564368537) (lf 7305550241306580729868) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084845) (lf 1062934181702942746) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 122606218043535) (lf 7600959361861928157208) (lf 122606218043535) (lf 122606218043535)) (node (lf 127007486189767) (lf 1157562552583929868) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114587355) (lf 9003074034455920082956) (lf 17114587355) (lf 17114587355)) (node (lf 3244315) (lf 16509747250) (lf 3244315) (lf 3244315))) (node (node (lf 7315365933) (lf 6862963501421172195358) (lf 7315365933) (lf 7315365933)) (node (lf 130305886871693) (lf 1157554862176436328) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117024664621220008) (lf 945838390622994452) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3457357)))) (node (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 96768768655502) (lf 7822203205952626606120) (lf 96768768655502) (lf 96768768655502)) (node (lf 114912858267791) (lf 747674506507681800) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788191944845393964) (lf 945847186716147732) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1187857) (lf 900827138327379996) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 9150548926545760272430) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907539) (lf 111055640870920) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372063017957968232630) (lf 891795194289471510) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 120407060603027) (lf 7822239221555506102288) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325175) (lf 9372026965513663807564) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066955) (lf 7305586270103599759372) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578889919) (lf 129752707727386) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1474732) (lf 7379454319987958022172) (lf 1474732) (lf 1474732)) (node (lf 99135754527527676485861384) (lf 10805755926) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1810649) (lf 7748308128972945932302) (lf 1810649) (lf 1810649)) (node (lf 3309867) (lf 137452107808836) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10403045515) (lf 3285391) (lf 10403045515) (lf 10403045515)) (node (lf 11879702673) (lf 8855337967672552390696) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 9529573384) (lf 5436448785) (lf 5436448785)) (node (lf 1153054011597586608) (lf 137447141163028) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 29139004497941) (lf 918841538850160698) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341811) (lf 9150485880549023481910) (lf 4228341811) (lf 4228341811)) (node (lf 118211661586583) (lf 1098987168514752520) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238745) (lf 9076689879462610255894) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1286173) (lf 9298122862643030704144) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 9372081016405773746266) (lf 1548473) (lf 1548473)) (node (lf 6241820749) (lf 7453232280287582666764) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 127554489745446) (lf 3252619) (lf 3252619))) (node (node (lf 819750800968704134) (lf 7527109337371195686940) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1486246157188972619) (lf 17248337958) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16577798375) (lf 1044913185855258638) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 127556905664586) (lf 3359031) (lf 3359031)))) (node (node (node (lf 112711552868493) (lf 3473785) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987412501) (lf 9371765739143089799212) (lf 64324987412501) (lf 64324987412501)) (node (lf 185823237144659) (lf 82466727706632) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675407239156768820) (lf 1126010965704917012) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 118208171548823) (lf 1144052856904466556) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124085) (lf 9150485882748046737466) (lf 4094124085) (lf 4094124085)) (node (lf 5973385289) (lf 15838576648) (lf 5973385289) (lf 5973385289)) (node (lf 13946306040904549089338) (lf 747682203894595610) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 34636696838159) (lf 7895963151853741735960) (lf 34636696838159) (lf 34636696838159)) (node (lf 117111747322053) (lf 141303619682312) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 9076680866765797359628) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 1044946171204288562) (lf 3490065) (lf 3490065))) (node (node (lf 15637749927) (lf 8855401011470265925660) (lf 15637749927) (lf 15637749927)) (node (lf 59928551710733) (lf 17248583748) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789404873) (lf 9076842997451894620174) (lf 132506789404873) (lf 132506789404873)) (lf 3293511))) (node (node (node (lf 113809185431687) (lf 3506559) (lf 113809185431687) (lf 113809185431687)) (node (lf 101717107859607) (lf 9150422825756193669166) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158293) (lf 10334978056) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 693636809342795798) (lf 2023543) (lf 2023543))) (node (node (lf 101165808427158) (lf 9371648630159615164432) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564735) (lf 9298276008120105762874) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 675616911396077580) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 1125984577425653786) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8191075032088930599054) (lf 9298059816646293913624) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 127008023109831) (lf 1157554856136638478) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967038111) (lf 9076897039547911536652) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 111063828348996) (lf 3375389) (lf 3375389))) (node (node (lf 15906250925) (lf 7379517371482252951582) (lf 15906250925) (lf 15906250925)) (node (lf 130306960629957) (lf 1157562558757945448) (lf 130306960629957) (lf 130306960629957)) (node (lf 893035) (lf 1098960780235292692) (lf 893035) (lf 893035)) (lf 3227987))))))
set_option maxRecDepth 524288 in
private def p29615 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b3c32a8b7497c31cd439d8ad70e722b6c2e88a35032e2f823bac74f0ee92f8639a873915b61cdc56e8aad0cae2fd42d385a309262f84567847d17252ffe39d85910e6e18ac8628bfea1931ce439b90c7832e19da5ffc5a70b46125439a873915b61cec56b85d1146a1cdc5ff50c58e761cdc2c886290c561cd456b873915b6173c56085d1146a0d7c5ffc1970cf916461a48343218a164432982688b23431c30385b30c1e1cd439d8ad70e6e2b7439585ab0b4e011c1038a5f0c622ffc11982e703f6100c3d287a70e8e1d2c42188710e02164431d85cd0769431e86286070c1216e42d9860f0e6a1ce456d873b15ae1cdc56e872b0b56168c1a6834302aa26f42a482e90e0221ac3a3884316ea19d45ff90910c622b0c0cb843d146a08dc2e8863aa18b16e439a873915b61cdc56e8aad0cee195c8628b7497ff1cd419e834305aa2aec39c8adb0e762b5c56085ef0b9e2f165e282c717fd2b26564856f1409304e60982c7179d4316023860f0e6a1ce456d873b15ae1cdc56e872b0b4e168c1038a5f0c6208cc17381fb08061e9c24c874b159e21c432a85410e01430e415885896eb2e4c00a8b74a183169c1a68349020d42fe2d1834d0686055285ec0bb001942ee1a1833d0cb60b5a85cc343067a193c16a50b18c9e42c285bc03f027942d67f987fea1671e340d550b18e6e1cd4374852f0cb542be139873ca1530d2c19e8023003a086a416c4bf07151e6e012838a8e7f07b43cd873f105a42a2856c0bb215700fc00650a98c0a16c2853c1f31505429639a85810b5d04ae18b812b03050e2e1a9838aa12f113c84b50a38b3a10ba090c33d0b3a060a08ec121023a0032850c03b00cd427e0c88150904716544118482a13b0bd40c8811f02a1426e505853492a301cc0388950a133191c2de509786be0ec209cc4f3092d04de09c8007026d42561a884490aea423c35185af078213cc1b350938c960a3a848c35f0aa61022847c54b0a9a0d9a4b2c95500de25927f2c0111c212a0e2d88fe503d91a8e22486a30b5d282e23784710c9e14e24fdca0b00e601c44fd4a0b941601bc541508d86a20d9283dd07b0665422e322869c8d470e8c215437986a60de4006469f8d3e16d4351508984e638a2843c03b00c542161638256a06f1d3c4134763a06e1d8a841c74910b542062ca878110da207283fc1af043541f60c8855b00c2054a411c81d10da20223fcc74d104616523d4c5450c2e07ec1f287a9104a1fe283dc7c920f321e443b5077878214d283ac8650ec541ce0f38027076541c627c86c4a0df1ffc3bbc8530eed41b619c83350c0e082a835c6070c5d41a62f686c6a0cf181c3165065832604142d3834ea0c717b433a47bd828e098c3c1885d0f79418632585bca0bf170c2de40ff832603fa82ec35f0769416e30385bca0b31564389505786260b4a823d0470ec5415641f879ca0a717242de50138bfe07ba082c193020905f60c7831702f940261a885bc967f1fb43ff4b03801e0044682471b8e5a15a438d47c390f21f0a1c1c35307052be6396871a905721b43c0461b8e5e1ccc30d4741822a1de43a087ef077d1fee1a883a507051d9643c87fa8db7084c80481ec8daf404c1de46d58f1a069a368c82b0b611b3e41f87648253168c2ce834d067a04a429b80b903011b2e39b87350d961b4436b86db167d1b2e39b87350d962be43678b028d971b543658af68fbf20643ef47a1842607c23a1c7430f41414630283bf202607c23f5c7eb06dd1e463a18790a09f12fc01280f4a0031054800473d8e7a06aa569c73b0e72174c2ea8ad2a09b1f641b9504b81720032824c4a106e6118c3ecc7d9208f21943fe50018bfa40523f6c8530fd9196e39b873506860cf4800865b05a61bba822c497159d196e32d8bcca0870d541f88366a0830504089503984aa40ec23048039032200a417c82f0b6140162d88461105f20bc400c83f1001196e81c9001200a191c325865b17e540fe1d285ee8cb7196c6054bdf858a40d232dc5a30b3a14d481f81a1067a0d2414684ff0cb61d0441785b117be17fc6004bdf8e761cdc31483ef07ee2f7c00b8b728cb71ce439b87b51002094c32d84608f1b16c43c68865105540fe13a8c0ca00b400439b8735200940f623182572077200c40c87b6a073400439b87350c9e401680286eaa06f21943d8503584ea407e2d8901f04ad196e32c865b15b11cf63c6873d0f62095a819c0c7172540c639d87390b56169c2e083b10bed40be7ef87b0a05b094c3d8873d0f1a06a2815c273174940a613a8256a04f20bc2d85025a03e16c27f1cfe30fd9408e12f90218b62095480fc82f203b20fc3da501b9fce07ba80cc039012d405e1eb900c95571a1c55550078072401a80acff1077d404e3cf901190321fc2807c3db077940367f883bca0131e6439e878d034d401e010800c9fe33fc43f650018b7216cc800882b0e7a1e348039008a0170dcc3f5cff70fd5402639d8739035207242f88bf903a22d72803c7390e6a09ac34e8c0d04ea2f32802c343067a0b4a801cb9100222d72800c5f90b613ffe13d81a89ffb00740064ffb807200327fcc82b1fef21943ec4ff58b623f940f84ff390a61e6a7f8c73f1fdf20b42d84fed83f20f7c5334feb8b7616e47f4c4bf08e93f9e2d88fe58f363f8e429882c9fc31e647efc8650f19) (ReplayFast.packedGroup 6 0x297c11986130c7621143a4885b218e1aca21ec43d0e721cdc39d80810bde16d433b87f7832e17da0aec0470e6a1cec56b873915b6020456085cf09ca110439582a30d66216c3a4815d03161d6c4de805d124608e4054415d808e1cd439d8ad70e722b6c0408ac10b9e139439b8add0e56433c0ae86111246017c561443d8e6a1cec56b873715ba164439c8adb01022b042e78bf70c222b0c3098a5f0ca613942d3834d069210f4023805f00c2248c4de90c702b910f639a873b15ae1ce456d80811582173c39b8add0b222fdc3098a5f06960d0c105432b8e6a020445d83650e6e1cd456e873915b62b3c32a873b15ae020456085cf0b2216ac2d1832b158610340238a05087a1fdc6014a058b4616ac2c887350e6e2b7439d8ad701022b041958ac3081a011c39c8adb0b9e2fdc3fbc61314be017c0308923137a434c150829d182628d221ec73b0e721cdc33a85b50bdd0cae308835b17b102062c887350e722b6c39d8ad70e6e2b7445d8be5158618440408acf0caa300c1b38bd90cea19245f7847d171502062d585a701020ecc2e68ad106b21cd439d8ad717ca2b0c21e873715ba18442a2873915b61cac5ff804707ca1fd43fb87470e96210c438863b065608cc11b870114be28d432b8c1281032b441ac85910e6a1cec56b873715ba2f945618611168a10f42a2873915b61cac1a58349067a0e945028bf70ba228d40f385c9038e2ffc02383e521961fd43a38759103a1654040892304722f8405240818e6a16ac1a6834b0166020c0408ac897ff1cd45f28ac30b560d341a580b5217e248a568cbff0b4e16ac1d88a050e6a1cec56b873715ba2f9456186110b22168c1a683491716041c24a897501ee2e6c05c84bf01e1281639a873b15ae1cdc56e8be5158618442c8859d069a0d2c1a48343067a0084012837d030a41945cd8ad1140a03444ba4be58e761ce42d585a718162f941af83b5206217c25f2c7350e762b5c6058a3517fe1cdc56e85a7069a0d245f286132192297a5f2c7370e6a2b7439c8adb159e195439d8ad7181628d42e8859117ee2f946014c0b97fe164439a88bb0b56169c2d1834d06960d241a18c0b21ae17341da83b303ce0d7c0138acf1716041c4ba80c101ee26f45cd815500b2054405b800ca1af302c2c890d718062fdc86c8be597fe164439a87390e6e169c2ce86750c8a19246028bef00262f641d28be50996128456850d98b22302c5ff835f00262f6286bc7350e722b6c39b8add0b4e168c3298655159e43561af84989817164439a873b15ae1cdc56e85ab0b4e168c30990dd14be42e44918c0b081a0ed402380610b9a26f48698acf219643540aec7370e6a2b7417485490e762b5c2228239031a1ce456d872b069a0572869c7370e6a2b7417485490e762b5c2228239031a1ce456d872b069a1954270815d8d66216442d87470e921e043ad881f028a02942ca810902ba01b40908a0498171cdc39a8add06be2b3c39c8adb0caa1cec56b861314be065c33e8c0a97ff164439a873915b61cec56b873715ba16ac2d38bff0b9a174451a8b57076a184c3088a5f1586065c1af8aad0cfa195c5af50bf8e6a1cec56b873715ba18442c88b6d009a42fc4de50c5808600320b0c0cd0e6e1cd456e872b0b3a0d3419e854905d216540a2833302c204240c08a0497ff164439a873915b61cec56b873715ba16ac2d190d70c26184452f8ac321ba4364869840d008e017c0308923137a063411c854905d22aec3ac87470f0205140a390c517fd437639a873915b6169c1a68349218d436e02d800ca1b31cd439c8adb159e1cdc56e86550e762b5c86b861314be2d545af867d0cea16d40cb85f09577011c02f8923031a2aea86bc59116ad43563298498a1a7164439a873b15ae1cdc56e835f158618445ab4bff8212164439a873915b61cec56b873715ba1cac2d585a70b460d341a1849902a2194c4de86b3219e050442d86130c221d2452f8ac30eb6103402f892304722aee22280a88b23164439a873915b61cec39b85a70b4618a45ff8abb09c213945678ac106be1252868c239088a18ea822c2e50e012aee5ff873b0e6e1644314862b0e6a168c1a68343208a2aec4de806102a92aee55d860f0e6a1ce456d873715ba1cac2d3834d0692433c863c2a3218d411639a873915b61cdc56e85a70b46194c32a9044a19f0ba42a486b30e022164866c86d10d5432e39a873915b6431627490c112e92ffe865873517fe28d439c8adb05422aec39585a7069a0d2486286b309d2431a865c7370e6a1ce456d8add06920d0c329865704d22ab2864d0b9124600c4863c10712e942e62d5834d069642e2862c7350e762b5c11b87370b2218a43158abb0c1e1cac2d5834d0696216c3a488450c76111449190b980be02d25ffc73b0e6e1644315873917fe192486347d790321f5a5ffc7350e761cdc2c8862b17fe304e0cb8aac97ff1cd439c8adb0e6e2b745bac65718152aee2c887350e722b6c39d8ad70e6e174451a8b7515761924864862a95772dd439a873b15ae1ce456d85cf1582174451a85cd0b221cdc56e88bb0b56169c1a583490c56065c556865703ce0ecc2e485bd2172193c6098aba97c301b41104b758e6a1cec56b873915b6173c56085910e6e2ffc315862917c2100c1af8b7497eb21744374b758e6e1cd456e873915b6)) (q (ReplayFast.packedGroup 6 0x1b2429c8b3c95931cd439d8343067a042c1698afc958321e43df4407869a0d242d3810280b31cdc39a873b16861cac2d585a30b3a0d34560804700b6016401c803b00ae00f453689e30242250c20382e70a92286c2218ac9167a14e4303862a959306240868565158742040a24ac18e761cd42d585a3069a0d2c1a18409078e010402183c3167a02c40a981211662250c4f18a1b00e204345bd4abb89462cea557c22f0c752ab6020839e951f0c2c199414785d2051a3d3c657208910f63d3843d17aa0e545eb4163979e2f041a4833d17460a2c0b14a6f9426206a534c76f10ba207a52fc74b0eb903762d3834901ba0412521c78702cd28d64208a1390f21e1a502cbf5101527463d8885190ca21424c0c26b0d1d24ce164901e91a3117c81d825290bf1ce439a85c50d39211e01d81208f771ce439a8349067a0a2c14686450b8a132434d47a7887a0e6c3d346178e761cdc39a86170f762d0a422c5b90ce91f8e05a89428f7b1a1459d47bb8c2a29ba30bc73b0e6a185a3d3c39117c51e8e39d87390bee1cd45a0899314b22c642ea803716a91d665e8902b1785185e308861714d90b063428ba484c3195c81942338d661eec436885882c709cc040409f8e9e1d8202ec73500ba290c39c873b06960d2419e809f137a17c42df821d051a2a3c04081a3177d05867fc85b0813f1ce439a8b210e762c7c02e8a430ba22fe202ec845008e1cd4468873916421cdc591873b163e1cac02e8b0509ca11042e7809f14d2065c55783630cae0b9414e86b310b21d1c3dd826102c22fec50285ee82c31ce439b85a70b4619dc33e86490929027e119861302c1017639a873916421cdc591834906860174329865704d22aba02ec845008e1ce439a8b210e6e2c8c2d585a7069a0d2c1a4809f126602cc01c805d13a201a42a482e9032e2abc14e8163017e1f8a0b1c1890f7901762d5834b069a02cc0368845008e211c39a873716461cec58f872b0b4e168c1a4834300ba29a4119861305ce2d145ab81fb0f461e9c3a8874b0f0e21c40838b8b02a21c044c080f7021216245cd816302d6284a04fc8450b460d341a1809f0582065c035806700760542160c7350b4e0d341a48aaf0fc61ce439a8b21053a1cdc59182e50e762c7c11c818d108a234439585a3069a0d241a1833d09d21d6405f89d102a200ec42f87470f7621ac13082c106661f343a4885b0d661abc2e6867f124604740068ae9016e093c147808085831cd439b8b230e5628d4509811902362ba458e82c10a761bf251ac73511a20d2419e8305061e0c2c5748a8f010204740d790a90515217e39c873516420a7439b8b2305ca1cec58f8239031a234439587cb10b20ccc35985cd124604740068ae9022e0c1450947598e721cd459084e9053a1cdc59182e50e762c7c2228239031a2114023872b0b3a0d3419e82630f761d1c3ac876d0f96029407c833300da03340af81851425211639c873516421cec58f85a70b460d341a48343108a1744521885f032e2abc0aa89d1020e260405f8b90924716ac2d3834b069241ca42fc7350e762c7c51a8933108e1cdc59185a3069a0d0c534861316da012c0aa89d0908b1cd439c8b210b460d341a1815513a2248c52182a10e6a0d342d38349146a24cc42f873b0e6a2c7c22282370e5607643c98749108a18e251ac5ab069a0d2c05a49238e6a248c55788470e6e2c8c39d8b1f0b560d341a5819714d202d42c88932937b1cec39c85c303be17c2491c923108e1ce439a8b210e6e2c8c39d8349067a096432b8a35180619dc5e385b50c8a17c460281df137a2eea51ac7350e6e2c8c423873b163e0d2c1a18613041629a2502c349067a170c2df8bc1182226f61468275010126ce342845e92472dac00a8b88905320a42d848bb8b623f8c1dd48478e721cd4590873b163e1cdc1a1833d0c62211c31485b30c0e065c2f88a4305aa17445e28ae890bf00c43f148478e6e1cd439c8b2116462abc5ba873b0e721cdc33b85b90c511fde3c0886d0ed91f963a588468fc7041c4c04591827e07cc309804b00d62db221ecb51169e0e3c5aa40c7818e03044d9439f803e0032195c34b02bb0d240f340818e761ce439b87350e56169c2d18add15ae2b6c0408ac1088213942e7832b087a057452f82330c2618ec42287490fc616443f2839e8b2316440238735218225d40408ac10b560d341a58033016a248a2c8c7350e762b5c0408ac108821ce456d85cf0e6e2b740ae8a5f0c261cac11981618c76210c3a387a505ce07ea0aec7350e762b5c39c8adb01022b042e785910e6e2b740ae8657155a0584561861117ee1cec39c87f68fcb0d6424c41618e6a1ce456d90c112ea0a8c0c580811582139439d8ad7088222ec3f2804700c2017c4de892304722aec3ac875b0eba1d1c3a4874b0f021dbc3e7882102c203ea3f2c8bb0e6a1ce456d873715ba057432b8aad218225d4151873b15ae020456085cf09ca11042c885ab0b4610341ac8197073e28d43f4823703b21e5e3a7879682bb1cd439c8adb218225d4151843d0e762b5c0408ac10b9e139422085910e6e2b7439585ab0b46300c359861110be2b0c3a587e511760e7c0ae8359081922ee39a90c112ea020456080332172248a21ec7350e762b5c39c8adb01022b042e784e508821cdc56e872b0b4e0d341a48653087a) (ReplayFast.packedGroup 6 0x1cdc39a873b16860b9c0458a1b00aa01ec39c8b412182264c15184e903161cac04081c7019e0c2c0478943046200cc19980fb0f9a028e42e876e811f16ac1a6834b010602ca045c0a300f61cec39a88dd06920cf4045808f051e038c006408f814601ec39a873b11ba003439a873b067a16741a6808b00aa0a240c081090cfe1ce45a090c113260a8c274818b008e1cdc5a1872b011e02ec4f181170a920ba4329814521861aba045c0550e6a1cec86089930e72022c2e3869d0c8a193408bc7370e6a1cec5a187391682169c2d18349068609a424b811881170204051807b0e6a1cec46e808b001903964f18549017e051c3fb80f8818f2d7c07b8b9281171cd439c873b1682169c2ce834d067a022c3428b3b01ca133c05d818081470d3401c884681171cd439d90c11326169c2ce808b016e02ec5d284cf0465022e2ce834d067a022c0c0408f8b460d341a1811702a1022e066805503421cd439c873b168243044c982a309d21cdc5a1872b0b460d341a1833d018e054432989e30d5e1524174885710b21d443a387bf10d609f437e83010d92015e16b8afc80ab01ec39d873511ba1ce45a0808f00aa003405b80571436038c072808116761a7c3428bb517862f4432d90bb182a0b2457e40578e6e1cd439d8b430686023c03d88dd00aa003405b85a3069a05444f182e92182264c0638653019a1ce45a082a309d2062c395834b06920cf402b87470eda1f2c42c80fb0d661abc2e6867f03ce0a3452c808103a62a3a02bc7370e6a1cec5a18343011e01ec46e8055001a02dc2d1834d02a2278c17485492182264c06386530172062c023872b0b3a1e0443581450dfa043436485371679015639d87370e6a0d341a5833d007200ec051821b02422aa450d806f1286015c02a805d0c62185c0458bba818f1cdc39a873b16861ce45a085a70b460d341a48343017202dc134849702a22ac459b80c70cae2e4a047c07b0e6a1cec860899311ba0d241a18ba1011e028c006816304d21cec39c87370e6a169c2ce8349067a098414586750102034c59d8467099a217c26741638e761ce439b873515620c2439b87350e762d0c39c8b410cae058a184c67704c31cec39a85a70b3a0d2419e86450c920a4c2678ace8467034c59d4119966e098455840a38e6e1cd439d8b430b4616741a1833d007200ec01e8b7d0cb60b6429c8b8315fa1b4c59e408f97421cd439d90c1132616741a68349067a01b40c281191435022e39d873506960cf40368213011d01ee04580a3003a2e8439a873b011643044c980a300f6286c00f801d06920cf408cc0cf05160202051c5ab069a0d2c059408f84462aa2045c7350e76250c860899301162c640198b5c811708cc08c87350e76250c39c8b412182264c15184e903161cdc5a1872b0b460d341a189230b9a0e04036801d003e023c598843906122aa40458a1b0ade028c194823114da065c5588657017e1acc4f1885702a21d440848a4281471cd439c873b168243044c982a309d2062c023872b06920cf4052875b0e961d2418580a286131cd439c873b168243044c982a309d2062c023872b06920cf411680a50eb61d2c3a483090147216c04086b10cfe0a4a047c38100da08cc49185cd0e6a1cec86089931286098c08c873916820a8c274818b008e1cdc5a1872b0b4e02340478a1b15520c3c116874b014a028c2c6843f01ee01740b490970f0e2cdc3a8865510ae1aca3a5c7350e721cec5a082a309d2062c39b8b430e561d6c3ae87490e96216c3e786b30666195c1738ab1032e29b21c0c7350e7643044c989430466098c2d590a304661cd439d894316620e045548073170110ae2a2859487030d2c19e907e84c7000c000873b0e6a1ce42ce834d06960d2419e80250042009c0c281e7143617041c085ef16760de40688b3100e22de2119c7350e76250c00180012182264c0c5804714b200c411a87a304661d243ad80a9014610e40368b3106f210aa119c23500621cd439c873b16820a8c274818b0e5616ac2d3876f0f26216c07d80cd02be0ecc2e681d70d62068433f8ad082bf000c000873b0e6a16741a6833d06f200845988b4b030a01c450d41198e6a1cec4a1815f023210fc21c844300ba2cc458c800100060de42d585a70b3a0ec41f8842882bf1cd439d90c1132608c453682331699046639a873b1286000439c8b412182264c15184e9008e1cdc5a185a70b46218401980311632296449185cd046629b403380630232194c32a90d5166d04661a185a3069a054439b87350e762d0c1738739168243044c982a309d2062c023872b0d66216c0af8b870e92286c3e6811906660afc57e42338e6a1cec0188a5900662c6449185cd0e722d0415184e90e6e2d0c3958ad7032e2ac432b823304c52b5e39b87350e762d0c1728197156121860c580fd01521dce3b7885d0eb5057e0c5885b10c21d243a6875b0f9a1dcc052833302be03e2568c73b0e6a169c2ce8349067a134c1498acf9676034c0404ac98a1e2cf2407c74d101d0e0639d87350b560d341a5838106fa2cc40598b19128600cc0388b4a88571cd439d85ab06960d3405989430b4e167421c8443087e2cc458c805d08560fc41d847c18e9e1f023bfc7370e6a1cec5a182e90a92062439585a30b3a0c2c56481450efe1e143a8874d0f0e21cc0b286fd0aca))) (q (q (ReplayFast.packedGroup 6 0x264c266869b15a103961a1833d05a902fe1a4833d0516171c147408f80ae04241db87370e6a1cec5a182e90a921ce45a0872b06920d0c28988130ea221a437e86530cae09a4558407b89fe016406687370e6a1cec2d3859d069a0d2419e860b0dd2192c327828f099e020459d80d301c9015e02c80cd0e761cdc39a859d069a0d2419e8181143601ec59e810d022e264c067808100ae2edc30590930dd1015e39b87350e762d0c1a1833d0d921b4c02b407b80b2033439a873b0b4e0d341a480e5017e1cd439d833d0b3a0164066834d0302286c39b85a70b4603440678b3b010201ec0818b3708ca14dc267860b0d2e1baa03dc7350e7602fc047807b166e040e0608b84817f1cd439d833d0b3a0164066834d0302286c1a1815b02162bf40818b37022e264c06080bf0d920b6208bc059019a101a081c7350e760cf42ce8059019a0d340c08a1b02162bf404785a7069201ec072c103132501ee39a873b067a167402c80cd069a060450d88dd0b4e03440678b3b01021194267869900f502fe39b87350e762d0c17485490312015439c8b410e5616ac1a6834b0caa138437e886b10de21cc3a387490e9a207440587850b2a120c0a383e100ba0f0459884390fc5023e1a1833d0c160b6203dc6970b79016602c87470e6e1cd439d8b430e722d0405f86530cae2ac404780e500aa1cd439d85ab06960d3405a89430e6e2d0c2a4818900b21d1c3c080bf0ca61ce45a086571562023c0a3804d00ba022c59b85a700f64172047c73b0e6a022c59b85ab06960d3402a80b512861fd439b8b430a92169c2d18349011e041c24c899306b20d7c02e804d087e04741f240bf8e761cd402c874701162cdc2d5834b069a015405a894310d61e0439b8b4305d2152439585a706921c043078117020e264c05f8ab1011e01ec1da835f00ba013408ec6171692065c0188a58811f1cd439d834d0692169c0838993017e2ac42d5834b00aa02d44a18b190f46023c025c197009629b208bc7350e7616ac1a5834d00aa02d44a18737168615240c485a3028e013402e840d06be039658c87350e7616ac1a5834d00aa02d44a185a70692041c5a680331325022e39a873b0b560d2c1a68055016a250c43588090f021cdc5a182e90a92062439c8b410e56168c32a84e10e02183c0458147090601341ac840d00b9022e39d87350b4e0d341a480c10115023e39a873b0b560d2c1a68055016a250c2d38349169200cc045c107132501ee4de87350e7616ac1a5834d00aa02d44a180590e8e1fd43c0873716860ba42a481890b46167403d835906be0174026843f028a2d9c1f181090cb60edc5bb8539159101ee4de87350e7616ac1a5834d00aa02d44a180590e8e21ac39b8b430a921ce45a0872b0b4e168c1d885c10be201ec025804d14da01740cb840d1562183c3d3407b8b4e168c1a6834916c600940838495093202e425f87bb01e1016639b87350e762d0c174818900aa1ce45a0872b0b56169c2d1834d06961db442c8059156243044c984e9054603ec07c80c1016a2cdc4a180310066296458c819714da012c04583b500f61262045c23106b20d7c02e843f0f5101ee32985cd0d65016639a87390e762d043b680592182264a02cc29d031213a405f80f880ab1cdc39a873b16861ce45a080472182264c0c584e905460154558805901ca016439a873b0116286c03d90c11326062c46e85a3069a0d0c0a8810900760474047800d15fa21a408f83050ea22cf43c3856502c9023e39b87350e762d0c39c8b4100aa2ac432b82e500f62374395803b023a003457e811f167a14ec36986fc80b31cdc39a873b16861ce45a080551562195c0458a1b00f643044c982a309d2011c46e872b06920cf406680d1019e2cec040828f0cfe1a5c35788590e8e1e0404789e300b200ec00680bb0cee045a047c18b0a9202fc0a340598b460d341a1815080ab015439d873900b2023c2e185f0811f0d241a1826900f6015439d873500b216ac0b185a7076617240e181c503a629640458a1b0e722d048608993054613a40c5873716861cac1a4833d0ca6023c147867f0c8a1a6c357867506ea216c1af8b310e9201742b78433103e10aa047c0550b92068403d87350e721cec5a090c113260a8c274818b11ba03340478943006208d407d81d504671dc4114c8490f29023e2d5834d069602cc0478ffb01ce0e2a0e9c05902c616ac2d383b482c743043d140598e6a1cec0458a1b00aa01ec8608993008e168c1a68349068609a44de81970ca629b402c81630102033c0e981fb046608a40758007016e05444f1806907e21dfa119c7390e6a422a114c7350e721cec5a085a70b3a2e9426787bc83f71ce439b848d0c9219d20e9c7350e76022c50d90c113260204067805500f61ce45a087370b4e16742da85c90b8e19d424684cb167603cc16041638e6e1cd439d8b4305ce022c50d805500f61ce45a090c113260a8c274818b11ba1cac1a48343067a06b4554830f04520ccc3e6874910b61abc0f4867f15fa0a3c1698119816e038e01d800c80b31cdc39a873b168629b4173808b1436015403d8739168243044c982a309d2062c02388dd0e5616ac2d38349067a0ed458c843d0b920e1c1c480e3035a2aa4187822906661f2c3e687470e921e9442d81fb0d5e185c33f805d051e0164073800c81c7) (ReplayFast.packedGroup 6 0x22ec0f980510c0a01e41098a82811318ac04485650b560edc2d1840b0a262992044c057007616ac1db85a30b661cec39b862b08160d2c028806d067a088403c85130aca084c52e405780a2012c30285b50b661cec39b873500ae196c37586e9057213fc03c83bf0fe220643cf81ef03e618ac6008bbf0b9240045f54079882a2efc2e48bea80af0d2c036833d04420edc2d1859d06860b6429c805d00ae101c5754057876e168c2ce8539069a01b40908407140e01d453e404f8b5616742e484288097103c2d9873b0e6e16ac2ce83b7020600e401f8079010e0224214804b0c56013c32d80c6809718141db85b30e761cdc1a5834303e6082c31483d707761fc440c879f03de0ae4025805c809f0edc2d18343069a054c02785ab08161cec39b859d067a0b6429c84a70222138402b8925137e2b942c88ae680af0edc02b850f0905138639d873709c1044625385ab076e168c205873703d2158454686cd0221129e1db85a30b3a14e439b84e900ae120c28784a689d30edc2d1859d0a7216ac20584e9022115861db80570596120a21ec3d7117501460288b8100822fb2028c5b50b661cec39b87350c0a10f43158b810072014437586e9057213fc2b083bd0fe220643cf81ef0acb2dcc0fc8c008ac316cc39d87370c56144e5b983df180101462d18343007200fc2d9873b0e6e18ac2d583b70816167419e82d90a720144203805d15c501461db85a30b3a14e41a1834d02a6120c02b82cb0a1e2704531805116e513a653086d914cd04461db85a30b3a14e42d5840b16ee2edc6038fed03f2298408889f889c32bd44e08af70b22249a02bc0571755129e53186cd14d5120e5bb83df180d10f621e8039170110f60f986050b6a16cc39d87370e6a0d2c1a1820b0c520f5c5c0843d0dd61ba415c84ff0dae07ba21ec03f06861cec39b85b30696082c31483d703e6181421587f110321e7c0f7843d002a2d941658b76887b2e141658b94885718141de84079766143c60743e58b623fe41b743e38312030414f80fc87c3199c2de43818e6608dc2e9863a86b315dc39443298afa132a184ca7915562a7a182cfe103d50b9e22c824d01650b9617e871085af113c2a685ae85831ccc31c429d845e18da131c6730aaa1c3a0aac19102a9098607782af020d08c617486fe83f7161419287290e4e192c2df905a83ab165c2cd840a83a713b42bd84490b5d05962ca8a6f02d1058e0c482e1021e050a0afc59514d203e2046c03d079d013e2d585a306960d0c105840b009d012e046804a82b70fc401e806482a31d843ea87e8828f02ec071414590960476412875e822f19142df85bc820716ac2ce842c81cb19142de40dd8b820ed2063c5c9177d028639b87350c8e1bb2047c353017219247f4405d80ba0b2c1628bd280971cdc39a804a811b1cdc39a85a30b3a14e429a86070c9e1baa045c74f0f1501765db82c7174d013e39d873700ba18c430b804e80f7012439c87351602174451c4059859607ba02ac5c90385013e39a834b06862db4105804f11fe0144489404f809a013c4d540498e761cd42d1834d06860154024815513c5012e30386ee8093015439a873b0b560d341a5834906860cf402c80cd016a41944a18993009201740268b4901ee2d82024c7350e721cec5a0834b067a0d0c1a48059019a41944c985ab069a015405a894300921cdc5a1807b0caa195c59b8ab121222c643d1803300962d2203dc07b0e6a1cec1a5833d06860d2402c80cd20ca031c4c9407b8b56015402485a30812102c30787350e721cec5a0834b067a0d0c1a48059019a41944c982a309d20d3405a89430e6e2d0c174854903121cac2d3859d0ca607ec380886b0e8e207442c86af0cfe133c59d84a5094e2da45a980a10b29015e5d483df16c9012602b873b0e6a01ec59e853100860164066805511ba16ac1a6834b06920d0c19e80b520ca250c4c98049000604a450d80cf01a2020459d828f017e1a5c2de860907960f141058b31012a017430b807116fd012639d873500ae016403d8b3d0a5a010c46e8049011a0032024c73b0e6a16ac1a5834d00aa02d44a1808b00922d22045c73b0e6a015c084808b166e023c39c8b4106960cf41a1834900b203348328993054613a42d5834d00aa02d44a1807b167a14b429880430e6e2d0c17485490312237439580f70062050c52c87810e8e216406e85cd0d661ac4329867f0ca10376491800c81171cd439c873b16820d2c19e834306920164066906513260a8c27485ab069a015405a89430e6e2d0c174854903121cac2d386550182022c0a187470f061db442c874901fa1acc40580330b9a120c58c83590769023e39a873b06960cf41a1834900b2033483289930b560d3402a80b51286015c03d8b3d0a5a010c46e85a70b3a0034046808f0062296449182630bca133406e8b3b01a2286a047c7350e7616ac1a5834d00aa02d44a18059019a169c5a4815f009a425c02e408d8e6a1cec1a5833d06860d240669065132616ac1a68055016a250c2d3859d16321e8c019826316a6133455d8b5080f7015c0218059019a1cd439d88dd0b4e16741a6833d00f6158c2b285611662286c59d8185011a108c85e84cc80f71cdc39a873b168601ec57e86d3011d01ee03d80e481bb1674066833d069a061439d87390e6a169c06e8021003e)) (q (ReplayFast.packedGroup 6 0x16cc39b873506920d0c16a85650b4e0c2454b8a9514f62fe436685bf182a0a342c8404f86960cf4024806d043604442d98349068602041cf804f0b8a2f0c1468bd121620b541118c14809f0d2c19e804900da086c1cf804f0b9a031a040c34b067a0124036821b069219fc1468655073e013c1bd80808cab19fc2e685ca8c7317242e180c68c2f1aa4346442b8e7610ac30b85d50ba22c2230bc73b0e722cb42e98b0a8b4f14b41ea459194ea1ce439a8a970d062a4a2b0c3730d1a1f741c9c83f10a90cae41f886684470b1c2b0411180920cac2e4839f0222126c036833d0696088c2e2834907263032088c32b0b920d2c2e0834903ce012419585c9073e01b419e834b04461704088837b0b450446024806d0b920cf41a582230b8a17041a4811109d32ff41c9c28d01010cae19585c707260cac024806d0b4e16742e384cb0b5610bc02585b70b6a16cc39b87350b220c241ea84ff09d21bac39c8735181a2fcc6078bcd058e40f4579868315e113a6024832b0b3a16ac036842f0b4e171c265859109d20c222c8c5c70b861cec39c8735164e2cac5948c0d17f21a0c2e88ac5036a291a1c9c39318190cae0248591073e01b419e834b044616fc063832b0b472fe4027c739009d10ae39d873908551646024806d0b4e16741a58349067a132c1468223073e020460644e98b6a16cc39b873506860cf416a82d30a621ba2270ca370ba22bb2253c1c90da90c261848bea80a33f9c3d0404f809e014451285cf14390e7e1098bbe87272fac2508bf2861310545f641298b8a0cf41a4828d0b820dec25f812885b313fc23141318c02143c1df40bf8a1a13a2027c73b0e72013a024c34b067a04c42e3821d0b8a1cd42da85b30e6e012437586e900961ce42d585a70b3a0d0c16985310a5e10a45c08407017e133434f4215841a3fd2098c2150e6a16d42d9873700921ba4375804b0b6e0d0c19e82d302620e7c5c04215809208545c041298252129c5fc42158b661cd42da87370dd61ba427f82b906920cf45df8c0d0cb642c45f9828d179a09d481e849b094212945f58ba100420b62094c4e1172e1d6413b8bb882231cec39c861680a317442e98a88809f2a9451185d5150d0126027804b0b6e16cc1a5833d0092172410e81291701012619e8049069208542e38111051e01445c04111809e01241a1833d05aa085460785c70b4e16745c08293003e044426582d9816e05ac07a4215842a0122088c52d022108565c08215181d0a7605b8ffc842b180c02883088093303c301805d1fea303c02e8603179a16345e685a30b922fac2e38c0d168e01746078603034216442e68343067a0b642d585a700921c5c2f2822f042a1eb43d587d5109221343e783b3045e1c5c39c87370e5618e4136868306662bfc56f86f907260a7231ccab90b9e2aca149cc0d0b4e167426982928093173439c873500922c042e780c715c1185e54f8a210ba22a722f2c73b0e722bec341901e8b47017460786030b4609ac80f8bcc8b4717942e28beb181e013c39a87390d3e126c301804b0b6e16cc2d1859d17660c24260853717e60f542868463081e41322f2c34b067a08742c885cd009e172c5c0804b0b6e16cc094c42300420f5404e8129001916462b285c317f11636135901e8acb15942df8bf88acb01746078bbf0c06303481a8bcc8ac31ce439a8a8114fe29c43418c0c8a271284274c82f08c5129e39d8739094e2b4c55e85d1157d13863ac827504f62e62253c73b0e7228bc51885cf1455120e3c681a880a30074241404f97da01440278b8100960d2c19e85c7043a16ac2ce85c50852101c3028309181d10ae5248a4b0b9e28ea184cbbf17422f340a9c2c704e6407a027c0511702054c2e4804f003e0c24606842b0376169c2ce8343067a0b5424184d30526303a241c0b7009616dc006442b809e172402585a70b3a0d2419e840709a60a3c040c7390e6a0202184c5c90096169c2ce820d080e134c6078c0d06860cf416a80bf05272fac5d08bcd09520b1c13b8ab482a701445c085ab0b3a303c0a985c108520a4a040c30901021a0c3408a7681031cd439c830901021a14551429386920cf4025834b043a101c149859d0b4e134c6068beb06860cf416a8bbf179a2e8413a82c709522ad2203c01d02d602720a9cc0d17f20cf4607834906860b54146832b177e1cec39c8bcd04ea0b1c55b8ab90ba228a2088c04b0b6e16d42d3859d017611d409e816b09a5043613a90b2820720cc2d840c78b56169c1d9408983e6066a03cc2cb1fe901462d9873b0e6e2fb430280510c520f5c7f8842a80a3168c2ce853906860cf416c805100ba1cec39b8c01080e298c57a861315ed015e2db836280a318140f9805d2035012e39d87370b661cd42da804b0dd201e41e38629007a1bac15c8c010aca17fc80d404b809601440218bec80a301442d9873b0e6e015c315807906860d3401e806d067a0b640908089078e168c1a1834d02a62ecc02e8565135227dc0868a6281130d0c1a6806d069616ac058833d05b2168c1a1834d02a601745b9856514c226a4026891080af015c0f98343067a0b64607805d0d96406a03cc04b17d9015e2d9873b0e6e168c2ce834b068614e41e3803d0c52082a025c5b30e761cdc02580570076022402b803b0c0a16cc39d873706960d0c105862907ae) (ReplayFast.packedGroup 6 0xe2c1c6840f07760f7c2eb86150c3607b40f7820d0606070c0e485dd0bb61ab431a87bb014235e43a48ed88143127425285c909360e2c20783bb0c2a186c0f781ed06060e241c6820d038607242ee86ad0bb618d43dd83d706ce0e8c1d0849101411eee1df850b175a1eec15d8ef88c2b07cc30a87d38392066a050c40f077e13fc2e48353076e186c0f681ef041a0c0c15c81c3014207242ee85db0d5a18d43e9842d0b5e0a745cf47d3881e0efc27f82b90c8e16042c186ed026e1c1c0aa87491d522e7415d87ba8c2b0f5c30a8363071a176a2ebc3d706ce0d8c23b838d0bad198635486608eb31d642d847d1882a402c1dd47cf86c60d9c1c6847706e21f363ec845e8f9733640088e6a8f9311dc22f47c79fde409c7f9901d0ef51f16153828e8f7b0b3c3de47c384ca07740ce47bf88a602ca3dec2d1069d1eee1dd83bf07ba0f6428283428f7309640cf42fd8aba0bf40aa47b583b6070a3d7c6c50f5d1eb620083668f570c740c247a9984e1e9e0088d0c8f4b0e341b840c5818a03623adc45f04a611dc12c86788b1f1a3413581c5039217742ec838d0c2a1d6c1c342d58d1e1a3439683070d5a0b343e186d905aa21ec2c787188f471c544c0479584d6071a3c9c74b077e126c207838a8f17142c3a58b3f08e91e2617d86548f0f11fc12f88d08f0b142c3a582c50ffe40f47f9826b03e21e0e10681c68f03191c38286f08eff00ec1a8800c8efb0d4484c474f8e9e3d023bdc2c50ebd1de635487618da22144346474f9e7e16c480888030e9e3b9c28583bd08c20f5c1ed847706ce3cd23aec2ed041507d631a81f50c391d3e798875d204e40747f78ff30b62200c80886d110a23fdc22f84770ec23a6413b82530d1a096435386a90e9e3d0a3b0c46309fe1dc43a48f370ec20eec2078415043636d23b8cd41002a38923b7c7f910fd1da61c683648ecf09ac346421b82ba086c10682b903e11d8e35583428ec3118c1dc83730c211d767f786cd1fe616c4808849b0942129479b8e99004a1d246a081f907be1d740f7847507761bd415c84ff081e0e2c2d985b50de11d7e12a81ef04b207cc0cf475d83f20f7c30f46119c36004464545d78d52197430885d68eb7103c1dd47599006117a14ec03f05390db61b6875787760e343aac3d706c5032e06580c50ea7094c3b180d88e930d4c3a4475187be0eea3a7c6470cf11d3628582c5077e095c38b87f28e97142c2314749804a04623a3c41506e51d1631b873b8fca1b0239ac357141507ee39a81fa8e7325444b243e389c60f8a118c72f04611cde3998aae8e571ce483446b38e621aca0a1c18902851c6639687188153063405440a5831a029231dc7330c7503f60c580fc81f3062c07c40fb831603ea37ec72f0df91c0639787008df71cbc37d46378e6618da394c825102d1c9e41287e68e4b20943c447178f8e1ee2389c7c70ef91c463e387688e1f20643bd470d90321d9a37fc8190ea91be642e880a803721b400d46d990da1f1236bc87910251b4e41f87788d9b214c41e46cb90a61d4a363c865106d1b16431884e8d87218c41a45b1906216c22cac8270b291b0641085948d63207c2ca46af903a165234cc81b0b290cce3e883328d2f1f3c199401b8e8a006a220c3511ff5059e0c38166814f06340534169830e05a21c0c44107010d6639a835884c71cdc131453d8e7241c2172c73705c902361aa808c82c714f40b146858e664342341c02510591a061a8908e8cb713cc84b412b831e04aa32bc73720b102d60ca80b4815f065405740b3832a02ca1b1c35106c502c60ca80b0829f06440a743d186aa0f420c2c18f030906060c781808c871cec32146418e76190231fc73b0c7d0d9e1a8836688e30d5c238446f86ae11ba236c35708d911d630283bc86c30d441b0438986a60e221c2c35307090e1e1a9838688e70d5c23943d586ae11d21e6c3550799064e1aa83d4820f064c0834101832604021e7c355079d0f4e1aa83d28cab1cdc38946398e721b1a2f2c7350e51174639c86c48b4f1ce436145a38e721b022cec0b91fd505fe0c7817e8307063c0c145918e6a1c9a2b2c7350e4913a639b871089c31cdc387442b8e6e1c32173c19505cd101e2a8909c873f0be483e434d90ba1e4a1a5c257044607ba1a4c6f50de10d0e1998595206e1f4a19ec38d06dd0c2638a84ff0a0a1bcc38c82b910ee07bc43c81f705ab1f24199429386661f543e9422584ae07c4111d0550f69087e010838a843702dc0b590b682bb00fc2034129843e0ce411241218c9216f2088c0b9051d031e32785bc8103008c07a407b9fee1ec202ec25904a9013e40c875680971434231404986960d24024804b0b8217240f3404b86860cf406382d5009e01240da81b70b8e044402585b7181e412c149404f818e02042e6834b02ba0126024806d06960cf402785c30442017431c85a280bb013c2e18bf9009e17242ce85ab009201b42178111009616dc2d9805d0b4e18e4184842a80bb0d0c19e80c705aa013c2e4859d0b560124036842f0b8e1ce41a6812100ba01ec6078c0d179a180c2f284e100ea28242e889ea809f0444024806d06960d2419e821b009e031c04085c10b8a04a41cf84e8818f04442da85b30e6e1cd41a1833d0dd61ba429782d2810301241cf859d0b5601b4217834b067a086c088804b0b6e)))) (q (q (q (ReplayFast.packedGroup 6 0xa843594291852a0cdc14847578eae0dba412c2c5205111f632787e308e6126c23b868d08fa0d72410c277203d207e246908c903b07440d4481b89120d9a40cc4890f59205e20a900106e613fc24d87e290270ad42d3480b81763b9c1628f309013145c29085ae8feb0e941b147f18de2195419a85e48fd3155437847e7891a0d9a3f1c64f07a91f5612c82528f93112c32047bb877e2cfc23047a38da216c47f7885120223fcc36683bd03da07bc30f84ff041a0ae437a81c70f461bb23dcc47f08bd013e027879e8edf009c34c476984f6036a3b3c3a1070d1bbe2e083a5070d1bb637785b90dd91d561d28387081e1d541dd472588ee200422f46ff888e0d8a34cc5c10d31012601f80490b6a0e841d18377012e02740ca817102de16bc2f2851d0de51b6610982a384f606aa0b3c6d10b6241d4428880301b2036c347868d0e96062c151857102ce1cb439283328d671acc841887c84f3084c0d5426f84f209bc1a14699874a0e2232fc1610f4a423423b87588c2705841b845d987b622ea2ead08d06c613ac2a985ae8b9f074436a45a9871a127e23b908c88fb17540d4445d83f20f7c1a484ff07790b5610981ec8323042441486c51fde1b347f986d110a21b1c7fb86c90322117435486890e2a0b542d985b50dd20d2437a81f30f72197a16ac1f5059a0b5222ecfb31f3610461c78370859b07dc346868904d61cb41868719038e071443d8881041a072436c81f10bb20b34309826d049e0a4c32f8c0885ab07b430e87d5041a173c3b381c683233fbc36681f502123fcc2d888030da2214436486470f860b542d98049069207cc0fc81f7033e066c13381db08be10440c8834f0f7a0bfc37986f10e2a1bd434486190e621aac3568633068506460c88195210e2dc216acfef0d9a07d42d888030da221443dd81f3033e066c12c81c908be11dc20882d5086a137c22e86a70b9e19d437a861888bb1a34344872d061a1dbc38c42d58da21b1c2ed85dd0e661a9c35586ad05a910465c6847d17b50ee61ed8f7d08c60ee41b9436d89420c267be80191ca506c63e580a11fde1b347f985b11006404436888510d8e3fdc36485ab08222eb47868bb109420db420a840f082636ac22e83bd03ea13fc28081b11e46127c35485b30b6a1a343448349061a0c240f982970ed2067a0d8cf0d09422ecc5d78fef0d9a3fcc22d86c90c8e1f0c34c85b3069207cc0fc819f033634d413381db036200e4220834f013a05d405e445d87ae0ee41b3847708b910463e585b10b560d440509027203a3fbc3668ff31006404437f86d110a21b1c0b18615077a0eec0fa84ff0a0a14042d4849f0b6616d41a481f303ee067c0cd825903921da439886a90d561ab47d98c091eea10441a182bf04a91da634485dd0e2a0e34374836305ee195a24fc6d11fee1da40f9819b0392127c3548fb319ca1e0e1ca83708ed33fbc3668ff30da21b1c30e87d50b9e174c24f45a99fde1b340fa83511fe616c440186d10d8e1b2432387c30d3216cc024834903e607dc0cf819b04ce07240ed845f08ee0d9c1b2844f071a0ecc2ed85dd0b52135c27684fb0e6618cc356834f0f7a0bfc3798343064a061c0c58956869307bc30f82b906911a667f786cd03ea0d442d888030f7607cc0cf819b04b2072424f86a70e621ab422f86ab08ee1da416ac1f7204e40747f78ff30b62200c36888510d8e0b5224fc3510b62200c36886c70bba12761c687c906c9058e250849d094a127c0b18ebc8b57200c808850b08ea11841eec3d708ee0d9a0b1cbe717d2046414e8d651b9e07e41ef81ed03de18741de83bb00e618cc280801500a61abc4158162814316c440190110b920284180874b07ba163e7818479803238421eec5b1202217240508301204e40747f786cd1fe6200c36888510d8e1b241ec83bd07761414280840f070e0e341ee87d50b1e1aa47cd80191ce50f762e485b120221b2436888511006409c80e80a106020f641dd840f070e0e2c1de85010a0a3fbc36681f50e961b1c22d867f0c8e1eec0f981f903ee163c39886ab0d5a0e3427687c3033e066c13381c903b6176c1da86330b56166c2d684cf069e1d2417f8b6f06850f661ef83dd07b60f646ad8bdb17ba1d2475a8e4908be118c7a784790a0a09dc34c868f04ae41e418387188603126c252838b081e0efc1dd850b07be0f6c7818d5b0e923ad2050c5c91fde3fcc2d8880320221b4442886c701421d2c18087e31e461aa4346858f04d61e0c0f647e381421724813901d1fde1b347f985b11006404436888510d8e18541de83bb0a0a14042078387071a1f540f981f90b1e067c35482591af21d247ba8ed904ee094a3eac1f50c3607b40f7861d0c3e0834181863305c6070c0e485dd0eb71aa435586ad18120d0a180c5b11006028436486470c2a1f0c2d888030e961724813901d1fde1b347f990110da22144363867f077a0eec0fa85050a02103c3dd838703e607dc2c7838d0a7a067c0cd87310d561ab412c81c905ab176c31987d503e20b541808343171a00445ac42d58eb60b523eac20d03d2071c135868f04a20c445e483428f773fbc36681f5204e40747f985b110061b4442881ed03de08340e3826b0d1a1a9c3ad861f05c60b5230ac3d70f920d9a050c5c910521b147f786cd1fe616c480886d10d8e126c24e84a50712) (ReplayFast.packedGroup 6 0x212442bcf1b0ef63dba424c0490a5e02ec0d881470fc637746b9849b04260f7c3d18f3e8fab1aa432786f30de21c5437a86890cba126c23b846c8fa714bc05d87e28f9707cc3e9474f83321d2e1a0834504d11cfe121820a88f30bdc134441184ee095a0a3c357028d06c61ab90ac8143060404e4089855e0a940c180ea8093012405081b11f9e02240628f3c86db0bcc11d834e8113077c044873e836302840248fef1fe607b40f88479204e40742d887df1fde1fb47f9835119a206c47d6839506e212a4765884908223c520d8c1f91ae207cc0cf8259204e40747b482c504a63c5413b87491d95028602480c50141064632085f0814302847f78ff303da07cc0cd81df10a90286307874f10a6183c0d880a10b620db4401874b03223c0a3abc6a90bb9129e32386730de1104e64380131e550e4613a81a482c709d412940c5894e429c0cd4049818a11e4062804902c608344128f3d042637647d683911ed10ee61238640872316c43ef8fef0fda1d5c207870d06a209d45ef8f15082200fc765809d09521f2a150c25903390a56813901d0da23f7c108c275041f06a40e487d482bb3fbc2d887ed0fbe1aca062c20d02c6209402480c509420ee442b8211041e197c0ae85b110061d2c2c7415d8b9a215c32f829509421b242d886d10fbe3f7c428837106e6103c209815d03521a3c34682a10e3221f41a681d9072221660088e4882bb09ec754815d1b810a563648275094216c436890270fbe200c7ef8851203a0dc41b9845f0d1a094c20986590529197e250865e90af209442ace25093b004464943b9842610543e885d907ae1f3c79a40c5841a3cdc10980c51fde0ee43f6849c818b373c1a888571d7a129413d8855018a1e3c3db81a903923d643eac7d50339215e1a8829d10ab213c78648258b862092282cdf30022318a0b1c04902c611e402481630a0a3c547f79027203a3fcc424c77b1ed11f2e0ab80da8ed332840088e328a0b0d4402481631f9e3eb47f785b10fda1f7c2088ecb09520dc41ca8cd08823046414e8d711bb20f7c1ecc4150775058e0b18fef0b620f643f687df10061274250874b1e361044781449d9e1a1da47be43d982c6083430785b10fbe1c3424e81910e9e084c1dc837106e6103c282803f02ba02740ab83d91d6a0e3c76745059bba0e3c6e543b98b621c347be8dcf0bb200fc207815d013a3af40ab83d8832316c440187df1fde1fb43e583b9077611d427f85050a0206423d2cdcb0032364a24ec36d02c7183c0d8874f0426058c2d887df0b563c3478d84a106e20e5463f41638c1e06c43a783511fde16c43ef880302c61274062c8030e1a373c14e8ebd1ca6117c13d80c482c71b343f68ff30d9612840b18fae8ed3142c80747258f161d2c1eb87fd06c63fdc3d2449d893a0dc21ecc4a50ed1086e25083708093083402485c1104a086c5f88bf31e7a084c6ec84790dde1a641d2841f084e175210dc20d0092170441286c90e4a1d54109821a8603112c1c3421b8e4a170433f8fef0b621b448138ff30fda200c428901d06021d2c1ec83bb08ea103c27f838707160ea44298dcb1e0600fc10d885487b31d2c1ed83d91e051d5679a801319251c962e083530d321d541d2849b0fde1c941b2482583be070a23ccf8500263342024c04902e333440b3c0111cc5049e83d87188093083430780a10e9e084c23c85b30b6a012409381671fde1fb423a850b0b1d059e1ed8f03204e40744128f4e824f183c050874f10ae21647f785b11fe61fb436685ab08ea0eec22e84ff081e34d41a49019015607cc0cd819f055a079a050c0a10f9501262da85b3041e084c1088353041a1b24024884902ce00fc106867f1fde1fb423a83bb09fe103c04e817102de17943798127001921261a983df07b6356c08c85b10da2409c75a880310a2407425283d8809316d42d983530cfe216c0b3804906ca11dc7f785b10fda200c1dd845f081e126c1c241679fde3fcc3f686cd08ea117427f88490692129413d81f702cd216e33f83d706c6012430acc3f0022364a024c3770b660d4c01f8049001a049c04e44798c2a216c42e83db1fde1fb423a850b08f121767818fef0b621fb440183010e95216e2d886d10b563f7c78d8c7f03a206a413a8ef890b30f5c1b3836308ee0e342d886d1100616ac7ef86c71e3631fc0e881a91366177242bcdab109f16ac2d847938a163fbc2d887ed10061e4a30ac2130c2a213c429c0190026314a427c20d0d9219fc6e5803f1fde16c436890271fe61fb44018851203a0c041ec8463077613fc207821b070e0e2c04e84ed10a51856109820d0c2a0d4c33f8fef0da21fb47ef83bb081e0e1c1c583a3109e00fc14e8855813a214e2bf84ce909f377461f81d1035209d46e0461587ae0d9c23b821306a616c4368882910061b1c3628615109e0a7422f84a51db2175c767484f9bba175c6f1461587ae0d8c1d083a306ce0f7c1a986150922126c252838b10920a742138ba1173e16ba424ccfb0232368a423c1e504ca067241fc5ab107b1e7c3db877a906f17041c34835986e00446c348338c9e11cc23884ab101120c605d8e39058a3842417c2c51e0520b637886eb063e0d62178c6f30dd20bc432a482b85ee1952413c2ab0b4d1ace20a875689cb07bc111c22304a90a560d581a904221a3c34684e50e32)) (q (ReplayFast.packedGroup 6 0x72415046d7853a0882366c7cd06e51b2e195879c8d8300840d846b1a19a1aba347c2c7203d1a2e28484628d131a2c1c990268c3f4094129461d858e180c81a461b8da21b1c2ee43bb8fd60eea30cc60721311766304803d07ee0f422c6c2c70695158e30483d08a77063436086b114be028c053832d01f914462cf859909ee13c484d45038a9614e2253c041001911f617c820a88f3009c0e3446782520884013823d03891176190818287b70acc083439989e613ac1c14397874642321c8c0b908e10d76327852f017611ca1a4c23f01690cce106879486070ed42cd84ce84df006468241e9841a07a413742cd803237b203dc07b04a50af60ef8825038a0674152825186360a3a0d2c19b033a07cc12c84e4832313c408341119c6a0044651405d894a117a029cdf9002231a2024c05d0222170c2d980490c9e3fbc36890271fe61fb43668fdf203a11740c882110586012402e81111fde3fcc3688fdf204e40742d9864f0fda1b3422e85c30322084402981ef03e6066c0e482508323409c80e8fef1fe60ccc3bd8f30822304440c881a51fde3fcc0f781f303f2066c0e482c304a31b447ef80c5009237046a88441035202e413d8ea8834b04440c8805d1fde3fcc0f8820d104a3cc2088c19100a6043e42988591965031610980c480a701742e680490c1e0edc0888fef0b621b2c7f987ed0d9a069412881f907be07b430e83bb077a08bc21b82c1021e212c029811d001e09b603980a684a30edc08887df03ee1acc30a82510eb61102128cc290022343a0fbce53002232f20d2c5b10fbe3fbc22d86c9034a3be405d81b1028e07da0d2c6cd0fda3fcc0fc83df077606941de41f799f6205c6b2419180ba01240c88fef204e3fcc80e81ef03e21dec0f981f9041a067c4128259066609d412841f583f2406a0c8c05d0b9a012422d86c9058a3fbc3688ff30fda1b347ef819107760ef40d281f303f207a40cd81c903be0e420d2c56303da187c30e853b045e10dc28882c10fca20520c8c60f07ae0f7c1ed81f706ce0d8c24683ab034a066c0ce82f304d20d141588190834b07240ef833304ea06a2088c3570dde1a641d2857b06ca0d8c2338489088e102c220842c80bb044402481a51fde3fcc2d9864f0fda1b3422e88290d8a1b447ef85b10fbe07d40f781f103e6067c0cd825900ba09b41dd83bd09fe0af4161c35d1e9d0af66a881c9060617247ac8ca5072a10541b88dc109521104138c0b91d5109b641486c50da21b1c166405d9fde3fcc02e81f5822201240d28fef1fe616cc32787ed0d9a117441486c50da2214436382b904da2f245e58d51028e3be415e82c3059a07d41dd83bd09fe158c28187d50de61bc41a48f750e2a1bd40f98619033e18cc253847308da02e424d8ea90d1e1a241388762859b0f6c1eb82cd1e9d09b615c8111009206947f78ff30b66193c3f686cd08ba409c80e88290d8a1b4436382c504da0ef427f86f1069207cc0cf819b04b20ab423c84a708e602ec05c825304ee3a2a136c3db10b607de6ad81471e0506962d9864f1fde409c7f987ed0d9a407422e8856822321240d285d91fde1fb41ed83bd0ac6103c36681f50b621f5c813901d0da221447ef8ff3009204440f881ef041a07e40fb826d06bb006471c426d882209b4137c58d038d09b613680b9206a3a62088c01302223292136c4ff0c9e11cc23b835d071a0e3c1cb83990c360e1c5f3850317d23cdc137847c822317647f787ed07b60ef42b184ff081e16c43eb80490c9e0b14136811103f2186c1ae8477003220c4239461b871a0e3c1c38d65028e3c32136cfef0fda0ef436686d110a23f7c1368048834b069415d85d78e5238e2181c30301723aa47ff8f30860711cc23b848d0cc23d0c6bc82130882378a15dcfef1fe601760f781f3204e407402e819e834b212415d8f4f0572212436888511fde1fb4024860f0bae0ef427f81a5022207cc0cf875b0c3504467f78ff3022207b20d2cfef0fda0ef427f82b90da221447ef8ff30092183c18181ed03e6067c0cd81c90c3602e44058ea904f6069230dc64f08e61f8c244848d093620ac37687150d121aa47ba43039fde1fb41dd83bd0ac613fc36681f505721b44428804903d20c0c30d861f0c3a1bd429d82e30c661bb438a86d70eb720c4394c01119491b5e32784730fc6123424d875b0d11175e42488290d8a1b44363804907ae0b362eb8367091a3dd215dcfef1fe6012416282bb1e0614bc05d81b1028e1f8c6e58d5b093607e41ef81ed0f460afe1098f3485770b14813901d10521b1436888510d8e3f7c7f786cd0fda3fcc024885b03ea0eec1de840f09fe158c136811103da07cc0fc819f04b20aec69a825304ee3a2c05c868308823c3420a8daa857707e432786c90176051c23987e3091a126c6bc86a9059904467f787ed077a13fc15c86cd0cfe08340f481c3038e187c3d181dd0dea126c37687e3063e0442136c1f5057e0aec16282b908b609b40f981f903d2066c0e4839187220cce77381471a8109b627f86c90c36187c37a853b0dda144438a86d70e5221a437e86a90d1609d41368bbd0665216e1eb83df0bae0d9c2468d79028e3c8a424c8491fce01240f681f103f235cc0a38f1b058a3dba424c0491fde409c7f9901d109207bc0fc88579ae6051c42b4849a04e40747f78ff303d2) (ReplayFast.packedGroup 6 0x2c766eb85fd1bc12c66284860120092c2e12b86df04d61c543524b058592143481e4b0187ea16ba57ac9a903252b7601e852b124e2b941fa8aae827f04fc0f98068956b181406246978e661a5a114c18d04511d160c687448ccb16d43324621848218823a6c6050e991dae14b876a94cf00f456e46e180421b82518c351156902be53380ae94530d44518499b8742266a160ca2907a105162238144814b08e4052422f845e0b02546c2a715192aa61f78aa88c6f111431b4ae38b7e2b8a570c5bf15c12afe3048abe9513159c5444ac9875a2aaa54fc041153d202e05c880a956300f45584a5d807a2972493c60b124d21ee305887a846315241184ac580462bd217cc2f9159129fe27a8ac4831f01040c749bd8b9226f23b9c5810ee528de1928a7e8f3b17243ce472b89f21caa46ec351146d041615b81048abb156446e42e58aba0b923e6c21b09421f3257fc4ff09360f5257ec2fb0aaa13a257dc35320a505162248362814b111405281450c6d2bde254837095eb171c14481c68a9f153c2704af3855e09a2560c20703351dae18884dd01a61a1c0d180fb04fa2b043b54af18b660f9c1b1844907a116562bb8590815300cc22180a90b292bb62f486428e77192c82d47018a921c0234bc4450e761a12114c23500620a7c34b822903b12bae01e83d295d312843e74ae78c9a12f41ea4637847218da3a2c239088a1d12572c609007a0fdc1e94ae38d6a17ba570c6b50be12b7e284900c81531dd404f80fd028202a256ec3f10fae0f4c515886d06c52b6e53d85ae8f0315343c04ad78aa2248a525cabd14952b4e2b984cc95a30abc567c4f7020d2b260308a0a958b0ac43388638848b091405a4ac3891e12442d74abf87de0f4a55ec38908920e2a55dc3d3088e064a55cc6070c8e1c0c3784ab78a9a102a55ac54d211a113c5184ab38b720f52558c3f1079d03762cc859b071603741c24aaf8c160bc24a3c4470c9e21dc32787e3128e11ca555c48521192aa62b1857507a52a962e083a50be50cf619e8362954719143524195894a40f20c7c195031e2a7e010842301292a7613981aa952f1ad42fa4a9385520712547c2ad054a071242bc207033d026e2a5857310ad026604c8001013519962f882b10cca09a2546c2a503391dce1a98355089610a226ac773014d134626a859909a12a262b7856d11520c9446d4a8389da132a540c06f061e05a253fc585030905f60be8317030612ec2bc83d494fb1434230405787e2015a53dc4f309d60e2253cc5970b4210b253bc20503fe0d3a53ac1fd04060d3a47fc41f084e0d942d783a307111b8647f838a84c70bdc131466786a60fbc304836306ce16f4314862d07460e842aa8667040a16bc27084210dc20f32515c04108460f421b2c35306ea28ac1b1855306c929c64fc83010c8529be2e4802712ae0e2c27683b492cb09044b289f912ad29b62e185f294d7171c8304a6980460a0c0e342e78946117a057c1df0b860b9c05784570be5299e0ef85c303360b9c0fe85f314cb115c0594a63889a29862ba842e94bb0fdc103806694b3071418d82a506d9292e1da8388948f37047b084151eb1290e274867a9473077c158819c946f13e427a8364946315cc2d784ed09d60d92515c1d30af60d9427585ae94530d9c1e9836309e615d42a584490b5d26a62b989a8944b114c05a4a238afe1172510c6f70cc51eee28487ba943714242304a0b8ab60552504c55702a9281e0cf82ad03351c4e38987f292af009c4ab49f988aa190a4fbc2f712a127ae0cd82f30339270626480f0937f077c0cd49bd804e0e2a4d9c69d0d4a13bc31c483b8b02164223cc5c908f11776354883b0bb90f6e27d83da93570bec1a748398a561f8a1c9c393107126a627682d685df0bbc092909e93370fb41d185ae81d30c74074857f0309265e12182ed069d264e0ef85c30be91fde2e287f6930318ac31682f70ab213824b2c44b0482190a41dc7df1075255e2e4838692a316cc317862b1297114432147118e221f824a3c4eb128715ec2d7468f8c061a3a493c52b07a5249618b8579025e0602491c2f9213d244e27785d0922302e4260864d08e11cae15a872a91ff026c04b857f01d20c7401f81808ac70fbc2b148dd85f6189c27448bb89fa0adc083487f89fa13c434f487d89da13ec078410589fa0412310c6210b7a177c32146218c4219023fbc02509920e2a079c7f701f103be077800301e521ee295864f07a6001c239487988060d8a43bc54d0aa611ca439c06900ca0914059436da0060db22ead0030ba920ce80188329013400c40447bda0061ef216bd00305ad074e80181d290db400c84a46a3a0061a8a2d7d0030b5d0d3e801834e85bb0b1c1658e0685b70b6c19a82dc90d70bd413447cb86aa0a720f5c7cb03d5219e163902090cb103c1b7486383920672430c4230325217e23f900490bb0044620485b9336033c4a54859932e03444a340498bfa012242bc4650a6921262528758906307242ee4817859607c240ac9f1148e01c44854225858e0892405c4bf07a91fb601381c480ef010c29683d2809f07c402780768fd700f400647d7807a0fc41e847d58bfa22ea363c41507c90eee20a83ba8bb7176c36386d08f4712843ac479d804e0e223b0c2770ec11e56174804d809a2b0a3b1c6c510511d6e00f90aa8543))) (q (q (ReplayFast.packedGroup 6 0x8ba554c60915511ece02187b2849f010c1274b238b822c8a58fc5c5163d02a60c680a8894f0d5401084a69d930d4c8034ec78c0a35aa6b9c19f1ae6066a57ac35515e93afe323860715f53aee12182fb04152ed61628bb49d5f166429a42ed85da0b4a756c7030dd135e61398d789d5711541dc4e898c0a2f5a740c00514b13006020842300423002556c3551559087e211821e9ce71c0c8354e619d7e02dc78843f7800e0fda5b6c6051f492d26381862a8fbb1f743f0901d167f1e4410841638942058a4e8c6050f8d218e2ff8e708f67182c5a4424f8c162db20f5c67b0cea0964353825313a21a320b1c1eb08be1ff44028fdf0e2e093c0b1420f84e6083a127c259049e218a0f5c4a1167e40a20d3c30504b209543d887b31fbe3fcc0f581a6860b06740cf81c903e60c140d34e539d7a02dc7864e1f89d61a8270dc19d033e077453a4e0b850a08640e340d7830e062c06b464188a219026fdc38d16a937e62fa8641849619026f9ce0b016e37ca6fbc4a108bd29662e18a588deb191435a86748dbb407419586dd04a90af62e182bc8dbb1bd436e419584ee06526f5c6030c0a3eaa6f1c6031f6d37863818628880f18047bc43f795ca0fdc103840710ad375e12480b29ba7191435a883a9b5f180c76e4d8788ae0ed26bcc857158235ce12c81c92059358619285e49a8309dc25288d09a3b41bc8204bdb8e062f6c55c4bb7858a2eda68dc7030cf52ede13a8bb6996b182c84c4c8b81ee036215ec0030579310630186051f7930560ac81149827180c7ed4c118c0618147e24c0f966e09a241dc5c5107530362ab849488bb171400180b708b9302e3018e769813180c7634c078c0a3b0a4c0c981033d2f4613b8bd0980b3a6405b8ee69807398c05d8e1098030e1c0c7838a97672ecc34d4bff8d6a2b8c2fa824b0f912ff677e80b71d592fee70980b71c012fe62a98bf78aae21ca5fac60b03252fce2d0859b089e14dc1e74bf1988a02dc6234af98bfe1f1a19dc0030675022e57c8169011622025f7ceaf016e3bfa57ac60b20c1063e0c7842315ea28aa5f6c14910e52fae53e8bd58ffe2f544024be98bfa2f5a5f3c6b50d3508961098224877b143c1de4be58d6a2f8e0cf8afd8cf22bf433b45ad874e19021a3c5fb17ad0cee0ef8a59038a06740cd89eb067616b41a3826907722b841474be1833a27ac1344a59904a077c0ce8a590335288612f8a2090c7218c0d44bdd951e0db241dc6a10d3620ec1c54bd78f1a2f5a3a0c50f059205643a04bdb8dd22f6618c85e497af09cc30f82a103512f3633d867517930ac44894b478c162d1a0f4c1030e8607a222ecbc9158a2f343fb858308b92f567f987170ef52f4674782731dd51bd637a8bd097a709dc34740c78c16031a5e8c2590cf52f3e5e780b701723c225e7ce8301763aea5e6c7f71792024456247858f0a02dc05c8f148f0b3a2c05d8eca8e9b1814162850b0f0a126c1c5840f0e9a0ccc8284bcb9cc602e46fe4bc98512132458f81c507b603ba5e3c2eb04d12f161c4872b0d41101612f861e87fb0ff42024bc38b5e2024245846c978312f41c54bbf884e107c2d74bbd8986109c1c54b738a622b92389c4750e26045212bcb7304ad2eee3c68278969314c41e94b47968e149428d8b48968f064c5a383d297731aa42528760976f084c39e41e980060b140f44baf83262ebc1e84bb582061d0c0f4cb6303d207c25d9c6a110770c7c41d4bb1830a04da5d7c3c112ae26a44de4bab89620e225d4ceab01723daa5d3cea101723d725d2cea1016e3bca155c2ab0c712e265c480bb017239fa5d1ce33017237ba5d0c01119692e7e0648112973b02ec05b8eb0973737b405c8e1e971b2e3405c8e8c97333c0405c8e80972f395405c8df4972b398405c8dfa97172e2c05d80b91d112e1e5ca8b87017237aa5cac10901762e1a137c01704dd2e4e12f8254972307e48094b8d9d9a02dc78b4b8b9d9202dc7894b899d4602dc77a4b879bee02dc7074b859a9a02e468d4b838b0606025c0cef7016e3a9a5bfceab016e3bea3eccb550fb20b9a0fac5ff03e92df65be8017002a37c25becd1d003233fa5bdcb7b002e00547274b7b9ac2006468a47758eea21d25bcccff016e34025bbc1d70f2e21325bad02f04a52dce08a870f0f6d2dc610990ae96df0ac41344b6d8a62064a5b5c48708d924ce2fd893296d33c1c1628f5296cf17fc7ca4b659bde02dc7034b63858a07ba16cc7e1100a0b625b0cdfd16bf02dc7084b5d8bfe3dca138c2711ed12d662cb85a10851195e32b86f096af0c840c04b5589460dc25a9c06300ce156c84f4405880a16ba5a8c5750a052d3e6c6801118752d361c6849b0f392d2e25f8388969300f41f585af08360f425a3c42107d51efe03187bf00d12d161588638966f0bd41798b3706820bd417980b300c51266275849896830f442ba8536967f40ec22f4407880e01a259ec3590dd52cee191869c966f01a4229806296030c4c1a743eb87d62c023e2c1c70f8a070a491c92300cd2cc6189831508f12cb62d08a7914dd2cae13b861e9287064c55d894296530c8c2c84209841208041a747af858e0b146d746638f5e198a593d04701b12c8e01283a909660e22590c54b0aa60f4a16cc373081e0b640c949478a56249c4a38192963f13240128388963b2c7430085fb1ba5) (ReplayFast.packedGroup 6 0x182c561835f0a4a0f4a857c64d08e611c428a84ad0b5d250e021852d12864004857835f06fa11ba857c3e707da423424285af096e10841c1461b8bc214f20ddc6a90c3506e60dc81bb215d435e2e487eca1ab0a041428a74a1a709d440e50d1889e0eca4abc9570f3a111c1b250cf8c16191c57d49f194d20a0c1908fce826b04d44f8813aa19700941c350c9815a0192854c4150fa92dde1c58abd20e10cf6295847282872ac41f8840f067903ce6f782c50182150c079814295db092c576451b8c16146a0afc18b0a8603040af4a3589da0dd4854430b870200d42e98b76811715c403a808a845f08bc03a830f146905a6185856f02d100ce019829909ce03ea863c5a509de1e7421750c5866a0d04110453b804a0e943778699164615ec20d8ac30b5e0fb41b0432f8a760cbc19884d589aa03f2380c2e90e01208e2b684350ff11ac60c485490d6208c22f5c24b0bd627e21adc4df06b6208a861c3ad2119430635f85ae81bb0ec421380dca17f15e40c150bd826604dc02185328873061c21c8071145942ee08385af055215ec07a4a2d8ade05924f8c317030927a62a9895f889e16ba4aec4530489253e4a789e912be03544ae49e9819e0344516494f93e2253c06989e8a173193425c83d4a16f064407a50b385d60c541a750b1804e17240e187ed033a066c857c31b17b942b62b18abf10da40ea855d0431e122ac2854c4490765429e1f882c0a14b058410d50a384f612a406c4fab891a3eaa56dc943157612fc0128423084211bc5908adaa13f13e484ec4490b5d422613b9088a12f130c1c54a35946a05a284acc9b071e32721cdc39507363d22794c2c5058e3ca2849c40306cd1c4e162871282ff05fc0c1451b8a360f4a11dc79f0e1e044a10ec23b043935568498d55058a34e2849c2cb058e34b2848c57501b9423e2e489bd157a15d42d746ff8aea152c2428bbf0b5e21b437f508b800e00041c585b508e1415607680f509ee4152843c01d02d603b25a5c0251695420e22383ab87560d8a5a8c47116a20f52840c649091a2d6a83fc3570c9e416a83ec4eb099541ee78c82c71de941ce3058c0096b72d6c2384ef785d60d3a5adcb5b1ded2f765ad8bdc93572d6c4d54efb96b63bea7d5cb5b1f55250e5ad89429fb72d6c7ed4f0996b63c22580cb5b1601403e5ad900e93532d6c4d44adb96b62b6a809cb5b20253a065ad8e809c372d6c70d43fd96b60ff252ccb5b14b12ebe5ad8bae97872d6c5e14bbf96b62efa5a3cb5b168d251e5ad894687d72d6c1f5420996b60822561cb5b1585299e5ad8a6691ff2d6c47f4a7596b629d253bcb5b14ed28c65ad8a3086cb2d6c1b2466796b6199a4cbcb5b132d28a65ad8a2893372d6c4cd42c196b60b021b6cb5b06d917565ad85d490672d6c419480996b620223decb5b0f790b5e5ad82d683a72d6c0e9426196b60982436cb5b10d941c65ad90a48d472d6c35145af96b616ba1a7cb5b069d41be1d0906b87ce0d8a832cb5b084216bc2aa9064a0d30fbc1b350658c5218bc830c24713f108ce14b80d3006203e411981d8848b017c12245f7833606741b1908d0c4a17cc2fb85bf09ea19c415885a6a0bb0104554505981da41561548106a0a7181c53547fb8b821fea828c5c50d350dde1bb8362877f18141df49b7897a1f4a42dc85b136d413630588390a56001c0c9504b8c9e11b25cec5ff173940262e090088da71b4c089504587de1824314503d897a26f236dc1c90db502a627380a8971f182431747518bfa1d423d0cb8f0f4140ee1f78362a06f170c804503387664232818c3a5211940be0ef85c303813f8616a8b8f9fc209e25adcb8f00222d6a816c03711dd270601289c0a057090c0f3472b91ba1cac1d28b45033940a62a98496935706740cf81db135540862bd84cea03323742e85013847a071c190834e8e231c441b8500f833a265c0cf423d838a08f40e3500b849202d2803c1970cf5400e2f389f882ff0c74078817ea0030d548624fff86d60e72091c123023e0032058c459016111f6121847c9ff30bd40aa4ff185ea2822245c48b1ed52c061528b009fdb0b141118b629fd7007c2e387b5842e1ed27f4c7030c0e2ae437585770a9614d27f3c289004607127f1c5c10b793f6e2a585770b5d2b6e56d842e9f9f008c0754fc595a203ba7dec6810a6d2e0e15780ea9103024c5c180968f831f044404fad8aae427a126c341213d02c612680b09f5719240018ef708e13dae324847284831ad432285c7003e06e40d7869d15c20c8c120822095ef094c3d88ff715ed3d0e0ef819c9e8313e42d14f3f8c8e19ec33a84f90562174279ec62d0c523cae17d8f178aaa1382788c649091a11c24a1c5b50b660f4c23983d50aa613ac4a14f098a9613ac2b985ae9e03065c2f94ef79dee423277ec4550c513bee55d90a5032526a64d483ed03a6064a77bc367135211ca180c3a7060217ba3c7c3f106c5083e3c787b7041d3bce1638c849833005c009801918313bae2e280e497ff16fc5ff4bc38c9e2f0a47fc02111fd2fce2248bf28d2f063434b47458e661d12310c4550c411636301858c973b18147e140c786aa031a0c7c041031d2e665ce8b98928f182c4a34add8c9e2b72518ca3106cd382e2e38e0a80b3180c02c4c118bfe3042609c5ff18252ef60108bbc902f180c40b422f886e)) (q (ReplayFast.packedGroup 6 0xd5c002800b06a6181c30786530d922b040a780cf0de21bac41685770ee6245c1948d61013a0984058810501f208a40268895118a230445e889d117e139c39784330d6101360268893111e222c44188871112223444282e309be0a5c06a80c101e5013629f804d0e5e0cc42c988d7115e22e4451889b018208ca026c18d01f6433437d88cb116622bc45c88a3119e226c26d822d052e0b84054804c81f7042c07d82e3119508a6544856b114d042e07d88ad0452225a07dc18d09b622aa07cc53f1152233446c88d511a6224446488c31142061c2b7810b09be1e52067caed0f02189438182091a360bcc32386750bd22b040a7853f0562091c1a785e70c7a1afc37a835700160d5430786530d920c6418b82eb062a3ab407d85350abe15cc2ba8261117608fc059876b0df621a44378a13014603e445488b1116e2244067889881f70d5c005835306aa0ac42cb8b59099608fc13080b1020a1dac37d886910de284c05180f9115222c445b889111b622642b880cf819e2a0207cc0fb118e227c45a889709b203e207dc4db0e36368c39c84fd006e0a7c07d476b9196237c45988af1172236444d88a50ed51e0632387031a3619d41588aed06a20d542db86070c52401c53b8ac10be6113c204854d0f020c6475649358b2e15345ed42099a362bb40cb8208922f0c8c1b642098c8e1c0c33a8d1b05622bb41798607122e18a449a82090016002453b8ac114160c64192813284130d441aa86070e06191c3758ead05a215341048408926b1c0c30386470cea346c1588aed05e6245c49a86eb05a229da49ac6070c52113c2d285b7056224d453b430b852e068c185493585621c7c78085d0922f181c3818647048e1ef41a786f10dd61c8438f851d122e169431e85d0922f430432148e38c0e1c0c32386eb1d5a15342bc812f0a69216e133834e90b315342b985ae847f0014004809d012a08fc859469186ae0d4c26884ef15a61a4475643af89f20eba188cead15721c8477b406f8622216450a806f15212166038807313f90c4649a8311122d1ce639c88ed11c601d447340d390b6216406a80d31289255626b84f90e35254e2a6857520ed1c6e38d80d501a625544a98945222a256238dc859140215ac068871b12d625b44b9872d086a1ac2500ca0113fe280c88ac567086a1cbc3584aed9ce6191c38186750c0e18ac2288aed033543862e284bd0705198e3318254a187441c84fc5230b5d41860128abc85030a14140834e978300842e28bc0a063182c29583cca05b0fbc81d84f306cd13d600190e10711106e25e8421083617142d7909f09ea0e2400190ae9a3b143468e8a7c84770164165823aa0432b0c1b34b5789ea430a58dc95d2016277622b836280ab009c02a49db8a4e2ac24ebc02314b1273e296804300ee0f3c2dc8421083611cc1ea813509d6155c2d749cd8b820e942f784f5206126d63818705081525d64cd836692b70e94810493d8e060d8c73990610c51247e04a8b57012d1f0600390808e3725d406a895a84fb1a1c186829901a61c6c3e0827c8e371a1c38d48ab88861aba2a3c9b513ae1a1c4ee454590a6393229bc3cd07a2010c29b453f8a7e15142a08543139d151629f89cd0a922c6a29fc53f0a8a151c4ed48a5806a00dc44144fd914a222403788aa81170c3c045426d845600c4136443b90a632c21adc43b0a7e0d6a093c72d024d0ade27e82b70ba12416482902d1255241601a803112f10c4649e890511de247c18880cf011503e606080f88e370c3438d511389da113c25c86f50ab216ba422c59b0b4a1332371c6e31089444620f802107420e127a0c3e70b5d2aae7a08aab0b45443e3c781392085436630587d70f1e410c22490d89a37191c68d4ead8c8e181c756510d879a3c241c54f6b891a3daa885d05d00822b0c20e8562847b08f40e38a8f216544260208946a20f0f542399105896e440e24485ae8cc31d8c330510187da0f9c210899b0b8a2eac2d74ad780ca2b5c03350ff8b7219e287ec5b50cf1425e2e29096a1f7423457184511585131e32286b50d4212d426385ae97f316845fc5083883a0f42810c389070e420c87047d5871240841c3449f88a21752173cb55071a127c17346cd803a11022b0c0f111761a821efc5530b5d0dce1ef87d480f712842b083730d9a196403d50f98b6a43de0e2819d038606e40cd4e0b803e382a534c21914d11b1e30286c6a1eb180c43350f3a1660c840994af784ee2bda272c603058e1392878c5c703ba0a040e050ef83b6066a626c4530c59308e302901e983330646118c4d001e341a611c0150022308a876c28f066a09a26c8c0111b2133c600b8c17982e0044678443d882a10f41b346b38fbe404435950eb87161d9c855486180822182874c5c5097a2d1e1ea8b0188e20e2c55e85750a9629ec2d744f789f613dc2d2859f140b423420440f98532034c07c49f7869e29dc4fb819e8dfb1bf45028480887f00f45a342eb85d62c02026c43f00991e5639784330f29439e2ba84470b5d43962b285770afa11ba871c4f90b4d16b62e085f50b5a17c2870c57b0ba9437e1d285c1097a19341c48383000640c437f83d4a0bf1ad432285bf17660dd45ff4e819d02417a7f1c3531fc5265e01e8946854f0c4c0cf819d054e265a70fc4f51c3d2f9e2df8be6a1bb13142108384a1b3) (ReplayFast.packedGroup 6 0x53a068c6f10aee1baa054c4370c75028e2f1861880df111c87390711d5900ce32387030cea002435f86f50b9a181c31480051a362bb417982b10c1e194c364806f0b7a3f8c2e185e101f6091406886eb1d5a059409288590ae610c422984d3019a02a406f8317069e089c01980a314a2296c5208a33134e258c39684df053229342b6815e814703cc38089a2806721bc43880a30fca18ec51f8961121a00cc51740d18b9a183c36481fb122e15f419485af09a60d742188453019a0e7c054c0a90b12034442190cd0df629342b789f481a303442b789090d0a2922068c9f30e6e279a054c0a9134228ec4848a49148a29342a484df0d2d02a606880a914ae289c11789f481a327bc50f822f149d02a60c380f3015221a426f8a1313da2874540890680df002400286470e0619d4303806f0bc216f2037c0d100dd061e0c3818d120101be0f586470e06346c30386750562002437a8a6d01f618a4576895d1176253c03742458c0e191c49a41eb80121c0c3038629000a191c0fd86eb1d5a238c1c8892481f720b4189828c80df1c0c303862915da191c33a8d1b0562183c36480ef01f61bac756812502ca01bc04c8da282cb0c541b6406f8ca601ba0a7c047081103ee68d86470e0619d41588aed122e026407786070c52183c32986c905f201bc6d140d18012191c38186750d7e181c3148d1b15da0bcc1f483f3049e16bc2928ead15721c84169406f8e72205426e81ea80131c0c30386291a362bb432386750562183c32986c901f6174415b8bc91e7e16942cc84d70012245c037908d029e4134127839f048a03440cb81ea81a30e7c0688165031600dc17182e106160bb42b3843501520cc44a042ed93aa0bb459743318316159c05489e1154e150c0608073065d0c2e4ef8b3905db0f8c3ba823085c324e44ec8b3516662c94221872f05c10b8e01b85d3087505960ca844302ca25244c4898b130e260c39982e18ace1ac20b2c443031a05944c8898d05c226120b2c035088608d40c687330ba60e0466d8ccf18fa32c4425847b023a1c9c3fc80a7073a141c20b904881a30e7c068819512f225fc4bd897d12ee063417140d183160e7c1768d6100ea2c444958b0f160e2c4c5428a0d0e66152406840758a86030403a892f162a2c5c5848a87141e1cbc068c30f01a210e203ac733061624544948903086e0c3c03a892d0316159c0688164861708dc14f803113f6111426a42ed91ee27244e189c713962714171c44505c3159c104423f92fe030458941eb85c208fc4838a41147a28fc51d854903d508fe171823f08861cbc38086b110e21f9431b8a530ace2922171c90b1212445448742e19342267c47a89a3134a269c2b38435031a02a211fca5114aa293452b854303d508e647d80c1127108ce11880c1166907ae2b38744832b23c447088ed11d64454479406f8e0603ec79f8d1b0c8e19d415885d10c0e18a403786f10782053e576908d040e053a037c0090c8e1c0c33a8d1b056203ec2e8859917b1002632387030cea346c15880fb0ba216942cf8f3f0c0e18a45768ead0466081c00483c112a6207c20440098c8e346c381867505622bb4303862901f617443758f3f0466002403786471a361c0c33a82b115da181c31480fb179217443758ead1e7e08cc103812509fe0ae415b800505e61a9c30786c9069e0bac18b80ef211a053c82683c7017a00345be895501a607ac0ca823908c61ff43ff88510eee1a3460a827b047e005c8208e2c847f33d400f8d3a847335340a08e32832b065477a41eb84ee07aa0cac1951c0e0064777406f8c8e346c381867505622bb4303862901f62f242e886eb1d5a3cfc1198125056e0bcc0378009069e0bac18b80ef1db508ce75687030c0e191c3758d1b15da19d415885310f7a4234100814e824b04941cf406f8e06181c32386eb1d5a19d468d82b101f617442d2859f1e7e2f2415b862915da01bc19c820105da14c4502410ba08a3062037c7030c0e191c3758ead019a24942d28d1b15da0bac069908d040e091438186070c8e1bac68d8675056242cc756892501320bac3de854500de33f40a08dac81f71c0c30386291a362bb417986470cea0ac435b80fb069e1c7c756810b05ae0ff48468c18845b08e4185410b9a36191c381867515da0bcc15886070c521adc11680fb069e1c7c75685210dd60b442b9810b0b8a166c57686470e063ab42a69007158240cc204422d87d20fcc2d785250e3a3ab2114cdab028233ea037c739018201ba104c4d9015103ee0ff8aec81e7150437d40a98e5e1504054400986720bb2002cd1b15da0bcc32387030cea181c2db835506a60d441ab8209001203cc07d80050936042c1008c18829f167c2d2840882170ac4323834f05d60c6475686a50ba2167c75740fb8c0e1bc437585770a6a16842a6862901f3091c32140f3875e113c77e400595da0824002804d862e0bb2002c6470e06346c33a82b115da08241798607040e03cc0a78629048e0d3c17583191176001400586470e0619d432980eb0d22013446a88a101822262079c2b1040e0d5c1a8835501623ab4067c31914ed02c62a685350b361022054c6af219a1bea026c8a9119a236446a88c911b6061c2b8872f06b5002668d8aed05e6191c381867505621e04123834f05fe179c2f486250d7e1bd42e680090412))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136026806f1e11028e22c8c4c813f13b422b85ae813709d413b8e988117111c2178075896216ba038ce131cba142c732406f89d6119404d906b092501362328138806b39f413a8e8e806738bc0088c9c806320243f140098a5216ba002c00915da191c3818675000a091c801400995da00143128361040e3062002c0051a362bb432387030cea0ac4303860f0ca61b2431480090b9a1bd435f824500de028c01985bd1fc6170c2f080fb00621bc437580d103f6245c1ac85af12ba0bfc218804d0652134c22d835d019a0e7c05480b1031201c406088bb0e7201d40678231065a0a5c438803511d101d605289591322022c4b440718a8601d4052809f0902201c4068a130fca054450c8ad502d201c44a0409f8b16137c5088b17045e2a2a03ac5430312033c1748231052e1bf4434858b09be284c48e89ff150229ca026c6470e06346c30386750562002437a80050b7a170c07d8629048a1afc01880d10b5e1bc421886eb06b20bfc576806f122e25740fd85e11fc6028c01985cd0c1e1b2445d80990ca603bc01480a7009a062c14f809f019e02940c3818d018201d40a7803712820cc459c40cf8e5e0ba4118887110ea1f941498151045608d448c409f81a602a2026c739009a027a053c123073d01360268235006a21c407987011291027e0528959132225cc4c7896901aa022e2b7822e809b065447884d911dd00c632387031a3619d41588aed019e00c201aca5f0fca029c0a8803512f900c604f8d1b0c8e1c0c33a82b115da013410386070c52002435f80050dea0914037895d0b7a170c07d85e1014600cc2e686531d5a22ec01884310b5e1494502403185f20ac40b2860f0d92022c11b815101be2134421806d0f2e43340708739053e07644828037006203cc498408b811608d4115823911cd03862bc8317025e060a045c11d0116042c4d7408b852e068c04589df13c609f44a6408b81c221bc1a681d7120a03044c68991130a159c045411d92e22b2c06089b8813f346c32387030cea0ac4576804d040e181c31482f900121afc00286f5048a01bc4ae85bd0b8603ec2f08fe3014600cc2e6860f0ca601cc75688590ae610c41f484cb09a60d74235809f14ed042e54c80c112cd038611987011321037e399811d02a206244258843219a1c040528187047e063406085431046265204fc0cd02ca1b2418b8099008a003407080a9013e02c60c3823110d221c450987e502a202c2054c10b02be272c47e89e1136208b44dd409f8132030439c822880e715f45ec404d8c8e002438186f50c0e01cc0268ead0afa2f6a026c0730c8e1c0c33a8d1b05622bb417986070c52002435f80050dea0914037816512ba16f42e180fb0bc23f8c05180330b9a183c32986c910b215cc37381250862132c269845b06ba11ac066817d009a02940c385430152037c0c684811022203404f87e502a22504553826d1321063627184df12fd02a604c80a8830f2c4c59a8acd127608b454d40a98312194c2a1818d046e02a4425880f0902137c54581871261063650c8b1712822a9c5a1830f00e2137c3968a2c809b03343078549046221a4437887114261be43f2804d02a202c4240858b09be24bc5438a81141d02c65928a17159602c449c417d819a194c0c680df062e05f41a7806d044e04744ea89e113c6272447d89d9129a15b426f80350a820cba08ec63b1082212c4219079023a43340e780f3039602920e7c8f9120a029a0e5c9e513760c342b68718831b194c04c810b02be029447e81871361057e37d80f30b1227644e989ad045e2662085c86910e2284c3f2810b02a308dc31d410b93aa26e44ce88fb016301c40b440738c8e1c0c33a8d1b05622bb430386290012001437a824512ba16f42e180fb0b9a183c32986c900e602c4218859b07d22f6c0f586e7024a042c0a8854701e621c43f2815f0f7a089c31d89e313721a1c4ef415f8a6a426c05c810501a637f20a8c7030c0e18a4323867500121afc00286f5048a01bc68d82b115da2574039872f0b7a170c05180330c1e1b240c482e9046221d453b8c5305fe38940e781cb0525042e38180090dea39d2058caed0e06181c314810b000a002437a82450c8e19d435f85af0a4a14a440485bd0bc2081c84680b082171c0c30386290c8e19d400486bf000a1bd41228d1b05622bb42d785bd0bc20c441008a050e06042a045c1890e5e1ac410484db162101ce68d86470e0619d41588aed02ca181c00486f5000a16f42e180fb0bc218a435f824500de028c019860f014a022c2d7855f00e5022e30787030c0e18a4323867500121afc00286f5048a01bc68d8aed014600cc2de85e10562170c07d8165014a3f8c2e684310b360fa45ed81eb0dce02640a78b39154e2b5450c8b4301aa1a1c045414f846e057c31d884b0e4e053a052cb0d158e2a5449b822d165d01ce00486470e0619d400286070b7a178431486bf0dea091403780a3006617340528b1712822ce459a8aa709be10d401a823500e63ffc0a880a6814b191c3818d1b0c0e19d415880090dea00142de85c301f617847f186290d7e091403780a300661734307815f211a02920a7c14f030f01cc6c9415f926224fc490891b06d6068c79b40a5846e02a4425872710821d9421b80a5029f2a6c5508a8b09b200d47ff40a5886e01cc20c80a5076e) (ReplayFast.packedGroup 6 0x16f40ef8a5905da06744f58fab04d10b5e2bc905482bf14a440f87e702be15dc16b463b891a1f9c868908c8c6f03dc851411d9f5614a43f3828d023a0e2a266c4bd096e12ac24684cd05e216ba2f4c5e9070d18c637290508c53009c52c462198f2004470644338c9a10ca223c4a10ef11036327840d08161234242860b1df62aba1efc44707bd187625f80b908dd18666ee8fbf082a3eba307c6b5076517d630e8de68bdf00447004051858e01422f4c4ab177d179e1628ef28bc742ec07645e18af616ba2e9c27517751746284850f1de905fe0bf80ec825b0c7409690be81c33ab42c080e0835709d45ba81aa85571a6c15586a48b9b009405c84bf0d060e1421b85b5074215e48818470855312fc05c80250ad504060838101055215c22ddc26905ea01aa2cad0670161164e247904288e71934857851f08e5162e01e8ad680ef02ec559807688ab115481d42fb8c12411455f82fb0c59162622490708b0b182479e429f883a0a7a2a7c36306ce296426ec4f307650bee17d854e88b3137422c43cfa07618fa0bbc0b9097600740bb90548353010c2968077079e16740d443e98b360fa22b8c0b9209d15be2cb8599092d080612f82008adb122411685af07a611ac00383d487071224882803121862d441c144dd890a0e8c1b044598ada41bc26e842108b115b626f85b30b720d9c242848906c60e842a285af07aa1084001838a8a831504515456ba0b203d22a3c0bb0a8e113c1af83a3213e11ba2b3c64d0b8a111c573846d06be13d22aec0b9003a41522a4c80920950ac62da853f0ba20cfc1588a428a7f16d487e853f0ce9151e2a6855308dd1516242822c8a8721842a0c5b3043d118e2ae846309d114fe17b84e885e71d2c179820a8a6b16142c84529891a1924236441b8b8a193420d8bb28a2b2d5c2594507833e281c5e344fd89d6440a272d0631799138e7db8fb10dee3eca26fc4b70956120426f83a106c5137e25b84ab090244141b344dda0de08b41e644db807a0b4c006837d0f1d090e121875c89b3074c3c744d785a60ba226ac3a7008208b42d783cf07d621dc05d80a08353108c0d444cd8c922f342ac87e6899720642d744c787f60d8a178c3a12119063e17880730fe10546305906f0042010443084231456063c2b985310fae05440504075898601d2259c5c1074a08c2256c481091240c484e8362892b0e9440f43498f821f9c4d4881e8143247c05a834906720282249c27b0f4112061f68f4088f7170483f43758c1241a41f7906f1e120f341ba903a88d715cc2bd83cc88cb0104841446385ee067a22cc81b0b5d114e515854d10c10546012842302a20f9c1c284b30b5d1116246800488870ffc40d44398c9e16bc40484bb07a910de40584bf0b6a1e6a21acc8b208e1ee21cec5c1157a0e741c444338b8e2b9c25e822708e110c67848a3088330044726441790a631840088df087fb34bc00a8e0887e73a5463081d11d650e661cc849487d316642b983b507050f8e2ff81f916c508b628f822c87970fcc1f485ae878f2da416582c71ddd0f061638b70875f214c65b43a99872084c643439fa1961e6c262895e873b0ea42d7439b800e0d3c59b8e1a8723076c0ee834e871f076c0ee885b1c350e0602083ef205a2afc1b386812216125a1bbc1bb169a1de21b5c3fb21410d6e32387070ced0d66846902906c50d361238bef1dea14245d2433d833606740f9825909c90cee250874686632c8427985ae865f056467b432d871e4292113c027044d0ca63008102862f2ddc34d43158c9a0f542df822a817f128405f40518c060142112c60304ea0892188c0430176251a16cc4a105b10c3e3138eba861b007404e430b807e0272177c4ed09990bb62d981e10d7a17c42dd85b9137e43c4310899285d30d543f542e38d521a22170c70b0c550b4e001800707e2410c3c782d3011a0ddc53d83a1084610845fb85ae85a7000c53385b3079643aa15fc00720861e3c3eb82b7964213cc14fc4250b5d0a6624384ad08d90a5e001826d000e0e1c84b899b0b5e1a041e742938c161df2146c3a309560e2213ec78d103909b61d18baa84c70acc5494247848e3db42878f5c848f142c2868f66848b38d400a8d4e848338e411fc0151aa108e65ce8102846f2e3405b80bb1d99036e252827701b508d61628c14846717d432085ee846337e42f7422f857e372a116c5150b5d08ae35a815f0d420c7c2ca422989e63f6a085c55105dd0376085835f0cb6008406e408185120202113c54b14f605a2104c1df0fd9080616386f70cc507ee0a2876683d70ce487940dd8b3603720ecc0b915b5075e7f48004831317243a64035831200d20e7c5bf098d072e01e90d8835302ec4e741a389f2431a0cac2a521d906363008ade83170e6c84a40e18c0e03820c4c0cd17a1061e30087ba816302c40cf417d8176250a0b4c027211d057e3228be682a3009486e414f8c9e0cf2097c0b7210d049600f87b4823b1534873410b89e627a207dc5851ac103ce2e28bbc81c3191c5ed40df8b7e071412081c081ab1a842be869c81a702dc07640cf90f2100c1038ac110ae17ac83380b08183115c6eb405592ca0152058c19b06ce0d8c13185eb0c6102a600180a78b82256a052c3630b7e43ec57186b50b3637e201bcff706e23f7c83a80d9006e06a2037c5c30675)) (q (ReplayFast.packedGroup 6 0x3c0098d5e8bc718045eb425784ae178c37b80cf093e1d042e490b1099a072430283d519de004473d43d58eca004466e83d519d91d9673783d51cf11d0664c80111c551bde37b85c90c5242c432084cd03920e3430286890d5e33ba37bcc99001e35122f1c2570c02178c0678819093e1bdc2e480270c820a340a383a10b5e12dc4de840f0e821d7e34d8e108def0a4437b8c97002238a237bc60104ee0564215801118e6051c7d58405192910ae7028819019e051c7d58e211c4610ac5558e270dee1aa456c449f814e3eac24f45e38c02178c2e486292162190426681c9071a1a243aec6af185a005462b46af801e004468946898d121abc00a8c27037630aa357cc5103763152344c00f002234441ea8d0c8bc72f4c64b800f1a851566639800f1a5511f60078c4884af095c1d7c8530eb9095e12b83af0022004c726425784ee056423e8c1910a6322412b8c7688fb003c00880131a0e38647048257804e051a0acc1590592143c12b43d584ee0dda158cd991b4a36843448c32839b19243f3848d030607342318397179a11b434082b084fb36fc13d827c86f70dec2a4432b833a40ac0cf4101804a02e425f81010b6a0f541958b5a8203009405c84bf20c21a0c080828d14f2160c2f142a3833a11f40cf425b84f603340d082a30d5e20741d44183839a1332080c6831696009405c84bf051a096c0bf81010306041a28ac5fd0c023b5a24fc49f0ab214543fd844b096512ae2cf859909560e723aeccb90022393a2c4cce7002239d21f4c58907d11d5e27d817e8dff009c2e481c7038609ac0e4837686571bfc24285cd0ad504c6287813105921fbc80e832b16151d363db879f058e1d7a3a2c4bf01721f4c30b44ad890a12b22b6c4850ad91ce62e28bc48dcf19145f2449f89be127a115c5bf0455159e2e285668a2b169428a438387de161217dc3ef05f50a5e2e28296811715ec04541eb866e07aa0ecc1d9086d0626013818883c307842d140a981520e0a264c5c109911a1e2e486e68ab31704343453587ce0d9a192c3250a690c062e08300879f27e41e744638ab2118a06ec4f301b9068e2cc81a28e6f15cc84847338c9a43a203bc52d00ed1cbe1f78b8e89b70d4c26d46a387da0d9a113c5c9044d04861ab81208533193414c426d8b8a09b21dec607169108262e18208835318041de417d82fa06a22b4c5c71fcd151e2249064809b152c02643a78c0e24f2171c64905c62d1c25583a6893f437c2e081cd0d0e12dc24f41cd9f56073224fc3a5093e1fd2259c5c10d0e12cc3e483450b4d146671080111921122e0088e6e88df32c422fc0111c8d0c1e0a5813684b7009425f828d0a8e0aa42c1825a83c3169c41381e121ad0b8e05d82e285e316bc05d851908de155c09a42e38a32122a12ec50f2029096e40d86a2839b1a64377848d096e0bc4216412784ea187c80f877905c6120c12e825b060e15a40e681268197129406588d108be030c593441f883e1d9a36cc64f1016145c25f91110db11cb6302884e8e4f17142de471d9eae02e474f440d881a3aac57043a78b8212dc1d346f186a20a72039c6e900e61bc238dc6471fc51c6625084a31d6d1c063028cc68df70044718433b957201cc756416182c20cea36cc4850871185e3278025101612fc290847102fe41545678337217d0e4e3ab83930c2d1a163ef87828707170432790df074a1a1424684850d0e0e0c22887f48d5f3a9436c8f70887f17f4357440d8b7e2a5a0ebc64b0b8a19da0e9c64703ad064e327852b0c16001c4938193081a0fb423681d321190dfe2bd837f085d031e063864f007a195c37d843e8797413481884af09760f2a37ec86d0f1d195e2e28af48a4b1704600451b807a182c28d83d1032614941f5451b807a109414f83eb0a35060e19b8182849b21cc12680b289fb20143f0821b843637da206c64f07ce154c1f7852b09fa001c20644fd8a563dac41c84fd0afb15f4557445380be247a0a8c60b10c214942298423145600840a8899b07090afe1f88465057d0ade1c6875680af0adc02b83f10fae21b457542b7807a015c82187d715e20ada21fc52b0c1610fc56e8ae515d6166432b46fb8b6a14ac37d860b03262aec1bf842117851bee2558b6a86930d2429446578bca0cd418c86568df302e43664439817210e2375c2ab14f241c2199c2c70d1e0ccc7fa46e7804e437c2b346e39c2a00446424441803e110235fc01119051a2e252868a892b125426646b19e4a012478f43a78b5e0e9c2f446af8d5e4012115c4bd0c9a08ac0018dd28d5f11dc80b83668d4f2b0c33a469b802231fa31dc63b0c9a0a6435b86e28b13133425e864d15ce11c424285770a05159e26684bd0c9a0a341c48abd07160aac4048567103616222bbc57705551a5e24282aa8d23008405344c98d6a19143fb84c917650fa625e864d15ce2d4423883e90a0508ae25e822b15cd06360c683dd16311a3623b805c8d1309d413e4687954a40fc4e688128d0b0bc441944cd899a047233bc35120b517a601085e90711198e01284bf101602e4580465b81d6288c078465394ee2602321c395214919064ab83628c7f171c34e86a101aa2ca456282ef908a0bbc2ea45dd8b8e0a041a78b3b08f116a61d28b1e82c71f740b1457989420e542ee878282c7058c10dc5a904350bb62e3864d06ae) (ReplayFast.packedGroup 6 0xe2c01280b9097e17240e640a9809e02a420d817d0f4902a60be804f015211641f8842a815305f46e0817d0152379404d80c70d1e379a063c04f1b96031c67840a9809e05f411c851502fa013c0ac8239015237946d18bd31bcd08e626f843308b105f6027810f02fa137c22c838b07e20fbc219841904723b9c7938ef91d160d1c78f4239809e043c20d84df08b20fc420c83ef08660e2c11c82451d523ddc7988c130596124a122c77107823b6c6d785d284733f747a38f791826174a0ecc00f18bd075e29680430b3a07620e6d0610d062d2c52c83b508421d5a0d1c3370b2102a632684bd0b8a009c52c903d0f3a20ec55e81a30769013e02780a9169d04063e9852f067502a602780a90a4604047614183999a004472f40a98a4602a4122804f086e013c0548407009e02a42398523039a3cb42e48629216219040c18f5f03920e340dd8f62839b02a40e6804f04ee11cc80f82c7093d07360278523048a07340c180cf0b9234fc00a8e1c8153013c23e804f0a46193c054823917ae075a11cc3530bf21c9c7e441d7809e075c79686871ec9075e027864f04720d4c0eb905b0b923cea11ccb9d009e08e479d87c7136e188211cc04f0d0e3f22054c523015208e4088c0cf075102a6027864f06a602a41be857120b502a602785230cfe02a432781111e590df60278b9d02061c5c13b84110c3e0ae412c837d0ae3172479c437d8a46067c5ce864f0202013c1a985bd0f8e18843e9852f06fa12dc151906d1761148e027851790a632b413cc0111c8508e613d82790f2208e2263c0171add127e7e684051cbd11f637d8c9e88e7180c7e5444d9e96004c64f440784f6101a20dc4df08b20fc420c83ed20de106c14b90e106be11ca21bcccb002239721c5c45909be41bc05c838b0b6a202c2a284708717009405c838b16960f0c1bc44338f3a26f4210899a8833064c41c44079f96180c5dd4215842a1bfa1f4d0e30be10ac6301833282b3182c3278afa823b0e84263404f876e0d4c027864f02b2171425e82b1183202a42b3811d000616f45ad8ae70dca1a5a158c3b7009e05644db84bd0c9e043c05485670002000c57384710a42145c24285af07420fec870844d15ad0a860088c5e82b305642eb41118b9242c43208afb0efa044426681c9071a17e43c64159809e1d141508783009e05643a282a107d20edc05486051d322ad415843e98c9e009c57d81470bf21f1c3af42a185420ea61d48011002a30a21d4cd0f001e314a178c47d1a050a860ac804f05e20df40678615054200441db8b9d17ae324a1bec64f01760d7429787d3028e1214883837d098d0bc60278159076e02a432785c9004e19dc266828d2162190440c81db03ba0e8440485af220e12dc1cd8b77066a2cc432a86ec8543422473a82a11c0a18145dd42a1976e38920acc04f0c9e0d4c4298c1905860a840ac85c920b604c401380491f290a8605c87490c2d0566302875517ae105a098c419196d013e1db804f048a1e941db804f048a17143268663097a105c1d782c30c020a842c78159026209cc207903d0ea90a862e2864d0cc6105c05d843307821d52122c64d097a171486f811d048a0fa4001826d157a1bac1c542458b8a12f408e90df0c9a198c05d873315ce11c40008523090a0bc415583a121c216445d983370c7104b61a581f31ae5013e12283b702021e9412283b70202013a03cc213058e069a027c353048a009405c800d097e013c2e486290f3a292c53d84fb10fa187409680ec809f09143aa82a10e9201e47a78605009e3c1c1128f0480f309143aa82a10e92004c21b8c75080e32ac1d48078886f004c21b8605009d10de642822519050a863b38b7b0c020a8411285e285430a54137427d89060a8430f425d90a632240078d3c809f084c162873d03e209ac3cf85710e1e055c08a804f09fe103c21b4245848a097461980111b0509762f7824504ba181421580cf093e3a246e1827d187110ae60b8015001e30c212ec5ef048a0edc34480cf10322c7424f81cd0856172401390b10c820a340a381c9074216bc25b89bd081e1d7c12e83d5987200446c4425d84ba0f546f4442b8bde1a24067849f048a0a4461b8db91b6e36c46d9801104ee24cc21546898bde09143ca86af0d1233d400a8d888d1319041c690b10392172431484cd0dee180434446af8d5e310a3cacc37001e33ca2f7c2450f4914566dd80131871091655a8795048a0edc20b80cf093e073428a85ef18dd145606785150f4242c432081c9071a014c0dd8c6d002237fa3d0cc5d002237b23cac2450f071e0c008801518351e0e622800f19fd0ca662e800f1a31095e13785e2848b095c122825b9956004471f424584ae09143c18795019e127c7bb83290f22096a3cbc85319351e5612b82c28f07095c12042458c02095c1db82450586033c24f81cd02221df43c190b10c8207241c6878d8376329c0088e3a8f07321c3c0c0111c2d1df665480111c791de60088e348eeb326c0088e2c848b214c2f187750c5242c432081c9071a09143bc85c9099a06ec653800f1aa51de63578ca88eeb321c0078d3a8bc7326c0078d4684af095c1db85e30ee61dd40678c1117ad1dd63ba8d7917d2338a3bac0131af22fa47cc47738ed630bc00a8c588ed7003c0088d148bc7178c12b47678eca32dc00b8c2c8ecb))) (q (q (ReplayFast.packedGroup 6 0x1724837815907de41a41b18a7b093d0406829810087130fbc3d942b783920ada198c0070fae0fc437e83d284631724003860b20de2ebc21084f5066225d20acd06f004e1724027860b201205641d2876f0dde0e24325838b0461127e2a3910c8933013c019416b82d604ca24acac90995124e0088e36815702ac5a94483802239620a8c51d0f7a054223dc6051f9111763028f6081a318147bf40058c0e191c002870301a22b0a09fc4a30b621d643ef813e88b3330c0088e5481f31cbc07c9044827f11dc6fd908c80b3001c1658059027e044a226ca7d216a016221ec4a1094634a2213c01119a910961ca8612883f03dc4b7441b8e22322a1f4c3e90be5101e2548c8a87bf180c7cf43c18b42169424b43b584ce19ea1d5c28304320c9a1cec59b0b4a133c8884231846213bc3ea428d81720a321c2d1090c160afc0c9424b82720d9a02ac0270b9201541258a70804b00941c24081851202021cbc5510a650e168378699070a1bba1c5c375157e089c8344389a0de1dbc1c2c53b0b522c8c1ba84b285530fec1d5426386ae02e415440818b8e008c04080f104c6404a1bec42f06f716642bd85830ad50d1e3f780c90da508ce1d685bf0d7608ca0c3c18708ee10f219dc6450d6e1a9a10ac10104290cce2e1907e860342e41f542e386ae0a72155c355055301047fe429580464002146c5c70c9a008c14484c10ac106c600f81b085170fbc304864f10f615b42cd84ac84f72194558426f817614b47b5424588fe288211cc42513b508ae0038381215907a61f787e68063121401841e5807610045f6417d88ba0a244e041598002029a048c47f012104be00a8d34824f0d4c2e2873a81bb084c0d3409184be1982047c79f102d01be38b8b3e809f01bc05c84bf009e00840478423043e15041c285b501ba11c2047c159025e188403780b9009e00841a9810903ca04bc226804f004201bc05c8733025e02440be808f06a63fec12e8473024e131c7c0412784ea049c81a412f809e01bc05c812f1d9209bc1db804f004201bc05c835302b208ac0f2c1e503d20032115c775025f056409741e980de12fc02780870b9a121484541e580de02e425f804f00420d4c07682a90aba144430e412f825e013c010806f01721ccc1a98ffb0c0a079414a8f2483cb1d743028bde8347003c6aa412f90a605f4027802100de02e425f8353025e3c44360800d03463cc43029027203a27447768e051dd207861638b92834701bc25f804f004217244de828d010e0aa2097c3b701223cd2047c17d00de02e425f804f0042192404784710e6e140c0b59054812301bc25f804f004226f40978b23104a0244154412f80de02e425f804f004217244de879d1496109c2cf8a7b09f604bc39a417d809e01bc05c84bf0c9e11c436c802102f9026e27c81e5034501be02780210136171425e8389178219340f0806f176608ac0f2c6bd0bda2f82037c09b097a013c01080f303c20e742558733000e171455e8bc10c9a11ec2a48bc30aae0f7c03781e5033a07a4179819a83d3067403280690156080c5b785ac83cb17141c4873903ca17b4145871f20a1078602780210136171425e8389178203cc32681e1176613e40d184cd1495078632685c506a6013c01085bd097a0e242b38a4b14f613e4318846c83470aac0d1863883a3004472b417d86a63fec60c4151829604ea093c2c9093d02a664680111c39026e04d85d681430b1c1628e908137026c0548eda8137054404d80a10b8209d4054812702fa301c76c84051bf9049e0a881e90153054404d80a10152075c5eb40a982a2026c050847b173a2f5a050c04f004212ac2e084230a4a087c41b85b9096e135204dc04f004206c4054809b03c2028409381d71e623aa47b78f7704f6120c0e88ca4824f026c0f080a1009e00847bb8f611c72012400a8f73019e354204dc04f004206c40a881e10152028409381d701363b6c7ee82730d1d026e04d8244824f07840a880a1015208e40938f2513a23f22093c0a101361b241718621175a3c6c0938f2285c70b146b981f3069604445ce4239891a1334846839707420dea050c04f00420104211906f09be150c26b80a082a3013c01081b103c202a47a28ee701360b14171804f02a2308c79c41e1858602a4027802103c23a6476d81b103d309d4745868f058a3b7481a81e9180d085632787d30a5e0d7430384990e1201ca0f0c0a9009e00840d881e11e4a3d141628273203e1a3c3028fdd03d23f220f0c09b042a1a3c11c824503c2304c00b8d791af908e60f482390026005c63f82c5206a18145ce8d791ad5049e3028126842b08540f482e38d1e3d1a122c68f206a0b1479342399efe274478142159dce3ce41628c228143147c05041e9809e0104211852b17e9073612589508153043c05485d7021e08e42e481cd173a09140eb41cd821e013c01081b10b92133411c81cd0c423efc7e48fc7058a08520e6c5890b92013c01081cd05c61724027845b0752004476481e918050b8e1998ce8839b172402780210c9e19dc0e642458c9e19da0f0c68f1f3d075e3028472839b0124738801119bd05f605d804f00420b8a0acc6c1009d031e010841e815317240278021051a12540f083a5060217a42218230809f013c0be80a90172009439980c7097e20e46f28db50bea3702063c04f03ae) (ReplayFast.packedGroup 6 0x9261328267007a0ce40fe854304922d4c033852d01760a64180451b8c8a00f402b83f120861e3c2c984910ce20ecc14f83150a4a02b45f985e30119144629582990a35121e32286b7090e19d225fc00f1a91103600c8cb286570054613431b8c6e1c34107431586362cea0afc31502bd0916322819f048a0caa1dfc40d03350c5625c849483c7211c53a8543033e078c42d41cd8c0e1c0c83f8ac1040e0734315415382a6105a0e7c287039d0aae20a87e10fe61d1c57f83be84f702e418a42458d722bf211fc5711e3907860078c5083330acc0cc413988fa04e403f83a88273214c12281e1075204e423e8863047e00f45eb87c70b520fc482182c10a22092a122c47d03c204e4122886306aa2f5c3e380c5002616b2122c1e1075204e423e8863047e0d545eb86d10f8e03147fb827b0d0908fe5eb87c7018a08fc6c580771b0908fe1f282631be1078671c813980320ea423e81e10a7e2d9c122847d03c204e41d4853f17ae03143e3823f1b8a366c3a48da8847f07842c5813883c311f409c83a9048a08fc31c84bf204e0aac80e81e08c7300f41f890430582092c60985118c7216842ab8ab110e601b45eb87c706aa108c288424588fa04e41d482450a7e2d9c0628dcb0b1711f41d4853f16ce0e963e38bd71d6a1f2c78142ab818a2f5c2c582aa848b304c11f8139075211f436890271fee407413d83a503c307847cd82451f3d09ee01e83f10f1e0b041c6863904f508fe23e81390752116c11f89970a7e2d9c2c5cbd70f8e2e6211fc139075208fc23e454584c60f9475a423f9826004411f43e58a8a410a11fc7c7021e01dc63f413980323d3c23e823f0b160f9409c8f5887cb08fc23e803d07e2162c16086391562103c3c7838d16ba0f922c5c23f1e9e11f48218b5d0a8a162a344c2a90499162e0628dc08a8b121403b84d907e20a7c5588545015a162a309c3570172129e00e8ffa88fb11f4253851688fb0ea40678b9d08fa129c309447d894e11f45ce83510f8e188414e8bd70d0f37d40088c6488fb129c23e40dd8b1e03743d244a7894e043a2d4ce091be21d2472044a78bae2ad42d48c3f0022129a2d4c3510c0a1f1c5eb85a90022384414e8dfc8d0b37c4704829d1b150aee163860505751a0e00a8e388cff120c66346638022390213cc85304f1198638f89b28acf161c2b342b5833e067419582b515f91956008865487ef2b4408384f706cd028e541907d211901fe1fb807f14ba2b0410386091d92028c6eb40b187de03e41b38f2b016119560078d088c730f14340824b84960d8a26dc8dd168904e601e904320de136c02b83f10f1e04e410f8bf685573ac41558dc68c631434310462982de024a309c613018a00446c6461d8022331a30bccbb00223942309c0c51875183e61e86cd18cd090e0cf82430339180615182f50be917f634085328bf715bc0ea83668beb282450583668be70fe453b80b08bdf004472d45ed8bda00542f745ed8bda3442097c12f1c2115762ae90b88bdf003c62a45ed802230aa2f4cda3095237922f1c11b013102ae01c8a7501560d3a2ecc85307bd17366058603002a35f22d6cc45188e0a7461845a998d60a7463f459d8c061d322c3c011001e342a20cc193210210622a8c4450b0d1066327828b032610640a745118aa23c3209dc4d9008614b428882f31ff2141c09d44a7956a364a122c5fb0ec609120f0cf9703c23e621d2cf8b1f0e0784722421d88460a5c25340978042108c54f809706420872052c3a5014916461ff849106cd161e323848d21021f9c84680b9032607542278ab7081626d4294859f0cea183c26945858de603ec09b457d9a6a349c14e8cfa8aef34cc692829d19f115c66ef829d1da114e62cc84ed0a7214a22b6c60907de0b0218ac4c10629159e6128015189d15863018f52872f13044888a7f0d3d04f618d80ee82670c9c09e81330e460e5a2aec5990ae615da03cceb900f2366a2a0c60317d501fe2a083f705d2176403f8a5c8aa3373c14e8ebc8a8f182c38d43f382061e440d086d5153a0fca2a1ca75033515062ec8a5d14c62b9216cc26b04f901be03782d88a7f00f4298453b9aca003c65e45318c16429a292c03907f64322096c2c50259148e2fe865e82c737940b18dd88a3f327c0078d4a81bb0b1406e451d86e20dbc24d840f0b0d138607c89f90682138228ac0f30042171413680c70b5d14460cf819d0546090c09d4503858e2e4227dd011100611d41ee8a1a89f30b1c0fa44f589421c92279c8dd0c7113be0cf819d03e61b6a259c0230965054619f815089bf013c3ea43ab82ea0eaa0b5c0b702d50e76027839c83cb16840f2433b8b320cea198c6071bc1032e13b80ca852f41bc14b42bf857e0cc226cc4890d450f3e2798546869341a41f783830fea0f3c07c83411e2d061e3008186845b07a41ab8649091a0d242de85350d4608b429f84f9103d13562d884a90d09133e61e84cd8022363a07cd04508aa03e20c3c415030d131e7e48ae91f7512fe30185ff1f3112f625184a11d8912b620a87508833122429584190afa12b2080c357020103861aa8531049e414c07044b78c0633a2126c24d124621ca02bc5b300ad12ce56282890cb512ae246904280ef0fc429680771032136455843e186a618241f79069208a0f842c2449f804604620acc607004e)) (q (ReplayFast.packedGroup 6 0x5cc3c7838d0a3a1f6c7f982d502c500de045807902720ea400c847d034201f47be847d06aa04e400c80370c1601e404581a1075201f4019803d015a03342538f9d04ea01bc0968b98815b068409c847d0752006403e8847007a0a4426880ff015a01bc7228caf06363ac2056cf89196e393475b871904e6107a01bc0790116068409c847d0752006403e80331efa11f41aa8037053a3e745ef8f02806f32cc7ce8eb504ea083c254870d006e322c3d890851c9d01f642381e3007a072c1f890430f1e164c1548491159e2b0c14f823902f62ac485582db15ae08a403e813d061901f614880bd064e01f4174408b80f204e423e8019075201fc1df8355022e182c37381970b7e191401981e3067200f405680670f7e0b9404586f5050e387c60640ad827211f400c83a900fe0efc1aa81170c161b9c0cb81e30d6a19142df831500660cd401e80ad1ae609ac350869d064a022c25a830d17fe10741d8408b827211f400c83a900fe0efc1aa81170c161b9c0cb8d7304e63ad203cc3a908fa04e42558f7d00f2006409c847d075212ac324803303c600f41aa81a1011608bc04b860b213214ac55d8bf506fe10bc82587210de61ba415c86730609025e0d382c71f42174c6e6408b827211f41d484ab19661514107870d1f3a18dc7244079803204e423e83a9095600cc03f83bf01161b9c13d8197012e35cc1398078812f11f41d48d7304e61512019c47d075201fc5ae8097018a042c01982c302720ea400c81e3067211f401e83f120861e3c2c982a90922093423b838d0b5e02cc4ed90a1081e07cc1b787db1fe60b546e187cd1b79042e0628139075200640f1833508fa042c7a48f570396410c2c982a9092202b47ad84770b5e07cc22682391de1042e7a783a908fa410c3c78477071a1df43e6876881e7004465040c582720ea400c847d00fe0d5408b83bf0c161b9c0cb80c5075211f41618067807a0fc43c780c100cd031609c847d00320ea403f83bf06aa045c30586e7032e078c19a82c3015b00f41f890430b260aa42488069053e2b0c4ed8fac812f11f41d4813909563d3a046c08d0a7e2d9a046c07f1825006623e83a900fe0234056801908fa0d540468123012e1b445eb81030f8e031409040ad811a11f41d4807f015a17fc11f853f1f1902b604680ad0246025c1d4847d027203cc10e8dc90ba63e42079c08d0246025c23e83a9007a042c08d860b0a7e03ca08dc123023613bc109825903560234091809700a23f6208dc08d015a3772085c08d015a048c04b83a908fa04e4255810b1b923e441128f92811b214c23e808d075201fc08d85f914ce2d9a08dc08d023611f41d4853f034202b41178123034e0b142c7874907e5046e04683a9024611f40568139034208741178153034e1d241e3408d812e11f41aa813903420914046410b88fa025c0d08355048a04e2046c47d075201fc609808d015a025c09180c504fa09d40098c42811b11f41d4803d011a17e485383de811b02b404b8249024611f409c83a9007a01fc0d0812904220fc43c7859305820ecc2dc859b028a2fcc22b836b056a1594046815b032e0994085811b0a860b64193424988fa0ea409c84ab10a6084623e83a900fe304c05681a1045e173c65940ad88fa0ea4056821110a6008426b846e8423025c23e83550272068410882458c16172c84c40198bfe0064734421188fa0ea403f80ad042208fe2ff86031fad084609180ad012e11f41aa806d17ae1b4408187c702433f7c38b8211047d03ce7bd8f8300de3e42056c12308fa0ea403f80ad10a6008426b8b6701e502b604b847d06aa04e40d085cb196a214c056847d075201fc60980f3024502b6090847d075201fc09c8c13024601b401e90430f1e164c24883b3053e14940568bf31562046c08f84ff013208341d4847d208611dc5eb90050b9e183a090c097075204e40d086130b9604842fc8123012e2f5c3688edb1fbe434c63541538b16048e16183a908fa04e4091821d08fa04e41d4904308ee12ac04b807f16ba3ddc7b487a31eb1048e1d4847d0272410c2488593053e2ac427f84ab08ee01fc5ae90051ed1022e288808a81e70e9423e409788fa0ea4079847d075201fc09c809710c638e40d0824504b2219c73b40f38a7e043a06ec21d0585025e09c847d0752048c0d080970cae0d5477585f901e604e423e83a9043a03741d7874902a5087601e83f120861e3c169906f09220de456189db049903ce09c847d06aa3bac2fc8011018a30e204bc5c5007a108c01080f3043a087c1c384b11b0e0fac04b80668247048c00885708117182c322803d062214ac493829915762fd41fa808b0a9241c437983970dd1048e00882490a361ca4206813903420ea423e807f048a099412c803d06aa0fc43c78593076605145f984571562019c0ad84ff023629d408f812300520a1c130849b075211f4821847707e233443e79039058e3302124c13903420ea423e807f048a09941338249069e0c04260451b8022146c2b8c01908fa0ea429f8cb2853314ac14c451b827211f41d481a100fe09142b8851b002210322c5cbd71d69146e13282670f1e164c28d83b314ea02ac056836a8ae30ea430984c180220ea409c81a108fa01fc122825918261ca45eb886718e10e5e383866d20ae1a7a180c91109820a1c1cb83251f89) (ReplayFast.packedGroup 6 0x1b4204bc0170f45022600b865e80f7033c2154079802e20a203bc0170b6101be42e8d94809b09dc3a940318a5a010c05d9081157e01dc09d40258172193c1ab908116b6003424480310b3601bc0a383fb06c6115c03c820300f602e43278b5b091200c41fd83632102033c0598147033a386c1ed89f1004a16cc026807280f709a419b808880f3067c50385ba80df02e43278b5b091200c42cd9081008a1f4c297806f033e141c5038ff9026e09a407d82f70dd901be037860720da02cc17985e504861bb2037c073031e0bf40ff80ff0b0a1ef409581391f9d009605c80790fc5005e3028017018a1bec00b8013004a03140684025818a01bc027802500f63eea012c0c5004a301a03dc06f012e0384062812100f63afc00b80a70bdd038603780c5024201ec093847a814f01bc04b8641071a42c40e48027014e031400b8277094a10d41c98e56818b025c090806f00f601fc0ac8c1880f7025c03785c9024211cc08b83df216240ec2f5866680df01ec0eb812100f6025c012801701c2040403783331f7e2db422e847b072a2bdc603406f80f60314037410180f60964090885702b5038603d80970242414c1a8851681b706740cf8205072101be037807b80f6025c070812100fe04f40808017004a0104090807f01b6003c68f40db9e1a005c090807f097e005c090835520a601fc16281071f6a10443d89075001e0cbc06d4107824201fc09080170026003c6b1828b1aad040600b812106aa414c03f800f183235ec1f7841915d235c2070c12100fe173203dc0e100f601ba070c07b012e009409085f906a203840eb83330c9e1f4c829852f06ba040422184eb00e6134c385859b0afe033c0aa83b3026e0d8c3138506818b031409040e1824201ec062c0c50806056a062c09702420d441b18367071a11dc0629053098e2db2062c0251bd631043ec8c0880f70484021856d012e031403d812100fe180c5bd407b86aa048400b8311049e2dcc070840f20a6041c009807b001e356203dc017004a003c5be87651aba09dc03d4107802e045c33140c5824203145b98256818b005c0098560812f025c0bd406f84f2005a012c025021d00c605c8439095e00c2012c121004a04a400b40378272041a012c1210bf20d540a880370002001c020806f07de0d9c8168363004a05ac1d9810d0706177c2de837d079a11a4062410d82a201bc090803707de0d9c1b1816b000e00042fc8ac306f611ac086416b82420fbc2fc85a10b361154224838303d214da012c12100de0fbc01b836306ce001c00081510bf241bc012837506920f3c561810d85ae0f32037c16b006f0544090806f1bc600dc2ec406f8332054408681210bf20da408b83df07de158c037844b0b4214d417d848d00a106660a880170332004c1ef4199833204820d3c3ad09c106661318380832303ac07a8191055e06620b1c70b04d10546090816302a20a2c0b5c03d1831058e0a8803d012e3064090835520a600f400b83ef02b240ec1b3838d08ee003c6b88d650f9a35ea04bc151007a025a0a8c12100fe05420a9c2210cb60cdc19090b682a304f4090410d834e04840d5810d040e056a086c153021a05448778023016e0d3c141816d216e3f3a0a8c1a702a6008c0b18121016e17e41a081510e160b3c315862f08a202dc006819f06a20bd40b584088357075c0d3c0b7052a054e0b1817b024201fc0a9417b8242025c0678017002603420b5c16b0f7d04a6067812882df0e9c1fc800482c700ec021815b802e04a60078ec6821b04340ee8128821b043401d80978032025c00b4139855e0acc0ce410d82720774156815b0c0a005c0908857003204320adc12102720ab442b81dd02a700642b6825c827b15b460c4139802e00640908ac10252025a096c2a5170504a61a28337004609fc0e281bf0b6e1b5a091c53f0831048600b801110c5046e3e1838f0a85045e0098016821b003c69f410b87de12141b040178032005c2ff8cde802f324c3808355096e414c00b83ef05160d9c0ac903b08ee0e346738cd10f9a32f200bc70100fe30a400b8cb281ff2a341418a768063193c018847081bb1f0c53b819b033e099c1c840c5892e40a434083cc81671e24415819e815b167428484fa814b02940678c1f002a3122052c0cf012f0044178408d90620672045c53f065101e6290817e80df0f4c53083d080a32d041e94037a0de0d245548ac320d100ce2848630804321fc0834019827211f41d4807f003200cc2a38c1310a604e423e83a90066008410e80510032151c01b806e8043022c028807904ea00cc23e80190b82087c24d83a90d2204e483988530042108c0f18f9f058e2c140d38f03041a05bc185408b806600643488853009e3e1203cc033003211f41d488530d2204e401b813080a311f401981390752037400c80330d220b0a01bc5c1009e078c19c803d00fe191435a83bf062a195c052905f0dce13240cb80370f7e0b9437a8557073100de02780211d9202740b780bc8067214c23e83a900fe02340198079011600dc02881a1045e0434098406f834208bc04b405182720ea400c81e3067211f401e81cb07e2410c154849101661a2485081f300de014413a8fe11b9d01467dc80511ba101be1d4813908fa00f41f880192086124434481e306720aa405990a103e62b0c4ed85810a4e)))) (q (q (q (ReplayFast.packedGroup 6 0x34e067815f02de0e241a890530c8e08b40698023045205bc0d4815d00f5034e0b7835120a6033c1c481a900f6057c32385b5045a43e40ee81db0f7a09941eb83f907fe252c0708335039617d409b8009145213dc069800f03d2069c21e858684cb057c0b7864706d208e20d4c16f06d2057c2da8647019e007c0928a5921f206a411cc3670782153a0d4c01f129628940d480e0845b033c1a88109045a09f403d829d0eb608e46698ca919d6099463742398ace339411c826f18bd08e611c8bf1012231a213ec23302ba0224661423382ba332a116c1df13ae06742fb8259071a339c6528af718d505be0b7822d14b2009c65e422d82de0d44829822d046602dc011800d197a03ee02a80fa8467033c119826f04ca334c6278277042509be6508ca9189611fc09d42658eba08e610884a504ee1e1c628423398c631a463780b380f21b0c059422d82de057c2da8647019e32fc0138641216201541d183a1045905be0af85b5019e05bc013864121620e8c1d085eb045b07740ed800901c21ef419a81cb0bea04da114c00f03d335b46b48d6f1a9634841088d6683970cd418e9012835300fc10c862882df033c32a415f86a2414c303903703520b440b7833515f6033c1c485f502be16141eb84ff0396079e7e48fbb01123e920ebc59907660d620d4c35120a6037433b8607206e036c3a589f7140e033c19f85f503520ae40f9827c8353181c0af85850c4e2cf20afc24b06ce152c3f4414f8946075a04fca390be1017e02f85b3051a193c0cc901d0752382c0d8801f14b200d440c80391c36096426d8a8f04a621ac0a7826b00ca1a8406a809f0ba9053e01c888106da018a02fc1b1003e017a055c35114d6057430a801f0362175c02fc21d0d6100d60278fab091a017c364814f03261f9c1eb8035003242048468a31017613b416d80ab0152385c76f82cb0352143c1a38aee806b1f9c1eb8193029e126c02f8649091a3eac02780192102423405c80bb071a13b422780ab076602a4889815f006a3b8a0afc50f02bd064e3f3805f0d9209bc25581e9029e19242468fab009e207c2768481097202ac00c84630cf6139412c819b03e6156411c8240829f017c364848d0a520d9c14f814e82bf06a411487ee829f3c4405d881f00be1b2424683670a52153429c8fab009e006405580a9091a0d9c1eb852909fe11d4808801900be167479840959d820e54632405fa10202542468fab009e42343f3805f0157113c52c83b280bf123484680bb0156017c2cf85388157025402f8649091a3eac0f484d9045a42343f3844f078a11b427685af0972118c52c8bcc812b00643a0805f80320aa43f383d700be185404a81ab009e017c04a86110c2a11147d5804f015606ac7d880491f69025604a867e815712347d5804f06a229ac52c863a812b12340a784ab0325017e2eb8385055a1be43f383d7091a42341c68fab02be017c52c804f0c920d7422780ab066e40641d984ed209613fc3e082190b3210a404e8157012a19e412c875f03ce2bdc11980491d8508ce2228ed283cf1c4c7e44095891a0d740278f0d009e1264389861680bf0ab40af8fab091a42343f3844f0df21f0402781e7075a12542a4857f0af6025402f819f04b21844846838d1d323cc457b8f44806b3b7c73e80351c0a106c63941e7870a1234156908d0fce113c027864906ba057c05586f90f823eac0f340aba11a078c1d980ab1e7d057e246908d0fce113c37c8385088a0d743e086491f56013c157815f0766079c24380ab91ba1c1c33c82650155057e246908d0fce113c119815e83cf0ce419b844f0766079c2cc819b0852114a157ce0b02350ab6027855085530e3440f429f878a08b2114c2c9045101961fd89dd00c904f609e82548533165c2a58134852b167c2cc85330269002634080088523404403b428b82ba20d2143c7430205005e00b832c8123005c048427d802e406a13dc017084909e600b883e84eb005c321415d802e0572139c0171655098e00b851284c3005c5da4257802e20820b0c01702c1093e00b84468493005c1bb4245802e0f6205fc017017d090e00b86b28377005c0dd423f802e3fd211cc0171fd908be00b883c8453005c36e4225802e1e4a10fc01717a9087600b87c68427005c2024211802e2ee2107c01710bd07c600b861e83df005c80a41ed802e1d820ebc0170eb1072e00b900c8357005c1dd41a7802e1f420d2c0170695066600b9026831f005c7f7417b802e1dea0b9c017204505ae00b86de82d3005c0f7415b802e07b20aac017203d054600b81f0821707a430483ef09b20104232905d05f616bc0d3810a811b11dc846838d04b21964046413f802e04fa0a3c3310c7a001209ec0172049040e00b81028277005c42441398b4a169c4c9412b802e1352094ca4b0606137a093c9130a7a1e72090cb2d004e1724537842d0b321784525410da162009c2e48ebf009e0d4c32080cf01ba16440fd83e107460f6c19a8b310b5e17d408b8101008a003408680bc822f10c40b4410d82f2131414180ee820f005c0d240f5804603d4078816d02720fdc06d407b80f61e92080c173026d03ee00390b103ba19041d083a3004e17241ed89f114ee16541ff839f06f616ba070c1dd0c0e0e4453b82e081a327ac546834e818b005c2ed40b38c820adc85840a7802e) (ReplayFast.packedGroup 6 0x8047748491011e1a240f181cf00f9023e1f8808f0115039e1638021011602dc00c81f51a550326010808b016e006405f88531dc238140038531042902fe10e80598032008404580b70172104c76f8e1704563cbc0b58f330a1a016423b9043028234ea02cc2cb0a1a118468e87ff1a761ddc7f983f100b1025e00a8d3a80c7008400c806301520196010808b016e006476f872d0825018e00c80210152301400c885300420b14285822f04f2087c3878e19173e1182010c0630f0a008400185c904c2018c138402180c600845e7821d0e39018e01080630a76028404580b900ca00840508e531eb209e47d240638142022c00180070b92190485881fb07460f6c0ee81db009602fc2e480a1011629a403180c88097012c0ab4083812e31f2025c10300960902031ce1b0006001c2e4864121622f741d1839105ea01a4031840101060e7a064c08b1c36046c0508007158a03242e490b108f20e440cb80e705ea1e6c034840111fd032601080a1011602e40018a5900ca03243968fa91f463d5472880911f4d0326010808b0006296405b8df31e163bc473080911e1d02fe1cd8283039603bc26285af17f21eb2032c0070a62019204bcca303123312010c08b01720284010809706d201941d4408f816e02e4003836306ce2fcc26e4021812e022c05b80210dc6023c04580b70172008431080a1015a059c63d408f811602dc04b80b90042188405f80a1069a3bfc5c48b6517fa083c0c3843f16fe369c5c08e0b01b9008604b802104b6008404580b9011e03cc5d1408f804202fc050808b019232a464f8ac50b56083404740c9811602e405b809700420d340508011048238c4067843f1c6d008605f808b012e028416281150b3a087c083870f03ba05cc13c85410a1a008408980c91cb905ce04580b90142025c08a81670576330a0b3c01105762e5a08ac0b9022a109c733411584f2060a05fc115043a025c08a81671ece02fc5d34167814213d404580b9043a3da208ac08b017202dc0508115019e059c698800f18f5059e08a808b016e188404b80a11df2033c05b80ad1a72003c6424115811602dc31080b9012e028408a8b811e2602b47904115811602dc31080970172045477a82bb1e31045604580b70c42148c0504097822a0284003808b012e02dc310853102af022c05b815717e2005460e41578022003c5bc4115843a055a04bc08b012e02e40b380b919a1025e08a80a1011602dc04b872d0d7e2fea04bc0a1011612840b980970f1505ce05b869b16bd055e050808b017202dc0ab817318ea1cb4650417382ae05ac64f409787ba025a0b5c0a1000e14c41204157822a055c0b580110142022471e416b8142022c05c800717463d7429880151709055e0ab800314b2028408a87791eee0e5429187cd0022090423b90931c6d055e0088ba2822b022c05c81151ed2042408a8ca50b8e2bd408a800b20a61bec249850b087e028208ac21d0213022c05b8c7f011600445af40a18586022c05b81030b1e012e3a1871702f500865628289041a0084365881680431434025816b022a126c38a8157004203ba045c4171d52022c08480bb003200d4027845b03f208743108e7d046e2e1c5e7817302ba028430a805f0155076663880111c05064e85881db03ba19041d0810b03b2064c05e87bd04c60a0434987070dd9098e2e3864b08f2088419186ed0d4a1c1403a4109817a04245b0823b802231aa0ecd0b10c96382c28a83910e0a12441da41938c96177408fc26706b5045e2c1857f1379042e32083a107461a0408b408b882e042c11d808b08b6064c0ec811f17522be411b411f8476022c22d8ea91dba2f2c08f878483b33b5c7538b8b172a047c76a408b882e022c75e82d30f05022e20b823b03b20da4032808b04c634a40448d2284c7011c3c1423b882e182c15f878283b300643d0408b882e042c04584170176064c091845b03b2028410e8b8702e608da0ecc2a11745047e16481728117006420b800b023e182c535808a823f006420b811f0b8e015c7498e9b1d2e13e468c411f83b2006420b8e990136349c032c003000e0fc43c7854f00ca2fcc224811f1561076600c81d904763a6c27c8e96847708ec0ec409b8006001c8378641052e44041b2842106ce0b0456185b9013620ea11dc0030562003c638410b8456048c003822b021642b2116cea3009e3a7a114c1bb0af20e343208e8283f3033c3c14141828207e411d4215802a34aa0f4c1f303d10816285826283ff00643aa41358eba0904139878281a704fc62f4073803207fc0698073183103860ed874e81a7081c560885701a626fc50381db026a09a419a894b01c104d656081db040e26fc09a41ff80e61d520f4c18f041a06c67f9815a835309ac0f84131826206a45d08e4a835302441088df082df007c0ce8221066e09a20afc64b0b8e0a14330414780e60d5c8298214826b252c1de40d39ce6181c42b862f140e058a002c00507f2051a039c0a501a60d7424287d30a5e02ec3278035009e0d443039053066606c406780730e160bf42c2850705a207fc31380db069e0e441108363054a06fc1d980010046166c09a40d381a6029600c80a481eb02dc07a40d386a2414c067815f0c8e06a40698a59137e077c4eb82bd000208140ce85f702de0d9c312866482df0d7c7f882990495)) (q (ReplayFast.packedGroup 6 0x214c08383a9008e00a401584a904ee052c0538ff720ea0dc406c802d0536030c273801b0eda03f2015c0b710a60d5c08383a9015200ac65b8c43028e08ca015c0b706ae041c1d480a90022054c1c68395005a00ac0178e6d03be02bc4c9810511c9054e05b885306ae041c1d480a91c9a051c72e86c71b2d05363d4801503c1052e1398028828f00f401883f109b20d8c126845708922b5c558405f806a0bb402f4107809e07da05cc04f0611022e10b8219069d017e04589be809b12a402640298052017c34340ab802237d2014c853017202ac027802901061e0a05cc0b9020e048c0ec41079d7203bc5be40b9882e0b1c0a580ab0062167408387df03b61e0c01e83f10f1e050c5328ad6815702b4055801918ba3a5400783e51a3102ae00c82cc8153007c05c405f90a6052c02f801918ba3a5415d821d0e8239f400880a880bf105c0a6805f0b66052c10e80ab028e3a2a02fc64f02960d5c33b85bd00be057430a414d857607620a5c04f0a0902a618880a905161bc46f6407185d60a9a025c6750cfa16d4025405d9b3a367c10d8da48067118402e803300e2004467740918cea118c1b3406f80de37646f28dc11bba02446c9414984fe0a0c1a7414186a2003209dcea1193e3d7c7b2812b1ea904e652381ef0ba2091c77f408b8116077c2e183e91d5604e41dc408b811628e475589928007000c3ad413380060a52096c003025904c6001837a81c7000c071412980060642090c00302a5047600182aa822b000c099411380061572085c0030965020600180808213000c2204101800605fa079c0030ad503c600190e481df000c4cb40ed800607aa075c00313e1035e00190bc8193000c86d40c580062d6a05ec0031f9d02ee00190008173000c7fd40ad80062ab2050c0031071027e001877e8137000c0784097800603b2047c00301d50036001800c811707742e1809e8107000c174407d866e057a034c07303a5016619b81ca80a3169419d4021803202a2005d04307e22c8402840038032000c712801900061272003c4212041000e04785c90116000c01080cd00b201a43e2833500fa002c003838b05a61cfc056819e80fb016404184370042033403e845b0016023c00185c900b201a43e2833508f20c4c18e810b017a04dc2fa826b0bae028423b836700c2024e032819e8107008403e85d70136032c047800b0c820e8c1d08003004203342e4805900d21f1419a847906260c74085807d08b602f409b85f5029216bc2af809b0106033c73840838106008403e84a5011e002c320838d000603342e4805900d21f1417f847904d6022c0e485d7087e07b405d81f10332031428087310d561ab416f86cf0c6a18cc06b83428017175c04b807d00b2023c064806908f209ac005845b0b92022c0ee81270006008406687c5066a04a42cf8a7b0b4a0c740038093201602e403280e790ae43fc33e909909d102b623c826b01590326047806908f209ac2eb8065011e01a403e845b004203342e4800300b2025c09485a50242022c0ee8a7b0b3e1f1419a8127017219f486784e910ae306205cc05900fa020c2eb88530042033409840ad84b207c42eb406980d2008412c85d704e6026e02c858880d307a40cf4059821e01f422d808f00b2026c05685c90042033400186410e5609b41d0864b00c6022c0ee81db0bba025c0af80bd029601a41d440ad815a120c06480111ced02b6663807d0bae02b4674409b8136023a041c09710a602e404180ef196233140738cda81df020c05c808f012e214c0778f911f820b4c0078d7481df025c429845f0106025c0e880e7811e039c04dc5c90462026a041c3b701ce023c2e4808b03ba02e404b807d0bae214c22d800301de32c466d80830c8202b402c826d07423374395815f18a2192c1c8806302960cac0738069811e172404581dd000e29d4200806881df02e404b80ef002239b2077c09710a6117c047807d0bae039c00780ef0b92022c0ed81dd012e116c00180070c8202b402c826d023a1cac0088e6f0c96057c03185dd14ea10040a6806881df025c3d340e78032025c28c40b98032025c28c80e7012e02e4077848b01ce02e4077809703a2023c01085d704ee01f4252809710a608c48678f8f0f0e391a077c08f012e214c6588cdd0462331205cc08f01ce025c03e8003076e02e466e8083009201cc66b40b981ce0044010809700fa116c06680031cde012405c8e6881cf175c0108277210a1ec483a80210bae09dc03e84a5012e39ac6458cd8811f023c0fb40c9831a01f205fc0191e6d02ee2eb8257004102e603980bc811f023c03e802100ee1f7c5aa80bb072a02e205dc853196502e604b843b012e214c22f4097812e02de00c8854814301f409d8020812f000c52c408f804204fc03ec5d7043a01f2045c00321ed01f60b8807d01761a6a03ecc03043a175a032c25903e1018e03a831680b3172401080cd0016039405e8059032618342e4809a80b319041d083a30216164406e85af019e0cd459885f50201012e0cb81c50372070a010c019011602e40258021191e00445cd404b8032016405080210096385c03180a905a6025a031c0650097006402c80a10042012c16980a904f2042202cc0630032214c010808b016e02e40038059017e3b84702822b1dca032477680e720860fc43c7847717e6) (ReplayFast.packedGroup 6 0x1c279806b007e175c0ed864107420e8c02780410b9209ac140807f0cae192c022806300120c1a03fc0270b920ac410e81f11e4e09641518082800f00bc85881ad00d600fc2eb81db009e09ac300807f010601140038093050a191434a805917c5024e01390b103b617240474073809e0564039804480d700bc85881db0c8203041418149012642c40ee864107420e8c01385c91c3629d417a806b080216bc098839e8127004c017802714b200d42eb8289009e19041d083a3008209ac04e8601012e07c412c819f03e6024c0d28043058e17ec2d78681026e03a44de840f013e33ac0078d7e813f027c0078d811aee01246b6409f99c230ac1b98cc8813b00bc0138a5901f6013a04bc02f004e296414490b1039209ac3ae82490299024e0d282c5025d001e32083a10866001c4de408f8f8a0cd4046c20b0125020e009804f0082010c09b85fd0ae615d44de407f8c820e841d1804f0082433c0228009026d01a66518ca7037632a202ec04f007a0902023c0131b7a04fc6cc403980263d8c7af8f5d049e3d92017c013005e07dc01c8023051209041ea808304fa057437d4039805e07dc0098039002238cc09f8dee8073034c01c402f802607dc135835100d20ea4023811b050a017403f8011011a090c3db822f04a609640ce819f03660324071802f15d2383a046c01302360a1403f8011011a29640418e571cba09d472a408d84d606cc0de819d067a0964129871701020a4c73b40818026397427e8e5480ff046c141826b02ba01e400981b30106330c03dc13f18c9017603483a902360a0c142826b00ee004c0fb87df0e1a200c02e82e71bb630f42038d8e80f301940ce4071858a0b1c793406984d60194135819d033e0a9c0ef81b303e605040d282c5058e01a417c805b00f242341ed844f0766167c2cc84ed00e101e600981b30282016c17c81dd078215bc8148553159e13ac038c07101fe0404021840a80e306cc0a0805b03ba076c1a887ab00e2082c205833501760f241478a6b1e4d01c600983ef008a01cc06b4069802608e2012c33501d60094040405f9896098462340598f86216a027c353004e0032025d01911ba1f0c2d14035a16219041ed81dd0742009c2e4803501d640641c88267033e26ac0258ac3022e131404b4041a16207740ed80270b922cc4038823d201d00fe01385c9022e01640c24037829e07da002c01300d21c0c00280f8802f00646438c9d006e327c01c8041003e32a41028c75007e050400b8c9a80830064643801f14b2328a01cc013194100de00c80ad190d00d658f856907b605f2018c02709ae027c72c81891c2100be70980e31a2500b61aa8cb48057088c0a840218b3607542a7401b835e245c0cd401380260064010802b0036321c02f87968027004c010802b1e9e008400d805f004200ac00c87808053026404e80392015008600d804f005a00bc01a8f591f5e3ecc01480bf03420a340188fb51f6e138c03c86a921ea1b0c3628020806300a4016801b009e3ec479b828d00463ed40c780491fe63e9418880ef1e1a0f8c6b2402f817200b605b802f0d06063c7f9802f005a006c1ab8029043a003c1468023028200c401b8615053a3c7c79286210a0601247934037808230fa018c02d043a00bc0ae80151cb200c4708402f805a0d5c0178d510052087406680231a6a15f40a0804302ba35aa017c109005e37040ae81471ec100be0848357005208740118119010636ac0ae8620805b214c0168f4f031e3fcc00d8f9506ae00a4011802f1b9602a46ad83e305c63c0a017c077202208740068f0301c6010c6ad84ad1efd00b600c8f348043023432e401d843a188200dc01d005a0084429802900360d5c60c8857093e09641e3813c804300b400e802f0042006400d82bb0e8100be00c807f04b900b6161801d814a007414680290059007600e802d819e090200ec01b006a029406780290046275c0a080b1005e011400e80f5004a02f40b680db0e9608840e381bf03ba27da012c4f1006d0076135828300ca036a00dc07b014a0d5c829801d0036175a00ec6070c9e3a0403d835720a6048c0118025001a00b400e407b90a6181c32781ff1d0201ec0e68c1880f7181c32781ff1d020d5c829804f00f6006c74e8f511e923d340958c9a80f707fc01186070c9e3a041ab905300e6003403d8039003a07240478f05043a3d42047c04f011e3dd47a6818b0375023e10e83fc80f70d5c0ff86070c9e16f4740807b040e215c0708a0702c6254203dc04f06ae07fc011800d0c0e01cc02280a1079612ec1e1842f089618b40f9828702d220bc7a7401d803a066c4f5819d01fe06fc0458085025900be014801d006a0504017819b033a27ac07f8af3037e0214047402f86ae000c01481dd03b600b416d802f006a423406280f113f216e41d58652805f122424281770aca16bc1d585f2805b076c0ee801d0c9e41fc0628acf036a27dc0ba808e805702dc4eb8029816e0ea400d802903be26fc52c89eb03fa435481780df02dd00a60148035021d00a6014801b016e0ea408783570c9a171c2de8113015203140a384850c1a132c03e83fb1c360d8c3a58457044243c453a85ba805302dc1ab83a9019e006c2e3864d20b6214c7cf80b7020e0ea442b825900360d5c054807b019e01fc32682c704aa1c5c08e8f7e8037))) (q (q (ReplayFast.packedGroup 6 0x7dc12c81f3000a00340e0820d001e2d540d887da801f04246d1400d8b8e37946e08af71b45002e000819703fa042400283510046127c09081be8003003c23b800b06c60e340008351001a008c02781f7002e00c43ec823a80631f646fe4001807a00ec00080170bae00c430e81890d3600c200ecf731f86062478f4017802605c2000c013000e00ec01e800100160d8c1c6800f091e11dc3e1819d003e00147a18a75019e04240f981f70766007401980170f3e056c10681c70b6a171c30d8afd1fa23eec0248fd2806707dc084819d000e1f0c00f8001007a00ec00e80050f9a00cc0088039038e03ac106807b02b6090c3cf40398b8e339a019c013007600f40008109000e001401988450072171c32281c706461a9201cce3d1cba09e47094033821639d200ec009003a1f643e680111b06042c6cb401d80261332005c013001e11dc7a1810906a20f5c1af83f10192190401181f7003a133c084800b00660e546c840338fb2368a00ec1f71e860074010807b00660e540e840338fb202aa010c1ab034e128c029839518d500760fb801b0522091200dc01308b1005e009824308b1003e0038f43033a080c1a88367211a1eb41fd80c9004e06dc1d988dd01cd002e09f8c328013004c61e8c3b186a09e461c4007802600e4027800700120424607819d1c36077c005853f00fa0054037400b8026001c0848039009e0024607819d03be005c0cf81f306a20034011800b001e079412583f107f60be409985ae801f004c0fb81030e8601dc3ef8fbd028600740b4815d0041002e009800700120d4401c800d09e6001402780230212005c177869f0036003c35085b9146e040c3a1819f1c3607cc18c804702d200cc0088013001600fc09c8c9e808f004c084800503ca443c08a403f8bce05a200dc1af0036067201cc00f000e04240028001038e002410681030e86056c0f9819f218a09a2019c2dd1c7e087470a402f802601dc11f8803005e00cc0088c6b00723214641868b18f500e600982cb0b563f52019c0131c2216ac731402f998e188400882cb1cbd00863d78046803b007409d401f87b62b3c84640178026166c0eb400f8026171c2e481f7000e015c00780130b8e001c2e1810900dd0056009800f03ed00260098109000a077485881f7001240bc0e090f100ae01bc007c15d03cd00260f48a06800f0d44003801f015a000c007800903ee004c2e48015002230846638c2504f2307200ac0331a09003e007800903ed003e00383510006007c2e4800f002a017a003c013000a005c00481f708f2083410485c9000e159c2f68241029a0844017825f0eba005401582c7004230ba017c20908f2009c2e482b118ae008462c4007801e004c00481f7002200141048479004e17246858d051a1a344415880070ed61d74010c07d08cd00260098009002f004c00287830ace008c4eb8141029a17b4003875d0b8e15a45628025041a0e44081874302b607cc09480852189001e04480b303ed00161a88007015200142e38021002e000c00f826b005e004410e800f1a0100ce1308e10805f087402f8213190100a6009878305ce159a010c351000e02a41204017800e0014705835101523fac06881ad05122a3400180ad003e191402c80dd033e26ac58d80510cf6124428a8021030216bc0a28098800b0d4400380a9003e29640178005006a005c0028283000e0d44017801f14b2012c001826b005200cc0ed839100b2047c0cf85e703e60692019c26b00f100a61358079002600bc003801f14b2001401a81f705060d44054804b00062a3413581db0722016408f819f135607cc33e803f034a11dc1628f291bee41ea002c00706a202a40178003151a09ac147833506720c4c0148017007200cc002808c8073004c01c8c5b188e31ec0658c8280730b140aa403383e209640cf81f30346069200bcb03002d00a61a8800701520904320802f000e007c2e480c721620d440548a8d051e0c74128802907462efc2c8826b012500be0098007003e29641a88003015a00bc01981f70b9242c40e4803900c6087462d8e8d1d0a3a3c1148e8680c707dc7508e7f044a08b201cc641000e007c52c85c9216206b409283510152031c05a86e1146a050404383a301e500ce003801f14b20d4400180ad015209ac1b48033002e00e400780131a9a1cb4696403384d605541a880070006007c52c802f015202b4036826b058a18840d48259033e00cc07f8063001e004c6408c7b1906093c63e40639aaa15dc0248d368067316c0078d16805f004c019802f06a2001c0548a8d019a0a3c18f8313063a0944001801f032a06740cf81b5163602640a2854f061e188c4a986ed0ca216f2019c02f06a2001c54680cd051e0c7c189831d04a2000c00f8a5904d61904858839d00aa0e341d181c900522efc1ff868106ce165423b855503e61bb401980690bce0692019c01306a2001c00180a9015a09ac008803f006638cc2c68e66807f1ffc7f981a302d100be1a8800701522a34066828f06720cd41058195033d002609f8566800f00bc13585d700d6001c004828500ca386a004c02706a2038c027801303e2066410e82591002067c02d83671e4a3a2c3468f14800f00bc00385d700e6009c2e482b10ee5001e2eb802f004e01ac85881ad03b61724135808f005e42c40ee802714b2) (ReplayFast.packedGroup 5 0x19c0cf82590269000e0888002801300040cd8007033e099c1c887c3003e03ac2e3800c8007004c1a8800f001a0024001867f0022133c005815d03ed004600581f7002205842c440118016003400081f7137e377461f85e904f50036009800b0002066c003819f04ce0e443e1801f000a008c094809b02f2028a004c00b03ee0d4400480a9001a188428f822f043e1f7c014400d86a20024054824106a20024054800d04f21d7a006c0130acd002600581f7001a00240ae8cc6801b002c0fb8001137e175c00a8011071a0e541b1908d07ae11dc6ee800d1d9d005600089bf0016003c2eb81f70c32005420a801b097a09ea00ac0131b56376413c8dd480230dbc3ef8011045e3842007c0010336001c0cf826707220d442e380250c8a03943068013001600040cd8007033e099c1c88005137e1c7c352869d108a237453f90328017004c01383510c820e84020804f000e1f0c0028001033e099c2e4901308f2022c00a8673001e005c4df8055021a0d9c20580e30016049c33480910042331c668801d0092339a010c02706a219041d08041009e001c3e180050002067c13385c9202611e404580150ce6003c00b89bf00aa04341b3840b01c6083412c85d700560b147f24015802e001c000819f04ce1f0c0028479011626fc02a810d03360e4419186410742010400a84910cd62bec30686ed1452089a00bc007000a0004027819f08f208342e48259005a005a00ac005000226fc00387c30016013c320819f04ce11e4045820d004e1724809804104b20d9c79f800f002a005e021805d00e200aa00ac007000a00044df8035033e099c3e184790016022c02a810d0c8208341d0802706a2102c071802e801f0d9c34087ad07da156c09b80448017001c000819f04ce1f0c0028479011626fc02a810d03360e441918641074201042e483510c8a03943528315098601d453f866f0d020d9c376899b0c1900061d4801303e6001c3e1800506a204240678a75000209640cb90b103ee002c1c68363211a1e3c1eb83fb00c2032402d84770ce619ac3388ac30046264c00781c10b7a03541068165122e03b4306815b0dda1e643cf874309fe3fdc3879011100611d404080950c4200441738015046a3282007c023071a423423b836307ae07dc2e3800f012a368c00980211d9500560098dc11bca35040268e6301ee30f2007c013001a37646f28d9301963702006c01303ee00dc7dd90a91fa1002e00081972162003400585c700ae0052005c001032e42c40fb81f30016005c00387c3000a0704106891702b61e643a18ff709fa2d541b88edb09362a8a006c00b002e00040cb90b10212)) (q (ReplayFast.packedGroup 1 0x1c00082930b8e0022000c009002600040058007000a191431f40018006002c00089bf033e237453f8367211a0f9c1d940098012000400180ad0336) (ReplayFast.packedGroup 0 0x21e000400c849d0002006471240018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29615 : (runProg 6 (evenMask 217) (s29615,get4 s29615 0) p29615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [15] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6277 := (m.poolC false [10, 54] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h68 h74 h82 h85 h89 h114 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s29615 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3703,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,Z5250,Z1137,Z1137⟩,⟨Z1968,(R (R Z6676 u55 55) u119 119),Z1968,Z1968⟩,⟨(R u49 Z2698 49),(R Z7186 u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,⟨Z1395,Z5541,Z1395,Z1395⟩,⟨Z2159,(R Z6790 u68 68),Z2159,Z2159⟩,⟨Z3005,Z7297,Z3005,Z3005⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z4768,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u32 Z1573 32),Z5751,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2300,(R Z6902 u74 74),Z2300,Z2300⟩,⟨Z3184,Z7446,Z3184,Z3184⟩⟩,⟨⟨Z773,Z5028,Z773,Z773⟩,⟨Z1809,(R (R Z6156 u55 55) u119 119),Z1809,Z1809⟩,⟨(R u112 Z2435 112),Z7035,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3452,Z7746,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5334,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2014,(R (R Z6720 u68 68) u89 89),Z2014,Z2014⟩,⟨Z2764,(R Z7221 u74 74),Z2764,Z2764⟩⟩,⟨⟨Z366,Z4168,Z366,Z366⟩,⟨(R u32 Z1431 32),Z5575,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2203,(R (R Z6832 u68 68) u89 89),Z2203,Z2203⟩,⟨Z3049,(R Z7345 u89 89),Z3049,Z3049⟩⟩,⟨⟨Z652,Z4847,Z652,Z652⟩,⟨(R u96 Z1606 96),Z5815,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2333,Z6924,Z2333,Z2333⟩,⟨Z3253,Z7482,Z3253,Z3253⟩⟩,⟨⟨Z936,Z5080,Z936,Z936⟩,⟨Z1845,(R (R Z6280 u55 55) u119 119),Z1845,Z1845⟩,⟨(R u112 Z2478 112),Z7062,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3525,Z7768,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3826,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1236 96),Z5380,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),(R Z6745 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2890 u119 119),(R Z7248 u74 74),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z472,Z4524,Z472,Z472⟩,⟨Z1479,Z5671,Z1479,Z1479⟩,⟨Z2231,(R Z6855 u68 68),Z2231,Z2231⟩,⟨Z3099,Z7371,Z3099,Z3099⟩⟩,⟨⟨Z676,Z4899,Z676,Z676⟩,⟨(R u96 Z1649 96),Z5870,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2360 48),(R (R Z6967 u55 55) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3324,(R (R Z7623 u55 55) u119 119),Z3324,Z3324⟩⟩,⟨⟨(R Z984 u81 81),Z5143,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1899,Z6440,Z1899,Z1899⟩,⟨(R u113 Z2604 113),(R (R (R Z7124 u55 55) u89 89) u119 119),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3579,Z7806,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z293,Z3863,Z293,Z293⟩,⟨(R Z1329 u18 18),Z5455,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6769 u68 68),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7273 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z547,Z4733,Z547,Z547⟩,⟨(R u32 Z1522 32),Z5716,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2254 48),(R Z6875 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3137,Z7413,Z3137,Z3137⟩⟩,⟨⟨Z743,Z4948,Z743,Z743⟩,⟨(R Z1759 u114 114),(R Z6036 u74 74),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2402 48),Z7000,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3399,(R (R (R Z7708 u55 55) u89 89) u119 119),Z3399,Z3399⟩⟩,⟨⟨Z1024,Z5188,Z1024,Z1024⟩,⟨Z1937,Z6560,Z1937,Z1937⟩,⟨Z2662,Z7166,Z2662,Z2662⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1141,Z5265,Z1141,Z1141⟩,⟨Z1972,(R (R Z6689 u55 55) u119 119),Z1972,Z1972⟩,⟨(R u113 Z2713 113),(R Z7192 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z342,Z3988,Z342,Z342⟩,⟨Z1406,Z5548,Z1406,Z1406⟩,⟨Z2167,(R Z6808 u68 68),Z2167,Z2167⟩,⟨(R (R Z3020 u51 51) u57 57),Z7302,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z618,Z4791,Z618,Z618⟩,⟨(R u32 Z1577 32),Z5764,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2312,(R Z6908 u74 74),Z2312,Z2312⟩,⟨Z3192,Z7454,Z3192,Z3192⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5038,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1815,(R Z6212 u74 74),Z1815,Z1815⟩,⟨(R u48 Z2456 48),(R (R Z7042 u74 74) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3465,Z7752,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3765,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u32 Z1203 32),Z5352,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2024 u119 119),(R (R (R Z6727 u55 55) u68 68) u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2781 u114 114),(R Z7225 u74 74),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z379,Z4232,Z379,Z379⟩,⟨(R u96 Z1445 96),Z5583,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2209,(R (R Z6837 u68 68) u89 89),Z2209,Z2209⟩,⟨Z3054,(R (R (R Z7349 u55 55) u89 89) u119 119),Z3054,Z3054⟩⟩,⟨⟨Z657,Z4860,Z657,Z657⟩,⟨(R u32 Z1629 32),Z5825,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2337,Z6930,Z2337,Z2337⟩,⟨(R Z3262 u119 119),Z7488,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5091,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1852,Z6320,Z1852,Z1852⟩,⟨(R u112 Z2483 112),Z7072,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3533,Z7774,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3830,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u96 Z1244 96),Z5393,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),(R (R Z6751 u68 68) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2927 113),(R (R (R Z7253 u55 55) u74 74) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u2 Z477 2),Z4568,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨Z1485,Z5686,Z1485,Z1485⟩,⟨Z2235,(R Z6860 u68 68),Z2235,Z2235⟩,⟨Z3105,Z7378,Z3105,Z3105⟩⟩,⟨⟨Z706,Z4914,Z706,Z706⟩,⟨(R u96 Z1654 96),(R Z5956 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2364 48),(R Z6983 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3333,(R Z7688 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z989,Z5153,Z989,Z989⟩,⟨Z1907,(R (R (R Z6517 u55 55) u89 89) u119 119),Z1907,Z1907⟩,⟨(R u113 Z2617 113),Z7131,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3614,(R (R Z7813 u55 55) u119 119),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3873,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5480,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2115,(R Z6773 u68 68),Z2115,Z2115⟩,⟨Z2979,(R Z7278 u74 74),Z2979,Z2979⟩⟩,⟨⟨Z557,Z4739,Z557,Z557⟩,⟨(R u32 Z1535 32),Z5724,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2261 48),(R (R (R Z6880 u55 55) u68 68) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3152,Z7420,Z3152,Z3152⟩⟩,⟨⟨Z749,Z4977,Z749,Z749⟩,⟨Z1765,Z6076,Z1765,Z1765⟩,⟨(R u48 Z2407 48),Z7010,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3430,(R (R (R Z7714 u55 55) u89 89) u119 119),Z3430,Z3430⟩⟩,⟨⟨(R u21 Z1044 21),Z5196,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1953,(R (R Z6587 u55 55) u119 119),Z1953,Z1953⟩,⟨Z2672,Z7172,Z2672,Z2672⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3715,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u21 Z1159 21),Z5275,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1978,Z6704,Z1978,Z1978⟩,⟨Z2748,(R (R (R Z7198 u55 55) u74 74) u119 119),Z2748,Z2748⟩⟩,⟨⟨Z346,Z4028,Z346,Z346⟩,⟨(R Z1410 u89 89),Z5559,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2179,(R Z6812 u68 68),Z2179,Z2179⟩,⟨Z3031,Z7306,Z3031,Z3031⟩⟩,⟨⟨Z634,Z4802,Z634,Z634⟩,⟨(R u32 Z1581 32),Z5770,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2318,(R Z6914 u74 74),Z2318,Z2318⟩,⟨Z3208,Z7459,Z3208,Z3208⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5052,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1822,(R (R (R Z6220 u55 55) u74 74) u119 119),Z1822,Z1822⟩,⟨(R u48 Z2462 48),(R Z7047 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3506,Z7757,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z158,Z3773,Z158,Z158⟩,⟨(R u32 Z1215 32),Z5360,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,(R (R Z6731 u68 68) u74 74),Z2030,Z2030⟩,⟨(R Z2786 u114 114),(R (R Z7240 u74 74) u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z403,Z4400,Z403,Z403⟩,⟨(R u96 Z1452 96),Z5649,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2223,(R Z6842 u68 68),Z2223,Z2223⟩,⟨Z3077,Z7355,Z3077,Z3077⟩⟩,⟨⟨Z663,Z4866,Z663,Z663⟩,⟨(R u32 Z1640 32),Z5834,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2341,Z6939,Z2341,Z2341⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7584 u55 55) u89 89) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z969,Z5113,Z969,Z969⟩,⟨(R Z1866 u68 68),(R (R Z6335 u55 55) u119 119),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7096 u89 89),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3555,(R (R Z7787 u55 55) u119 119),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z267,Z3852,Z267,Z267⟩,⟨(R (R Z1275 u9 9) u17 17),Z5401,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2070 112),(R (R Z6758 u68 68) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2942 u89 89),(R Z7257 u74 74),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z519,Z4620,Z519,Z519⟩,⟨Z1508,Z5697,Z1508,Z1508⟩,⟨Z2239,(R (R (R Z6865 u55 55) u68 68) u119 119),Z2239,Z2239⟩,⟨Z3114,Z7386,Z3114,Z3114⟩⟩,⟨⟨(R Z720 u74 74),Z4923,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5996 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2378 112),(R (R (R Z6988 u55 55) u89 89) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3341,(R Z7695 u89 89),Z3341,Z3341⟩⟩,⟨⟨Z999,Z5164,Z999,Z999⟩,⟨Z1920,(R Z6528 u89 89),Z1920,Z1920⟩,⟨Z2646,Z7143,Z2646,Z2646⟩,⟨Z3618,(R (R Z7823 u55 55) u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z309,Z3877,Z309,Z309⟩,⟨Z1370,Z5521,Z1370,Z1370⟩,⟨Z2133,(R Z6778 u68 68),Z2133,Z2133⟩,⟨Z2988,(R (R (R Z7283 u55 55) u74 74) u119 119),Z2988,Z2988⟩⟩,⟨⟨Z562,Z4745,Z562,Z562⟩,⟨(R u96 Z1549 96),Z5740,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2275 112),(R Z6884 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3156,(R Z7435 u89 89),Z3156,Z3156⟩⟩,⟨⟨Z765,Z4998,Z765,Z765⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6086 u55 55) u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2411 48),(R (R Z7018 u55 55) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3436,(R Z7721 u89 89),Z3436,Z3436⟩⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z5202,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1957,(R (R Z6638 u55 55) u119 119),Z1957,Z1957⟩,⟨(R Z2676 u114 114),(R Z7178 u74 74),(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3756,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1191,Z5308,Z1191,Z1191⟩,⟨(R Z2001 u55 55),(R (R Z6714 u68 68) u74 74),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2755 u50 50),(R Z7217 u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z350,Z4100,Z350,Z350⟩,⟨(R u32 Z1419 32),Z5568,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2188 u74 74),(R Z6817 u68 68),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3045,(R (R Z7328 u55 55) u119 119),Z3045,Z3045⟩⟩,⟨⟨Z647,Z4822,Z647,Z647⟩,⟨(R u96 Z1602 96),Z5785,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2328,Z6919,Z2328,Z2328⟩,⟨(R Z3235 u55 55),Z7473,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5066,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1832,(R Z6252 u89 89),Z1832,Z1832⟩,⟨(R u112 Z2473 112),(R Z7057 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3519,Z7762,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3797,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1221 32),Z5372,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),(R (R Z6737 u68 68) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2865 u55 55),(R (R (R (R Z7244 u55 55) u74 74) u89 89) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u65 Z447 65),Z4508,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1466,Z5660,Z1466,Z1466⟩,⟨Z2227,(R Z6847 u68 68),Z2227,Z2227⟩,⟨Z3082,Z7361,Z3082,Z3082⟩⟩,⟨⟨Z668,Z4885,Z668,Z668⟩,⟨(R u96 Z1645 96),Z5858,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2345,Z6945,Z2345,Z2345⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7608 u55 55) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z979,Z5134,Z979,Z979⟩,⟨Z1873,(R Z6408 u89 89),Z1873,Z1873⟩,⟨(R u113 Z2515 113),Z7106,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3561,Z7796,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z282,Z3859,Z282,Z282⟩,⟨Z1307,Z5414,Z1307,Z1307⟩,⟨(R u112 Z2076 112),(R (R Z6763 u68 68) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,(R (R (R Z7268 u55 55) u74 74) u119 119),Z2962,Z2962⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4688,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1516 u85 85),Z5705,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2243 48),(R (R (R Z6870 u55 55) u68 68) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3121,(R (R Z7392 u55 55) u119 119),Z3121,Z3121⟩⟩,⟨⟨Z735,Z4935,Z735,Z735⟩,⟨Z1712,(R (R (R Z6013 u55 55) u68 68) u119 119),Z1712,Z1712⟩,⟨(R u112 Z2388 112),Z6994,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3393,(R (R (R Z7701 u55 55) u89 89) u119 119),Z3393,Z3393⟩⟩,⟨⟨(R Z1015 u18 18),Z5174,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1927,Z6552,Z1927,Z1927⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7154 u55 55) u119 119),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3644,Z7842,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z330,Z3881,Z330,Z330⟩,⟨Z1378,Z5529,Z1378,Z1378⟩,⟨Z2140,(R Z6785 u68 68),Z2140,Z2140⟩,⟨(R Z2996 u114 114),(R Z7291 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z588,Z4761,Z588,Z588⟩,⟨(R u96 Z1559 96),Z5746,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2285 112),Z6896,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3167,(R (R (R Z7440 u55 55) u89 89) u119 119),Z3167,Z3167⟩⟩,⟨⟨Z769,Z5014,Z769,Z769⟩,⟨Z1798,Z6108,Z1798,Z1798⟩,⟨(R u112 Z2431 112),(R (R Z7031 u55 55) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3446,(R (R (R Z7729 u55 55) u89 89) u119 119),Z3446,Z3446⟩⟩,⟨⟨(R u21 Z1105 21),Z5213,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1962,(R (R Z6660 u55 55) u119 119),Z1962,Z1962⟩,⟨Z2681,(R Z7182 u74 74),Z2681,Z2681⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3704,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1138 82),Z5256,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1969,Z6680,Z1969,Z1969⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z7187 u74 74),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨Z336,Z3976,Z336,Z336⟩,⟨Z1403,Z5543,Z1403,Z1403⟩,⟨Z2162,(R Z6791 u68 68),Z2162,Z2162⟩,⟨Z3006,Z7298,Z3006,Z3006⟩⟩,⟨⟨(R Z614 u74 74),Z4774,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1574 32),Z5752,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2304,(R Z6904 u74 74),Z2304,Z2304⟩,⟨Z3189,(R (R Z7449 u55 55) u119 119),Z3189,Z3189⟩⟩,⟨⟨Z774,Z5029,Z774,Z774⟩,⟨Z1812,Z6168,Z1812,Z1812⟩,⟨(R u112 Z2436 112),(R Z7037 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3454,Z7748,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1199 u119 119),Z5336,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2016,(R Z6721 u68 68),Z2016,Z2016⟩,⟨Z2770,(R Z7222 u74 74),Z2770,Z2770⟩⟩,⟨⟨Z374,Z4184,Z374,Z374⟩,⟨(R u32 Z1432 32),Z5576,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2204,(R (R Z6833 u68 68) u89 89),Z2204,Z2204⟩,⟨Z3050,(R Z7346 u89 89),Z3050,Z3050⟩⟩,⟨⟨Z653,Z4848,Z653,Z653⟩,⟨(R u96 Z1607 96),Z5816,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2334,Z6925,Z2334,Z2334⟩,⟨Z3256,(R (R Z7483 u55 55) u119 119),Z3256,Z3256⟩⟩,⟨⟨Z941,Z5081,Z941,Z941⟩,⟨Z1846,Z6284,Z1846,Z1846⟩,⟨(R u112 Z2479 112),(R (R Z7064 u55 55) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3527,Z7770,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3827,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1238 96),Z5389,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),(R Z6746 u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2891 u119 119),(R Z7249 u74 74),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R u2 Z473 2),Z4532,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u21 Z1480 21),Z5679,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2232,(R Z6856 u68 68),Z2232,Z2232⟩,⟨Z3101,(R (R Z7373 u55 55) u119 119),Z3101,Z3101⟩⟩,⟨⟨Z694,Z4900,Z694,Z694⟩,⟨(R u96 Z1651 96),Z5871,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2361 48),Z6969,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3328,(R (R Z7627 u55 55) u119 119),Z3328,Z3328⟩⟩,⟨⟨(R Z985 u81 81),Z5149,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1901,Z6444,Z1901,Z1901⟩,⟨(R u113 Z2605 113),(R Z7126 u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3589,(R (R Z7808 u55 55) u119 119),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3866,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1333 u18 18),Z5459,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6770 u68 68),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7274 u55 55) u74 74) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z550,Z4734,Z550,Z550⟩,⟨(R u32 Z1523 32),Z5720,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2255 48),(R Z6877 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3139,Z7414,Z3139,Z3139⟩⟩,⟨⟨Z746,Z4950,Z746,Z746⟩,⟨(R (R Z1761 u66 66) u114 114),Z6040,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2403 48),Z7002,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3424,(R Z7709 u89 89),Z3424,Z3424⟩⟩,⟨⟨(R u82 Z1028 82),Z5189,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1946,Z6580,Z1946,Z1946⟩,⟨Z2663,(R (R Z7167 u55 55) u119 119),Z2663,Z2663⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1145 u85 85),Z5269,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1974,(R (R Z6692 u55 55) u119 119),Z1974,Z1974⟩,⟨(R u113 Z2724 113),(R Z7193 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z343,Z4004,Z343,Z343⟩,⟨(R Z1407 u89 89),Z5549,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2168,(R Z6809 u68 68),Z2168,Z2168⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7303 u55 55) u119 119),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z621,Z4793,Z621,Z621⟩,⟨(R u32 Z1578 32),Z5765,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2313,(R Z6910 u74 74),Z2313,Z2313⟩,⟨Z3193,Z7455,Z3193,Z3193⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5040,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1817,(R Z6216 u74 74),Z1817,Z1817⟩,⟨(R u48 Z2457 48),(R Z7043 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3467,Z7753,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3767,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u32 Z1206 32),Z5353,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2025,(R Z6728 u68 68),Z2025,Z2025⟩,⟨(R Z2782 u114 114),(R Z7226 u74 74),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z382,Z4260,Z382,Z382⟩,⟨(R u96 Z1446 96),Z5585,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2217,(R (R Z6838 u68 68) u89 89),Z2217,Z2217⟩,⟨Z3060,(R Z7350 u89 89),Z3060,Z3060⟩⟩,⟨⟨Z658,Z4861,Z658,Z658⟩,⟨(R u32 Z1633 32),Z5827,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2338,Z6933,Z2338,Z2338⟩,⟨Z3264,(R Z7578 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5101,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1856,Z6332,Z1856,Z1856⟩,⟨(R u112 Z2484 112),(R (R Z7078 u55 55) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3540,Z7775,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z261,Z3831,Z261,Z261⟩,⟨(R u96 Z1245 96),Z5394,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),(R (R (R Z6753 u68 68) u74 74) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2930 113),(R Z7254 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u2 Z479 2),Z4584,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u21 Z1486 21),Z5689,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2236,(R Z6861 u68 68),Z2236,Z2236⟩,⟨Z3107,(R (R Z7379 u55 55) u119 119),Z3107,Z3107⟩⟩,⟨⟨Z707,Z4915,Z707,Z707⟩,⟨(R u96 Z1656 96),(R Z5960 u68 68),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2375 112),(R Z6984 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3335,(R Z7689 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z995,Z5155,Z995,Z995⟩,⟨Z1911,(R (R (R Z6519 u55 55) u89 89) u119 119),Z1911,Z1911⟩,⟨(R Z2626 u119 119),(R (R Z7133 u55 55) u119 119),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3615,(R (R Z7814 u55 55) u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3874,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1360,Z5501,Z1360,Z1360⟩,⟨Z2122,(R (R (R Z6775 u55 55) u68 68) u119 119),Z2122,Z2122⟩,⟨Z2982,(R (R (R Z7279 u55 55) u74 74) u119 119),Z2982,Z2982⟩⟩,⟨⟨Z559,Z4741,Z559,Z559⟩,⟨(R u96 Z1546 96),Z5727,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2269 112),(R Z6881 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3153,Z7421,Z3153,Z3153⟩⟩,⟨⟨Z761,Z4992,Z761,Z761⟩,⟨Z1770,Z6080,Z1770,Z1770⟩,⟨(R u48 Z2408 48),(R (R Z7012 u55 55) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3432,(R Z7715 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5197,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1954,(R (R Z6588 u55 55) u119 119),Z1954,Z1954⟩,⟨Z2673,(R Z7173 u74 74),Z2673,Z2673⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3733,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u21 Z1160 21),Z5284,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1988,Z6708,Z1988,Z1988⟩,⟨Z2749,(R Z7200 u74 74),Z2749,Z2749⟩⟩,⟨⟨Z347,Z4044,Z347,Z347⟩,⟨Z1411,Z5563,Z1411,Z1411⟩,⟨Z2183,(R (R (R Z6814 u55 55) u68 68) u119 119),Z2183,Z2183⟩,⟨Z3032,(R Z7321 u89 89),Z3032,Z3032⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4812,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z5772,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2319,(R Z6915 u74 74),Z2319,Z2319⟩,⟨Z3210,Z7469,Z3210,Z3210⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5053,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1824,(R Z6224 u74 74),Z1824,Z1824⟩,⟨(R u48 Z2466 48),(R (R (R Z7049 u55 55) u74 74) u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3510,Z7758,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z159,Z3774,Z159,Z159⟩,⟨(R u32 Z1216 32),Z5361,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),(R Z6732 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2852,(R (R Z7241 u74 74) u89 89),Z2852,Z2852⟩⟩,⟨⟨(R Z404 u68 68),Z4416,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1456 96),Z5653,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2224,(R (R (R Z6844 u55 55) u68 68) u119 119),Z2224,Z2224⟩,⟨Z3078,Z7356,Z3078,Z3078⟩⟩,⟨⟨Z665,Z4875,Z665,Z665⟩,⟨(R u32 Z1642 32),Z5839,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2342,Z6941,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7587 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z970,Z5126,Z970,Z970⟩,⟨(R Z1869 u68 68),(R (R Z6336 u55 55) u119 119),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2511 113),Z7102,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3557,(R (R Z7791 u55 55) u119 119),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3854,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5404,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),(R (R (R (R Z6760 u55 55) u68 68) u74 74) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,(R (R (R Z7261 u55 55) u74 74) u119 119),Z2946,Z2946⟩⟩,⟨⟨Z522,Z4628,Z522,Z522⟩,⟨(R (R Z1513 u85 85) u89 89),Z5702,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2240,(R Z6867 u68 68),Z2240,Z2240⟩,⟨Z3115,(R (R Z7388 u55 55) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z721,Z4927,Z721,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6004 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2385 112),(R Z6989 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3375,(R Z7696 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z1008,Z5165,Z1008,Z1008⟩,⟨Z1922,(R Z6532 u89 89),Z1922,Z1922⟩,⟨Z2647,Z7147,Z2647,Z2647⟩,⟨Z3619,(R (R Z7828 u55 55) u119 119),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z310,Z3878,Z310,Z310⟩,⟨Z1374,Z5522,Z1374,Z1374⟩,⟨Z2134,(R Z6780 u68 68),Z2134,Z2134⟩,⟨Z2991,(R (R (R Z7287 u55 55) u74 74) u119 119),Z2991,Z2991⟩⟩,⟨⟨Z563,Z4749,Z563,Z563⟩,⟨(R u96 Z1556 96),Z5742,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2279 112),Z6888,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3157,(R Z7436 u89 89),Z3157,Z3157⟩⟩,⟨⟨Z766,Z5000,Z766,Z766⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6088 u55 55) u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),(R (R Z7023 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3437,(R (R (R Z7723 u55 55) u89 89) u119 119),Z3437,Z3437⟩⟩,⟨⟨Z1095,Z5204,Z1095,Z1095⟩,⟨Z1958,(R (R Z6640 u55 55) u119 119),Z1958,Z1958⟩,⟨(R Z2677 u114 114),(R Z7179 u74 74),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u18 18),Z3758,(R (R u2 Z61 2) u18 18),(R (R u2 Z61 2) u18 18)⟩,⟨(R Z1195 u85 85),Z5309,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2004,(R Z6715 u68 68),Z2004,Z2004⟩,⟨(R Z2756 u50 50),(R Z7218 u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z351,Z4116,Z351,Z351⟩,⟨(R u32 Z1425 32),Z5570,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2189,(R (R Z6829 u68 68) u89 89),Z2189,Z2189⟩,⟨Z3046,Z7331,Z3046,Z3046⟩⟩,⟨⟨Z648,Z4824,Z648,Z648⟩,⟨(R u96 Z1603 96),Z5800,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2329,(R Z6921 u89 89),Z2329,Z2329⟩,⟨(R Z3236 u55 55),(R (R Z7475 u55 55) u119 119),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5067,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1834,Z6276,Z1834,Z1834⟩,⟨(R u112 Z2474 112),Z7058,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3521,(R (R Z7763 u55 55) u119 119),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3799,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1229 96),Z5374,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),(R Z6740 u68 68),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2866,(R (R Z7245 u74 74) u89 89),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z450 65),Z4512,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1471 21),Z5662,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2228,(R Z6848 u68 68),Z2228,Z2228⟩,⟨Z3086,Z7363,Z3086,Z3086⟩⟩,⟨⟨Z669,Z4887,Z669,Z669⟩,⟨(R u96 Z1646 96),Z5859,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2351 48),(R Z6960 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7610,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z980,Z5136,Z980,Z980⟩,⟨(R (R Z1894 u5 5) u33 33),Z6432,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2516 113),(R Z7118 u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,(R (R Z7799 u55 55) u119 119),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z283,Z3860,Z283,Z283⟩,⟨Z1311,Z5417,Z1311,Z1311⟩,⟨Z2083,(R Z6764 u68 68),Z2083,Z2083⟩,⟨Z2965,(R Z7269 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4692,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5706,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2247 48),(R Z6872 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3125,(R (R Z7393 u55 55) u119 119),Z3125,Z3125⟩⟩,⟨⟨Z737,Z4936,Z737,Z737⟩,⟨Z1723,(R (R (R Z6014 u55 55) u68 68) u119 119),Z1723,Z1723⟩,⟨(R u112 Z2389 112),(R (R Z6997 u55 55) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3394,(R Z7704 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u82 Z1016 82),Z5176,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1930,(R (R Z6553 u55 55) u119 119),Z1930,Z1930⟩,⟨(R (R Z2651 u50 50) u51 51),Z7156,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3645,(R (R Z7845 u55 55) u119 119),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z331,Z3882,Z331,Z331⟩,⟨Z1380,Z5534,Z1380,Z1380⟩,⟨Z2141,(R Z6786 u68 68),Z2141,Z2141⟩,⟨(R Z2997 u114 114),(R Z7292 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z590,Z4764,Z590,Z590⟩,⟨(R u96 Z1560 96),Z5747,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2286 112),(R (R Z6897 u55 55) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3179,(R Z7441 u89 89),Z3179,Z3179⟩⟩,⟨⟨Z770,Z5015,Z770,Z770⟩,⟨Z1799,Z6112,Z1799,Z1799⟩,⟨(R u112 Z2432 112),(R (R Z7032 u55 55) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3447,Z7735,Z3447,Z3447⟩⟩,⟨⟨(R Z1121 u18 18),Z5225,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1963,Z6664,Z1963,Z1963⟩,⟨(R u49 Z2686 49),(R Z7183 u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3706,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1139 82),Z5257,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1970,Z6684,Z1970,Z1970⟩,⟨(R u49 (R u21 Z2700 21) 49),(R Z7189 u74 74),(R u49 (R u21 Z2700 21) 49),(R u49 (R u21 Z2700 21) 49)⟩⟩,⟨⟨Z340,Z3980,Z340,Z340⟩,⟨Z1404,Z5544,Z1404,Z1404⟩,⟨Z2164,(R Z6792 u68 68),Z2164,Z2164⟩,⟨Z3009,Z7300,Z3009,Z3009⟩⟩,⟨⟨(R Z616 u68 68),Z4777,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u32 Z1575 32),Z5760,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2306,(R (R Z6906 u74 74) u89 89),Z2306,Z2306⟩,⟨Z3190,Z7451,Z3190,Z3190⟩⟩,⟨⟨Z775,Z5032,Z775,Z775⟩,⟨Z1813,(R Z6176 u74 74),Z1813,Z1813⟩,⟨(R u112 Z2437 112),(R Z7038 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3456,(R (R Z7750 u55 55) u119 119),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5337,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2018,(R Z6724 u68 68),Z2018,Z2018⟩,⟨Z2776,(R (R (R Z7223 u55 55) u74 74) u119 119),Z2776,Z2776⟩⟩,⟨⟨Z377,Z4192,Z377,Z377⟩,⟨(R u96 Z1440 96),Z5581,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2205,(R (R (R (R Z6835 u55 55) u68 68) u89 89) u119 119),Z2205,Z2205⟩,⟨Z3051,(R Z7347 u89 89),Z3051,Z3051⟩⟩,⟨⟨Z654,Z4850,Z654,Z654⟩,⟨(R u96 Z1608 96),Z5819,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2335,Z6927,Z2335,Z2335⟩,⟨(R Z3258 u119 119),(R (R Z7484 u55 55) u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5082,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1847,Z6288,Z1847,Z1847⟩,⟨(R u112 Z2481 112),Z7066,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3528,(R (R Z7772 u55 55) u119 119),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3828,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1241 96),Z5390,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),(R (R Z6748 u68 68) u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2921 113),(R Z7250 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u2 Z474 2),Z4548,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u21 Z1483 21),Z5681,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2233,(R Z6857 u68 68),Z2233,Z2233⟩,⟨Z3103,Z7375,Z3103,Z3103⟩⟩,⟨⟨Z695,Z4904,Z695,Z695⟩,⟨(R u96 Z1652 96),Z5934,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2362 48),Z6970,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3330,(R (R Z7628 u55 55) u119 119),Z3330,Z3330⟩⟩,⟨⟨(R Z986 u81 81),Z5150,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1905,(R Z6512 u89 89),Z1905,Z1905⟩,⟨(R u113 Z2615 113),Z7128,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3591,Z7811,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3868,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u82 Z1348 82),Z5473,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2110,(R Z6771 u68 68),Z2110,Z2110⟩,⟨Z2976,(R Z7276 u74 74),Z2976,Z2976⟩⟩,⟨⟨Z551,Z4735,Z551,Z551⟩,⟨(R u32 Z1532 32),Z5721,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2259 48),(R (R (R Z6878 u55 55) u68 68) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3145,Z7418,Z3145,Z3145⟩⟩,⟨⟨Z747,Z4971,Z747,Z747⟩,⟨(R (R Z1762 u66 66) u114 114),Z6044,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2405 48),(R (R Z7005 u55 55) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3427,(R Z7710 u89 89),Z3427,Z3427⟩⟩,⟨⟨(R u82 Z1030 82),Z5192,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1950,Z6584,Z1950,Z1950⟩,⟨Z2664,(R (R Z7168 u55 55) u119 119),Z2664,Z2664⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3712,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1148,Z5270,Z1148,Z1148⟩,⟨Z1976,(R (R Z6696 u55 55) u119 119),Z1976,Z1976⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z7194 u74 74),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨Z344,Z4012,Z344,Z344⟩,⟨(R Z1408 u89 89),Z5557,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2170,(R Z6810 u68 68),Z2170,Z2170⟩,⟨(R (R Z3023 u51 51) u57 57),Z7304,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z622,Z4795,Z622,Z622⟩,⟨(R u32 Z1579 32),Z5766,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2314,(R Z6911 u74 74),Z2314,Z2314⟩,⟨Z3205,(R (R Z7457 u55 55) u119 119),Z3205,Z3205⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5043,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,(R (R (R Z6217 u55 55) u74 74) u119 119),Z1818,Z1818⟩,⟨(R u48 Z2458 48),(R Z7045 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3500,Z7754,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z3769,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R u32 Z1209 32),Z5357,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2027 u119 119),(R Z6729 u68 68),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2783 u114 114),(R (R Z7238 u74 74) u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z383,Z4276,Z383,Z383⟩,⟨(R u96 Z1450 96),Z5597,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2218,(R Z6840 u68 68),Z2218,Z2218⟩,⟨Z3061,(R Z7351 u89 89),Z3061,Z3061⟩⟩,⟨⟨Z659,Z4862,Z659,Z659⟩,⟨(R u32 Z1636 32),Z5832,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2339,(R Z6935 u89 89),Z2339,Z2339⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7580 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z967,Z5108,Z967,Z967⟩,⟨Z1858,(R (R Z6333 u55 55) u119 119),Z1858,Z1858⟩,⟨(R u112 Z2485 112),Z7080,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3543,(R (R Z7778 u55 55) u119 119),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z262,Z3832,Z262,Z262⟩,⟨(R u96 Z1247 96),Z5395,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),(R (R Z6754 u68 68) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2933 113),(R Z7255 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,Z4600,Z512,Z512⟩,⟨Z1489,Z5691,Z1489,Z1489⟩,⟨Z2237,(R Z6862 u68 68),Z2237,Z2237⟩,⟨Z3109,Z7380,Z3109,Z3109⟩⟩,⟨⟨Z717,Z4917,Z717,Z717⟩,⟨(R u96 Z1657 96),(R (R Z5964 u68 68) u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2376 112),(R Z6985 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3337,(R Z7691 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z996,Z5158,Z996,Z996⟩,⟨Z1918,(R (R (R Z6520 u55 55) u89 89) u119 119),Z1918,Z1918⟩,⟨Z2628,Z7136,Z2628,Z2628⟩,⟨Z3616,Z7816,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z300,Z3875,Z300,Z300⟩,⟨Z1364,Z5505,Z1364,Z1364⟩,⟨Z2130,(R Z6776 u68 68),Z2130,Z2130⟩,⟨Z2984,(R Z7281 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z560,Z4743,Z560,Z560⟩,⟨(R u96 Z1547 96),Z5729,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2273 112),(R Z6882 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3154,Z7422,Z3154,Z3154⟩⟩,⟨⟨Z762,Z4994,Z762,Z762⟩,⟨(R (R Z1787 u3 3) u33 33),Z6084,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2409 48),Z7013,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3433,(R Z7717 u89 89),Z3433,Z3433⟩⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z5198,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1955,(R (R Z6616 u55 55) u119 119),Z1955,Z1955⟩,⟨Z2674,(R Z7175 u74 74),Z2674,Z2674⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3738,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R Z1173 u55 55),Z5285,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1990,Z6712,Z1990,Z1990⟩,⟨Z2750,(R Z7201 u74 74),Z2750,Z2750⟩⟩,⟨⟨Z348,Z4080,Z348,Z348⟩,⟨(R Z1412 u89 89),Z5564,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2184 u74 74),(R Z6815 u68 68),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3035,Z7322,Z3035,Z3035⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4816,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),Z5775,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2326,(R Z6916 u74 74),Z2326,Z2326⟩,⟨Z3211,(R (R Z7470 u55 55) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5056,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1828,(R Z6232 u74 74),Z1828,Z1828⟩,⟨(R u48 Z2471 48),(R Z7050 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3512,(R (R Z7759 u55 55) u119 119),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z160,Z3793,Z160,Z160⟩,⟨(R u32 Z1218 32),Z5362,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),(R Z6733 u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2853,(R (R Z7242 u74 74) u89 89),Z2853,Z2853⟩⟩,⟨⟨(R Z405 u68 68),Z4476,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1457 96),Z5657,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2225,(R Z6845 u68 68),Z2225,Z2225⟩,⟨Z3080,(R (R Z7358 u55 55) u119 119),Z3080,Z3080⟩⟩,⟨⟨Z666,Z4876,Z666,Z666⟩,⟨(R u96 Z1643 96),Z5848,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2343,(R (R Z6942 u55 55) u119 119),Z2343,Z2343⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7593 u55 55) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z971,Z5131,Z971,Z971⟩,⟨(R Z1870 u68 68),Z6344,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2512 113),(R (R Z7103 u55 55) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3559,(R (R Z7792 u55 55) u119 119),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z276,Z3855,Z276,Z276⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5406,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),(R (R Z6761 u68 68) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2958,(R Z7265 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z531,Z4652,Z531,Z531⟩,⟨(R (R Z1514 u85 85) u89 89),Z5703,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2241,(R Z6868 u68 68),Z2241,Z2241⟩,⟨Z3119,Z7389,Z3119,Z3119⟩⟩,⟨⟨(R Z723 u74 74),Z4929,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6008 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2386 112),(R Z6991 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3378,(R Z7697 u89 89),Z3378,Z3378⟩⟩,⟨⟨(R Z1010 u18 18),Z5168,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1923,Z6536,Z1923,Z1923⟩,⟨Z2648,(R (R Z7148 u55 55) u119 119),Z2648,Z2648⟩,⟨Z3620,(R (R Z7829 u55 55) u119 119),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z320,Z3879,Z320,Z320⟩,⟨Z1375,Z5524,Z1375,Z1375⟩,⟨Z2135,(R (R Z6782 u68 68) u89 89),Z2135,Z2135⟩,⟨(R Z2993 u114 114),(R (R (R Z7288 u55 55) u74 74) u119 119),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z564,Z4752,Z564,Z564⟩,⟨(R u96 Z1557 96),Z5743,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2280 112),(R Z6890 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3158,(R Z7437 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z767,Z5001,Z767,Z767⟩,⟨Z1796,Z6092,Z1796,Z1796⟩,⟨(R u112 Z2429 112),Z7025,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3439,(R (R (R Z7727 u55 55) u89 89) u119 119),Z3439,Z3439⟩⟩,⟨⟨(R u21 Z1099 21),Z5206,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1959,Z6644,Z1959,Z1959⟩,⟨(R Z2678 u114 114),(R Z7180 u74 74),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3759,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5330,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2007,(R Z6716 u68 68),Z2007,Z2007⟩,⟨(R Z2757 u50 50),(R Z7219 u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z352,Z4148,Z352,Z352⟩,⟨(R u32 Z1426 32),Z5573,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2192,(R (R Z6830 u68 68) u89 89),Z2192,Z2192⟩,⟨Z3047,(R Z7343 u89 89),Z3047,Z3047⟩⟩,⟨⟨Z650,Z4839,Z650,Z650⟩,⟨(R u96 Z1604 96),Z5810,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2331,Z6922,Z2331,Z2331⟩,⟨Z3249,Z7477,Z3249,Z3249⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5069,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1843,(R (R Z6277 u55 55) u119 119),Z1843,Z1843⟩,⟨(R u112 Z2475 112),Z7059,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3522,(R (R Z7764 u55 55) u119 119),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3813,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1232 96),Z5376,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),(R Z6741 u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2878,(R (R Z7246 u74 74) u89 89),Z2878,Z2878⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4516,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u21 Z1474 21),Z5668,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2229,(R (R (R Z6852 u55 55) u68 68) u119 119),Z2229,Z2229⟩,⟨Z3087,(R (R Z7366 u55 55) u119 119),Z3087,Z3087⟩⟩,⟨⟨Z670,Z4888,Z670,Z670⟩,⟨(R u96 Z1647 96),Z5865,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2352 48),Z6961,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3320,(R (R Z7614 u55 55) u119 119),Z3320,Z3320⟩⟩,⟨⟨Z982,Z5137,Z982,Z982⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6433 u55 55) u119 119),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z7121 u89 89),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,⟨Z3566,Z7802,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z287,Z3861,Z287,Z287⟩,⟨Z1314,Z5422,Z1314,Z1314⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6766 u68 68),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7270 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z543,Z4720,Z543,Z543⟩,⟨(R (R Z1518 u85 85) u89 89),Z5707,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),(R Z6873 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3130 u57 57),(R (R Z7394 u55 55) u119 119),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z739,Z4940,Z739,Z739⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R Z6016 u55 55) u68 68) u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2390 112),Z6998,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3395,(R Z7705 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R u82 Z1017 82),Z5177,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1932,(R (R Z6555 u55 55) u119 119),Z1932,Z1932⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7159 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3647,(R (R Z7851 u55 55) u119 119),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z332,Z3883,Z332,Z332⟩,⟨Z1385,Z5537,Z1385,Z1385⟩,⟨Z2145,(R Z6787 u68 68),Z2145,Z2145⟩,⟨(R Z2998 u114 114),Z7294,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z591,Z4766,Z591,Z591⟩,⟨(R u96 Z1561 96),Z5749,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2287 112),Z6899,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3181,(R Z7442 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z771,Z5017,Z771,Z771⟩,⟨Z1800,Z6120,Z1800,Z1800⟩,⟨(R u112 Z2433 112),(R (R Z7033 u55 55) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3449,(R (R Z7737 u55 55) u119 119),Z3449,Z3449⟩⟩,⟨⟨(R u82 Z1133 82),Z5228,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1966,Z6668,Z1966,Z1966⟩,⟨(R u49 Z2687 49),(R (R (R Z7184 u55 55) u74 74) u119 119),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1140 82),Z5263,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1971,Z6688,Z1971,Z1971⟩,⟨(R u113 Z2712 113),(R (R Z7191 u74 74) u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z341,Z3984,Z341,Z341⟩,⟨Z1405,Z5547,Z1405,Z1405⟩,⟨Z2165,(R (R Z6807 u68 68) u89 89),Z2165,Z2165⟩,⟨Z3018,Z7301,Z3018,Z3018⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4789,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u32 Z1576 32),Z5761,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2308,(R Z6907 u74 74),Z2308,Z2308⟩,⟨Z3191,Z7452,Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5036,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1814,(R (R Z6192 u74 74) u89 89),Z1814,Z1814⟩,⟨Z2453,(R Z7040 u74 74),Z2453,Z2453⟩,⟨Z3460,Z7751,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1201,Z5338,Z1201,Z1201⟩,⟨Z2021,(R Z6725 u68 68),Z2021,Z2021⟩,⟨Z2780,(R Z7224 u74 74),Z2780,Z2780⟩⟩,⟨⟨Z378,Z4224,Z378,Z378⟩,⟨(R u96 Z1444 96),Z5582,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2208,(R (R Z6836 u68 68) u89 89),Z2208,Z2208⟩,⟨Z3052,(R Z7348 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z656,Z4854,Z656,Z656⟩,⟨Z1624,Z5824,Z1624,Z1624⟩,⟨Z2336,(R (R Z6928 u55 55) u119 119),Z2336,Z2336⟩,⟨(R Z3261 u119 119),(R (R Z7485 u55 55) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5086,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1850,(R Z6308 u89 89),Z1850,Z1850⟩,⟨(R u112 Z2482 112),(R Z7071 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3531,Z7773,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R u96 Z1242 96),Z5391,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),(R (R Z6749 u68 68) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2924 113),(R Z7251 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z475,Z4564,Z475,Z475⟩,⟨(R u21 Z1484 21),Z5685,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2234,(R (R (R Z6859 u55 55) u68 68) u119 119),Z2234,Z2234⟩,⟨Z3104,Z7376,Z3104,Z3104⟩⟩,⟨⟨Z697,Z4909,Z697,Z697⟩,⟨(R u96 Z1653 96),(R (R Z5938 u55 55) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2363 48),(R Z6982 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3331,(R (R Z7629 u55 55) u119 119),Z3331,Z3331⟩⟩,⟨⟨(R Z988 u81 81),Z5151,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1906,(R Z6516 u89 89),Z1906,Z1906⟩,⟨(R u113 Z2616 113),Z7130,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3613,(R (R Z7812 u55 55) u119 119),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3870,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u82 Z1351 82),Z5476,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2113,(R Z6772 u68 68),Z2113,Z2113⟩,⟨Z2978,(R Z7277 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z554,Z4737,Z554,Z554⟩,⟨(R u32 Z1534 32),Z5723,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2260 48),(R (R (R Z6879 u55 55) u68 68) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3147,(R (R Z7419 u55 55) u119 119),Z3147,Z3147⟩⟩,⟨⟨Z748,Z4975,Z748,Z748⟩,⟨(R (R Z1763 u66 66) u114 114),Z6052,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2406 48),Z7009,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3428,(R Z7711 u89 89),Z3428,Z3428⟩⟩,⟨⟨(R Z1040 u68 68),Z5194,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1951,(R (R Z6585 u55 55) u119 119),Z1951,Z1951⟩,⟨Z2671,(R (R Z7169 u55 55) u119 119),Z2671,Z2671⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3713,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u21 Z1149 21),Z5273,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1977,(R (R Z6700 u55 55) u119 119),Z1977,Z1977⟩,⟨Z2734,(R Z7195 u74 74),Z2734,Z2734⟩⟩,⟨⟨Z345,Z4024,Z345,Z345⟩,⟨(R Z1409 u89 89),Z5558,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2176,(R Z6811 u68 68),Z2176,Z2176⟩,⟨(R (R Z3025 u51 51) u57 57),Z7305,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z628,Z4797,Z628,Z628⟩,⟨(R u32 Z1580 32),Z5768,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2315,(R (R (R Z6913 u55 55) u74 74) u119 119),Z2315,Z2315⟩,⟨Z3207,Z7458,Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5045,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1821,(R (R (R Z6218 u55 55) u74 74) u119 119),Z1821,Z1821⟩,⟨(R u48 Z2460 48),(R Z7046 u74 74),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3505,Z7756,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z3771,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨(R u32 Z1210 32),Z5359,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2028 u119 119),(R Z6730 u68 68),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2785 u114 114),(R (R Z7239 u74 74) u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R Z401 u68 68),Z4308,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u96 Z1451 96),Z5624,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2219,(R Z6841 u68 68),Z2219,Z2219⟩,⟨Z3075,(R Z7352 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z660,Z4864,Z660,Z660⟩,⟨(R u32 Z1638 32),Z5833,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2340,Z6936,Z2340,Z2340⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7583 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z968,Z5111,Z968,Z968⟩,⟨Z1865,(R (R Z6334 u55 55) u119 119),Z1865,Z1865⟩,⟨(R u112 Z2487 112),Z7081,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3553,(R (R Z7783 u55 55) u119 119),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z263,Z3842,Z263,Z263⟩,⟨Z1255,Z5399,Z1255,Z1255⟩,⟨(R u112 Z2067 112),(R (R Z6757 u68 68) u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2936 113),(R Z7256 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z518,Z4616,Z518,Z518⟩,⟨Z1502,Z5692,Z1502,Z1502⟩,⟨Z2238,(R Z6863 u68 68),Z2238,Z2238⟩,⟨Z3113,(R (R Z7384 u55 55) u119 119),Z3113,Z3113⟩⟩,⟨⟨(R Z718 u74 74),Z4921,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1658 96),(R Z5992 u68 68),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2377 112),(R Z6986 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3339,(R (R (R Z7693 u55 55) u89 89) u119 119),Z3339,Z3339⟩⟩,⟨⟨Z997,Z5163,Z997,Z997⟩,⟨Z1919,(R Z6524 u89 89),Z1919,Z1919⟩,⟨Z2645,(R (R Z7141 u55 55) u119 119),Z2645,Z2645⟩,⟨Z3617,(R (R Z7819 u55 55) u119 119),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z308,Z3876,Z308,Z308⟩,⟨Z1369,Z5508,Z1369,Z1369⟩,⟨Z2131,(R Z6777 u68 68),Z2131,Z2131⟩,⟨Z2985,(R Z7282 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z561,Z4744,Z561,Z561⟩,⟨(R u96 Z1548 96),Z5733,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2274 112),(R Z6883 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3155,(R Z7434 u89 89),Z3155,Z3155⟩⟩,⟨⟨Z764,Z4996,Z764,Z764⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6085 u55 55) u119 119),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2410 48),Z7014,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3434,(R (R (R Z7719 u55 55) u89 89) u119 119),Z3434,Z3434⟩⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z5201,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z1956,Z6636,Z1956,Z1956⟩,⟨(R Z2675 u114 114),(R (R Z7177 u74 74) u89 89),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3739,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1180,Z5294,Z1180,Z1180⟩,⟨Z1995,(R Z6713 u68 68),Z1995,Z1995⟩,⟨Z2754,(R (R Z7216 u74 74) u89 89),Z2754,Z2754⟩⟩,⟨⟨Z349,Z4084,Z349,Z349⟩,⟨(R u32 Z1418 32),Z5565,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2185 u74 74),(R Z6816 u68 68),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3041,Z7327,Z3041,Z3041⟩⟩,⟨⟨Z645,Z4819,Z645,Z645⟩,⟨(R u96 Z1601 96),Z5784,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2327,Z6917,Z2327,Z2327⟩,⟨Z3224,Z7471,Z3224,Z3224⟩⟩,⟨⟨(R u82 Z920 82),Z5061,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1830,Z6244,Z1830,Z1830⟩,⟨(R u112 Z2472 112),(R Z7051 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3515,Z7760,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z161,Z3794,Z161,Z161⟩,⟨(R u32 Z1219 32),Z5365,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),(R Z6735 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2864 u55 55),(R (R Z7243 u74 74) u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u65 Z443 65),Z4492,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1458 96),Z5659,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2226,(R Z6846 u68 68),Z2226,Z2226⟩,⟨Z3081,Z7360,Z3081,Z3081⟩⟩,⟨⟨Z667,Z4881,Z667,Z667⟩,⟨(R u96 Z1644 96),Z5849,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2344,Z6944,Z2344,Z2344⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7601 u55 55) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z972,Z5132,Z972,Z972⟩,⟨Z1871,Z6348,Z1871,Z1871⟩,⟨(R u113 Z2513 113),Z7105,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3560,(R (R Z7793 u55 55) u119 119),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z277,Z3858,Z277,Z277⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5413,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),(R (R Z6762 u68 68) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2959,(R Z7266 u74 74),Z2959,Z2959⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4668,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1515 u89 89),Z5704,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2242,(R Z6869 u68 68),Z2242,Z2242⟩,⟨Z3120,Z7391,Z3120,Z3120⟩⟩,⟨⟨Z724,Z4931,Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6012 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2387 112),Z6992,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3388,(R Z7698 u89 89),Z3388,Z3388⟩⟩,⟨⟨Z1014,Z5172,Z1014,Z1014⟩,⟨Z1924,Z6548,Z1924,Z1924⟩,⟨(R (R Z2649 u50 50) u51 51),Z7151,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3639,Z7836,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3880,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1376,Z5526,Z1376,Z1376⟩,⟨Z2136,(R Z6783 u68 68),Z2136,Z2136⟩,⟨(R Z2994 u114 114),(R (R (R Z7289 u55 55) u74 74) u119 119),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z567,Z4758,Z567,Z567⟩,⟨(R u96 Z1558 96),Z5745,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2281 112),Z6892,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3163,(R Z7439 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z768,Z5013,Z768,Z768⟩,⟨Z1797,Z6100,Z1797,Z1797⟩,⟨(R u112 Z2430 112),Z7028,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3445,(R (R (R Z7728 u55 55) u89 89) u119 119),Z3445,Z3445⟩⟩,⟨⟨(R u21 Z1104 21),Z5211,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1960,Z6656,Z1960,Z1960⟩,⟨(R Z2680 u114 114),(R Z7181 u74 74),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5333,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2010,(R Z6718 u68 68),Z2010,Z2010⟩,⟨(R Z2759 u50 50),(R Z7220 u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z353,Z4152,Z353,Z353⟩,⟨(R u32 Z1430 32),Z5574,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2201,(R (R Z6831 u68 68) u89 89),Z2201,Z2201⟩,⟨Z3048,(R Z7344 u89 89),Z3048,Z3048⟩⟩,⟨⟨Z651,Z4842,Z651,Z651⟩,⟨(R u96 Z1605 96),Z5813,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2332,Z6923,Z2332,Z2332⟩,⟨Z3250,(R (R Z7479 u55 55) u119 119),Z3250,Z3250⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5078,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1844,(R (R Z6278 u55 55) u119 119),Z1844,Z1844⟩,⟨(R u112 Z2477 112),Z7061,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3524,(R (R Z7765 u55 55) u119 119),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3823,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1235 96),Z5378,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),(R (R (R Z6744 u55 55) u68 68) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2888 u119 119),(R (R Z7247 u74 74) u89 89),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z471,Z4520,Z471,Z471⟩,⟨(R u21 Z1477 21),Z5669,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2230,(R Z6853 u68 68),Z2230,Z2230⟩,⟨Z3092,Z7368,Z3092,Z3092⟩⟩,⟨⟨Z671,Z4892,Z671,Z671⟩,⟨(R u96 Z1648 96),Z5868,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2359 48),Z6963,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3322,(R (R Z7619 u55 55) u119 119),Z3322,Z3322⟩⟩,⟨⟨(R Z983 u81 81),Z5139,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6436 u55 55) u119 119),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2603 113),(R Z7122 u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3572,(R (R Z7804 u55 55) u119 119),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z289,Z3862,Z289,Z289⟩,⟨Z1317,Z5453,Z1317,Z1317⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6768 u68 68) u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7271 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z545,Z4732,Z545,Z545⟩,⟨(R u32 Z1520 32),Z5714,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2253 48),(R (R (R Z6874 u55 55) u68 68) u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3131 u57 57),(R Z7412 u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z741,Z4946,Z741,Z741⟩,⟨Z1749,(R Z6020 u68 68),Z1749,Z1749⟩,⟨Z2401,Z6999,Z2401,Z2401⟩,⟨Z3397,(R Z7706 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R u82 Z1019 82),Z5179,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1934,(R (R Z6556 u55 55) u119 119),Z1934,Z1934⟩,⟨Z2660,Z7161,Z2660,Z2660⟩,Z3649⟩⟩,⟨⟨⟨Z333,Z3885,Z333,Z333⟩,⟨Z1394,Z5539,Z1394,Z1394⟩,⟨Z2146,(R (R (R Z6789 u55 55) u68 68) u119 119),Z2146,Z2146⟩,⟨Z2999,(R Z7296 u89 89),Z2999,Z2999⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4767,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨Z1572,Z5750,Z1572,Z1572⟩,⟨Z2295,(R Z6901 u74 74),Z2295,Z2295⟩,⟨Z3182,(R Z7443 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z772,Z5019,Z772,Z772⟩,⟨Z1808,Z6152,Z1808,Z1808⟩,⟨(R u112 Z2434 112),Z7034,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3451,(R (R Z7744 u55 55) u119 119),Z3451,Z3451⟩⟩,⟨⟨(R u82 Z1134 82),Z5248,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1967,Z6672,Z1967,Z1967⟩,⟨(R u49 (R u21 Z2688 21) 49),(R Z7185 u74 74),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,Z3701⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29615 ok29615)
