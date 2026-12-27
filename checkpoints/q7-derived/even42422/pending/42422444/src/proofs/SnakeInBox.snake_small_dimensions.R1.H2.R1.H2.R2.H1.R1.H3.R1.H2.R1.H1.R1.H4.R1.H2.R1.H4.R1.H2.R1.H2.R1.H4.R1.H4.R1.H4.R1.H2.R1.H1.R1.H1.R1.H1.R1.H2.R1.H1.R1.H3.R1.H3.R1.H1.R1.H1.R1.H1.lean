import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s33083 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 3375433) (lf 115459056353306) (lf 2113602)) (node (lf 8560118009301034123400) (lf 6641602569237720039448) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12175328519692063694914) (lf 725157614727577612) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528037642313) (lf 108860778528776) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198828687) (lf 3375481) (lf 127554489745446) (lf 113811198828687)) (node (lf 103366442524836) (lf 7896044218846057807900) (lf 103366442524836) (lf 103366442524836)) (node (lf 14027399313) (lf 111059332055060) (lf 14027399313) (lf 14027399313)) (node (lf 136905775538391) (lf 135249326424076) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 48929945346057) (lf 954848888547205148) (lf 135254024044626) (lf 48929945346057)) (node (lf 4094009373) (lf 7379508369780556333096) (lf 4094009373) (lf 4094009373)) (node (lf 9076798001593970114710) (lf 17248321572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093889002893308837950) (lf 1044919782924828692) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 8191075032088930599054) (lf 1144030862041055299) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1459212463588810818) (lf 9371909862027747311674) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 8389369885) (lf 14094180434) (lf 8389369885) (lf 8389369885)) (node (lf 3244315) (lf 7305658333195195957270) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1188989886728896521) (lf 3162451) (lf 107763145932836) (lf 1188989886728896521)) (node (lf 11611185293) (lf 7822320290746845429784) (lf 11611185293) (lf 11611185293)) (node (lf 121509793849541) (lf 1044923633632083980) (lf 121509793849541) (lf 121509793849541)) (node (lf 1080992018976014504) (lf 1125974681821478920) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 82209907429036952849072136) (lf 3473789) (lf 9076707919149887209540) (lf 82209907429036952849072136)) (node (lf 135802102669479) (lf 9371927859933582409756) (lf 135802102669479) (lf 135802102669479)) (node (lf 8043744303020015894674) (lf 1157515274254319638) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775456473) (lf 82472901722126) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1270064574955225115) (lf 783718698635870248) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228309039) (lf 9150548923247225389096) (lf 4228309039) (lf 4228309039)) (node (lf 14564368585) (lf 17248337958) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 1107976775717404692) (lf 3195139) (lf 3195139))) (node (node (lf 160532187643941) (lf 7379400270195359711248) (lf 160532187643941) (lf 160532187643941)) (node (lf 1630279) (lf 9372062994310682837068) (lf 1630279) (lf 1630279)) (node (lf 6376054863) (lf 137449758998636) (lf 6376054863) (lf 6376054863)) (node (lf 3309861) (lf 108861718052886) (lf 3309861) (lf 3309861)))) (node (node (node (lf 24740957921293) (lf 3490139) (lf 115459727441956) (lf 24740957921293)) (node (lf 1433743) (lf 6641539521041959993372) (lf 1433743) (lf 1433743)) (node (lf 14027448523) (lf 738678859104550926) (lf 14027448523) (lf 14027448523)) (node (lf 13429788191944845393964) (lf 84671790792716) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 29139004497941) (lf 927820693310562320) (lf 9076707920249398837318) (lf 29139004497941)) (node (lf 8120639529) (lf 7822230222052832739358) (lf 8120639529) (lf 8120639529)) (node (lf 118761551708356) (lf 1125988427595989014) (lf 118761551708356) (lf 118761551708356)) (node (lf 67627146502203) (lf 9076680867865308987406) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1286173) (lf 819750794189783086) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 8043708253324154880046) (lf 516157) (lf 516157)) (node (lf 67626072629275) (lf 13154656324) (lf 67626072629275) (lf 67626072629275)) (node (lf 3178761) (lf 945866977925742612) (lf 3178761) (lf 3178761))) (node (node (lf 161631833538599) (lf 9371765723749927010320) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259970569) (lf 9372081028500401651824) (lf 57729259970569) (lf 57729259970569)) (node (lf 778329) (lf 9076437670186895654920) (lf 778329) (lf 778329)) (node (lf 3506479) (lf 1125982378402873366) (lf 3506479) (lf 3506479)))) (node (node (node (lf 918820095555379332) (lf 3211625) (lf 7748524314949199642662) (lf 918820095555379332)) (node (lf 11879686289) (lf 6641602571436743295004) (lf 11879686289) (lf 11879686289)) (node (lf 7583965263) (lf 1125988427059118094) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279994892218925104) (lf 7453376395475658784780) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 87421443301523) (lf 900803493190197272) (lf 115462277578826) (lf 87421443301523)) (node (lf 67624193450011) (lf 9297996769550045495326) (lf 67624193450011) (lf 67624193450011)) (node (lf 119311441748119) (lf 1107974029354909722) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 1044913186124136462) (lf 2072701) (lf 2072701))) (node (node (lf 34636696870935) (lf 1144014369366499382) (lf 34636696870935) (lf 34636696870935)) (node (lf 1450145) (lf 9371864823832450269238) (lf 1450145) (lf 1450145)) (node (lf 138003407855771) (lf 1157560357452955718) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490065) (lf 137447141638164) (lf 3490065) (lf 3490065))) (node (node (lf 101716168335525) (lf 7600761203478323494936) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 747686057956655112) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105561) (lf 9076491713382424199176) (lf 2105561) (lf 2105561)) (node (lf 3473729) (lf 882790196608270362) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 9463472261) (lf 3539273) (lf 135250265948186) (lf 9463472261)) (node (lf 12483674284) (lf 7527055291976643887128) (lf 12483674284) (lf 12483674284)) (node (lf 119860459299010) (lf 725162012774154252) (lf 119860459299010) (lf 119860459299010)) (node (lf 1621357445551554600) (lf 909801898767892488) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 927837191354318991) (lf 3473785) (lf 137450094542886) (lf 927837191354318991)) (node (lf 12617949348) (lf 9297996768450533867548) (lf 12617949348) (lf 12617949348)) (node (lf 1522263958689046594) (lf 127552006717460) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 140204310421687) (lf 909805195020632078) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 101715094462601) (lf 1134992876326379548) (lf 135255500439656) (lf 101715094462601)) (node (lf 12685107373) (lf 7379517376979811090472) (lf 12685107373) (lf 12685107373)) (node (lf 8120901719) (lf 882796797234806822) (lf 8120901719) (lf 8120901719)) (node (lf 9445881521099733975230) (lf 891802890870751252) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1318945) (lf 1144046259834699888) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 9371927876426256826426) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853149) (lf 1157562557281550418) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 91269531746326) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110511187370117) (lf 3293523) (lf 7748524313849688014884) (lf 110511187370117)) (node (lf 846773498580074636) (lf 7896134288639582126104) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793800333) (lf 9395511308) (lf 121509793800333) (lf 121509793800333)) (node (lf 8255283307) (lf 7748272099076415275020) (lf 8255283307) (lf 8255283307))) (node (node (lf 114908697059465) (lf 3383707) (lf 9076743947946906239044) (lf 114908697059465)) (node (lf 135801968320663) (lf 6862945487022662680606) (lf 135801968320663) (lf 135801968320663)) (node (lf 1744981) (lf 1157533965952270358) (lf 1744981) (lf 1744981)) (node (lf 9445854497302006923448) (lf 90169483231246) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 102815008792731) (lf 927833887450095656) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341871) (lf 7822230229749414133804) (lf 8523341871) (lf 8523341871)) (node (lf 14564270233) (lf 1157562554328760358) (lf 14564270233) (lf 14564270233)) (node (lf 3260675) (lf 945863679390810132) (lf 3260675) (lf 3260675))) (node (node (lf 99517145063557) (lf 6862900443329807499280) (lf 99517145063557) (lf 99517145063557)) (node (lf 1468220762355195970) (lf 9150548947436481200212) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 8523603999) (lf 1157562559697469558) (lf 8523603999) (lf 8523603999)) (node (lf 3227943) (lf 8560199059796312801302) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1207006483456327693) (lf 3440993) (lf 1107975676206350372) (lf 1207006483456327693)) (node (lf 3288719401) (lf 7600770212876601507868) (lf 3288719401) (lf 3288719401)) (node (lf 122609439695047) (lf 882794047180668942) (lf 122609439695047) (lf 122609439695047)) (node (lf 16174932143) (lf 738667311950757900) (lf 16174932143) (lf 16174932143))) (node (node (lf 1243022086335823893) (lf 1080943082922860560) (lf 115462009143366) (lf 1243022086335823893)) (node (lf 12416639129) (lf 7600878300367170224158) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587207) (lf 747686059164614682) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204713140411) (lf 108861181181966) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 85837127537679366701088780) (lf 963865983540813870) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788214909369626001440) (lf 8043618184630142189620) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 121510733439179) (lf 909835987185123398) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178765) (lf 1107996566926999572) (lf 3178765) (lf 3178765))) (node (node (lf 11678318759) (lf 8043681215233716191248) (lf 11678318759) (lf 11678318759)) (node (lf 99135754527527676485861384) (lf 17247862817) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1056857) (lf 882780298318872584) (lf 1056857) (lf 1056857)) (node (lf 3277107) (lf 7305649328194964455450) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7527046286980976582788) (lf 3342701) (lf 9224263840848648126502) (lf 7527046286980976582788)) (node (lf 16174686353) (lf 7379481341585722294300) (lf 16174686353) (lf 16174686353)) (node (lf 5436448785) (lf 141297579147284) (lf 5436448785) (lf 5436448785)) (node (lf 16846348531) (lf 108861046964236) (lf 16846348531) (lf 16846348531))) (node (node (lf 118209782161559) (lf 981868287690825752) (lf 127556905664586) (lf 118209782161559)) (node (lf 16845873339) (lf 9371864810638310735902) (lf 16845873339) (lf 16845873339)) (node (lf 122609976631495) (lf 747687708901818404) (lf 122609976631495) (lf 122609976631495)) (node (lf 14020102025499227422780) (lf 137448483930126) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 52231030431771) (lf 927851479636181059) (lf 52231030431771) (lf 52231030431771)) (node (lf 1597507) (lf 9150566945342316298294) (lf 1597507) (lf 1597507)) (node (lf 9224371956933029675162) (lf 945866983227408458) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293461) (lf 7231817313704694988822) (lf 3293461) (lf 3293461))) (node (node (lf 101716168335497) (lf 6641539518842936737816) (lf 101716168335497) (lf 101716168335497)) (node (lf 7969930299079227113608) (lf 945844441561317384) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9445732885817342951584) (lf 9224110701968642834440) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3178821) (lf 7748524308352129875994) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 13221601413) (lf 3260747) (lf 7453232293481722200100) (lf 13221601413)) (node (lf 1417261) (lf 7896017195049270280216) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1157515273583230988) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899561) (lf 945830695786921992) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 26939175854093) (lf 3219847) (lf 891820485607211076) (lf 26939175854093)) (node (lf 4228309031) (lf 9371864809538799108124) (lf 4228309031) (lf 4228309031)) (node (lf 118211795902611) (lf 1318932) (lf 118211795902611) (lf 118211795902611)) (node (lf 1144050661371822262) (lf 9529622542) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 7969822190145161576584) (lf 819741998096760862) (lf 1126035154961088620) (lf 7969822190145161576584)) (node (lf 12685058205) (lf 8855256902879259574312) (lf 12685058205) (lf 12685058205)) (node (lf 5973385241) (lf 909818394999078950) (lf 5973385241) (lf 5973385241)) (node (lf 1056889) (lf 11006148628) (lf 1056889) (lf 1056889))) (node (node (lf 270353) (lf 6198790635077291409424) (lf 270353) (lf 270353)) (node (lf 125908377247941) (lf 8855365006862502707272) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353229) (lf 17248878696) (lf 16980353229) (lf 16980353229)) (node (lf 3522845) (lf 7453367393773962166294) (lf 3522845) (lf 3522845)))) (node (node (node (lf 110512261177481) (lf 3473749) (lf 9224263839749136498724) (lf 110512261177481)) (node (lf 11879702695) (lf 8855419023669752184856) (lf 11879702695) (lf 11879702695)) (node (lf 990904631520952460) (lf 1107974028415385612) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722712141) (lf 909804095509004300) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7674566190327676371080) (lf 3539327) (lf 13154222148) (lf 7674566190327676371080)) (node (lf 1107986675685179542) (lf 7527046288075924013086) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51132995510293) (lf 1044923634303172630) (lf 51132995510293) (lf 51132995510293)) (node (lf 69827377979483) (lf 91268994875406) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120407194820755) (lf 810742495423397932) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325087) (lf 9371864818334892130348) (lf 12819325087) (lf 12819325087)) (node (lf 67626206978075) (lf 909834881834975265) (lf 67626206978075) (lf 67626206978075)) (node (lf 3326211) (lf 1107993268392067092) (lf 3326211) (lf 3326211))) (node (node (lf 1026915284316102788) (lf 8043492064049366286352) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 113263121064130) (lf 9298140915524447191126) (lf 113263121064130) (lf 113263121064130)) (node (lf 14967070879) (lf 5682236760618164142088) (lf 14967070879) (lf 14967070879)) (node (lf 3424553) (lf 9224281846451064619030) (lf 3424553) (lf 3424553)))) (node (node (node (lf 95118293082253) (lf 3539297) (lf 7305793449980110340134) (lf 95118293082253)) (node (lf 3288670225) (lf 9150296715071022415900) (lf 3288670225) (lf 3288670225)) (node (lf 122609439694991) (lf 909815644944941070) (lf 122609439694991) (lf 122609439694991)) (node (lf 16107815086) (lf 747674511205515276) (lf 16107815086) (lf 16107815086))) (node (node (lf 30238650343447) (lf 702645109250031640) (lf 9076843028238220197958) (lf 30238650343447)) (node (lf 16711622837) (lf 7379535385880762466334) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003847) (lf 1157533966220705818) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578857147) (lf 909805197302775822) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 121506572230797) (lf 900818886352986164) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105535) (lf 9372080995515052818484) (lf 2105535) (lf 2105535)) (node (lf 121510733373595) (lf 1157552660871446598) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 14093533204) (lf 3211535) (lf 3211535))) (node (node (lf 26940786663461) (lf 9372080975723843518480) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 725157614459142152) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827025) (lf 74774038609928) (lf 1827025) (lf 1827025)) (node (lf 3424565) (lf 9224110711864247484442) (lf 3424565) (lf 3424565)))) (node (node (node (lf 43433863553039) (lf 3457393) (lf 111061815083046) (lf 43433863553039)) (node (lf 20535787572) (lf 8043591149838238384156) (lf 20535787572) (lf 20535787572)) (node (lf 14027448525) (lf 141298384551956) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 111060070252556) (lf 2023543) (lf 2023543))) (node (node (lf 819742003801809042) (lf 1143997876692082712) (lf 1126010965705195594) (lf 819742003801809042)) (node (lf 1126004373065261210) (lf 9298122870339612098590) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804653068487) (lf 891802896977936420) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153060609606779068) (lf 909809593067159572) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 86441664234464075638292494) (lf 1135017065582231619) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 680003) (lf 9298276005921082507318) (lf 680003) (lf 680003)) (node (lf 6241869909) (lf 17248632906) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 9076491721079005593622) (lf 3277079) (lf 3277079))) (node (node (lf 101716168319113) (lf 7600770210677578252312) (lf 101716168319113) (lf 101716168319113)) (node (lf 50033081294923) (lf 88519813726216) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876163) (lf 91268592222216) (lf 1876163) (lf 1876163)) (node (lf 3293509) (lf 9224263834251578359834) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 40133852274697) (lf 3359055) (lf 7305793448880598712356) (lf 40133852274697)) (node (lf 90673421238059478307602444) (lf 9371765728147973521432) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59929625468941) (lf 891801246301208588) (lf 59929625468941) (lf 59929625468941)) (node (lf 132506789159081) (lf 1044909887589253128) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 44531361882121) (lf 3375485) (lf 7748542345840383574084) (lf 44531361882121)) (node (lf 7986405399) (lf 9371909845535072895004) (lf 7986405399) (lf 7986405399)) (node (lf 133605361377491) (lf 141303753916436) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 7231799294908138962958) (lf 2039929) (lf 2039929))) (node (node (lf 50029859676187) (lf 963857187447791646) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 7896107275837910876200) (lf 4228341815) (lf 4228341815)) (node (lf 14564384981) (lf 1157552658723962918) (lf 14564384981) (lf 14564384981)) (node (lf 2105593) (lf 909818389160312852) (lf 2105593) (lf 2105593))) (node (node (lf 1319057) (lf 8043465042451602014224) (lf 1319057) (lf 1319057)) (node (lf 7822338331541218279556) (lf 9372026963314640552008) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376087639) (lf 1319020) (lf 6376087639) (lf 6376087639)) (node (lf 3178789) (lf 9076680872263355498518) (lf 3178789) (lf 3178789)))) (node (node (node (lf 900812294115631236) (lf 3473751) (lf 111061680865316) (lf 900812294115631236)) (node (lf 11745419407) (lf 9372080980121890029592) (lf 11745419407) (lf 11745419407)) (node (lf 12322848423588720623686) (lf 141296773791758) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 68727060930605) (lf 82472767504396) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403111059) (lf 756683906732064784) (lf 137452107808836) (lf 10403111059)) (node (lf 3825639465) (lf 6862972508620426952734) (lf 3825639465) (lf 3825639465)) (node (lf 119311307530437) (lf 10805755926) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727731871803) (lf 7748515294555805351950) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 981871590655615122) (lf 954857684640227372) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114325175) (lf 7600878309163263246382) (lf 17114325175) (lf 17114325175)) (node (lf 67626341195803) (lf 1157540566109143108) (lf 67626341195803) (lf 67626341195803)) (node (lf 3482023) (lf 108858899480596) (lf 3482023) (lf 3482023))) (node (node (lf 30239724216359) (lf 6715398548333900709904) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 9372081014206750490710) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114587343) (lf 7748272096877392019464) (lf 17114587343) (lf 17114587343)) (node (lf 3375405) (lf 127553416003606) (lf 3375405) (lf 3375405)))) (node (node (node (lf 112710479093893) (lf 3260771) (lf 107763280150566) (lf 112710479093893)) (node (lf 11879702697) (lf 6715371533333206204444) (lf 11879702697) (lf 11879702697)) (node (lf 13893165199) (lf 88520216379406) (lf 13893165199) (lf 13893165199)) (node (lf 62129722695729) (lf 7453367388276404027404) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1252030385236410391) (lf 783709902542848024) (lf 1126008766681940038) (lf 1252030385236410391)) (node (lf 1531963) (lf 7896044219945569435678) (lf 1531963) (lf 1531963)) (node (lf 103366625961301253300994070) (lf 1157552657918656538) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144052860663513274) (lf 945833994321805326) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 8117414157133615939724) (lf 1135006070465912884) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105533) (lf 9297996782744185028662) (lf 2105533) (lf 2105533)) (node (lf 138003676356811) (lf 13288874054) (lf 138003676356811) (lf 138003676356811)) (node (lf 3375377) (lf 15570108436) (lf 3375377) (lf 3375377))) (node (node (lf 57727112241161) (lf 6641530511643681980440) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 725164211529007112) (lf 128106595147913) (lf 128106595147913)) (node (lf 1810641) (lf 6125012661583527231496) (lf 1810641) (lf 1810641)) (node (lf 3350935) (lf 9076545766473557393434) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1216014783430656015) (lf 3211639) (lf 115459861659686) (lf 1216014783430656015)) (node (lf 3825639445) (lf 9150404801462079504412) (lf 3825639445) (lf 3825639445)) (node (lf 14027432137) (lf 108860308766740) (lf 14027432137) (lf 14027432137)) (node (lf 69826975031351) (lf 115458116829196) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386419851410) (lf 810733699330375708) (lf 9224416987425234813010) (lf 963870386419851410)) (node (lf 4094124061) (lf 9371927861033094037534) (lf 4094124061) (lf 4094124061)) (node (lf 8191327264458147414166) (lf 1044925284308811812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243728991) (lf 1125982378402168852) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 87421577519247) (lf 1117005965339246659) (lf 87421577519247) (lf 87421577519247)) (node (lf 1728707) (lf 8043699252721969889338) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 1126010968322555978) (lf 6241820749) (lf 6241820749)) (node (lf 3473689) (lf 738672809508896790) (lf 3473689) (lf 3473689))) (node (node (lf 6789194545579406164104) (lf 6715371531134182948888) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99740291233317385855918146) (lf 1107974028146950152) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15638241445) (lf 107761266884616) (lf 15638241445) (lf 15638241445)) (node (lf 3227975) (lf 111061009776666) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 1204357) (lf 3424585) (lf 127553684439066) (lf 1204357)) (node (lf 8560118009301034107016) (lf 7527046284777389129752) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 120410416455883) (lf 1157503178955145228) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642281) (lf 9224263824355973709832) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95668115996815) (lf 3408249) (lf 11140956198) (lf 95668115996815)) (node (lf 103366442524836) (lf 8043618171436002656284) (lf 103366442524836) (lf 103366442524836)) (node (lf 16174948497) (lf 115459526115348) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672215) (lf 137448349712396) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 84628054252200188107210772) (lf 963856087936163868) (lf 137453047332946) (lf 84628054252200188107210772)) (node (lf 8389107757) (lf 7527082322370501181480) (lf 8389107757) (lf 8389107757)) (node (lf 1777753) (lf 1157560355171254308) (lf 1777753) (lf 1777753)) (node (lf 17114816759) (lf 10334978068) (lf 17114816759) (lf 17114816759))) (node (node (lf 8191210140627843104918) (lf 1080981565829988419) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1459212463857246274) (lf 8855419042361449857082) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 14832853205) (lf 14093918290) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 7453232285785140805654) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1188989886728962057) (lf 3195219) (lf 9076680879959936892964) (lf 1188989886728962057)) (node (lf 12684992653) (lf 8043681219631762702360) (lf 12684992653) (lf 12684992653)) (node (lf 112713566560397) (lf 1157552656979132428) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117020815994978472) (lf 135249057988616) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 82209907429036952849055752) (lf 3506557) (lf 9224281871739832057924) (lf 82209907429036952849055752)) (node (lf 135802102669463) (lf 9372026939125384740892) (lf 135802102669463) (lf 135802102669463)) (node (lf 8929188018558074372242) (lf 747686058896179222) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775456441) (lf 7231817309306648477710) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1270064576834273307) (lf 810740296400142376) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228309023) (lf 9372026945722454507560) (lf 4228309023) (lf 4228309023)) (node (lf 16711885013) (lf 1107976778603741222) (lf 16711885013) (lf 16711885013)) (node (lf 3219847) (lf 1125991174495322132) (lf 3219847) (lf 3219847))) (node (node (lf 160532187676709) (lf 8043483056850111528976) (lf 160532187676709) (lf 160532187676709)) (node (lf 47834058006599) (lf 9372081008709192351820) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604055) (lf 16510099574) (lf 8523604055) (lf 8523604055)) (node (lf 3326245) (lf 9076689879462610255894) (lf 3326245) (lf 3326245)))) (node (node (node (lf 42333143965709) (lf 3318163) (lf 1044925280752042020) (lf 42333143965709)) (node (lf 105015105872015) (lf 6862900449926877265948) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 738668412871671822) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788193594314162220) (lf 9076491715581447454732) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 46731190542357) (lf 954842291477438480) (lf 9224281872839343685702) (lf 46731190542357)) (node (lf 8120639513) (lf 7896017198347805163550) (lf 8120639513) (lf 8120639513)) (node (lf 120960574963908) (lf 1157562553255018518) (lf 120960574963908) (lf 120960574963908)) (node (lf 13946297033705294348346) (lf 7453376396575170412558) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 15944730714125) (lf 927837185984978990) (lf 15944730714125) (lf 15944730714125)) (node (lf 516153) (lf 7896026217641687826484) (lf 516153) (lf 516153)) (node (lf 104576584825608357357961290) (lf 17248583748) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 1044946171204288532) (lf 3211529) (lf 3211529))) (node (node (lf 100617059377319) (lf 8043618164838932889616) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485877828) (lf 9372081032898448162936) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 778321) (lf 675614712372822024) (lf 778321) (lf 778321)) (node (lf 3162419) (lf 135249997512726) (lf 3162419) (lf 3162419)))) (node (node (node (lf 918828891648401540) (lf 3342697) (lf 891803992932794406) (lf 918828891648401540)) (node (lf 16174686381) (lf 7822194192156302082076) (lf 16174686381) (lf 16174686381)) (node (lf 5436465169) (lf 88520752545812) (lf 5436465169) (lf 5436465169)) (node (lf 16175145169) (lf 7748524300655548481548) (lf 16175145169) (lf 16175145169))) (node (node (lf 100615582834835) (lf 918817891968114712) (lf 9076743951245441122378) (lf 100615582834835)) (node (lf 8254873627) (lf 9371783745845017919518) (lf 8254873627) (lf 8254873627)) (node (lf 135804250415303) (lf 1157560354500165658) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732019293) (lf 127552879132686) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52228882915351) (lf 1144021519950659638) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105521) (lf 7896161326730020814902) (lf 2105521) (lf 2105521)) (node (lf 138003407790235) (lf 1126008766681628705) (lf 138003407790235) (lf 138003407790235)) (node (lf 3522833) (lf 16509747220) (lf 3522833) (lf 3522833))) (node (node (lf 92919941079177) (lf 7895909108658213191704) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 882794046778015752) (lf 128106595131529) (lf 128106595131529)) (node (lf 1777825) (lf 7453223270889304653832) (lf 1777825) (lf 1777825)) (node (lf 3506497) (lf 107762474844186) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 11074084997) (lf 3162443) (lf 137449289236506) (lf 11074084997)) (node (lf 1425580) (lf 8043564126041450856472) (lf 1425580) (lf 1425580)) (node (lf 119860593516738) (lf 1157507577001721868) (lf 119860593516738) (lf 119860593516738)) (node (lf 136905372803301) (lf 111059801817096) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 113261375897743) (lf 3506553) (lf 7453376426261984362564) (lf 113261375897743)) (node (lf 103366442524836) (lf 9371783744745506291740) (lf 103366442524836) (lf 103366442524836)) (node (lf 1522266157712302146) (lf 141302814277652) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 135805995245751) (lf 945833992576466958) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119307280507017) (lf 1144000075715338268) (lf 137454523727976) (lf 119307280507017)) (node (lf 12685107357) (lf 7527091329569755938856) (lf 12685107357) (lf 12685107357)) (node (lf 5973401625) (lf 1157532867514368038) (lf 5973401625) (lf 5973401625)) (node (lf 2105473) (lf 909817289648668692) (lf 2105473) (lf 2105473))) (node (node (lf 270367) (lf 1144052856904466556) (lf 270367) (lf 270367)) (node (lf 125908377215173) (lf 9372026955618059157562) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832804045) (lf 127554154233960) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 9076545764274534137878) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110512261111941) (lf 3342675) (lf 8560181053094384680996) (lf 110512261111941)) (node (lf 1433647) (lf 8043708241229526974488) (lf 1433647) (lf 1433647)) (node (lf 990906280989769924) (lf 10805673996) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7315742795) (lf 639588120148426764) (lf 7315742795) (lf 7315742795))) (node (node (lf 97316510998665) (lf 3441023) (lf 9224317900536851087428) (lf 97316510998665)) (node (lf 855785096552431766) (lf 7895963155152276619294) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 48933972369477) (lf 909815645481811990) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058409375531192) (lf 9076536752677232869390) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 102814874558611) (lf 954870334661230632) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341855) (lf 9371765739143089799212) (lf 8523341855) (lf 8523341855)) (node (lf 16711884953) (lf 891820483057057825) (lf 16711884953) (lf 16711884953)) (node (lf 3285391) (lf 1044942872669356052) (lf 3285391) (lf 3285391))) (node (node (lf 125906229502117) (lf 7379409277394614468624) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468220762757849154) (lf 9371909876321398472788) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 14967070935) (lf 7453115184498247565320) (lf 14967070935) (lf 14967070935)) (node (lf 3260711) (lf 909809595349286934) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1207006484530069517) (lf 3473761) (lf 1125990074984267812) (lf 1207006484530069517)) (node (lf 3288719377) (lf 7895918118056491204636) (lf 3288719377) (lf 3288719377)) (node (lf 13893198023) (lf 891801246435426318) (lf 13893198023) (lf 13893198023)) (node (lf 17114456239) (lf 90169349013516) (lf 17114456239) (lf 17114456239))) (node (node (lf 1243039680132481045) (lf 1116971880478695440) (lf 9076743949046417866822) (lf 1243039680132481045)) (node (lf 16711622839) (lf 8043600158137004769310) (lf 16711622839) (lf 16711622839)) (node (lf 48934106587159) (lf 1157516374034399258) (lf 48934106587159) (lf 48934106587159)) (node (lf 139105067229371) (lf 9076689875064563744782) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 85837127663781805736280084) (lf 981880382318731310) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564857) (lf 9371864822732938641460) (lf 1564857) (lf 1564857)) (node (lf 138003542139091) (lf 909835985037639750) (lf 138003542139091) (lf 138003542139091)) (node (lf 3244301) (lf 1126010965704917012) (lf 3244301) (lf 3244301))) (node (node (lf 12215189671) (lf 9371864802941729341456) (lf 12215189671) (lf 12215189671)) (node (lf 114912455614661) (lf 2105377) (lf 114912455614661) (lf 114912455614661)) (node (lf 106390194915959185433296928) (lf 891787497707831304) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309875) (lf 7453223280784909303834) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1171471) (lf 3285391) (lf 7748542329347709157414) (lf 1171471)) (node (lf 3959873589) (lf 8043564128240474112028) (lf 3959873589) (lf 3959873589)) (node (lf 7583965257) (lf 90170758299668) (lf 7583965257) (lf 7583965257)) (node (lf 16577880275) (lf 9224263826554996965388) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488019) (lf 1080947480969371672) (lf 9076843030437243453514) (lf 100615985488019)) (node (lf 12819325083) (lf 7896134291938117009438) (lf 12819325083) (lf 12819325083)) (node (lf 135804116164807) (lf 1157516374705487908) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 738672804676943892) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 34636696838159) (lf 963880277192015939) (lf 34636696838159) (lf 34636696838159)) (node (lf 565315) (lf 9298140897932261146678) (lf 565315) (lf 565315)) (node (lf 9224371956933029609626) (lf 1044946171204288545) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326229) (lf 7453178242589612261398) (lf 3326229) (lf 3326229))) (node (node (lf 128105521160359) (lf 6862900447727854010392) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769480) (lf 1157540562082611208) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 876611) (lf 7231871349203642138632) (lf 876611) (lf 876611)) (node (lf 3195205) (lf 8560181047596826542106) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 13221798021) (lf 3293515) (lf 747687705345048612) (lf 13221798021)) (node (lf 59926672416781) (lf 8043591147639215128600) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710733) (lf 747686058225090572) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108474212521) (lf 115457848393736) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 26939175854089) (lf 3277179) (lf 108864805060676) (lf 26939175854089)) (node (lf 7986470967) (lf 8043735265026314502172) (lf 7986470967) (lf 7986470967)) (node (lf 133605361361107) (lf 1056788) (lf 133605361361107) (lf 133605361361107)) (node (lf 1117028513516011702) (lf 1107963581577723918) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 972878685320454280) (lf 837756396606275614) (lf 137455463252086) (lf 972878685320454280)) (node (lf 12684992669) (lf 9150404808059149271080) (lf 12684992669) (lf 12684992669)) (node (lf 8120901705) (lf 945847192018108454) (lf 8120901705) (lf 8120901705)) (node (lf 1056881) (lf 1107975676205760532) (lf 1056881) (lf 1056881))) (node (node (lf 1319071) (lf 7379382255796850196496) (lf 1319071) (lf 1319071)) (node (lf 117111747289221) (lf 8855392028460266979400) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832738461) (lf 1157560359734657128) (lf 14832738461) (lf 14832738461)) (node (lf 3359007) (lf 7748515298953851863062) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110512261243017) (lf 3539285) (lf 7748542328248197529636) (lf 110512261243017)) (node (lf 11879702671) (lf 9150566928849641881624) (lf 11879702671) (lf 11879702671)) (node (lf 990906280989720716) (lf 1125988426924900364) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129722712109) (lf 9395404812) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 7674638256168252850316) (lf 684626312694005776) (lf 1107993268392394820) (lf 7674638256168252850316)) (node (lf 1107989974220062870) (lf 7895981169550786134046) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12544200349672429731908) (lf 1157552657650221078) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 69827377979451) (lf 9224119712466432475150) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120409073901723) (lf 837764093187670060) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325179) (lf 9372026947921477763116) (lf 17114325179) (lf 17114325179)) (node (lf 67626341195859) (lf 909834887673495620) (lf 67626341195859) (lf 67626341195859)) (node (lf 3350935) (lf 1126007667169984532) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682362613892) (lf 6641584550441164013584) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117661167575234) (lf 9371927891819419615318) (lf 117661167575234) (lf 117661167575234)) (node (lf 14967038159) (lf 7231763262812585050120) (lf 14967038159) (lf 14967038159)) (node (lf 3457321) (lf 945838392368316438) (lf 3457321) (lf 3457321)))) (node (node (node (lf 112710479126669) (lf 3162467) (lf 7453367402570055188518) (lf 112710479126669)) (node (lf 7583703081) (lf 9297870667660967264284) (lf 7583703081) (lf 7583703081)) (node (lf 13893197967) (lf 909805198712061966) (lf 13893197967) (lf 13893197967)) (node (lf 17047339182) (lf 91268860657676) (lf 17047339182) (lf 17047339182))) (node (node (lf 47830836387863) (lf 711652308504789016) (lf 9224416980828165046342) (lf 47830836387863)) (node (lf 12416524441) (lf 7527109338470707314718) (lf 12416524441) (lf 12416524441)) (node (lf 47834326425623) (lf 909815645750247450) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578660539) (lf 111060204470286) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 846764701413228684) (lf 918833285130903604) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1548473) (lf 7896044233139708969014) (lf 1548473) (lf 1548473)) (node (lf 122610245066955) (lf 108862456561734) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 1108000964973576212) (lf 3244303) (lf 3244303))) (node (node (lf 31338833174565) (lf 5829873772398985314328) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614601) (lf 88519813005320) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105567) (lf 9126969352) (lf 2105567) (lf 2105567)) (node (lf 3522871) (lf 7453232287984164061210) (lf 3522871) (lf 3522871)))) (node (node (node (lf 43433863667727) (lf 3482023) (lf 9076707902657212792870) (lf 43433863667727)) (node (lf 20535787574) (lf 9371756723147742019612) (lf 20535787574) (lf 20535787574)) (node (lf 14027448521) (lf 107762944606228) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511255) (lf 9076707888363561631756) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 963857191877664914) (lf 711654507528044572) (lf 135253487173706) (lf 963857191877664914)) (node (lf 1548349) (lf 8855419026968287068190) (lf 1548349) (lf 1548349)) (node (lf 122609976533143) (lf 909817295487451172) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153060609606779068) (lf 1044917583901540372) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 86441664369572614550798358) (lf 1144026463994478659) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1614019) (lf 9372062982216054931510) (lf 1614019) (lf 1614019)) (node (lf 6241869901) (lf 1107996569813041226) (lf 6241869901) (lf 6241869901)) (node (lf 3293463) (lf 9224065673668950442006) (lf 3293463) (lf 3293463))) (node (node (lf 128105521160357) (lf 7895918115857467949080) (lf 128105521160357) (lf 128105521160357)) (node (lf 58829174317131) (lf 141296371859464) (lf 58829174317131) (lf 58829174317131)) (node (lf 1990851) (lf 9224119709167897591816) (lf 1990851) (lf 1990851)) (node (lf 3342661) (lf 7748542322750639390746) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 40134926016521) (lf 3440975) (lf 7453367401470543560740) (lf 40134926016521)) (node (lf 11879686309) (lf 7379535382582227583000) (lf 11879686309) (lf 11879686309)) (node (lf 100344237589254090412032012) (lf 909815644810723340) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835670185) (lf 127552476479496) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 44533509398537) (lf 3391869) (lf 8560199085085080240196) (lf 44533509398537)) (node (lf 65424633159703) (lf 8855419025868775440412) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410953375891) (lf 137449758998548) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259286072) (lf 7453160223793056235534) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 50031738724379) (lf 1080950779504255006) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 9371846801737359360040) (lf 4228341807) (lf 4228341807)) (node (lf 14564384969) (lf 91270270517286) (lf 14564384969) (lf 14564384969)) (node (lf 2105585) (lf 1044926379994693652) (lf 2105585) (lf 2105585))) (node (node (lf 1351717) (lf 5829873768000938803216) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 9372062992111659581512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376087631) (lf 2105452) (lf 6376087631) (lf 6376087631)) (node (lf 3195173) (lf 9224254824853300346902) (lf 3195173) (lf 3195173)))) (node (node (node (lf 900812294652502148) (lf 3539287) (lf 9076707901557701165092) (lf 900812294652502148)) (node (lf 1433767) (lf 6198817663272125448220) (lf 1433767) (lf 1433767)) (node (lf 12322785372643846045710) (lf 725162012908371982) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 62129722466349) (lf 9076473701182937939980) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 783705504496336912) (lf 7748542346939895201862) (lf 14161207443)) (node (lf 3825639449) (lf 8043564129339985739806) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 17248206870) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827243630683) (lf 8560172033800502018062) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 981886983952629915) (lf 963864884029186092) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819226783) (lf 8043618181331607306286) (lf 12819226783) (lf 12819226783)) (node (lf 67626072694859) (lf 1044942876494856260) (lf 67626072694859) (lf 67626072694859)) (node (lf 3514795) (lf 13288128532) (lf 3514795) (lf 3514795))) (node (node (lf 1324087980348211239) (lf 8043564121643404345360) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259987013) (lf 9372026973210245202010) (lf 57729259987013) (lf 57729259987013)) (node (lf 14966972575) (lf 8559928836122088685576) (lf 14966972575) (lf 14966972575)) (node (lf 3391789) (lf 9076843001849941131286) (lf 3391789) (lf 3391789)))) (node (node (node (lf 112711552835717) (lf 3309923) (lf 9076680881059448520742) (lf 112711552835717)) (node (lf 11879702673) (lf 6862945485923151052828) (lf 11879702673) (lf 11879702673)) (node (lf 8191291231262545068174) (lf 10805690382) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132188991536) (lf 7748515293456293724172) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1252047977422454807) (lf 810731500307120152) (lf 135253218738246) (lf 1252047977422454807)) (node (lf 4094124059) (lf 8043618172535514284062) (lf 4094124059) (lf 4094124059)) (node (lf 103367511432038939215151126) (lf 88521021685786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144052860663316666) (lf 115458251046926) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 990895282853224588) (lf 1144013269854871604) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515697) (lf 8855337975369133785142) (lf 1515697) (lf 1515697)) (node (lf 122610245001371) (lf 13288611910) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408145) (lf 1108013059601661972) (lf 3408145) (lf 3408145))) (node (node (lf 26940786647049) (lf 6862891440528599253016) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 1157509775756574728) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105565) (lf 7305604282303086018568) (lf 2105565) (lf 2105565)) (node (lf 3375425) (lf 9224119719063502241818) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1216014783430770703) (lf 3252619) (lf 9076743931454231822374) (lf 1216014783430770703)) (node (lf 4094074917) (lf 9371765730346996776988) (lf 4094074917) (lf 4094074917)) (node (lf 16174948557) (lf 141300532297748) (lf 16174948557) (lf 16174948557)) (node (lf 1684412239320891446) (lf 127552744914956) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1253401) (lf 837755297094647836) (lf 14093746258) (lf 1253401)) (node (lf 8389107771) (lf 9372026940224896368670) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571222) (lf 90170758889508) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093889002893577470014) (lf 738675003700232212) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 105014031999119) (lf 963886881576763476) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 8043708259921224646714) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 1157552661676752978) (lf 8389369941) (lf 8389369941)) (node (lf 3490073) (lf 90170020102166) (lf 3490073) (lf 3490073))) (node (node (lf 8560118009301034123428) (lf 7379454317788934766616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12175256455500821782594) (lf 1157560353292206088) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 15369543845) (lf 7453376393276635529224) (lf 15369543845) (lf 15369543845)) (node (lf 3260743) (lf 9076707896060143026202) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 1597587) (lf 3457353) (lf 10335649818) (lf 1597587)) (node (lf 12550791341) (lf 7822194189957278826520) (lf 12550791341) (lf 12550791341)) (node (lf 981897982156300482) (lf 88520081440780) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129453998121) (lf 7748542312855034740744) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113260302041231) (lf 3424633) (lf 1107976775717978150) (lf 113260302041231)) (node (lf 12617973941) (lf 8855274910680699322396) (lf 12617973941) (lf 12617973941)) (node (lf 1728595) (lf 127550328414228) (lf 1728595) (lf 1728595)) (node (lf 140204444672183) (lf 675618010907705358) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 84628054252200188107210760) (lf 981870486714081308) (lf 15570141288) (lf 84628054252200188107210760)) (node (lf 8389107741) (lf 7822230227550390878248) (lf 8389107741) (lf 8389107741)) (node (lf 5973401685) (lf 1125990077601628196) (lf 5973401685) (lf 5973401685)) (node (lf 17114816703) (lf 1125984577425457172) (lf 17114816703) (lf 17114816703))) (node (node (lf 8191210140627843104910) (lf 1135024762163740739) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747322053) (lf 9150566947541339553850) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853197) (lf 17248698450) (lf 14832853197) (lf 14832853197)) (node (lf 3293467) (lf 7748380190965030502422) (lf 3293467) (lf 3293467)))) (node (node (node (lf 110510650499205) (lf 3227987) (lf 9224254832549881741348) (lf 110510650499205)) (node (lf 97318390243469) (lf 9298059816646293913624) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 88520082161676) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117024664621220008) (lf 7305550241306580729868) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 79724190736521) (lf 3539325) (lf 945863681135755332) (lf 79724190736521)) (node (lf 135802505322663) (lf 9372080982320913285148) (lf 135802505322663) (lf 135802505322663)) (node (lf 8929206032956583854226) (lf 1157516373765963798) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153058410315186392) (lf 84671925010446) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1270064576834289691) (lf 819747495654899752) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8523341879) (lf 9372062974519473537064) (lf 8523341879) (lf 8523341879)) (node (lf 14564368537) (lf 1157560355305472038) (lf 14564368537) (lf 14564368537)) (node (lf 3227907) (lf 891820483057057812) (lf 3227907) (lf 3227907))) (node (node (lf 99517413531813) (lf 6198817656675055681552) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027664488512367419458) (lf 9372026966613175435342) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 8523604047) (lf 17248993398) (lf 8523604047) (lf 8523604047)) (node (lf 3162407) (lf 9224263832052555104278) (lf 3162407) (lf 3162407)))) (node (node (node (lf 42334217707533) (lf 3375457) (lf 127554355527716) (lf 42334217707533)) (node (lf 11745419407) (lf 7379409283991684235292) (lf 11745419407) (lf 11745419407)) (node (lf 14027448519) (lf 747686058359308302) (lf 14027448519) (lf 14027448519)) (node (lf 17114734799) (lf 6125057699778824273932) (lf 17114734799) (lf 17114734799))) (node (node (lf 46732801155093) (lf 963849490866397200) (lf 8560235114981610897478) (lf 46732801155093)) (node (lf 12416639157) (lf 8043591150937750011934) (lf 12416639157) (lf 12416639157)) (node (lf 120960776315076) (lf 738678859909857306) (lf 120960776315076) (lf 120960776315076)) (node (lf 13946306040904549089338) (lf 7748524301755060109326) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 51129237069837) (lf 954858784151855150) (lf 51129237069837) (lf 51129237069837)) (node (lf 516145) (lf 8855256909476329340980) (lf 516145) (lf 516145)) (node (lf 104575551798932480008470554) (lf 1157560357318737988) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3227913) (lf 111057922768916) (lf 3227913) (lf 3227913))) (node (node (lf 100067236446375) (lf 7822320286348798918672) (lf 100067236446375) (lf 100067236446375)) (node (lf 99135164195684672269221896) (lf 88520216551438) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 761937) (lf 738665108095533064) (lf 761937) (lf 761937)) (node (lf 3195187) (lf 137449020801046) (lf 3195187) (lf 3195187)))) (node (node (node (lf 918828892453732493) (lf 3178861) (lf 108862791794726) (lf 918828892453732493)) (node (lf 11879653521) (lf 8043555121041219354652) (lf 11879653521) (lf 11879653521)) (node (lf 5436448841) (lf 141297310679060) (lf 5436448841) (lf 5436448841)) (node (lf 16175145137) (lf 8560181039900245147660) (lf 16175145137) (lf 16175145137))) (node (node (lf 118207768879251) (lf 927825091357073432) (lf 9224317903835385970762) (lf 118207768879251)) (node (lf 11585104751533025091610) (lf 8043681222930297585694) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 119311441649815) (lf 1125988427864424474) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732019261) (lf 9530343438) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 34636696870927) (lf 954865381221621818) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105505) (lf 9371900852629469298742) (lf 2105505) (lf 2105505)) (node (lf 9224371956933029675210) (lf 1126008769299300422) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178773) (lf 16778215444) (lf 3178773) (lf 3178773))) (node (node (lf 128104447402149) (lf 8043483061248158040088) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906121) (lf 891801246032773128) (lf 128107668906121) (lf 128107668906121)) (node (lf 2105553) (lf 738665112927502344) (lf 2105553) (lf 2105553)) (node (lf 3522881) (lf 9076680874462378754074) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 13221568645) (lf 3195211) (lf 7231871364596804927524) (lf 13221568645)) (node (lf 1523884) (lf 6715425574329711493144) (lf 1523884) (lf 1523884)) (node (lf 1679437) (lf 725164211797442572) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 9076707886164538376200) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1187857) (lf 3539321) (lf 7748524331441874059332) (lf 1187857)) (node (lf 1499191) (lf 8043681221830785957916) (lf 1499191) (lf 1499191)) (node (lf 1522266157846519874) (lf 10805411860) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 140204310192311) (lf 1044913185855012878) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 972865490711134344) (lf 756691603313459230) (lf 16509747308) (lf 972865490711134344)) (node (lf 16980091067) (lf 7600878305864728363048) (lf 16980091067) (lf 16980091067)) (node (lf 5973385289) (lf 891803996489564198) (lf 5973385289) (lf 5973385289)) (node (lf 1056895) (lf 1044925280483049492) (lf 1056895) (lf 1056895))) (node (node (lf 270365) (lf 5756068777307456864272) (lf 270365) (lf 270365)) (node (lf 117111478853765) (lf 9372080998813587701818) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353237) (lf 141302814310504) (lf 16980353237) (lf 16980353237)) (node (lf 3473693) (lf 9224119716864478986262) (lf 3473693) (lf 3473693)))) (node (node (node (lf 92919001391241) (lf 3391829) (lf 891802893421166628) (lf 92919001391241)) (node (lf 1360121175547961358) (lf 7896161310237346398232) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 936861435992506508) (lf 9396297740) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8255266891) (lf 747674506507747340) (lf 8255266891) (lf 8255266891))) (node (node (lf 114908697043081) (lf 3473791) (lf 1044942872938086468) (lf 114908697043081)) (node (lf 1107989974287311014) (lf 8043537107742221467678) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 51132995625029) (lf 945844442500841494) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 7453232281387094294542) (lf 2056315) (lf 2056315))) (node (node (lf 120407060603027) (lf 1080956277062393896) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325111) (lf 8043618180232095678508) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 891820489163980868) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 107759387836436) (lf 3293443) (lf 3293443))) (node (node (lf 810742502202318980) (lf 7526983229984559317008) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 118211393167559) (lf 9372026969911710318676) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070927) (lf 639585915219591176) (lf 14967070927) (lf 14967070927)) (node (lf 3309863) (lf 111060741341206) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1207006484530167821) (lf 3490145) (lf 135250937036836) (lf 1207006484530167821)) (node (lf 7583703087) (lf 8043492070646436053020) (lf 7583703087) (lf 7583703087)) (node (lf 113813078204559) (lf 1157533965415399438) (lf 113813078204559) (lf 113813078204559)) (node (lf 17047617742) (lf 7305658327697637818380) (lf 17047617742) (lf 17047617742))) (node (node (lf 1243039680132513813) (lf 1134986279256612880) (lf 1044943972449714246) (lf 1243039680132513813)) (node (lf 12416622761) (lf 9150404802561591132190) (lf 12416622761) (lf 12416622761)) (node (lf 52232641470535) (lf 882794047985975322) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067032763) (lf 7748542316153569624078) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127663781805736280076) (lf 1144009971319988270) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564849) (lf 8043744285419708792884) (lf 1564849) (lf 1564849)) (node (lf 121510733439131) (lf 945864784204152902) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293453) (lf 1044950569250865172) (lf 3293453) (lf 3293453))) (node (node (lf 12215238823) (lf 8043708236831480463376) (lf 12215238823) (lf 12215238823)) (node (lf 119310502125765) (lf 725156514947497992) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827037) (lf 909801896485748744) (lf 1827037) (lf 1827037)) (node (lf 3326259) (lf 738675008532152346) (lf 3326259) (lf 3326259)))) (node (node (node (lf 25840603766799) (lf 3408241) (lf 8560199068592405823526) (lf 25840603766799)) (node (lf 168229171806260) (lf 7379508363183486566428) (lf 168229171806260) (lf 168229171806260)) (node (lf 5436416017) (lf 141298250317844) (lf 5436416017) (lf 5436416017)) (node (lf 16846315731) (lf 7748542315054057996300) (lf 16846315731) (lf 16846315731))) (node (node (lf 118208171532435) (lf 1116976278525206552) (lf 13556875338) (lf 118208171532435)) (node (lf 16845889723) (lf 8043708244528061857822) (lf 16845889723) (lf 16845889723)) (node (lf 118211661586583) (lf 882795697723179044) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025498287898684) (lf 882787994900283412) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 52228882882575) (lf 1080973869248479299) (lf 52228882882575) (lf 52228882882575)) (node (lf 581699) (lf 9150666024534118629430) (lf 581699) (lf 581699)) (node (lf 9224362949183415074970) (lf 13556596769) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162391) (lf 693636813235109910) (lf 3162391) (lf 3162391))) (node (node (lf 128104447402121) (lf 7379409281792660979736) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 1044923633363648520) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 23757406274) (lf 7748380183268449107976) (lf 23757406274) (lf 23757406274)) (node (lf 3227973) (lf 891797395863027738) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1122313) (lf 3342667) (lf 91270471270436) (lf 1122313)) (node (lf 59926403915789) (lf 8855247886883911794712) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 1157516373094875148) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803273) (lf 9076743914961557405704) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 44531361898505) (lf 3309947) (lf 9076689904751377694788) (lf 44531361898505)) (node (lf 3691307031) (lf 8043744272225569259548) (lf 3691307031) (lf 3691307031)) (node (lf 120410819158163) (lf 2105364) (lf 120410819158163) (lf 120410819158163)) (node (lf 1144050661371592886) (lf 1125977980355641358) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1269787) (lf 900806791725080606) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 9371765736944066543656) (lf 16980091053) (lf 16980091053)) (node (lf 5973286937) (lf 1157540564095877158) (lf 5973286937) (lf 5973286937)) (node (lf 2105599) (lf 1125990074983677972) (lf 2105599) (lf 2105599))) (node (node (lf 1319069) (lf 7526956208386795044880) (lf 1319069) (lf 1319069)) (node (lf 125907840311429) (lf 8855401035659521736776) (lf 125907840311429) (lf 125907840311429)) (node (lf 16980353181) (lf 1126027460996972648) (lf 16980353181) (lf 16980353181)) (node (lf 3408159) (lf 882787997585014806) (lf 3408159) (lf 3408159)))) (node (node (node (lf 756688309946753156) (lf 3359063) (lf 8560199067492894195748) (lf 756688309946753156)) (node (lf 1450159) (lf 9371927857734559154200) (lf 1450159) (lf 1450159)) (node (lf 1695823) (lf 1157562552583929868) (lf 1695823) (lf 1695823)) (node (lf 68726792478765) (lf 1125976880844013580) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7674638256168252850312) (lf 702640711203520528) (lf 1126007667170312260) (lf 7674638256168252850312)) (node (lf 3825655833) (lf 8043555122140730982430) (lf 3825655833) (lf 3825655833)) (node (lf 12544200349672429731860) (lf 88520753250326) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 68727732002907) (lf 7305793436785970806798) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 120409073868947) (lf 900814488306475052) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292335) (lf 9372080991117006307372) (lf 12819292335) (lf 12819292335)) (node (lf 52232909905947) (lf 909834885526011972) (lf 52232909905947) (lf 52232909905947)) (node (lf 3416479) (lf 909835981346619412) (lf 3416479) (lf 3416479))) (node (node (lf 1026919682631049348) (lf 6715371526736136437776) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117661570228418) (lf 9150666042126304673878) (lf 117661570228418) (lf 117661570228418)) (node (lf 17114587351) (lf 7305550239107557474312) (lf 17114587351) (lf 17114587351)) (node (lf 3506473) (lf 115458787917846) (lf 3506473) (lf 3506473)))) (node (node (node (lf 112711552868493) (lf 3195235) (lf 7748515307749944885286) (lf 112711552868493)) (node (lf 7583703057) (lf 9371657643955939688476) (lf 7583703057) (lf 7583703057)) (node (lf 14966972615) (lf 945844441963970574) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 9224119711366920847372) (lf 1974385) (lf 1974385))) (node (node (lf 47832447000599) (lf 756688304778575896) (lf 13288439878) (lf 47832447000599)) (node (lf 16711622825) (lf 7600896314765679738910) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003799) (lf 945844442769276954) (lf 65426781003799) (lf 65426781003799)) (node (lf 138005018534075) (lf 9076707889463073259534) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 990879889489084556) (lf 954870335466537012) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1548465) (lf 8043618185729653817398) (lf 1548465) (lf 1548465)) (node (lf 138003676356819) (lf 141300532609094) (lf 138003676356819) (lf 138003676356819)) (node (lf 3260687) (lf 1126015363751493652) (lf 3260687) (lf 3260687))) (node (node (lf 22542605918217) (lf 6198808653873847435288) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 141296371138568) (lf 128107668906183) (lf 128107668906183)) (node (lf 1826977) (lf 1107960283042840584) (lf 1826977) (lf 1826977)) (node (lf 3359035) (lf 747682207786909722) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1215997190170869775) (lf 3506545) (lf 9224281855247157641254) (lf 1215997190170869775)) (node (lf 1482805) (lf 6863008536317934354460) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 108856349040660) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511223) (lf 9224281840953506480140) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963870386017198226) (lf 774704902311346204) (lf 137452510462026) (lf 963870386017198226)) (node (lf 4094124085) (lf 9150566932148176764958) (lf 4094124085) (lf 4094124085)) (node (lf 135804116066455) (lf 945846092506480676) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754468700348) (lf 10066509844) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 86441664369572614550798350) (lf 963883575726948419) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630403) (lf 9372080996614564446262) (lf 1630403) (lf 1630403)) (node (lf 8389369947) (lf 1107996567665557578) (lf 8389369947) (lf 8389369947)) (node (lf 3408153) (lf 7231862349700968775702) (lf 3408153) (lf 3408153))) (node (node (lf 128104447385737) (lf 8043492068447412797464) (lf 128104447385737) (lf 128104447385737)) (node (lf 58829979623499) (lf 10805641224) (lf 58829979623499) (lf 58829979623499)) (node (lf 16242213058) (lf 7305793433487435923464) (lf 16242213058) (lf 16242213058)) (node (lf 3162439) (lf 8560199061995336056858) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 40134926082057) (lf 3457359) (lf 7748515306650433257508) (lf 40134926082057)) (node (lf 11879686285) (lf 8043618169236979400728) (lf 11879686285) (lf 11879686285)) (node (lf 114912724082885) (lf 945844441829752844) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664621449416) (lf 9076842994153359736840) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 82209907356971112272592904) (lf 3416479) (lf 909834884116725828) (lf 82209907356971112272592904)) (node (lf 93696104730989123407757334) (lf 9150566931048665137180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133605092909203) (lf 725164212468531222) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445145505848) (lf 7748308128972945932302) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 50031738740763) (lf 1116979577060089886) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 9371864816135868874792) (lf 4228341791) (lf 4228341791)) (node (lf 16711885015) (lf 141298385125414) (lf 16711885015) (lf 16711885015)) (node (lf 3162371) (lf 91266713174036) (lf 3162371) (lf 3162371))) (node (node (lf 1315079681447624741) (lf 6641530507245635469328) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8412670170696942895236) (lf 9372081006510169096264) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523604059) (lf 135250735710316) (lf 8523604059) (lf 8523604059)) (node (lf 3227941) (lf 7453376400973216923670) (lf 3227941) (lf 3227941)))) (node (node (node (lf 900812294652559497) (lf 3391835) (lf 9224281854147646013476) (lf 900812294652559497)) (node (lf 12819226767) (lf 6346391615862070296604) (lf 12819226767) (lf 12819226767)) (node (lf 12322848423588720590862) (lf 725164211931660302) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68726792233005) (lf 6125012663782550487052) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161240211) (lf 900799095143686160) (lf 8560199086184591867974) (lf 14161240211)) (node (lf 8120639541) (lf 6715425577628246376478) (lf 8120639541) (lf 8120639541)) (node (lf 990910679573217476) (lf 1107974029086474262) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827243630651) (lf 882783599538503694) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 981886983818403986) (lf 1116987273641484332) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325167) (lf 9297996778346138517550) (lf 17114325167) (lf 17114325167)) (node (lf 50033349713947) (lf 107760797450308) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 1107994367903711252) (lf 3547567) (lf 3547567))) (node (node (lf 161631296618535) (lf 7379508356586416799760) (lf 161631296618535) (lf 161631296618535)) (node (lf 40136939708425) (lf 9372081016405773746266) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114587295) (lf 639585921125171208) (lf 17114587295) (lf 17114587295)) (node (lf 3457325) (lf 10067214358) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112711552966797) (lf 3342691) (lf 9224254833649393369126) (lf 112711552966797)) (node (lf 16174686383) (lf 7379454319987958022172) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 17248141326) (lf 1712209) (lf 1712209)) (node (lf 13577380161132188794928) (lf 882782500026875916) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1252047979033067543) (lf 819738699561877528) (lf 137452242026566) (lf 1252047979033067543)) (node (lf 67624059232283) (lf 8855274911780210950174) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311441748167) (lf 10805788698) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135045111048782010) (lf 9076743918260092289038) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1302559) (lf 927841584031490102) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 9150485880549023481910) (lf 1515681) (lf 1515681)) (node (lf 138003407855819) (lf 17248600134) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440913) (lf 884756) (lf 3440913) (lf 3440913))) (node (node (lf 57727112224777) (lf 7379400274593406222360) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 738678858701897736) (lf 114912455598217) (lf 114912455598217)) (node (lf 1810593) (lf 8559982879317617229832) (lf 1810593) (lf 1810593)) (node (lf 3408193) (lf 7305793443383040573466) (lf 3408193) (lf 3408193)))) (node (node (node (lf 96217938927759) (lf 3277175) (lf 9224317884044176670758) (lf 96217938927759)) (node (lf 3557072917) (lf 7379535384781250838556) (lf 3557072917) (lf 3557072917)) (node (lf 14027432081) (lf 111055640731668) (lf 14027432081) (lf 14027432081)) (node (lf 1684415537855774774) (lf 9076842996352382992396) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 13745439023113) (lf 900805692213452828) (lf 1108000964973789266) (lf 13745439023113)) (node (lf 4094074909) (lf 9372080983420424912926) (lf 4094074909) (lf 4094074909)) (node (lf 9076770979996205891734) (lf 141298250907684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 115457138711704186634616894) (lf 882790193923571732) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606218043535) (lf 981901273039798339) (lf 122606218043535) (lf 122606218043535)) (node (lf 46734412161093) (lf 8043744288718243676218) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 115459526328402) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 9224110709665224228886) (lf 3522841) (lf 3522841))) (node (node (lf 8560081976655523119240) (lf 7895963151853741735960) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12175328513094859710530) (lf 1125988426656464904) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 127558718357668) (lf 8560181037701221892104) (lf 127558718357668) (lf 127558718357668)) (node (lf 3293511) (lf 9224281848650087874586) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 13020315780) (lf 3490121) (lf 1107970178648211482) (lf 13020315780)) (node (lf 12483674284) (lf 7379481339386699038744) (lf 12483674284) (lf 12483674284)) (node (lf 113263389532354) (lf 141296639574028) (lf 113263389532354) (lf 113263389532354)) (node (lf 66527500509225) (lf 8560199052099731406856) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113261375783055) (lf 3449251) (lf 135251071254566) (lf 113261375783055)) (node (lf 12349513892) (lf 9150422815860589019164) (lf 12349513892) (lf 12349513892)) (node (lf 50033618231379) (lf 127554154201108) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775308983) (lf 882783596853755918) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84628054252200188107194376) (lf 1116978477548462108) (lf 1108013059601694824) (lf 84628054252200188107194376)) (node (lf 12685107381) (lf 9297969753449839362088) (lf 12685107381) (lf 12685107381)) (node (lf 5973401673) (lf 1157562554194542628) (lf 5973401673) (lf 5973401673)) (node (lf 17114783967) (lf 747687700647411732) (lf 17114783967) (lf 17114783967))) (node (node (lf 8191210140627843072142) (lf 1117024657037197379) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907840344261) (lf 9298140900131284402234) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353243) (lf 1157560358258262098) (lf 16980353243) (lf 16980353243)) (node (lf 3375389) (lf 747680008763654166) (lf 3375389) (lf 3375389)))) (node (node (node (lf 92919001325701) (lf 3277139) (lf 7453376408669798318116) (lf 92919001325701)) (node (lf 103915460010125) (lf 9371864807339775852568) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 141296640294924) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052578913616040) (lf 7453124193896525578252) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 97316511015049) (lf 3359103) (lf 115461874925636) (lf 97316511015049)) (node (lf 135802505322647) (lf 6715371534432717832222) (lf 135802505322647) (lf 135802505322647)) (node (lf 8929206034056095482002) (lf 882794047717539862) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315055288) (lf 6125057700878335901710) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 87421711769747) (lf 900812289283219496) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228243487) (lf 9372080988917983051816) (lf 4228243487) (lf 4228243487)) (node (lf 16711885001) (lf 1125991177113255974) (lf 16711885001) (lf 16711885001)) (node (lf 3252619) (lf 909834881834975252) (lf 3252619) (lf 3252619))) (node (node (lf 125905692598437) (lf 6715326490739862650896) (lf 125905692598437) (lf 125905692598437)) (node (lf 1468216364308684866) (lf 8043744303011894837332) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 6375989279) (lf 17249026170) (lf 6375989279) (lf 6375989279)) (node (lf 3211559) (lf 7748542320551616135190) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42334217805837) (lf 3408225) (lf 11006738468) (lf 42334217805837)) (node (lf 12819226767) (lf 7526983236581629083676) (lf 12819226767) (lf 12819226767)) (node (lf 114912858267791) (lf 1157516373229092878) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114734767) (lf 7453223273088327909388) (lf 17114734767) (lf 17114734767))) (node (node (lf 46732801187861) (lf 981863889644314640) (lf 945864780647383110) (lf 46732801187861)) (node (lf 12416639145) (lf 6863008537417445982238) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 1157515274522755098) (lf 1761367) (lf 1761367)) (node (lf 140204713140467) (lf 891790798793261070) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 51131384569877) (lf 954870335063883822) (lf 51131384569877) (lf 51131384569877)) (node (lf 466993) (lf 9371765743541136310324) (lf 466993) (lf 466993)) (node (lf 104576584825608357357895706) (lf 1126007669787672644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326217) (lf 13556596756) (lf 3326217) (lf 3326217))) (node (node (lf 100067236446375) (lf 7896107262643771342864) (lf 100067236446375) (lf 100067236446375)) (node (lf 99135754527527676485877768) (lf 10805583892) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 729169) (lf 747672307484491784) (lf 729169) (lf 729169)) (node (lf 3227955) (lf 6125057707475405668378) (lf 3227955) (lf 3227955)))) (node (node (node (lf 918828892453707908) (lf 3244397) (lf 9076689888258703278118) (lf 918828892453707908)) (node (lf 16174686377) (lf 6862972507520915324956) (lf 16174686377) (lf 16174686377)) (node (lf 7583965261) (lf 88521021014036) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011328954544) (lf 891789699281633292) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 118208171548823) (lf 963853888912908312) (lf 1044946171472969802) (lf 118208171548823)) (node (lf 12685107355) (lf 8043699237328807100446) (lf 12685107355) (lf 12685107355)) (node (lf 135804250415255) (lf 1157562553523453978) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020102025499227553852) (lf 135249460641806) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 52228882915343) (lf 963872580610580538) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445588753034933305504) (lf 8043744286519220420662) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8191345281055680184474) (lf 1157562556476244038) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3277077) (lf 6125012669280108625942) (lf 3277077) (lf 3277077))) (node (node (lf 97318121824393) (lf 6198817661073102192664) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769540) (lf 909815644542287880) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1712289) (lf 90169080578056) (lf 1712289) (lf 1712289)) (node (lf 3547567) (lf 7453376403172240179226) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 11074117765) (lf 3244363) (lf 7305658340891777351716) (lf 11074117765)) (node (lf 1523886) (lf 7379508360984463310872) (lf 1523886) (lf 1523886)) (node (lf 59928551710789) (lf 738678858970333196) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899593) (lf 9224281838754483224584) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9346855575561) (lf 3187075) (lf 8560181070686570725444) (lf 9346855575561)) (node (lf 3825655847) (lf 8043699236229295472668) (lf 3825655847) (lf 3825655847)) (node (lf 120410953392339) (lf 17247862804) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144050661371822294) (lf 78072573493262) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 972878685320454294) (lf 783713201077731358) (lf 16778215532) (lf 972878685320454294)) (node (lf 12685058221) (lf 7896026211044618059816) (lf 12685058221) (lf 12685058221)) (node (lf 8120901717) (lf 1157533967026012198) (lf 8120901717) (lf 8120901717)) (node (lf 1056893) (lf 90167201529876) (lf 1056893) (lf 1056893))) (node (node (lf 270361) (lf 5829855753602429288464) (lf 270361) (lf 270361)) (node (lf 125907571875973) (lf 9371864833728054919240) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832803997) (lf 15570575464) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 7305793441184017317910) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110511187435657) (lf 3424597) (lf 108862657576996) (lf 110511187435657)) (node (lf 11142112670088899641358) (lf 8043744270026546003992) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 990906280989769868) (lf 17248124940) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727060930667) (lf 882782497342128140) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 6493974569610265067656) (lf 3506559) (lf 127556503011396) (lf 6493974569610265067656)) (node (lf 1107989974287310998) (lf 6862963501421172195358) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 46734814781461) (lf 1157540563022135318) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827377979499) (lf 747675610717143054) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 102815008776339) (lf 1116985074618228776) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325103) (lf 7822320301741961707564) (lf 12819325103) (lf 12819325103)) (node (lf 51133398212635) (lf 891820487016497220) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 13153894420) (lf 3318163) (lf 3318163))) (node (node (lf 1026919682631073957) (lf 7895918111459421437968) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 963883583378350274) (lf 9372081013107238862932) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587355) (lf 5534662808028219293704) (lf 17114587355) (lf 17114587355)) (node (lf 3326247) (lf 9076707893861119770646) (lf 3326247) (lf 3326247)))) (node (node (node (lf 95117487743109) (lf 3514795) (lf 137449960325156) (lf 95117487743109)) (node (lf 7583703085) (lf 8855148809891132719132) (lf 7583703085) (lf 7583703085)) (node (lf 14966972619) (lf 909805195020738574) (lf 14966972619) (lf 14966972619)) (node (lf 17047617710) (lf 7453232280287582666764) (lf 17047617710) (lf 17047617710))) (node (node (lf 1237015) (lf 1143993478645571600) (lf 127556637229126) (lf 1237015)) (node (lf 12416622745) (lf 9371765731446508404766) (lf 12416622745) (lf 12416622745)) (node (lf 52232641470487) (lf 891801247240732698) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204578857179) (lf 8560199055398266290190) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 85837127663781805736230924) (lf 837768491234181172) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564833) (lf 9372026952319524274228) (lf 1564833) (lf 1564833)) (node (lf 138003542139083) (lf 1157540566243360838) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326221) (lf 115455969345556) (lf 3326221) (lf 3326221))) (node (node (lf 1384489) (lf 9372026932528314974224) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 1157502079175065608) (lf 128106595147973) (lf 128106595147973)) (node (lf 1827033) (lf 1044909887320129544) (lf 1827033) (lf 1827033)) (node (lf 3391797) (lf 90170288537626) (lf 3391797) (lf 3391797)))) (node (node (node (lf 43432789811215) (lf 3441009) (lf 909818391442309158) (lf 43432789811215)) (node (lf 20535754804) (lf 7822230220953321111580) (lf 20535754804) (lf 20535754804)) (node (lf 7583965201) (lf 91270269943828) (lf 7583965201) (lf 7583965201)) (node (lf 137455464243410) (lf 8560199054298754662412) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 118209782145171) (lf 1134990677303123992) (lf 1107996566927278154) (lf 118209782145171)) (node (lf 16845856923) (lf 8043744273325080887326) (lf 16845856923) (lf 16845856923)) (node (lf 135804116164759) (lf 891802890870751265) (lf 135804116164759) (lf 135804116164759)) (node (lf 140754468946140) (lf 891795194289242132) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 52231030431767) (lf 1117002666804314179) (lf 52231030431767) (lf 52231030431767)) (node (lf 614467) (lf 9372026953419035902006) (lf 614467) (lf 614467)) (node (lf 9224371956382669815962) (lf 13557309514) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211543) (lf 84672461881366) (lf 3211543) (lf 3211543))) (node (node (lf 97318121808009) (lf 7526983234382605828120) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 1157552656710696968) (lf 1663051) (lf 1663051)) (node (lf 1990885) (lf 747672312182259720) (lf 1990885) (lf 1990885)) (node (lf 3260741) (lf 108861986488346) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 22541666230281) (lf 3391821) (lf 9224119724561060380708) (lf 22541666230281)) (node (lf 11068532865974057410572) (lf 7379517368183718068248) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59928551661581) (lf 882794047046451212) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803241) (lf 9224317867551502254088) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 26939175837705) (lf 3342715) (lf 9224263857341322543172) (lf 26939175837705)) (node (lf 7986405415) (lf 9298122869240100470812) (lf 7986405415) (lf 7986405415)) (node (lf 133604958691475) (lf 135250735710228) (lf 133604958691475) (lf 133604958691475)) (node (lf 1144050111280234678) (lf 6051207674188580175886) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 32437673631771) (lf 927828389891956766) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091037) (lf 8043618178033072422952) (lf 16980091037) (lf 16980091037)) (node (lf 8120901657) (lf 1044926383820439590) (lf 8120901657) (lf 8120901657)) (node (lf 2105597) (lf 891803990382395412) (lf 2105597) (lf 2105597))) (node (node (lf 1319065) (lf 7895891089861657165840) (lf 1319065) (lf 1319065)) (node (lf 8412670172896167502018) (lf 9150548940839411433544) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9298154428528259072156) (lf 1157562558757945448) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3440927) (lf 107762206408726) (lf 3440927) (lf 3440927)))) (node (node (node (lf 900803498022609028) (lf 3424599) (lf 909817291930681380) (lf 900803498022609028)) (node (lf 12819226791) (lf 9372026936926361485336) (lf 12819226791) (lf 12819226791)) (node (lf 43435743043599) (lf 88520215658510) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930637) (lf 7453160222693544607756) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674638256168252833928) (lf 711647910458277904) (lf 135253084520516) (lf 7674638256168252833928)) (node (lf 8120639543) (lf 6715398556030482104350) (lf 8120639543) (lf 8120639543)) (node (lf 12544200349672429617172) (lf 141297311383574) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 68727732002875) (lf 7453367389375915655182) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 837756402579759250) (lf 927836086473351212) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819292319) (lf 7379508373079091216430) (lf 12819292319) (lf 12819292319)) (node (lf 52232909840411) (lf 945863684692525124) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 1044943972181000212) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 7379454313390888255504) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9372026971011221946454) (lf 1646665) (lf 1646665)) (node (lf 14967038111) (lf 7453124191697502322696) (lf 14967038111) (lf 14967038111)) (node (lf 3522857) (lf 9224317875248083648534) (lf 3522857) (lf 3522857)))) (node (node (node (lf 95118293049477) (lf 3228003) (lf 882796793678037030) (lf 95118293049477)) (node (lf 11879702701) (lf 6641584557038233780252) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 1044923633766301710) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129722695761) (lf 7305793435686459179020) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47832447049751) (lf 774702703288090648) (lf 1107994367904022598) (lf 47832447049751)) (node (lf 16711622809) (lf 7822257243650597011486) (lf 16711622809) (lf 16711622809)) (node (lf 65426780905495) (lf 1157540563290570778) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052860663513306) (lf 8560235084195285319694) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 990895282853224602) (lf 1080962874132160564) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548449) (lf 9150422830154240180278) (lf 1548449) (lf 1548449)) (node (lf 122610245066907) (lf 13288128545) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 127550597431316) (lf 3326223) (lf 3326223))) (node (node (lf 57727112241189) (lf 6346382606463792283672) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 725162012505718792) (lf 119310502125705) (lf 119310502125705)) (node (lf 1810649) (lf 6124994647185017716744) (lf 1810649) (lf 1810649)) (node (lf 3473723) (lf 91269800181786) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1216014782356914191) (lf 3539313) (lf 945847188461338662) (lf 1216014782356914191)) (node (lf 3825639461) (lf 8043600157037493141532) (lf 3825639461) (lf 3825639461)) (node (lf 14027448465) (lf 108862456250388) (lf 14027448465) (lf 14027448465)) (node (lf 66528440148023) (lf 945832894810177548) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386419859607) (lf 783712101566103580) (lf 127557442535506) (lf 963870386419859607)) (node (lf 4094124077) (lf 9298140884738121613342) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061571270) (lf 1157540563961659428) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 1107967979624251412) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550765582) (lf 1080977167783411779) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1663171) (lf 8043681238323460374586) (lf 1663171) (lf 1663171)) (node (lf 6241869853) (lf 1157560357721391178) (lf 6241869853) (lf 6241869853)) (node (lf 3424537) (lf 7453223278585886048278) (lf 3424537) (lf 3424537))) (node (node (lf 128105521160329) (lf 6641584554839210524696) (lf 128105521160329) (lf 128105521160329)) (node (lf 58829979639883) (lf 17248092168) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638241477) (lf 7453367386077380771848) (lf 15638241477) (lf 15638241477)) (node (lf 3211591) (lf 909811794372542490) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1188972293469110281) (lf 3539279) (lf 882795694166409252) (lf 1188972293469110281)) (node (lf 12684992677) (lf 7600959361861928157208) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082829) (lf 1157540562351046668) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621449384) (lf 9127690248) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 82209907429036952849072140) (lf 3441021) (lf 111063828348996) (lf 82209907429036952849072140)) (node (lf 101717107859607) (lf 9298140883638609985564) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929206034056162730178) (lf 738678859641421846) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070709319761976) (lf 8559964868217642598414) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1270046982769180699) (lf 774711499381112872) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8523341883) (lf 8855401018067335692328) (lf 8523341883) (lf 8523341883)) (node (lf 14564384921) (lf 11141390374) (lf 14564384921) (lf 14564384921)) (node (lf 3187075) (lf 11140382740) (lf 3187075) (lf 3187075))) (node (node (lf 160531650773029) (lf 6862891436130552741904) (lf 160531650773029) (lf 160531650773029)) (node (lf 8412670172895966150788) (lf 9372026965513663807564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376087583) (lf 141303753916524) (lf 6376087583) (lf 6376087583)) (node (lf 3260709) (lf 891795196839772182) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1155085) (lf 3440987) (lf 945846088949710884) (lf 1155085)) (node (lf 1564847) (lf 6420178592157042720796) (lf 1564847) (lf 1564847)) (node (lf 114912858300615) (lf 738668406630522894) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429734148749316948012) (lf 7453178237092054122508) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 115459056910483) (lf 918813493921603600) (lf 111063962566726) (lf 115459056910483)) (node (lf 3825541145) (lf 7379508364282998194206) (lf 3825541145) (lf 3825541145)) (node (lf 120960776315090) (lf 1157560354231730198) (lf 120960776315090) (lf 120960776315090)) (node (lf 69827243499579) (lf 107761669537806) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 981886983952621714) (lf 810743594935025710) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325151) (lf 9371783754641110941742) (lf 17114325151) (lf 17114325151)) (node (lf 67626072694811) (lf 141300398391364) (lf 67626072694811) (lf 67626072694811)) (node (lf 3383707) (lf 1126008766681628692) (lf 3383707) (lf 3383707))) (node (node (lf 161631833489447) (lf 7379517363785671557136) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259986953) (lf 9372063014101892137072) (lf 57729259986953) (lf 57729259986953)) (node (lf 778333) (lf 78074452492296) (lf 778333) (lf 778333)) (node (lf 3457327) (lf 1107967979624955926) (lf 3457327) (lf 3457327)))) (node (node (node (lf 774704907479523460) (lf 3178857) (lf 7453376409769309945894) (lf 774704907479523460)) (node (lf 11879686313) (lf 8043537106642709839900) (lf 11879686313) (lf 11879686313)) (node (lf 5436465225) (lf 1107974028549603342) (lf 5436465225) (lf 5436465225)) (node (lf 13577380161131920359472) (lf 107761535320076) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1252047979033116695) (lf 837753098071392280) (lf 8560235117180634153034) (lf 1252047979033116695)) (node (lf 4228341787) (lf 9150422816960100646942) (lf 4228341787) (lf 4228341787)) (node (lf 135804250415315) (lf 17248239642) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144052310303523002) (lf 9224317870850037137422) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 17044242358287) (lf 954870335600754742) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105529) (lf 9371846809433940754486) (lf 2105529) (lf 2105529)) (node (lf 120410684874907) (lf 1107994370789785670) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457297) (lf 135247849947156) (lf 3457297) (lf 3457297))) (node (node (lf 89464347826477860678565896) (lf 7526974227183351070744) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906181) (lf 1157515273314795528) (lf 128107668906181) (lf 128107668906181)) (node (lf 1777873) (lf 84671522357256) (lf 1777873) (lf 1777873)) (node (lf 3440961) (lf 7453367395972985421850) (lf 3440961) (lf 3440961)))) (node (node (node (lf 113811198713999) (lf 3309943) (lf 1044926380263669798) (lf 113811198713999)) (node (lf 11363464596172608667668) (lf 7600896313666168111132) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16174948553) (lf 111061479538708) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672243) (lf 9396125708) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 31337759301641) (lf 927827290380328988) (lf 1126015363751706706) (lf 31337759301641)) (node (lf 8389107765) (lf 6715425583125804515368) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061472918) (lf 11007172644) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093889002893577273406) (lf 891797393312530452) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 7010483411371519295630) (lf 1135023662652096579) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1459208065542299714) (lf 9298122885732774887482) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 6241755165) (lf 141301337915474) (lf 6241755165) (lf 6241755165)) (node (lf 3195163) (lf 7231871356900223533078) (lf 3195163) (lf 3195163))) (node (node (lf 8560118005452542083208) (lf 8043537104443686584344) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12175328519691929477186) (lf 1157562552315494408) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 1908841) (lf 891787500258377736) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 945840591391571994) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p33083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49062f085db098948fe23780a2a47b13145b2523b85fe1bb291cca7b00ba056a91bc3050b021a7c3769235910648ce44e889aa46348b44e08017245f044c50c522d8bca0d941b18055016d48a63d087f190861fc25a3d229168d487e90f8d00a4571cf43be5229834a0a02913c37f244717b43f49163911e214a66fc71512c6176c1b2835f06b2337c0038c9502b629ec8b18d010516488a66fcc2f0e2a489466f8a7aa44b176c1b2835902b5337e66f87150bc20d941af835901720a140878c95168e030450c4cdf99be050c64a522384fa2d1a8b1c7150bc20d941af916300162d9408980c3143148861ac83510c4e0bc290fc27d192948761b783fc904f1234394c001104e21ac394521b804248663d28741911e1d0290bc2950e5d485627683b4a42702f400345b98e2a16e42f452118e2214242cc85ca8643142438882b7064219dc1a4869d23d21f7a1dac3750769483e38a864ea41b0d442e98184a41704ac0035209832a055a903c5cb0dfa229c4225203832a16249015205832a0c2c1968366a40716b42f452018a4212fa8ffc37308e616b48fc91ed0bd2100c290839e8ccf1c6c23f8666a3fb19a415751fb8e36199a8fcc5830b0a0e7a636cc6d18d60d9a8fbc40308b547d63ee8348a3db11cc8f685e8a3e71284251866d0ad547c60e681f8a3df0dcc1ce51e1a3c20d228f6c3cd08b547ae39e8850a2df070c155476fa2de1dba8f4c7371109479e2e58789113a211a8f2c1950b2601740ac484d8e7621342e551e38b9e116a8f0c7db114f22a445351df8806159a8eec8910edd476e44e87ce8f0321ec3c051d98bee0e728ebc485017d341e30d86aa9823097c18781a5181f304460783669a0b34146838366a3ab065c08885e106cd1f460a7827f0f16221c3e851d38cd217d28e8c1a5239f0c3c141417f832605fa8e6cc6f18e20d9a8e5c5910de9279e0c9819713cd04460cb8110a393203c41247f980f647143fc51c780f61ea63d491c590f61d4a8e1c3770815470638186968fab22a43ea43af86ea0eba380c70d0e0146fe389865f069221c443987e090db227443651bd8442017a41ac8a910692066454881890cb223c43251bba2ea06f28dcc8550bd946de2758692a36b1eac3b8c86b0ee146ce2f285db000e00348d8c009086546be1b183590026004411451698bca0d941b1805501651abe38b87150d5e1adc35e86c117791ad633591688d5f1c5c38a86af17121ad45c646af8d761abc5c34d859b0a0e9a8d6c8430ff946ae8a887a4a3531c943c051a7886a44828cac15d02492ed638d871917691cce39987aea3231ebc1d587330ffd189e0db871b0e321c5c38a85db0ba6189c33486d70db245a4326868f0d2214b416c8567086a131c146844b04e645cc3e28d4f0e460db43fb83aaa2bf0dc48ca46278e361c5c38a86270bde193c36c822b05b2457c6d2477f82be049403d877f0ea322443a8517b89da03e2313c71b0e2a189c3265167839e07640eb8bfb1a06002c0d84d7786da10dc8c8472fa2ce0702313c1b706a20d7c156871b0e2e1c5421a872f0db61b5c16c85f30cda193c115862722be361c6718d611b3e0dc42258d770a7a46428afc29722be455a313d1a122f60a5c8ab916f0c4d45ee1b685e10bb6364c8d283a7076e0eec1df8d4522f62fea8d2c36d225146861b6871b0e32187430f83b7039e0e9c0de8d858ffa210c3d6472f886a1c6c38c91a106ee157422584031aba0db439787210e461fdc1d383b70f9218746c947c9876e0eec1df8d4517f600341cd472f86da1c6c38a82970c9e08ac0e087ad0e5e1ff41d584d11b09189e1b6871b0e321e9c3fb81bf07560e9c0e784d1076e2db43138d7a8e571f2439591a38e5200028d0c5db0ba6159c8cfc379233b19b42fa519b801a001a5b6c71b0e3218143038b6ca32f0dc48cb4bb58c0a181c5da51998176001a8cbc4d1232b0eac24691938fee224441151918c564482407c87b101d463e1c1918d8fd21c7c38ec71d00011e8e39987a2a3170ddc0088423073d122e1b8848aa31344f4410518786be0d641425131800244c40d14765911e1d928c2c1430245460e14281b2a3030a5c26891729053210c414485990b217b28bfc5ed0916216642c917d90d6209a8bdc00d22f312fc1ce5177879e18728bac5ed0f4e224442a517386e2123413991719052210c3e5516f91221f128b6c297229717b48a58272a2d7004400351698e321c541af83510d1e1a4427782aaa2cf1e9c39187c504e545960628c94a2c717842ed8013098945860a180cca2bf07048aed11b0f89456e39187a7037d456614a8cbea2af0a5c139515590b217b28a9c7c322a3223c3cc4749911e1d228a7c36f0c561c9a88ed11d101d45362f68271229721648a4c86b0f911c9643d8724a28f02940435121a2421002409c843102545161b7840f07fd450e68081d71b211c9e1ff880f0e4e45063928000a2434484407513fa2462032405c80b227b223c3f4513b8e321c54275868ea2730dbc2f651378382449e89387a6a26b17b442d872d8e5e1cb40005133800244c63cc888f0e3944be10a8413225b050c026512b875644a63fb91278e461c863908000a24b2154891c8910fed4486393911f90ae17b288ec87b10ad446e44887a6a2331c6c38a823b0c9d445e23582530c0a197a88ac3ad07cd) (ReplayFast.packedGroup 6 0xb8c8a547d19aaa35fc2688d9e8c7b1c6c38b87150c7a1f445e04973816e273a450c607164521b63018b1a90a7006c5f747e98e321c5c38a8bc30cee2ee23e8c63b166918f638d87150c791ef638d87190c4a1c545df8a3716462e64303801d17dd1eee8ac8d248c7b18dc31e8b3285070bc410741718e2a05c41af83590506487c5a547b987c60e6a39dc29502dd06a638a871b173e1c5c5d1835906c605c41148b310c7233f41af81a9191d198639e87628b7f030464a43038faa2202127c01717dd06a6140827d169505c638a871917421c5c5d1871b173e06a40078171163a180c1278b31036218e42fc8d8c849f08840d44219a24a17b20b8c1a9007e066c38a871917421c5c5d1871b173e1c2c0b88b8f08d6180410c8b31034e18746c84219849e18e418182190cc221b43dd41718e2a05c4018873b139505c60d4800f007e066c38c871517421c5c5d185e106ca0d7c39d89cb02e22a440338581060a06945a582bd0b7e030459545bf831a1f420b8c5e506c60d9405a806b035200fc0cd87150e2e2e8c38d8b9f0e1617842ed835f06b20144598824f0c720c0c5e48bf304321ee43de873f0e721e4c4508113191e055c3768a2701fa04542df8cb702e205e4574473b811a06a4007873a8353066c38c871517421c5c5d1871b173e176c1b2836306be0d640d485ff0c02180c5c78b1d10a6272c0c887e9034a2d2c17f815b152225cc88c820092e70af400a8033144e145c060810704fe476c3ba47e98e2a1c645d0871b173e06a43008b8f0c062c7442989cb0e2e2e8c2ed836506b22cc431c8c2700821fa2429c5e506ca0d8c01880b68fd3056c54847238e2e1c5414b8da90db20bbc31341a99b221c542fc87190e36176c1b2835902b62a440d4861e8643222434f41a98e2a0c845a58d910e2e2e8c38d8b9f0bca0d941b181a5035207d459880b714f6272a38fc5f90e361c640f2861e8643366c38a871717461c6c5cf862f12e617b442a87230fee1e9c429871f0fd21c6438a8ba10e2e2e8c5e582ff1b2217e44b9871b173e17941b283630c3e18740e781f503ca0edc05b8d21139606f40df825506fe0c846a183a9079e35725b7d22307052d9642985ec87fb17b488e83fc96c348a40cf4b5f8f1222743ba4b478e7221c2595c113144d2c561af835905152b3e004822894f705041088639008201a46134a738e361c646c88d0103ea189250cc69f07922224402c8731009270606280c314e5258e007800682df1c5438d8b6f0e2e2dd40b78a7a8eb7066c145416f8e2a1c645b9896314320b0c38d8b6f02de2d7c300851308d61c5c5ba870b0bca176c6cd869f0c6e22245b08739100a27041e4875b06f610ca4e0c71512c628640b78b5f002a006491689c092c71c5458a8acf12c617842ed836506be131425f810f235e466258ac7150e362dbc38b8b7514f72cac31c8d9a910b07d40d8475b807e1c5438d8b6f0e322dcc0b78b5f0c02144c235870b05861a7c44287370eb6063c3ae8a7b00a2270412a80a28eb700fc38a871b16de1c645b9816f16be1804289871716ea1c2c91b875b0c6e270402a8b60959f1c5438d8b6f0e322dcc0b78b5f0c02258c5678b150022337a58ad1d91b212b3e38b871516ea1c645b98b650e362dbc0b78b5f0c0217942ed835f06b234fc5b08433007e366c31c8b2b00aa01744e08a7b159e0b0415e8b47162934fe31b837d1a7d05be38a871b16de1c5c5ba816f16c218dc6cd473b8442018a0b7c7150e362dbc39d8b1502de005438b8b750bc20d941af8d9b0c7248c4595486f8172001a39dcd9b02de005438a871b16de1c5c5ba85e50bc2176c31c886f165648b44e0873b08660fb401f805d0bfe29ec567923c8eb71c5c38a8b75060a160438d8b6f08de09540c8871916e61c2c1b2875a959f1c5c38a8b75060a160438d8b6f08de09540c8871916e61c2c1b2850f0eb71a7c44188850e6a1cdc3c4875d1092053404f85cb022a059c035920d159d1cee38a871b16de1c5c5ba8639165621bc0b780150e322dcc38585e10bb60d941af835906f60e145b2850f0af61cec2ff869f11061cd441684b70226286406192388e7705bc00a836306be196e1008217847607320b7cbf70e2a1c6c5b7871916e6196c3018b150e2e2dd43859245006600c450c89c1031e11bc0b78b610c6e085c01f80a30ec21cec43a865c842f1c5438d8b6f0e2e2dd431b8c270086085a0b7c7150e362dbc38c8b730cb6180c58a8031138200cc50c9249248a05bc66f4217a44a29ea0b7c7150e362dbc237871916e6145c0c7871716ea00fc051875b0eba1d7c39a87370e721e243dd87770fc2212c082816f14f6017459586390606085a0b7c0cf0e2e1c545ba870b0ba60d941a88581060a172c0a6834902de04540c18ace8cb721bc32d9243248121be38a871916e617841b2835f05864924917465b97ee1c5438c8b7316ca143c38b8b750e161a7c44287370eba1c6c5b7865b0c6e2d8431c8b2b0bca176c922886f08660f8c6c8486f807e01544e08191247d196e38a871916e61c6c5b7870b17e6491432d886f0e6e2214924924716ca143c34f524ba27a1fd2924c2c105862c540198a18a48f2fcc6c683e32481196e38a871b16de1c2c32d524584a6095458a80311381490e38a871b16de1c5c5ba838516c218dc5f983e31b19)) (q (ReplayFast.packedGroup 6 0x123c25e40978e2a1c6438d8bbf06ca0d7c04980cf0bc2043c51b82c30bca0d8c07580b7139e1c5c5e08305031a1c2c14980e90e6a301c5ea87dd012e0d22073c71b0e2a00341c4839317322eb407482fe81270e74049873501d61c6c38a89890bca176c219841b01ce46cc149814d175a0e145cc40e78e2e1c5438d8bc101261cd43c480eb1816039c1af8359053a28dc1408a7b169d106e20d87150e3603ac1ac836301ce08a459985e5073a26241b28041042a273c65080b3016e46cc105820d017208e49108cea88371c5438d80e701261cd444d871717821604385923b162a2d3a1cec0e701d61c6c38a836306b205c41148b330c7a011c613427fa33212f20d4c5fb0739039e073800b0e2a1c6c4c481a9230e2d3c0608a37000e0d941af85e1053a043a0d4c19b01261cd43e787170e2a1c6c5e083050e322efc07182bd04fd039e38d871501261cd41498bad0bca0d8c1b280eb016e273c44d87890e2e2f0418285810e1617841af86ed0352044c51b80c1169e106c07383ed070a05c4021863d179e069400b8b2288371c5438d836506be17840898a3701822d3c2f2836301d602dc4e78b990f7a05340d28041166506a638a871b0bca0d8c1b280eb016e273c38b8bc10b0206342ed8b1d008606a4219838517320bfe38a871b0bca0d8c1b280eb016e273c2f0835f02262f5400c8a3685271c5438d85e506c60d9407580b7139e20b43c48717178216040c68719177e176c28780e9163a12dc021837b086606a2074c71b0e2a17841b2835f018603a20a6c7150e3617941b1836501d602dc4e785e106be2f3c00c80e9822628da073c71f0e2a1c6c2f2836306ca03ac05b89cf01261cd440b87890e2e2f041828581031a176c2e9924106f60e140b8804308d2053460a841b022a189c1f78c350ad61f4a049c7150e36024c071d187169d024e3ee87950eea1c5c38a871b17820c140c680eb0e322efc38585e506ca0d8c15e8293146e038c2e085090a262edc5cc8b9f01ce03a457d816f06460d240bb806b0166273c049871b0e2a17841af834504a20244591817700662bec073811081271c5438d8719177e038c2898b990a122edc2e08775052628dc15e87dd0f2a1c5c5e08305031a03ac3858c0b01ce03a457d816f06460d240bb825101262c8c0198bce81c71c5438c871b177e0af438588830d361a7c3ba8293146e17841b2835f0226043c17f8bcb01ca038c5db867702dd0bfe014802710d90a4e15e818d0a2e030408140eb8e2e1c5438d8bc10e322efc01f873d146e063c28b82c3230e2d3c3d982930f6632dc38a871b01d62bec39e8a37031e26242ed836506b2055c08a920b05fe001c5c58899025a0c7439f8bbb0f26167c0b942ff8e2e1c5438d8bc1230e2d3c17f8cb713121c2c9058007171604b45dd85750d721ba23d9c7170e2a1c6c5e08719177e461c5a78cb701d62bec39e8a370586145c01f89890e160d7c1a880cf01a205bc15786710d36220c39a878914f62a8c3d98c8f000d29ee0c7858101822c723d9c5db06ca0d640ab477790e61eca39dc18f14f504a6443877681d71c6c38a898906be0d641a881290e760abc0758007001e0a0490f8b4e8e771c5438d873d146e26242f285e10e76001c8b58009138219ac89d83e917322cae5958d5c8e771c5438d83510ba60d94094873b0552060c39e8a37191f02f44e041298e2a1c6c39e8a370e3204a4348866b13831c5438d85e10bb60d7c1ac8285097e323a094c16f0e2a1c6438d8bbf0e7a28dc1618517031e00fc38b8bc11312176c1b2835f06b22704003800f00120a045a78d01019e04a40ab8293954616040608b1d16be040a094c0cf0e2e1c5438d8bc106b226244e0800706be003c1408b4f05fe32640048719177e1cf451b82c30a2e063c38585e506ca0d8c0bc80b5139e04a40818c3917aa1ddc14980930e6e1f7e3ef834882531c6c38a89891382001c1ac835f001e0a045a7873d146e0304551812904d62e2a680ccbb19bf2fdc07e8c9493831c5438c871b177e17842e9836506a2270433b8bb701da13ec05e818293831c5438d873d146e17842e989c1017202f465f84fb19bd27062e9836506a227040c141278bb60d941ac812702ad326638d871506be0d6400782811a06326413e8b4e93831c5438d89c099fb0bc45c5473b8e2a1c6c39d8cb71312001c4e0c73d146e1c5438d85e10bb60d941af8359017602e414284bf02ae2eb44e08c9499bf03545db4cb78e2a1c6c39e8a370bc2176c1af8359001e0044262828b191f2eb48b28b4e97e70a145a74bef8e36483a5e4c18f020e028c5d0c777110e1d723e9c54117751cf65cf8bc9053b033c38d87150e322efc38580e11742039407180b915f62a8c5db816f0d2a142433b82b70646338c08b8b8b0d364884446829d0e7a1f4a5e4cbc917971c6c38a8989000d2f262f0836506be00240894ba18bb60d941ac8b9f0172055a5cfc36506be17840874b8fa3ce05325b9c2c30d36041c4458b4b909e1dea598c3bb1a8a134469c4b2b97ee0ef46a148538c0a214a58ec305029d228615e869e8e7734841af835119760aac39d486d8e361c544368601114121b638d871510da2e62127c603049d2c6e548884495d31ddc44388488e731ce43af4a9191521e4a53dc10716be053a513c67d0f8a21e644888789397) (ReplayFast.packedGroup 6 0x441f48b2b1739016638b871513160c84003805900ae1cec59a43218e2e1c541908b9d0bca0d8c1b2802d016a274400187170e2a262c1b285e10bb6174c1af83590226055c51c886f017a04b400c84bf09f22ef45f58baf090e2ee2190c02d0bc217941f48011028e1c5438b836306ca02d44e8898b0bb6174c1af835906a2044c5ea81571472005c4378b27030e31945f78afd01a245bc5ba41478e2e1c544c583650bc2176c1af83590226055c51c8007017a48041428051975e03145a8402d8e2e1c5438c8bc31316024c1b285e50bc2176c2e9835906a2005401685ff0c02180c5ce8b2704a60f9c0198031005628e44e8818f0586145c237805101462f243b087630ebe213c3f388730fc621443bc8105019e061c57e80d3177213e40a380692426055a034c7170e2a0d7c1ac8aa5018603045d78b51070a0a2c0d28068828f1c5c38a85d306a20d94067818715fa1c2c2ed83591806056c0b5816d154a0d240a385ca80a31c5438b80930e322f0c0168601173a180c593803113a200cc51c83650bb60d6401f8051192a056c552804101822cd40d28b5080a300fc04987150e2e1c645e1802d0c022e743018b27006628e464a87170e2a0d942ed835f06b2056c145802f954a03045a8402d8e2e1c5438c8bc3005a18f401682531b220f8c19087150e2e00bc4e88191002a014442787610146171443b87e70f6e21c443988890e322f0c3858509164e00cc51c85170d3d1716049870b0cbd142601f87170e2a17942ed836306b2077c0cd843304522e8c0228b3480a300b46c883e30642094c049870b10ea197a017c02d1b220f8c12980150e2e1c5438c8bc306ca17941b180b3006200bc01f8b2714720b040c785170b8a49045d7873b166a014455280c30a12041c17e877b16a2213c58a87b50336077a39dc7150e2e2e8c049863b1b35171638b87150e322f0c28b803f0bc2176c02a8053166a2a9418087750a13030c2be873a8643005438b87150e322f0c04983650bca17842ed83630b8e1714237846713a22e8c0598031005e0154029803f164e28e459a8aa505820c0439d80c30ee9094e04987170e2a094c12a8b2700622742016cd910e2a1c5c2848a390e322f0c5ce8513012611ac38d870b06be0d6431281f5005a0a2c4e88b5104aa0af432f887110e60c82284c509019e1c5c38a871917862e7428980150e16063c16181050ef6213c445869e8a13364438a8717173e28e45ce80150e361c6431281f50e2e1c5438c8bc30586024c38585e10bb60d7c1ac828b16a2142464a837b018a1dd62628bae8e7f213c3b0473d84aa11bc04f4737830e05b457e427f8e2a1c5c51c898b06ca17842ed835910de055c55280c304fe2eba39ac491000d1c7e38c87150d1d0a7638b871506be0d4414e424f849e2c9a376c009000d18f616082c3164e00cc51c450988d618042898a18853b0abc14e8b74896f214c5ce417189da03ca04bc09702e111a61ba800d07a20e6a14ec7170e2a1fa414e8bb88837213c3c7439d8e361c6430f42ff87a200ea14ec0d5197d038e0718aa11516047452a42938896470a071c0e315c604645c4414d984633640a18c8a81d70e1421940e787a200e2071c11b022e2be204ccd19052e364a049c71b0e2a176c1b2835901d6024c0ad8aa2812f18f461340938e2a1c6c1b1835106b20d7c04980cf012e475466f8a36812f1c5c38a871b178216041828015012e2eb404c82ff146e1c645df85170586039c06080e281cf06340a640998126033c38d87150bc2174c1b2835f06a204540c18afb02320a745dd4097812e024c06787170e2a1c6c5e083050b021c645df870b0bc2176c2e9836506be0d442878099022a060c57d8119177615ac2b386ad090a1ba444f8737105e12d4061829281331c5438c871b177e1c5c5e08093019e0c142c085e106ca0d7c1ce40978126033c38b87150e362f0418285810e322efc2f0836506be025c08a80e7002a02645d6839d8526143c0c682c3018605360838b5f0295026604b871b0e2a02645dd855f0bc2176c25f40e7812e1c6c38a80991776157c04980cf06c60d7c1ac835123aa270451b40998e361c5404c8599176e024c06785e10ba6166c5d2835106ca167c57d8187089a13e404b852d017a03ac38d8715131217942ed84090866039c0034099812e04540a68093019e03ac38d87150bc20d941af810f180e026451b414d8126033c38d87150bc20d941af8359021e28dc0608bf2812f024c067871b0e2e1c542e9836506be0d440c18afb012e2eec08c82ff146e03440b7814d19ce47f436b414d8e2e1c5438d8bc106b20d4435686b919f9026638a87190e362efc16185170e2e2f041828581031a03ac38585e506ca0d8c0a587890e6a1dd442381070b96005404c8972812f024c06787150e3617841b2835f05261c5438d8097029a2eb40618c6885ff024c0678b9e853b0534149c10f146d053638a871b06a2174c04980cf06ca060c57d871717821c645df870b0bc2176c28b82c301a62edc24784fb0ad219c435683050b021ba491a869a812f1c5438d83510ba6024c067836503062bec0b0818d0e322efc38585e106be05345d6850f021e025c51b801501a2030c5b9816f0ce20aba0a6c7150e360d442e980cf06ca060c57d85e10bb60d7c0878a3701a62edc24784be81d3))) (q (q (ReplayFast.packedGroup 6 0x1bcc32f871702de1bcc3598b6a8a87150c37e8841109e22ba3e7c01303611ef68d7839a8f7700b42f647b98c5217b23dbc36d232207023dac36d1b0a070239dc7170e2a1cec32f8b810d622dfa39dc7170e2a1cec5be47b39a9e0dc46b389cb19a11dd66a783711ace334429f87748f2b10d48e1479385c633623c7cda91a4a1df46714789852e1df6171872e8ef71dec3c48d608ef71df43bd47899a9e1354654477d89a2135c657475f8e361d7a3b1c763194a0a643dd477b9b0e134c65f475f963e2ed45ca40938e321c54049886d0ebe18145cd471f8abe129a35ec7f70e3d1ade1b6912a805b1adc35e802c8eeb216424647618e361c643b08b6d16b6180c5ae4763852e1eea04ccd1901321cba3b0c71b0e322c44589860116111d7e38c871510da2c923acc17901151d4e3008b208e772ec43598bb28e6f21742f647258016001a38fc4c707551c2e68e82971b3d1bce38b816f16aa1ac45ac465f8d7e1ae4016463d90ae44e22e2c629237516fe28989b100e626ea289c06f00e22aea287c15f00f600043928752896f041c1e385c50ef9125e189815a88d709840594467890609a405a439d862e1bca1c6c47123ed0c8623c85850bd10a76389865e84ff1204059415b832a056a129c3050dd5093e00685f70f7106962e685d1085d051e28d85b308e617a2093c5cb163605da04bc0012352047a034c2c30a2e172c5748102805f147c087402d8e2a1c5c04b8147005a01ac38b87151316024c1b285db06b200bc00a80a5000e2744034819104aa11bc0508aa50eb2055c9058127025a22a408a8b8d15fa2ef43c9831d0b3e05d2017c7150e2e0d941af85e1022628e401785db098a2ebc0a3898b06b22fdc64a80c301fa2a9465d886f02ad051e0178009001e069204bd225154a01a601787170e2a17842ed835f06b213145d78c95018e1cea017c02f0e2e1c541b285e10bb60d7c1ac800d0022004c0ad828b02262a945a885bf147100be38b87151316001c64a802f0e2e1c541b285e106be01a41f181131472025c5d780c3028e2a9204bc5e10bb612fc24b849101761c7c14e4069805e17dc38d87190c3900be016806b0e2e1c5438c8bc3012617942f0835f06b200bc0348baf0a1e36443008603173a2c9c1f580310066005412989d11472064423780a105861d7c4398779020e031439d40699b2200bc016806b0e2e1c5438c8bc31316024c2f285e10bb618043018b9d164e0fac1c2838d006200541298ba3000e2744233819101421d8c3f38851097e124424a8bb9177a15cc9084059885e0e62017c0930e2e1c5438c8bc3005e2e743008d9080a308e4107402f8e2e1c544c583d100b2004c00387170e2a0d942f085db06be0d6401780b9017a043c64a8285097e014451c402f8e2e1c541b285e10bb60d7c1ac8113192a055c142802f1471016638b87150e322f0c049836306be080c034402d80b200b404b824f07b20f3c0d2c7170e2a0d942f085db06be0d641458113098a2d4451c81a51929093e04b8059005a1c5c38a87191786024c2f085db06c60d7c1ac828b1b222d443018b2704060f440198c95098a28e40d2c0c5175d025e04b80930e2e1c545ce846b0e322f0c289802d074218041e38807109e222c02c870b06be0d6414588a116a1025e38b8715173a0d942f28363002a02d404b89d0829b0b040ef4059833600b438b87150e322f0c04983650bca0d8c02c89d1016a05345ce860114e5053638b87150e322f0c04983d9006201a659386031b21016601687170e2a1c645e1809306ca17842ed835900b2002c034815b154a05341e883d9098a2ebc6c88c95185e031c301804116a22c9c0d28b34829b1c5c38a83590bb60d9402c800b00d2056c5528093011a1c645e1898b0bc20d7c5ce80370072180408781f510de0532034c015012611bc12a8191005a0e8438b87150e322f0c01f80a30ec61d7c3f3887310a220243bc8069173a180428983c680d3005401687170e2a1c645e180930e160d942f085db0ba60d441e883d9098a2ebc2878c9518ba36446a1860309622c9c2e58033147209fc16187370209016602c800f192a1c5c38a8097173a0d941af85e1022628e4046802d0e322f0c04985db028e2a940618baf098a0f3c034824e812f1c5438b836506be17840898a3900322fda02cc7150e2e0d941af85e1022628e40cd80930bb60d640ad8321154a030c0608baf16a213142fd80590082010c59a8ba3034a0e14593839d096d01661bd87170e2a1c645e1809306be0d445e7863d002e2e7459383851822025a016c7170e2a0d942f285e10bb60d8c1af8359005a02d44e880590226056c51c8aa50642030439dc28516a10c866038bd5011e30e202cc02d0e2e1c544c583650ba60d4402c8afd030e0614190886e8a13108c03040598e2e1c5402c8aa5007e17941b18365005a02d44e887191786024c2f0835f022628e4190850906f618f45ce83eb0bee1cec00b8b2700d230e463d806d00de468488c8c708e7700b438a87170bca0d8c1b280b513a2016455285090bc2024c38c8bc3007e0d7c0898a3906f618f45ce83eb0bee0c8438d8bd500d2187a31ec51708de09540c886010032028c1e487630b8b1f9c40445098e2a1c5c1b2835f0bc2044c51c85e50bb60fa42628b9d175e00640618bd486431c5c38a85e50bc2) (ReplayFast.packedGroup 6 0x1c6c38c85e10ba613dc07280b9000e03d401380290c49024e2f287150e3619342e9864f0482116c04c873b22320d441af82ad0456024c0b7cd611ace0a5c0e087af0f4e1f64448885d0f8a05bc2af865f05b21cba0b7c9890f76455a049c5e50e2a1c6c32685d30c9e090422d809906ee024c2f78365098e05bc05e871e82df1c5438d864f0482179432685d308b6026439d80930bde0d941b68377045610d488c80e502de0d8c420875f017200b410c835886cb0db438a871b0c9e08ac32684350f6e0eac385872286c70db42f287150e3619342e9864f0482116c04c873b06ee08ac21a911901ca02e40b78d9306b236a4385872e86b30db41d583a716620efc8cd8bfa82df024c38a871b0c9a193c88c835106be0ab4115843506c61fe442082970f6a0edc59887610bf607ea049c3590bb605bc2f287150e3619342e9864f0482116c1bb80990e76024c2af8409017a0814449813c82df179438a871b0c9a174c327824108b6026439d80930abe369c38d836d0e2a193c115911906ca05bc2e28d9282df0d441af82ad0e321c5c14b816f0ce62da43588b708e771c5c38a82ef10ae1b6a049c09922321c5438d864d086a193c11580e50172174c1b682410bca116c1bb873b01260d944208763052e1c2c1d383bf0f9246cc5fd47638e2a1c6c327820522320d441af82ad0bca19342e9824108b60ddc11584350cbe1ed41c683b70f7a2cc239dcda90ebe1fe2049c71b0bc2174c27b87150c9a193c1b6911906a20d7c156822b086a0d9442087d10c5217b442a88910fee1e9c1d381bd076e073c049916686cb0db438a871b0c9e08ac32684350f6e1c2c1d540e58ec61dec3db40998e2a1c6c326864f045610d488c809901ca34840abcd5d234217bc3c940e586ca1c5438d864f04824834326822b086a44641af8351055a039462381571995189e89483a682af343c1b6850f0d6e329426388990fb9039604c87150e36193c115864d086a055c8d085ef01c9055e313878881cb446438a871b0c9a193c120862706a20d7c1568365241a08ac21a85db06b203943db878f02ae2742072d1190132179438a871b0c9a174c327824108b60ddc2fa85f90bee26ec1b19221041a0d6411480090c4e0d441af82ad06ca48342f085db0ec6001c05d84f70ad2055c391873b13a2369204cd1191a42446404c86b50e321c542ed85d30c4e48842b480e51ace1abc3ba88a90f65039631387150e36193c120911901321ad42f2864d0ba6116c11584350e321e4c2f780e5098e1a5414687b5109e365c3be8cd8909f0edc910820d0776350c1bb85db0bc246bc8bc40e58e2a1c6c32684350c9e08ac04c85e50ba6090422d83770bb6446435a86270ad21024910820d22d2262438c85e10f6e0eac14687f70ffa1a54448884309f2208c3d681bd01ca35ec6cb897319b103960e783770ba6176c313856908124884106836306be0d641a881d703b2213c072889f1a0a33dc4b98cc681cb0ddc8d791b301ca00d2427cbeb17b625cc5ff47938e321c54348868f051a131c3db4099a232348438a871b0c9e08ac31380990f1335846b3878919a1026688c87150e36193421a864f045609042f285d308b64884106862706ee0db404c87930bde27046d4878f0e160e9c1db87c9077e0eec1c6916917f63514357800d109e00e24e0c79322321c5438d864f0456189c04c85e50c9a174c120845b244208341a8835f055a0d9490685e10bb60d8c1ac87f9098e27440ac8221138207ec4e749d1a442189c38c8717052e05bc3398b57159a2dc453c86b3022e339a4e0c5ef06ee176c2e984232316102424985688f27446438a871b0c9e08ac313809906da193421a82410f2617942e9845b244208341a8835f055a0d9490683770bea27446d4878f0e160eac1d384c7077635142fd89c08e1744643fb889110aa17b4314870a93a3179438a871b0c9a174c327824108b60ddc2fa91190456189c04c84350f264884106835106be0ab41b2920d0bc21fe426389d10bf6069c4e749d18bca17841b1835f03f627044e7c3e70125026604c8d9693830ddc2ed85d306c60d641148423081222642b447f98e2a1c6c327822b0c9a10d414b87b68f27488431387630ff227046b08d6719a20b8c3c949c186a20d7c156876302de488431387190e2e1e3c3c9867309ae2dc43598cc28ff327046238d0f194a332c1b683ab02be1fe23abc7d90ead27063db8c4d19a232a40af91c7038126ee38d87190bca17841b1835f03f20fa4312475386c60d7c3a991b303f1262e26b83aa8ea71c6c38c85e50bc2189430f85f723660fa2049c753012526261b683711a9d25ce29f848c8f270d441af82ad0e3217842e9876309fe05bc5a9867316ad17168b385c51b3d02663c9809890b3136440e887310711d4e42c87529153131c14686949143157c205489f8bca176c44dc2210865226605d80f8912701740ad487d8f8a455a438c86b10f91b0e361886d90d6224a3dcc7b91b19216633c876090af158c31348538d2a0a34397484f839e46ea3afcd670ebe36a23eec7dd1a4921066a88d9309a235ea416d1af000d1f7668784d11a291d4e38c87530fb91d7e2688d888ea71c643af8bb50ea5205e44887f7100f0db41d347e9809e08a23eec75f172e180c58c47d383461e662f691630f311bce05e85648cbf)) (q (ReplayFast.packedGroup 6 0xb648ab4b1584560702589c3ff0a5a12942548382908f0a6c0e0867d0456211a588c1d9037d1eee1db87ba95fb14b42638aa495f72b342524af98a9615542f44ae990ca2d92571d15114312b36001839e954b19b42534aa3a27a0dfa550d18d06fd2a2e8d683aa853f07ac14f81ca94f709d4137463da43a203c31e4151827206540a885e894f30f8c35e4a738e9e1fca3f1c3b5076610d41db87e294ab00341e891ee94730f2c1d84a37879e0ec250cc1d5033d274600686bc939f11c41cd49c186de1cb24ddc29b038126268f488aa8efb1df43914973879e0eca3c8c2d90f21086610c83a887fb0dbc20783fc9153147432f489f8a5a123244ec3730bee17d2449c80b0db122461db84a923dd223e33d8607037d217e1db885f23dd221e1dd83a891070f046ed487b886e487489f83aa90e703f4435c0dd0ee2468a433c72d0f9609ba430c1790105217e254848890bb0b1c15747b98bf61ee242dc47d0169215e44192330dd12156214839e90a709d40d64851811e012a427c4370d6d212e8f783b70751196632c83a690930ef41d4484188ea2102423c6f70ca51eee3dd83b0908b4084421c4af1e21210613391fa907b103c2578382906f07740cf482f839e067a416c401103b131c21a83b490170c54354480384fa1f9a3fec3b7086a0ec23fcc22b0caa19423dac4af0f691fde04791410e86012a3f3c26f0fcb454c0d147e3a43a1f86405837e8fbb0dcc00347db84fa44c23ecc275042206d23e8c84d115d1f363bd87088f9317ec009839e8f7f0dc400047bd881e0e0a3ddc43524391ee600981b48f6f1c8489183a88f6b12248c483828edf09bc3b780dc8f670f4401b47b1882648723d7c40f06fd1e9e29e848c8f2710dc1d547918a5a1b7a25bc515096d01661b9805880d3063c034478f86f247ca17fc00d05fd039e00680e684a71c3c12947198e32341a1c1c36b07051a7e388869e8d3b1c4434e414b831a052a0a4c18d0291053e0c6814e8dfb1c3437e46ff8e1a1bfa37dc70d0df502760c8809c87030dac1c0437f86d60dfa34dc7110d351b9e38786e6874b0db41d243a986da0ea2051c1910145027e0c8809e820f063c0834103831e040a082c18f02091ba638786e88dd71c3c37543ff86de0ffa1fdc36f07f50fe61b783f888030dbc200465d8e2619723c4c7e70f2100063ec80008f0b1f643e6476b8fb21daa3a7c7d90e9d1d1e3ec87468f07210c3c2477390861dca3b4c8430ed11d36421874c8efb21cc40e477b90e61efa3bac887106d1d9e443882e8ec7221c4014761913a20f23afc86b0f051d4e43587668e9721ec433474390f61d2a39ec89110c11cee44887428e63223c42f45ed90b617b22e5c8510b951c8e42585ca8e3f21242e54717908e172a385c8450b950d263f183488e131f841a440018e6200022a1c70f0b3a1ac42ba854289130dc4244448d86e2123224bc37322d505ce0c5817282eb062c0ba40a1832202821d5c36d075505de0c5817680af015c24b438d8b5a0e321cec717073911ae0cc846a84ff066413f450980221422017c197005d06a600981a88deb064439e46f186e647e2377c00f23791af61b991d88d6b1c5c8e546af859a474205bc199016d02c60cc80b0815f066405740b5833202d21cdc373073502ce0cc80b282ab06540aa4153832a054a0acc19502b1101e1bb8406830f064c0c341838326060a1ccc37307310e7e1b9839e89470de425144a186f2128224fc379093d1aae3899116872f0dcc1cb43b386ea0eca1d8c375076112961bc84a4894f0de42534113832e044a086c1970219043e0cb810e880b0ddc202440986ee1022354c7170de91a9e38c86aa8d4b1c64354465f8e321a9a2f2c7190d4906060c98180830b064c0c245e18e2a1c222edc7170de1174e38b86ee88cf0664233424f86e6093a2e2c31323c9102e44387b0874f0d242e591eb0fc90d963ed834886c70d243f387e486bf11641da4359814a018a1a8c40f229d06be211822882af0a3413940e585b20844106409986ee102c099808a80b7016c003409384720732016c3770be900a6177820e804f446469091190e2a1c6c327864d004e1ad421a822b02ae179438a871b0c9a174c327824108b602640138093223200a468c802d1a51024e38b87150ac619a436b402d8bca1c5438d864d0ba6193c120845b223210d41bb80271312343c072820d0132024c05c802d11221fdc1d383bb105a342a072c2d901c905be89187c481cb1c6438a8d1d0c52452c2f6828d10aa1a5444886bc805300a46ae402d93121f144118855005900a62f287150e3619342e9864f0482116c04c873b1b4e1c5438d864d086a193c1158027131200a4448885510461f14072802d8bda262401387150e3218a401686af0a5a35fc13988a90919039604c9119004e1c5438d864d086a193c1158793012602e44c482410052224442a87c50bde17942e9845b06ee1c6416c82050f7203940de87ad10861ff41d584c710a503960e780e5000e002c8a140e583ae07645ef81af04ea09c2049c7190e2a17842e9835f06a20aac27c869480531c6438a87f70f4e0eac45481c0804f446469080990bca1c5438d864d0ba6193c120845b045610d488c835f06a20ab439d809302de0ddc8d085f9004e02f42af87530811009e8d085f90bee26ec1a8835f055a) (q (ReplayFast.packedGroup 6 0x72c19a82c5004d484e2fd81b2a4230884106520f87da0eca906c5870bb508de106820f043e086c11b8288985f0884617520788ea1924105821b23f548161658288a40717e48e94c2f985e082a900c5910ba547fe0f986a30c4947f62d786d30bc147e619e8333041d47de29385230351377619a8ddca3e7192c8f6c6a90db5472600985fb239147ae8d98406a3cf19348f2c65304bb09748fd51e18b560d9c28d85190351476e0a385b3035214641b351b3802617ec8d951d1880e470c8dec3b1076a45662d59158985f08fc106800f044230bc8de91d10369476617791d58c961b6a603cc070dd14726106820b036206d48e4830723a9474618391d0a3ab0cbc8e8c2590511472e2c9815aa39306d416681b090d3002c0f881b08e9f18fc3a78868a38f002c0f881b2a37b08840078c2f059a06d28d9cbeb08a6343c20451a98016078c8d451af8a4e1a9a8d5c58b06cd46a60d8830f0365468627a80f4a3230c34106518d8476459a218c307041910b621885d90859461e185820ca2f30c2c02f47478e8e1fca8b7c3bd06fd45ae07e8022806714a4019512b847244ac02851698aba2a928b3c20f0612082a8b2c23104c6082a8b1c2e7026e0c4c106515b8da6350a8acc51b0641454e8e4848ca29f08ec0e4514388aa0ed289fc2cb0d4d44ee174820ca273112c1da512b8392082c19682c7223144960e482c7041e0cb488ed11d041d447e111820ca23b082c88cc25f06120a2288bc23903913776196820e9bb7086c1054da78332065c6d34da99992050c6374da78016078c01a4da58332064c6cd4d9f9b2e0e0a6cdc2390105365e8c4848a95c7134c8af4a2983aa06f457187a493e706640c981971452265c03789f29b2708ec1074d918b6e06026c6c5191b1316cc1b34d878e061a3a420c64f0ca621040e44d85866216c409981829aff18b42a084008fd309843f44d7b852a205a1acc0a500120d646b8c061062648226b3c0b71ac3096c1054d5d8d0e2c726aac51d0d49354628c848f09f5353e05d84ef0cd6128a38cc2d50e31351615e869a9a8716d419c868d0bc134fe13480b69a7314ac0874d298c2617d2692c4f507692d7e5af8102960b14ac3534a5793ee2c140618a569a430f7c3114d1d8aba102268cc20b065e083268ac5850b1612925d1c06700c2098405a481d8ea2477403d881d01bd009e0138ba2969f009c5a74151804e0542598c02716612be60138af88643009c1904147804e051a687c02723fd342e01392029a0f009c90245e9804e47b21b3c0270bd10a260138366850f0a241a982869a0b13441d24d03884642c2680d18d07011e56296879499fb103438ac435080d009e38a802699ef0b641074ceb8a5a470a661cc9915ed2cfe08c8a88967b2cf459f86b116751c5638a8cc299cf10d44034ce3839e06ca66fc36b2269336629e8c1099af10bc008842a96f316a4195920695cf292c06889e2956b229c37f4a8f951e2b9c08b8b78955f02f42b08138947b28f455a811b155d3346052803699970bbc1064cc785b209c2661cd711b3632fe3158cbb86de44d2574c1d903790fe61b7911f101e45548be8ae907f132de1b7912099671004574c43515d20ed2658c009175d32be5538b0f01a627e2654c3b7100d32968998a1899430dac39b4c99970e045c54f4c9589da129a647c4bf0731322e316854118210d66004835898f745440d04c71a2aa31a68a4826e98cb08ac1054c5d86da44d2626d15103452a2e2638a8a988f157c2044ac795b22b1c06a89ea9873108c2034c35806a184c01b463d8c5618f2406c437101a4872617c221001e06c2611c66909f52e3e0058c22860306341808047171d2ba6263848c8c832ba43204c2783ae06f2611c1e30361300e6018270983f075c0cf8c15a35606f2608c36f0e4d2e360e78b8c913f073c01c471b913e470a38ac71b0e2a112c3264c0b8f9609ca603d2330e2d300e8b8848a97ff456c3cd4817a24e06fa406c81710192fee0f181c897ef134c3da4bf38776489a1a3c1910e461c7c39c812901420d1c0834bef8b0615aa5f5c01307352f7e19d8184806700cc169811297b719b42b080bd09492f5612d80b68d331a6433d4bcf81f600ea5e5ccb319620d9a589c40f16252f0e14681ca97830a5c0df4bbf853606fa5dec4c7177712a42514bb98bf217d25dbc4c70952127a5dac561017a2a925d9c4350ca52ec614c8272975f0de49094bada3461d7c0904ba58306022a5d1c30f04ae0d9a59ac36f16692e7e60f8c1d06cd2e7666b8cd506cd2e6e14b826e973311ec8fd4b978bba179c0ca8199085601825cac525021d2e3613a81b297170a5c53dc1bf039e29ea5c4c8710f5529ee53d81b297030ef46ee4b7f89a20ea25bac47507612dce0f281c896e3478437f47af87821eba5b6c80f07fd2dae40e87a696d309a40434b618a5a122a5aec47d08d52d6e2448b59876e2d5e26383b296a7131c1d54b51898e19f20e2d1f1038927461f189d0969f13b490a83b308e62d3a382c2c70e0a0aba5a7c3b3154a0f5457c4b35a2822a8440787ba966708ac2874b318cda129425184dd15f12cae2228a38964f44cc0cf4b258dbe1b5c18686a89647002401d4b218532200a58fc6490c492c76165865e90972d841bf42b3894a127c00184c710950ac6159834b05612c6e1dd837e9633) (ReplayFast.packedGroup 6 0x6644e1870d0bc6062415f82c305762c5c5c28b4925122e0c23792730bfe186c14e8b7710ea145442652898bce0d8430b91fa8e13028439c87089987064c0ca86bf0d66330a943c193032a1ac459fcb3f15c14a160cc819506ae0d84114801100c14a0e6698c0d0826336a940c64b0dbd34e60e5803b0c460b2469c527f844e0d9a3f7c0c707051e563f587ef224645f44038795091549f612b8228a4f71ca4245520fa4de483a93cc18d03162eb210cc36d0776086293bc525022505662c48158a4eb16dc0c14b2381662c8c05a527385a21a9a938c261016d49be1d98473076949b628f8525093d49ae33486dea4d3102423891c2a4cf00341cc5265a3461d4c8a480cd24c7046c138526187a20eca450c815080116f62de85e0847b0ddc4504233847a08cc144485580222152095c0030256019a92fc27d24bb068c92dc0e504e1496616c820ca367100c8d95257879a47ba6c6c4710cda34543368aa51b1a129292ac37f07e6201a929c4af091506a61b981a8a4a30dac5b7517f86e245fa927c241005149361e785f70c4149260018060a48f32a41cd5227851a45ca680c215033d2f1e16c895096bf06640ca800f00c12cde381864c960307041398aeb845633da55fc03d14d300dc00581fa94bb08ec3284a258c5217b2510c35d069e0aba50fc35d069e0ab24f8c193032e27c406a8aea9437064c0cb80b9055203c2503c3b7039e188a4d5c9ab1a9927b62f181990bce065c01a803d001a0f9a4eec199032629724e4c1990326271e2268084938b09f461b49bd876e489a4d5c55f199d212e0ea884a93430d741ab8361069e2e7c2af8c0c9327333c1de8bd892a309f43f2c7e504e11e361de809e8f170904041478784fa09c22e3cbd703aa327a0edc295038105c60c98197017605c20bac241041d052633585f481ff19ac34b40e99a222f9c50c8cf2813f178c0cc81950bba065c4de809f1342264c07480c3098a2712074c199013e065c4c98195134230ac004800f137a000c1ae835706c20d3c5e98bc718e631b43c3817501d203fc4e2857d0a22171c0cc88bd032e264c0ca89a10312052458082bf03b60bf4081812982521f7a2e3c34106862d7c0a741758332064c4d58195134204e44e4811918cd03fe1ae8c2b06ae0d3c1b0800f18da00245e9809f137a31cc0ba81d5239a076c0cc81931356065c4c980ff00061e1c5e388bd032a26840c480e9138a15f458082fd029e106c1a4816b0b8d1e1e0cc81931356065c4c980f3138e034c631409f985600244a88bd3013e005c1ab835d001e0d841a78c6d137a052463945c79b3630da0bac35706ba0d841a78c6d02930dac0cc81950e3a2a848a8840d157e067a04fcc2b12a226f46398197032a27740c989ed013e045c50d814906d606641028065081a2a820a4c197032627b40cc8083140e01b461b409f832e06544ee8951137a05242be809e829331cc1b58d00813f25440cb819513ba05243c687390f161d9c3c38a91143e1214633819313da26f4639836b000612d42e085c7144205d41a2809e9443064c0ca81390ac2326c2af8c7f0c5a14b40cb89ed00de448250fc003032a064c615895118ce04dc09c819713da27744de85e30baa06642ee84bd144215f40a4841b114628942b28a6900da01bc5038a1f040a100c0324a258d5a1b345128b09860a1ba2534c19312a2066461b8a5d88a602124a8cc2b137a2544001800f001229740cb819513ba238453480c71a0129a61ae8357032e29a2580c71d22a206640ca8aa10346103455fc21100c929760cb88e117c633b452e82d90e5a1f2c38e87410046073c0ea8d0903960a3413e826c94d30a045074a5d832e064c4f6819513ba04dc50d8117199925466158009001e26f40018a5d14d22f8c07e8ca704fa065c0c980f1051a0d741ab828112a2219a534c0031856003c0048a5d06d606640ca80010e3a2a843f99151081a0e0403280c50422068a52ec35d0332064c0ca8361032e2f7407e8017193e03c455f8a4514ba07e40e18083248e29a255fc19703262f7407e8c9f01e2005c1ae819906c203045848b01157e07e40e18083166e491e0368c4096130d741ab82808e571cac1394a17818209b2074c5e30bba03a24fdc4ef055926fe0cc81971612285c00b89be937b000c1ae8199032606541b08197002600340088c05179a26f44d08a4513ba03f400b8c0914ba03c40fc81c30106492453449bd801a00445e689bd039e27ea4dec00d00222f34602801300060d740cc819306ae0d840cb924701fa030460480f1050226f455f8b0103f2070c0418b37249301b46005247801a00445e6819711c2008c607c73b0e4127ee008801313f6491c602834f06c20d741ab8c0f032e0a0413e8a0ea48f30141ae819906ae030400b8281137927ee602835d06ae065c4fd80c105022c02922c2cd058a072a921c36b0e59490609b858902b548fe1ec83b0935f00d401d848108d5265e4d780d1132d48f601d80350a3612041b34ba184aa11bc14e45018586145c0828ba1014113f628085cf09f905de036832702ed48ee2de8186a4730dac1b7908aa46f14fc24542278a4214641d94225844a089c144523586ea0eb48ed8beb0b1606a25bac66716ea47ea918c453080d48be28e85e4a45b1d04010522989a61222912c76b0fe5488624080b4a43f))))) (q (q (q (ReplayFast.packedGroup 6 0x47d43ef873f025248cc2058b7705ba2c5c00b86a90d4e32642ff86150b02094c0ef8b83033611bc31c80a3165a00fc11442dd813a0c7418c810705b90c760c98adb032a0cac19180e30d0a2d5218cc195013a2a0c0c98adb06ae177418282f98d52326216ec197143a065454181991386178c0c4834902521c645bb412996961cfc28a867e820f06644e1825104aa2c5c9448b82813b026c0cc8193031206541a3809d022e0be44d881070b82172428585150a2e2bbc5728af50252053407182dd06320d8c1288255155a1a6c57943198bc6064c15f871915590b762f1835d11621bf4338865e829b178c1ae86830cbd04a60c9819506320c7c565868501c5041e0c9809d022e06644d882f9068e026c1ae8189032a0d5c16e8aad002e094415f834301c6144c579871308de04a418c8acb0d0a2bd430181071792028c060875d158a102c3ad814c820f0afc1288017032606541ab8361007e01040a18a3d020e08a43bc819b0eee0532094c2bf04a2005c1a481290e7e0c72289c199032626c40c486450c8e2bb40448abb08c6144c18d8bc50e110d0e1a382bf0332064c08b89b104a2005c17c81890e1a0c7c09483630692050c458873f0146170c37f42dd8326027408b819913620d1c04d8189032a0d5c2ee82dd0b4a0d0c15a82c315962bd49448af308de1a1407186b90ce21a1c57785a30dfa22bc42686a90c2d1ae62f18b1c8d0b178c3428b1c8b4b027408b8193013606542d2831b06320c7c55d8acb01c6070c3238af30d5e2bdc3258a1f0e0636843178637238630446bc46af86ae177435445a5813a045c16e8199032626c404d8189032a0d5c2ee86af0496095455d8af30d3619243238ae515da038c8f6846d0b4a176c37f86170fa11abe04e811703120b7417c8363114a0d5c2ee86a9013a0be408b809b0326185c3748af68d37179c1b0861923f519fe00c846d0a73041c18ec14301450b760c987130e222bcc9448af4813b06541ab85dd013a1aa454f4129802e09440948106813b064c0ca8a4d063a06644d183470dc20bec04e8a9d0586145c16e86db0a7217fc33f824b04aa29ac3238a9a8cff145c161870f031219fa29cc2c30e1e06540cc89a30312179c1b091fb153609542378363237e229404d86e7032a0d842f391fb1536180454688a50326026c31b8a8f0dd2178c0ca85e70bba15ec549838508560a4c1f342dd8e1e06540cc89a30326293404d85d50312179c1b0834f05ba178407185a90a7217fc8fd8a9b04aa2dc233fc363111a1a7a29cc193032a29342d486ff115647a434f42dd8e1e06540cc89a30136064c0c4867105ba17fc34e8881111a229c1b1824b04aa29ac54d86470df6038a16ec6710136368438781950332268c0c485e706c247ec6ca8a9b04aa180c31c836314be29944468d450d5e29c204ec6e1068e178c1ae809d0db61a9c04d8da1032a06644d1819305ba2a6c31b8639151e299429c8bfd0032005c546861b14bd14e60cc85e70bba065c26d861b07c646c401a44db83320d5c1b08197007a00dc0fa8ace85bb06540cc89a3032e4a2430a8a5f057700f400b8bfc813b178c1ae865f0dc2064c0ca8a4d068e026c0cb867f0d0a1a0c53b80f701a21b74660409b8baa0d3c356809d0bc20aec342868301360b8c0c9819701ee2b6c5be8b5501ae32e204dc6ad0baa0d3c2f086710bba0d5c2ed81930312065c298853f0a720b7417086a50e1e026c08c869b158e2b6428581058e3e1dd426d409b8e1e064c0cb80f7033206240ca8a43133e29d454080d1056a0c8c28584db196a20ec41a86e524560d94385809b02090b760c981950d710aee04e85dd06ae1ab42ed8193032a0aec16e86b9823a046c35c8a5285bb1ab42ea834f0bc219c40cc81950e720b7434d8119133e11bc2318a850c8a29fa16ec2e10a2e0b0c2ee83570d5a176c352870f0a7214c40c482dc911306640c989a904aa2b7239cc193032a2b7c08c8a868d4b064c0ca8b3e8d3706640c989a908de118c56e864515a90b860c98195032e276c08c89ea85bb2134445869a85771ab42ea834f013a178433885dd06ae176c0cc81930312179c1b08197057647ec44482dd15b6270c5c38a1d170a2e0c38783050586145c12a86a50cc248ac1b1816502c2040e37a814302050b760cc819303120b741708347022e2bd457b89b10e722bca444c199031206540cb8a83153e2a744d189e515360b7417087398e1e0b0c28b825506c61a96446869a85771ab42ea834f013a178433885dd06ae176c2ff82e30575185e08b858115ed0d1e0c98195032e27d408b89e4857706640c98189032a065c56d89c3170e2a0c50e8b850e1e160416185170d3a22244458b4717422e0c3228b7b0b4e118c426409d8bba0d5c35685db0332064c0c481950bce0d840cb80e30e1a330c9438adb13862e1c5418a1d0b52160415d825504a2092c5c18b17167a47ec30b86190c922e145bb8b7b0a2e0064236806f0e460d1c39c814301390aee0ca8a830bba0d5c35685db170e1604182819315b616a41958197143a06644e1870d0312179c1b082bb06c622c444687010ce21a945c191fb0bfe2d245c2861516ee11b428a83a69693065c50e88778a2e1a7a352c18906c621dc0cb8a1d0332270c2f1835d08de2e841d385ff0a2e1a945c242bb83262b6c2d48197143a) (ReplayFast.packedGroup 6 0xe7215dc52d098e129a15ac3c10701043e003803701720b4c087429d86ea17d2129c27d1d2109362ec85df08e6323a125c4230a1204b4204422f8ade17342b641df89ae0ea20c4c2a9039905de126829c82c71cb40abc7cb04e1053612080888253064c0cb800301e5041e381926a820710d465b40eb8332064c57689cd00da2d02071c66b09d6129a051c4532385027666685e30bce264c1f4809e8137454c1ff406999a6336c0cc8195081a4a0c20780650dde4a1466640438326065409d8cdd0bc60d740cc8193031206541ab85dd032e026c0348043023a046c4e9899b013a293c389825508de028c07580e302c60c7c2ed86ff14a622b44538575168e1c2c14e85170bfe1a9c52840eb80d2010c08e811b014606540c9809d149e026c07581950332064c4cd846f0e2623cc0c483570bba1cb43548a530aea0bec2f687170c5e48cc37540eb832a064c0cb89d30a16145c525814d14a1028e0ca80690086046c08e819306ae177405182fb0d52294a051c04300d2047408d8193032a1674071859b1492192c51f831b032e274c2cc8a4b029a2944161819913360274527846f04aa23cc04d8189237e180452283ad0206359489483a4813b01a4021811b023a064c0ca809d0b3a166c0718645149102760348043023a046c051809d032606543578a5305f615d4387809b0312301a051c193032e06544e985150a2e29140b28a50813b010c0c98069023a046c0ca86af14a60bec38781991336065c4e9809b0312170c231846d14922914322864902ca038c51f8a51063e092c1618b70808701a404d8199032606240ca83570bba0b8404e8a431352028c0218739058603ac2e1846f08c62b7456a86450c921aa40718ab90d4a0ca4125830516e103ae03482e100861ce428b81890326065404e8a430aee028c07580e30b3a213445188af01360d5c2ee81630dfe176c1a086e90d4903ae051806905c2010c39c85170326065404e8a430aee0624083884d11160b0c2f3836101d647ec2ff869e81d7064c04e815715aa028c03482e100861ce428b8195148615dc0c481070b9648ac330870b1032213443a82c3033226a448985e30bce2b7444480eb0cba19fc0948ad1002a0fac1d0843902d318ac89a4157814601a417080430e72145c0c98195013a290c2bb8189020e172c4268875058606644d4891306ba0d84322864b15ba2224075829d0c062aa4094801504021cb40e687cb02ad04a691586610a71041e0348193013a166c56a864b041d040e38185e30baa0d5c2ee84f70cda1aa436e40eb8bfe02740c9806905c2010c39c851705860654521857701361abc35283050205010e0518193013a01a40ca8169008604a42cc859d15b2053407140a3832602741ab85dd0e1e041a021c193013a01a417085e306ba144428a8ad715a2010c35381651112064c56e8169033226a42ff861b1552005c051873f10ea0a72021c193033226a40ca8a430bce177401f804301d62b4a0b2c5e706c205920b4c193033226a42f3836108de11b456e8ad102cb18548fd412980d2064c0ca809d148615dc0c4884d114601a40c98195013a290c2bb809b0326065452183570bba2c24083c6a915c102760cc819500d204644cf8129150a11bc12a8193020e038c386809d0b3e0b8404d85e306ba06241ab85dd0dfe22b44578b47053a17fc0b185db0d4a15d442685170d4e1ce20b1c3570bba47b2094c193032a041c071809d033201a408c899f0b3e0b8404d85e706c2065c8fd85ff0d5e1bfc36d88ab23d204a439c92890c2a0aec52d4129858621da083c199032a01a408c899f0326041c54286470c8a299c044806d18b5041e04e819500d20464170809b0bc60d740c98197020e04a439c8685029a29d407b80d119821c0c32f41298332065408c899f14ce01b423782550e2623ec2cf82e10312145c094884d0e161f0443a8a91045e0a740bb8603024f034440b4107813a01a40cc81950232267c23787130b3e0b840c4864b14fe01bc09481070e721a140a68a75150203442858126820f145c0834129832a0d5c2ee85750d522a22083c199032a267c23782550e26178c0c485e7109a1c2c2e588751032198414e843d014217fc30083a1002a0fac53e409d833206540348119133e23ec170809b03260d14195816502c20c9c19180e314ce29d43238685150a1ce42378501002e1cb452d87ad038606ec6938703143d01a60c98195013a2b6c0348b83020e0cac19380e30c8e2cea083c195013a2a0c0c98adb00d22e0c3578c99060a16040cb8a1d020e2e1428b82c3025206644e1809b0312058c07185a90dfe22bc458884d06c6118c1258b7b0c922cea0b1c1991386064c56d81890c8e191459d8b7b0496169c23183a68207215c34f4069832e027450e8107170a04a40ca8a830332270c0c98adb03120d5c2ee82f904aa145c161830500d205a40b3816306921cfc5a5810280d30c142c0846f04aa145c16183a70b9605940b086610dea050c0344107825202740cb8a1d032a2a0c0cc89c303262b6c04d85e306ba06241ab85dd020e0afc15a8b1716aa4a243428b8301c611bc354865f0e3232643388b770b0214545bc4129813a064c56d819506ae177438782f8820f027418e8319020e065c50e8195150606644e1819315b6026c2f1835d03120d5c2ee83610692)) (q (ReplayFast.packedGroup 6 0x2c5c254926707c20d9c685854f00ce3ba458cc2110c521f4a58bc9a309152c2624280bf15ee3afa582c00124ca20ac2454af7814a0d645678adb032e0384085808508a2185a56dc00318690d66052800308122b6c1ac483d8a7a18ac20787ed1079229639688a495eb18ac39b4af3877a2aee2578aba95db147c0864ae5877a201a570c53d24f52b7e912838295bb075c0ee8dec95b716240304ad78d6a1b723a3c0a514fe16c4042402381fa0f0415a874700452b5638191e5166d2b4e26983aa95a308440468062959f108c2fe4acb895e3cea444c4d311112b1e1088aa38482082a53fc0a5228e0cee042833b03051fd626983bb157229fc3fa840d154516f625785bc958b134c61c8423086a22242044ac38e5248a23f6cb6d0fd92af625783bb15770e049258ab989a60ea2556c36d06e23b12550ceaf0c523aca02ed20900ba2a82554d20900a62a862c48408953f017c031859324112a762d68bee947f131c1da42fba47e07b40e481cb05f628fa54dc1d703aa36ea549c61706ce10fc2034a91881e2cd2547d1c3080e16ac2c28568951b112430b485b80be216c0334a8980060f6401d4431832a066402f430f861e10c23cec74b0f392a1e13787e70f8a084488d8b15041527362f789cc950b45c42444a8386d600043ff87f324aa1cda540c3bd0add29fe20484070a5a10d42469193074929f662d89da94ef083453b8a670856019a53bc20d14ce019c23e805e94eb463411d821d039a083c19682888c2f107c30b48b1883e101c23b88b094d70a3410b41eb847607aa532c5ef14c9299e185920894cb137411384a294bf09641014a5ba38649a46c44a5384de03540654a518e061b5a525c7f3070128365a18abd01a6283241dc697227e1a3a2bbc83b0aed28465248ac301a22842524c0d701aa27a251ec4a3147a129a41dcea9042e0a34129883a9487096c05a4a3f875a2c7a51ec5830989287e0d08a1d98d21e7a4f5c5ef062e341c36c41eb841e082c0e481cd03d6377488c49db847610f22d2c3830b4a122a352c7030d4927363818690938b1e843e589c3935206824d8c5ef0d261a4428f85b509f126a60e78bc304dd268e410882b22a2267e3c2925e8cbb13d432e8d2493270dac31592231079262e2f782a90e060d040e5869109ce184416a86a692271c0c2e148b19ae2018a457c3bd070122ae2a78408914f0f5427283b2914b1e840d048938b06162c20448579a162e8a2bbc5771da63b943158cde908f000441587a68aef15dc764844b2386101c62d91bc8dc3112c8e8462f8a5a10222bbcea90c5e17bc2bb84a91d62163c3708ee71db63b4c4468857108d22363158ee48dc3163c25485ef1dce3b6c3708857898e135c25180bb1d411b8676d88471db617bc77286291dd215748e1849f04a61b82423c36b22aa17b439b8871235a1ccc1d583a9086a0ef46df8857108e3a82445c441083e101a444c52d22bd22068d6882910ef0eac38dc4350e3515fe1dd838124962dfa2bbceb106d617bc7738ee50d5e3b4c2bf8edb0aee1f2c2f686291dd2186c2ae8d1d0d6a2c6436e45778fe215dc1c084d7077a3a846df885781761f422bfc6af0afe3b4a41dc36b10cd1f462f886ec8f83075450c81bd0f2b0844632457f89a215fa3bcc55d1a3a36348e14577a35a1fc42bb47778b060d9a3bac3410c36481419f475d87b20eca3adc53d0e4d1cfe1088739a4b209b2388c26f03aa31ec3e144c389ea0eca260c4c30bae1302317c62f0e220dac7588ed31db63b9431586af22aa1cdc25491490e66353c750871f852a2c0238cc0fb10d51c4e14a8c708433134c10c47119da61c3e772858f0d5d1c261fa927a8dff0a3426383408d5f0dac315840f16dd1a0e29d862d22fd18be31785ef1d621a0c35784a906d63b6c7748ee51a9e18a475086fb8e6e0a5437ac73322961bae57581c08dcf3b7c3148ed88dc310d426383ab0fea1fec8a8914924b91ae6663820c8d0717bc34186af8b923b6a341c37b06d617bc2fe8c5b1db63ba4772862922aa49448a4840d0812101c62385490aa61104752836705c6137c3508273051a1a4a2e4c7030b9118be341858f0e06170c2a7862f05b214b41bd821d0d5e1a944e28c028d5f3104352c61b0bde17f42e1852d0a9e122c317882b05b20bb43c2827305120a34343c6a30d21170e2f785c308111a0e2c786828d0b09cc362828d0dee1a5a341c5a91dd218a4772467f8f2a0e0232ec64b0d2d18be2f788930419186e111913a8c2f10941b346158ad2010a2e5c2e30a7e300a2e4c55d1a3a170e2128b248b7b101c8e1840d0a5a367a2d4d17f24a21696296840d0811168e206859b876e15ba2c7c4af1d21087610e823504151606269857f8912208c4109123227a15de1c18cfd075515d62c3880a8adf0dac55043018afe0c021fec62b07f912de0c784b68adb17ec91a453986e6478228ac37323b5144e1b59140849b11c4126450b86da0002280d2711acd10f689281cc881717dc690439d8462376a1b1c00919a107fe1b6898a83fb07fc1ad81fc868f02ec64a4345a256024a1a1c5ab1aa10d0633491c0867f19a46c3432b8476194a194c33f0b790c9e19f923a86470db491c431d8a4e1c6218cc2d716090c161b991f685f714746ae42f9890634fa16ec33323f90b0e2fd8bea80af163c02b42bf8b2a) (ReplayFast.packedGroup 6 0x158c8e14c3584fa0682603c27d052a1c423cad1310f2a143a5f7c3bb0add2fae046803897930eec5e2c50b0ade1ffc38ac40d0e2a201a5bec7a10f96497259dc80719fa2c6a554c27d150d272e31489ca91631eb43e5871f1e350a0e43a823b231a0d3c141474b8ac6470c16ec5ef0ac62cea153c003049904c616e82a7017204c400182212422162453380670e96340a3abcebf163e41623a5c2a701720b7490882210b12299c001820b0dde096c120885b026210c443a85f91162097411582d91a3217ec1b6874b0c521d5a2c4c003084a10242c480668eaf000c110843120b242e4397861b052e0a2485b810903e22cdc3ba844f24791d2e53a905885bb0a9c24283a100062df42fb8c390846093421a840915b6092c296806b011a04b405591fb0e962aa43ab80b900f208ac10791670c9e0ccc16e870305e12aa63ff882b100e122c1db8aa8970f0db43964b7d8e9604c4810474b8e962d261b68ad18e5a27aa562c45302ea09048e186d30ca52a2e31491349147075c0d0474b9eba2a2c61c82a70846092c1d08adb00d604b40558435081214b48af84d1098e1d2c58e862911463c4c78a8b490681228e3148423049602ac61c8485000609342fb813110ea190c78f8f6311463d92545c1311e5d228e8fd8ad50e0610d4327822b047e309c3ba8a8b0f590a9e15385fb0bee108c5628fb9163a21d42fd836d1f123dec444c72d17850a9e0988f97054e04c4242836d00060884218820b10ea08ac38d87ad1146222451281db20ad22260ed905c854f04c45688f75054e04c4653888b06da087443a8f7f170e075c13e81a10f36454488d8b651f2a17fc8fd888916f92f0e0eb87a10f5a067c3ca8c26970f04c43744b7d8c523e6a568cad1054d2d7e0e08b19845600a2568c71b026227ac81049c584fa27124f5c7cb0f42497a153c131054e17ec4f58eec94eb000c39b91bb10a71e140e7885304e127ae09882a70bf60db438d85ed1e5a0a9c2fd8131090a18a479982211147332c05f474b86da000c8dc917f224612a456842a78e962b1424282a7017d22260eb8c27037e08ac14b864f0e063e6243bc1d710ed21d653a823b039a0b1c0e4474b8e9617fc2fe471b89a646b4414871b15a521362298b1923851d2e09886428dd33e5c2fb8fb88c873cbc2fb8f58871b029401a413182620896257836d0002463c415840d0c5e494a098c131044a114c7484225844a04c6203841f084a470c374813116e204542fc848523ce16bc2b486d324210896242836d0dd2190c1dd8435100e0a9c05f9123237210d40358131071a14b4201915f16be04b426384d11eba3d8c31482251ec90e367ae8629071a3d92153c11516e1089600187030682170c15182a70806153c112806300ce02ac4f592088dd31fd432146a5819e02fa321c1310bf23d621c6c2210b86192c1054131871a1024098852d02ef0db45c14131871a101c21a83a102621024296817711122c8c8cb806b06f6210c096824b18d63c3c78980ab16f21a9478a4177871a2df41c68407086a0e84098836d081214b44448b710e42448c40383bb07721adc26684c9000220ac8a0874b238a49e4396824b011a01e411587cb0f42102429685ed091612b41be8c93109a228c43a8f5d24ba082c0bb862904f608443748642970b1c0c3274b7d881214b45be4b83800220ac9294b7d9346494a444c38d080e10d44448408871b10341b6838d095e463a5bdc0b91f9d2de629f862922fd2c8e77580b91df50e361d08131159e0e347884877852a06fa3a3c0fb01b90e36206838d095e1d1a1c6c36d000220ac3ff806b074244d443b84c709a23d747b186291eca2c8c381838d0b852dde3518ddd05552dc677a8b6d81723c0a5aac3bb095e19fa5a5c2a103992d2615387749687033c8eb4b4186da2cfe0008b3d8ffe20ac43b4b3b80520bbc94044e789ce0cfa58fcda5068904c656d857702622c7c5674b2d8f461e1492e4b1f881a0db42298b1f077a0dfc3f587f122460ea426384d10b7a17b47ae862916473d8c7b28b370c160cfa58fc4530b7a374a58cc17504822c266c2808a95ef07240e682c704052b6e918857695a332a41cc4aada03e17dc8214aa9800612a41cc8844933f2b4441b479d8f3a18fa3e9c4af1346494c2968409081a1d1e1c187f30dcf1e8c4cf45778aee04c409684231d7d0d5614c8a26825b000c2048407049611dc05a8ba306aa04b45544359a2aa2d948a8914924bd0c4e17186292299092e00186e700bb018c030831300b904c61ac824b014a1b9c051840302620212373c003081204b4030424b86b202f47548253155a000c58c8c390496108c12681990156102429685ad0ac604b42a8836700ce0f8410883990952149459181cf033a1e84414848b0dce1f4a1acc35916123b221acc5ef014a0d6457b8acf017e2b6c0cb87472386114493686168e8f100c3a34b0996122c642118b1d1db62c5e61c8423081216b40018b16963b000c9428430963315dc75f4b178a921254458836707c2499a584c36d0006121405f8af71d52094c2bb8b091d0e30e42118435049a3a3c204852d0b5a2c5c1cc8893097e148c2b48519067e465c7494b178b5a108c61b800307c20d9c685854f00ce2c6474a4b09890a02fc57b857700063aa4129836d161230e4211824d081214b42d68c5b1dca))) (q (q (ReplayFast.packedGroup 6 0x2ac81c8b491e8d1abe6609010843308642fc86af0eae103c5f790028eaf1d5c10c85f90d5e02ac1b68e3f1fea0eec16e87eb0fe61fc4891911b0f0a17b43148ffd034e3f4c58083a9051a0a5c26383411ff51d5e10c86af0eae103c31585f906da400c1dd82212422203410582d91d4a08ac58f8a751fad1d5e0558ff88d5f086405e80b90eae103c2fc819b0d5e103c315836d150e0eec4c985ed1dea46b455c4757815617e43ab412b844204ac9084757a1c23d1c7d68abd21d11abe5f78d5c843316247e780b9017a1624055836d0d5e0eec10c875720662aec7bb4219817a02ac7858b231ea218ac10c46af817a16240558d5d10861abc81c473f8f421f2c39f81a2913f12bc3738a4a8eaf18ac2078bf28b1302ac1b6872d16fa09f47a3824b86da05a20f5c7330f0a2c02055c589049607ac44f8c7b01562d0405e8b6f028617ec05d8d1906da1cb404b8cc10ead227e44f824b06da1cb42c480bb017a07ac0558d1916de392c0a1809719822faa44fc24b06da1cb405d81eb01563bac0968b3a8b13092c2c48bc9113e17e458e836d0e3a1d2400087f3017602f400190031f7244140a18417012e01241bf916f1dc602341db8e1b163e00e484081cf1af5227e1b6872d0bf202ec77981a7116116260f590470b120db400087f3082e0dfc8b783b7113d2cee6608f06913f092c1b6871d0e9202ec05e81eb00063dec7888de71f9e050c04b804917d6023444f8d7a8b1307ac59d433b8676021a04bc15f2346025c3af82d90242083c29685888b93057c2e4424b849607ac6498d67a08217ec8534c93849607ac6494d5da08217e487b4a7394e60132654cd5d1f6931a67d980b91ffd07ae63480bb03d632a26aec0b9200135461dd8c9898d3092c6344a6794ce2f0a6a2c5bb030507ae0f5836d15a2066c0558b87178604b478f4b53886a2d4a69fc87703ae1e948a88c349a43429c2fb90f68e3f157480541eb9a422d241b6872d0f5a1f2c38f81ea9a430db45688f589a333e5c2fd8f7a9a0f3c3c2fd8f2c98f73c442fd8f2e96df3f3c2fd8fe29683397c2fd8e4a95af105c8c74ac386da2b0a545c7650f8519fe20b8b6e849719fc2fb85f90496408433f824b0bee17e44228c7a931717bc2b18ccb05de102410f8ad684ff00d413f803a8cff19fc54585fb13160db439091a3226a2d0488d9149098e1344580828d0bde42c485b86290d2e1c0c85c498b8bf6341c1b69135168242c482c862909a242e44c590b69a0f17ec1418f969517092c545836d0e42468c89a8b412236452426384d116020a342f79047209a18a434b8703209d02660ba824108a60262681c71b19830a545fbc7ad0f962c02545c24b05060db48238f7b202a2d0454584d1209e262c8264b3b8156392a33fcb3b17ee0eec33f8c8f1933105c2b74c8f895e3d725fbc36d17ee2b3a63dc36d159d2fde2578f5897d73aa458f9014967702ac58e83bb167619fa5b0c26323f52cee2578e32963b02ac73d4b17955a17ec8564acfa31e0004206882b16c21022543cf5917ee3ee20d3c23b0416069c0e446e984fa38ca19cc7030476210216ec4171635092e16e8b870bee02ac1b680030f4227ac7978f5d1c66085420b819f0496073c0ea8dd30e3a15bc3a483b706710b7605586e9170e0dec3d089eb0c8638cc7ae8bc3042a0b7478f46e986da1cb44f58f5917923cba19ccbeb00950b760cf81cf229d092e2fb81eb0fa6350412541eb992207ac78f42a781721ba2141c4d31681092e0f59058825b08ec8c6820b0392097c11440ab850617ec2fb8423163a2b3c03580ab017a2c5c0964131a2ba09ba055c2831872108c20485ad0bf617dc567806b054e10d458e836d000604c408a80010e421adc3ff8751098e201c1db839911260d9c29280bf049604b401d808d015601dc03c91fb02ba08ac07b864f058e0ce488e4131850630e42fd8131191e410487d900105ba2a1a56dc1250f061f2a567c3a1159e2b6a590c55d2385299e1dd91ad0fe22cea2c4d1c30aef08ac21a850e85072c8463d8577193208841058589017a484453382830dde02341158ebf017602f47f18f9719824162668c79502be10d48a0913123861e04108852d041a0b640924bff97fe30d2590cc7b164215da660c15f052a01d43d481c0993308841058589017a484453386ef04b634642fc8003163e029403f91c30aba0bc41a9830f040206b2590c2212422082c11582d90bf20a0c05d8b210e5e0a545e48fb896432f2484045778aee31ea2e4c4d701bd0a0e05d80bd0bde21d411d8283069e0d740e685c9055d15de2bb821101760db45908c9919820b64107822b19a2070414a826b22623dea668cb870f59330e5c382950f5a0702660c36d0aee08445908c990176330c6608cc7052a06e47bd8c35170e1e82663c273170e1f2a661cef5170e0a546054c99a02a1f6c78f4b21817621d464c8cff19222c8465c4c99817a17bc43a82830b92368a2bbc36d017a02ec001843110ea082c11583a1048215dc2c4820d14ce017c0468c9905b2330639782951ef632a65a48ef499333f5c7c4815f0e4232563a8807498f731ec09890a698f731ec64a46f58dea1cda64ac131192741042fc8bc921ed323e6c0887520f131ee0988c6996923d42273c6a109cd2a1e05c836d1ea209f43738a870e6e0a543148fb698cb) (ReplayFast.packedGroup 6 0x105456790e094bb0a5439548759fde02f486441538616054a3cac3c10add025e04b879510ea2b3c83848758f2a02ac83240978f2a1e2405e814f06d602ac2f7900f20223f1c7838ce9089a47447538435089210fc787815f0a1e364c8a08721012e08ac3c091dd0186083c06d82d9098e2c02419c14f015640ba3cac1a70f2a1e241bd8833017a053c2ff8b1d16662cba419ca5d172d1e560d3814f015633c443a47898f2a20cc3c4412f825e3aca3c4c41520ee18ac2078b350f1120ce0d3814f082a33d44ed483199ea1b848194795882a41e420a814f0f12069c6ae85ff1b0d1e2620a80ab20c21054055814f034e40a239fc0fd01950fc61e0916a829f29d41f88789052a0dac3968bc30e7e09f47ae814f1d2211345468f46829f3d74546814e8f130a541b5872d01561cfc288c27d1e750fc653a8adf1b1a0fc408a80cf0a223acc758451194ea2b7c6c683f1163e29f225ac4eb06810fc625a836b0e5a3d7413e89c519a244c43ca873f042210d414c851106d6468c3af815f041a082c16c822b024a143c1f883f7166912d6546836b0e5a12d413e89c519a21e5439f8435053214461da84eb20e512d654684b51e3231bc37044b583360dec5cb8a8d029e17fc7c4414f86d6468c3b8871d0e92057c20a80ab1e8e3344787809704f615f428884b5106620c43c48805029e105c10a8d951932012c23683c68a23141428880da9b1b0dac055872d1e7627148324adf9b1a29d222bc62b1669111e22b844706cd2a1e83c8d8113b529d653a8fa7082a2a1c14a8adf0c563c0c13e836b18e12b7e0558fef082a376c56f4fa7882a29d45438fa7081e02ac05e90c91ea209f414a8415000609bc4f587c30ee61fc48a8837f186a0edc0e781d50766131c06e80fb0076384a7d3ca75017a10540558003052a43247d388030422085456f8e7908621b827d3c0bd082a3d423ddc7bb06fd29d653a8fd7082a02f483c4a759f4e3c0c1b58a749f4f02f420a836b0e5a27147a84f89833629726c3ca5d1b0d3dd62268eda8b6f16dc0424adb95b609ca087c10f00711fb63f683829dbf0dac37d4415882a3dd41b58c8f1dbd3dfe2b184089eeb10547b6c0ab21a93c4e108822b183d29ce20b814314e60e0a788c36b15ad3c3e1b5815f2346463c3af840d0812101c2968435024a3bee575850e9dd70c5436c4ee9895e2a4a567c37b0aed2a4e1b58ace9317262c2ac854f15253b7e000889e85f70bec3ae4a5399221b847a34415882a264c5294b5b86d6463a1a8c53d06a1294e20a862b06d6294c37d8b5a9d4304946dfc0d704e5352e3af812496b7069c78f43f98a7a0fe2529ca53082a2a363158a9094a70dac20a862b0df60fbc1bd80ab172e3c5a097c17504821164097808a93471ed41c187f30ed61e14529498ba3862a34204474b89c60f5c1d94415815610543a590bf1316268c0d38cc120e1262e20a8f470e971d2c2de8485019e02fc1b580ab1316437431481a70df641923a5c37b0aee1aba226c44d139247422bbc44b0dc2101c2ee85e7032a06643778432887b47442bb843c8d5f02ac79d4415815636fc3a58415204e268c357489f90561fcc44f46af99e621d435744159b7e1d2c20a49a3895e1fc4414889f96b60e0220ac27d090a033c05f8115095e02ac4f5889f13461da43f883b7091203340658383098e132c26780d5082a0ecc180c8031a960c023a5c7d3090a033c05f836b1d421d2c2dec44b0b791d2e055900f0df618a43a590309d4316f42258ea0972f000c096c875172e04b23bec77d0871297643a844b06c22dd452e4eb388b205d41af824101160cc493a4b3399fe47442268ea9086a0dac599843c9d4302ac6ac88749d2b31ac3704e9383ae0a5443b87a50f5645448a4819f01ca09ca6dfcdbf1e8d376e66e86e09b7f02ac79d8c910dc1365610a87f69b27224c93f4b938a7a18ac8a247298e522e4a450c4370a1622826c6c1150d49060e1988182964f075c5934d89895e3d1a6c3cd6910ea41aa6b8c2951a331cb45fb4c7b9ace02ec68c458985da083a10cc5ef164902ae2c48219015642c458bc5fb208d2ab655685f9162d092e1208c7a8157092c0554ca9995234625a4c5f7203502ae0558589169217ec81c4cc39eee02e47e54b49843202ac84f4589969216247ae4ca981723f8a649cf2d0bee3d5a63dc20f01160b648ca4c6987ee12325f9d0b10bee44125f5c7cb04e62f2616c8d929727134c3d34b7d83da445a5a1c11516852d061b684370a1d21d643a812c967743a42fb909e965f3f3c2fc9002963b40e42fc90e8831f063c05e80bb1ed5063e7f980b91f4d03260c6818f01912c06092852d093d2b7e7fc80bd21c12ae67a880bb1de9292e8bc8a9e91630eec55c4219949622c410c4abba1f602ec7de4a87a1f602f48024a83995202f405d8f6e94ef31a405e80bb1ed929d639689c4908729d48234219908608641b68a7515a2411a53ac5f92209292e10c80ab21d922c61dd8a8290873d7410cc24b043120361b68001086e205490e47eb86da2fca3abc41715be458210cc2190eae02ac2fc90e907761fac64c8e708fd702ac0d390710bf243a41dd811506f60e841b680030442484410582d904563d1c53b85d70bb209741f387eb21c202ec6618fac8fd70dec24284af098229d4597863317251d363a687a08eaf)) (q (ReplayFast.packedGroup 6 0x18561a785dd06ae0bc430a45779e4618b478c449d800a474a1c6c79d033d0c4e25785a88067001404b89bd006504b6315831280cf12bc2d240338b4600cc34d8067025a270c13e836b165a1fcc3fe90e3190e41aa189c7f3102a1eea033c9c300ce045405f812d04fa025c1b5800509ea1f8c8e9869b0625063e37387188067019c08a80970aee019c3458115017e00cc6a589db0fc635a2033c5a300ce02ec05e89c3025a025c1b5800504fa063c8ce871305620e3434487e704de1f2c3f88211025a066c04b80050bea082c24e83b507660a1c32483b7168a18ec1bf438d9ece3dc47b58f73052e0e32389cd8700cd1a2614c8d5c871b18b4638418f80ce02ec344414180060e32097ca1d1869019e4e1818f019e02fc096827d00ce025c002800306d604bc6b4814101da41ac74982951a72200c1378211042a1f0c665820b041a39b48a890e5047e08d416c920b05ce30d4314916d10b60a240e790e307b21a8c311412f825a270c13e8067031e033c04b836b0c560504389812e80cf019c0c74689812e0506344829c80cf270c257812d04fa1a2c4d1840d082e103c38c827d00061dac3d18785019a068c137814104220a540338e4e831f063c34dc9c30e3204b437389c28d1704b44e1827d095a1c622bbc00516da15dc6c94689842e08ec4ed8a210d161a240e4864f0d360eca71dc0bd1e05364e22583b51a97364c5104d1982be06260c491a2990f0a5c68c49c3951a270a35fc48d0d7e19f21fec62b07f928864ed8a21042d2b3e05c8f049387168c7a347958a7e0b8c2dec15f1a96468a256c7850f46270a1fccd73185e39ca1d3ccbd185e38ea15ac4ad09560e9a0c4c77101bd04b609681890b7a04b474a8acf0259008e01192250569008e04b8003004504b60c483f90f2a04b253dcfa901723fd23abc09700061d5a3caca7b14fa3c7c001809704ae103c7bd89db17a61e546434a7b94fa29ec63f89da98470bc402142579b4e095a53dca7d1e311f6615788410d1217d2011c0fd00462e34065412d9f660fe4001837b025a3c1a3abc7570fb229ca1fcc3f9159e29ea5b6c44b0dc20ed42fa8a8f0baa178c6114a7b87f2062453d8eb31f4e2db453d8eb303120fe477a8fa7932612bc04b80031f4e02e47888a911c7d3e9e04b80031e222a4471b4eb383123f1c591cf4714fb0dac3d74a7b83120fe453d862b1f4d29ee7a3809700060a5438c87330f0a29ea1fcc3f907de3edc75943f99f6e062453e8f0b0c56103c1fc8b2294fb3edc1b58a7d1e153f1e3158fc69f97474c8264fc7881e0fe27dbc5a31f6706244c990388313168c0c4418f951a063a189c31321c9168e22583b10b46101a7d3c0971f4d34e654690de971f07b469c4257a3522fec0f18b8f039606cc12b8335248a0a227d3c00306d63a9a7c4c459247d3dee0f2914e8f77103c3dd4ce399c606fa7b6cb7303ca06cc90f81b0804f49140134f0f9a2230bc7274eb398d61b847854ea7a2ea3a9a548cc2f044210c2097ca9120d503b6076812e9d4f0a546388b8d037d0ff62078b65227a0ff243ac29717ed15de43a85771a49363620b83828313363466f862b21c100ce019818910ea34942dd8bde9b2703bc10b4d8d800a025c4dec9bd0bea127489c49bd817a025c0028d8d137a18a431585f50cda3ff24decd8d012e00146c9840f137a376e24e85f4937b0dac4de83b29b2702f47fc4d8d812e00146c38d8d0bea02ec24e8fad0fc718ac3f14d8d812e00142fa866d093a3634314862b21e936361b587e321e60a644e590f48fc7103c3f14d87812e00140a44d5d9ee20a547ec47fd881e0ff61bf87fd07f9081e1088206882b0a5489b40978156025c20a8f3a99a302e47f74b97a05e17e48674097812e10547b64097812e2e5c05d8ee9015610548644b97812e02ec5cb483da05220f481347ed8a7a18ac20787ec972f02ac20a8b97132643225cbc415015642fa04bc0ab012e10547d04b7b86d62b8243acd25006602040c44415882a21d45b68875012e3bd2599c5ef09ea1a4a580cb7b1ef52ae666e86e11ff1105643a8415012e3d74315840f07f22ae255dc1d7186921d604b836b10ea1ebc55d4875951a10523c4c36b000115de2bb818880670aa427a8033098510563c48415012e2ae422591c307620ed4203852d076e131c206848d23120dfa419c2d904e51e2620a8f4681db1164120835f01da022a2bbc2a909ea130c2248bdf0067072c01980f6882b0dec20a85770f111ebe0008718882b1e2420a836b0e5a000438c89eb19ea1b823c4c41506d600048708719895e227a20ac0970176069e7d68cb90dc1053e39e8608812f02ac20a814f10ea053c05590d50f12053c04b80ab034e419204bc115019e02fc04b840f0c561e242fc814f015617bc001836b052a00048c7856f102a1fcc25483b7219e0ffc3d7852d1af6380424f81cf098e1c6401d40979062025a3c4c833029f20c43c4814f15bf33fc4ed901494eb0dac68c478990621e240d3908290630dac6b8481d852a219a3c4c789151a025a3c4cadf0f1202f41bd881d0aee3fe240ec0cf052a053c001837b06d615dc0978b1d1da6057c6bd91a30e42073c0ec8771103a382c06c822b01f6082c11089ae8f13105487d8415029e29d43c4836b14fa20c253ac41521f629d43c48adf86d629f631586fa94eb) (q (ReplayFast.packedGroup 6 0xa7c26587570fda008c5b58097000a000c8e981e507f2172c2bf8a911cdd132e0018005012e008c0f58485022a02fc256829f03ca474c1f984af06d6132c57090e70afe43ba14fc3f3095a07ac257829f0cf61d5c3f684af0046025c00280031e1e032c8e983f88cf7008c04b800523a60a7c1f984ad03d612bc04b800306d62a4433d84d101961ed483784111ca119ee57090ee853f0fcc25681eb095e2dac04b8003053e1d5c3f685cb9522398214fcb6b20c6025c5b58023000a0dac8e98c8721ad07967b681e5053e0d5c8c144cb96d64352256c1eb099612bc25684d11a721222256c023095a025c0028fca899712140f58b6b07e612b441e902c895b07ac257836b16090fce77481eb83d62db425684d109963d1c29e87a719be208c4109123227a172c1f9823b041e073416c922687e73c6c1dd8b1b07e634122e5cb6d095a134426581eb1e8e1e9c41191230f26212478f8dd316fa3a420f5c4ad052e2db426884cb03d620ac3d38f468b4b1fec3ff91490b031ccc5c540cb89a2032a299d1c30d9e1932265cb6d095a13441b58b3e895b008c04b80050957474c7b1431384223132181c4d1052e07ac59e42bd84762dcc420820f0da217d2095c12b06260dac0958cdf095a3d1c12b812b09a62d0c01186ad0b021fd438d84ab0f9621fc7b18299176219f433d826f063e0af434f82f5060512b626986b707ee209a095c12b16d6337c85f862b21a904ae01180cf16d612145b680bf0ac6102420687b509aa04ac86d42a1823a037a12bc0230257025c24e40cb82561224411882b22361e141508b9a80cf1f54172402396d6019c065802304ae270c1b58001044a0fd47d880b91ff9095e7f880b91f49008e0118257062712bc561430386060b9212bc0cb1ec9008e0658b6b04ae40c479f84af0626008c83443139aca025c6178cc121b239ac3f88d8c84af2dac06585ca8047359404b800304ae3db4701802321a50a8613a826b19c504ae2688a8522ad032e18984ad01960a842578067012e0dac26580b90a6618a40958cc319a630bc33f8e3e8a671a0c4de44cb81960a842578067012e0dac26586290256330c6558c2f0cfe38da265c6831f5512b6150827d06d62cb44158ca124a61b040b1431386260894150431381960a840338b6b095a0c041898629054912b65b584af02560a92180cf9d01723f9a152cf9f01723fb2121c2a504860732095c53b0f79032e15080cb060212bc57984d30f6a48a44158821227a0e041db86e7157a121406780bf012e000c09584ad04ae1c4a256d045171e379a095d015081a04ac84184171ca50c0615084af019648a44148cc081970a8403386bb01961aec18084af16d6025c0019065205e008c12b8e0086032dac04b8003219e41948178d591ed9032e2578b6b04fa268c53e84ad138a20ac3f985a50ed2494c2448381019a032c29d85330996119406a830094fb09f42578b6b165a20ac2d292530a76417a35dc6bb0d7f12bc5b5809700060dac8178a9121aa2b5c73446bb852a0dac53e42a180ce2dc45b6836b019e0a8435d86bf104a085c11d820f03920bac42e46bb85422db41b586ba8d7f134c7908f1d053218a42f691b9229620a443c86be85432b4c78f821704760a84152820b041e072464891188d771aec37d4ad396da357476f46bb8c5a0a5426981eb0ffe20ac56986bb091a10d46758f489abb0a5426981eb0ffe20ac569848d086a33ac3454a279dfe02e477747bd9b2e1ef235dc4d5091a1b0435d8a2704e505de268848880cf019c0bb809706d6364c71a8d5d095e2b846bc4e3582ee1e2471a84af07ea3c448784e3582ee3d2c1a88f609b2705dc7748f649af340f46bc8c2f1ce9357678a8c9b185e38d2033c17700ce35746c3c4af1ec935761b58ae11e962c1613e8b049a970df41d183fa80cf05dc6a587f31056019c7b245a58fe620ac2d24d4b8f0a1e8c92f8f648b973cfc5b5827d165a20ac3f983f500ce430a0bbc5cb0a7e337c31481771eb934e6285882a96f318a47ae4825a31a08ec10788250399172e2e58b6d96d63cea412c32d05e1172e5bc8b6b0b9614fc92988250f02025c0018a911aba2db22e5c53f24a6208489e84af1a721ef42e54b79895e14fc9298821227a0e0c20688250f0204545b58097090a102420385ad0ad217746a58c2f16f22db65b68e668b97172c8134d5d895e14fc9298821227a0e0c5b58097090a1ef420b8d491cc2172c617883c9a9712bc5b58b791a73172c8164b6d85c646125b5c4850b450fd6257836b10561fcc39b925307ea0e0a173c2e704192d1629e84008ffb14f4415881516d610023d7c2971551168e56780330b461ebc3fe90fc959f00cc3d7907700661ebc6be89da94fb09f44334a759f5e02e47fd47af94fa1eba375c6eb22ad28863168688943b135414c91a3104e1dc48a480df023a2ec24e1cacf1df126f67d580b91fed20b61b58709231d1ebe3d785a300663d7c3fec29714e91ebe1b587af00663c7464689da8fc703f406e47bfa00e02e47df47bb9fa602e47c1479d9fb202e47c5476b84fa12b22d1c5a3006643ea2d1ca7d0b451c4e70d8bf51ed9144e1b585132346209c34dc78122923a82344c53d0d11168e66f85a3012e00142fa86690d173d943168f468d13000441388151059172e13e84af0b9518ee24587bf1055) (ReplayFast.packedGroup 6 0x327c4c98ce9052a27241f48cf1077a26fa2e3c36106ba07e40cc835705021fb45eb8ca30b8e318c42587ef04fa00644d947ed80460d741ab8361069e27145e991cd1906212c05e89bd077a1fb24e2c36b0fb51fbe0ca819703aa28644ea89f70f421fc43f749c38332064c6cd836b0422264c4e187db18c5270e0cc81931b3606dc108802306f6178c1ae83570bce065c4de80bd19060a045f48acf1a9a03f413e83e9077a283a4dec36b137a1f6c61b49bd86d6263c4d1c7db18cd263e1b581990326065c0af856f0e5a44c43d0827d033e2f4c00e801b131d264e011836b06ba064c0ca8357032e2f7467a8c9f188202f46358281198a03f4000815f13d21fcc3f789d28b37000c0cc81970b3600da417c36b0332065c2b7871d076e4544417803c931707ec4f6488f86f6179c2ee889b06ae0d844478228916331143fb8c12911f20f41bb805a910b0dac0cc8193032e15bc38e91511432067c6228ca3003600740af898e90bb134c267483d86f6209e2f385dd0855094e1298c40904719a4528482183ba076467447f58da2193a3f6c9c918ed1f561bd85e30332179c0cb8023006e00d46be81f500660f9a3dfc52d05b2010a18ec829102632ca13bc5f904ed0c16182831d079e49cc35f47bd87a20f3c100402f85a600ba3ddc58b097d1ed62fb86228f67147c29284a28f3b147493947958a3644523b0c265016d1c5e2fc8884866f0cdc07a81808d931b2419445478e2e1d842a3476b8bf606c234fc53d0241120e241869e83df086c0f781b086231eac0df415b8622056a3abc3710e591ca66df84ce8e3721e488d912309a20a5c4478b7e87e32c440ec921907e11c6607680068e2b284450645af8b0616bc1b3471383aa30540d04243a4c6122a11fc23f04851c16382853d0a7e428a382d0ab0a82426235fc01324251a0e4498682845f1afc11746f1a0b21b9e78f84af20f11b0637885688d7f15a42c284068d77020c6a280868d430bd415c83648d3f09a405945e58a4e179234dc33f23a60d0416585f70d4d1a0e28c8a5a8cff160c28c85ab06cd19ee20883fe8c4f49a42dc91c28b9716b41b345c3839e287a2c7d1ef073614648d5451388460e6a240c48124e1138e1b78000899f0dc441344cb86da189a256c377233910f600687b287eb18ac58943458c523f4219cc377000d01d6095836b00ea44a4458407585be04ac03a836b0e520d1456142df850604aa11cc33905bd0146049911700a208e4196885c86ff113c8e142578ca6481c3274243846a0a22095c12b04860fd412b8075019e0b7c1bf43f984ce2dd21fac25700ea0ce41bfc2b516450d162578f4285bf08ec10b81c90e0a210216dcd431081095e1b5837f05b6095c50e908684af0dac12b82de85b70dac1bf82db05c60b6403a83f5068a42221fac36b05b60b6410783f3845610521bfc83120e10d163348115090a1c0c36f86d90b0e159c2e8845515a90b6e29e884722821a6c8d1424382560b6c85f412b8256090c1b5834500021c64648843c868b11341bf424395962a4a11cc2391b4a2d2c121412b825620c41b58a1d1dd23c82095c34500ea0fcc095834487e7112c1d3c703080e2cdc329847b04b90d164188ee91e2d04ae1b5844d1ae204aa0f5c00f152104ae84487951d6101d60f5812b06d60d1403a41eb83d607b48a7437f8b1e2a4a1a2c7291c162bcc7a342a199fa0dfa0f5c07502560dac39484d32346209c3b89071052a0a840f5412b850601d603a836b025628741b590f305bf2b842578f6282570dac50e812a84af1cb43d687cb13762bac5d8412b9dd23d8a03ac257025619a403a836b05be0dd442384c7076634a48a74301814a393212bc12b00ea0b7c12b83750bfe0dac00088151726210c8e9425786d6211c00084c7102a1d745c98e1f21060dac12b42df80ea0b6e1b58acb15c10ad61b58a211b0e2dea095c07506d62b840958d8684af07546bd412b8a7a0b8c289407584ae01d4591812a84ef07d400581b284a309f47a34243a22e08e4121911c8257095c85f807580ea04ac27186a1067d04ae1bd8a93095e32444c5844b166e470c20386630a9e10ca03ac12b054a1c0c2ff8b971ab217e41a2823b15264634105864f00ea199429685c3045104ae067836b20ca0a545628ec91a32131c19f8b77068101d61b58ec92282471439687a1000220ac0af8d5b1aae123409584cf05b20b7c16d820f041a08ac10880750a1e44c40cf846304a209dc15a42a586ee474a12bc25721ea43742258485022a101c547840d0b360eba12bc2e30a7e144a0f5c36b14b907960af829515b504ae1b585bd1d91008e15281eb060207ac25783a704ae0a9401181e5025629ec2bf8a74874f07ac04b812b03ca008c1528257095e0c0453a84d1091220ac1d387bb0ed63dec66143a789a2122441587850006032c5cd827d19850c0628583f4854b2dac0f2812b144e008c180899305490af66688fa08047008c04b83f3074e001415e43a787f20fcc0f5802303ca04ac04b8003074e2a4424e879d09a21ed42068f7f1c7a105c7ea43a783d6008c1fc8003012e0fcc25780cb03ca04ac0018097152200148e987bf095a02e478883a6895b3c4472143f987e6066c35f81ea87e707940958b010fa607aa14fd1ad0e2907ae0f2812b16e1079608a848503d612bc05f84ad07e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30844e28c0d03b203f40af89e6916306640cb87f7011e22f445c801d11650f060cc819517c2304c6228da9011e22d44584127833206543778197141a00f41e08991134a26dc50781271a1200cc68d4a0f97c600cc5f8412783b2049a4dbcc49006631624d2cd3b0066362a093ca0d024d26460cc81950dde305c0198c24824f06640c98197011e22e44d2812713210f060cc8197007a005c1ae835706c20d3c5eb8ca31796302461d8a0f03b226da04fc199032e283401e878b002e0d741ab8361069e004c1e08bd719462f2c653809f18750f060098199032a1bbc0cb803d1422347c62d8199032e00f45fa8d8f013f06641e081d9013e26de04789b6942306640cb8be3189234ec6848c1718e6023c0ec80fd1321283e00b835d06ae0d841a78bd717960f046534a0d86ba06641b0819714d208024fdc2ef0ac6010a095c01719ba32e46a0812b1b0127de1ba80170bc617542fb897313e3474c8cf84fa93db005c1ae819903260d3c0cb8295055627e455389b501a6006458783ad137d27a631587b093cb0a5414c8d2293c710d435b49e1802e32f414b8ca293b3005c64e84d719c11e2e0cc81930f15275e2ea85dd06ee0de42b349d383aa486c0df49c58332065460286ef18d5270e0ea81a0937b0db489381bc937306640ca800900c12676619853b18392636667898b98ee050c60c48219316208468b45c79a1a171c5f0498b83aa076467c489b8332064c44d4833899e3152094c5e30bce0e84094478d94c2275c0628a6282e346143c0914082530fa43c640f184fa458200bc01702e2356400b80bb106604a40c9819701e20a345c38bea825f09f4097449389262272452c193032a04e23dbc36d0f6d223e263884e8253005c05d835d03260d3c0cb812913f603c2129c253111e09f43c98cf2911f1e4c63f4833802e1fee05d8379000d1ea621b8d77196e1af63168da08b8f0efc68b43e7833206542f385dd05861bbc21742a980f21ea40de4017802e36020b1c1d51149016e267872d0a5a1f2c4198042802f064c0ca8163017204e4296801700b6286c68f836d032e1cb45fb828d09ee03da0b1c05b002e0e8430a8cdd02c60aa435e8d6f0ff60f9c44784c70b8d1fee2fb8d4106a236621f3c5e306ba179c1b083e68d7b0aa400b805b0c2a058c1d085e306ba179c1b087fb098e1af444783e787ce0fac2fd898a911f0d740cc8361032e2afc6c7836d17ea0efc3db47fb8552016c30a85c70d7b17dc6a08ee91921171e2f1835d0d4e0cfa154c2a900b60a9430a44f7898e133a154ccdd1ade005c02d861506da32441548d41095e2b82154c37323a5058e0c981970b8e0aa44dc80f080b7005c1d085e30baa064c2ee819709ee04a407b828d02c602ac25f805b086a36040118da31a8213448f783b7074a1fec8a4917d04e61efc4c641af8a5a010a02dc0170742065c0c985e30baa13dc07b828d00b6010c16c8cc680b7005c1d081970326178c2ea84f701ee058c05c80ab051a1af409485dd0a5a159c203899d05b2083c10681c30b36223c0d7805b19d926760cc819506ae09cc4ce87cb0a122a7c414859b131a34da4cec35d06ae0d841a782730f961e0c414898d19aa2e7c8c28c82931b12342688da28f7b474c30a46bd8bc617541ae8193069e065c27b82ad01ed058e2f185d50326065c27b80f2802f005c648411d879e1af200bcd810326065c00b80b9023a09f467f8d5906ea03c4079828d098e058c244882b0f0a09cc170c2d9008614b42674163895e3504009886e823b02e46c08193032a065c07880f3051a131c13787cb105212342968138802f33746c08199032a005c13e8cff1ab204740a186ef1855047613e8cff023a18ec296853d052635ba08ec35706ba0a142ee85e3097e17540cc8193032a0d840cb84af018a35044c689d300261f240d485fb0d7e1ef40da811d13ca159c20189c913c201bc62d411d832e06540c989d30a7a047417084871ade08144f1833901de073200bc35706ba0a142ee85e3097e0dc40cc8193032a0d840cb89bd095e35046ac843d17ea270c4ec899d1482005c00c8a5714da0f3c10187c9138a04740b149c58baa06542ee8a710ace100c51f84ce938717540cc8193032a17740cb80c3028627a461581190a12159c50949bd832606545378ac10232045c60146158baa18524dcc0ab23a526ce6b784131b3126a600185d5032606542ee8043026e159a4d1c36b06de34ca4c9cbe701fa31fa44dcb39137201bc55b40858332064c22c8084911f0d741ab80032305212e0af819313e22b222dfc199032a4922075c199032616fc075483d886e201a413c5d5032606542ee8139026e0bbc2b247ef86e20dbc6b441c586ba0d840e245c78bc617540c9819706ea00141bc80f101e60aa427b405b80b60ddc1b9882680b7171c02d47ed86ba0d5c1b0834f173e31546b4836f0fed1d6e1b6836f1a91016e1ab836100b608a22e3c0bb0b3608442e381af0eb635a4641836f04fa1cb43f6475b817208441b8875b134506be1ab8361035d1d6e1b8875b0fb631fa3adc371081a44c413e8371191a18ac3ad47ed8f961e844d4819c8b8f08446398d3704fa0dc4898459b881a179c2ee837b113620f444780230b36171c05d8be90b462a046a645c78422166c1bd85e306ba179c1b0834f138607e415585c717ba) (ReplayFast.packedGroup 6 0xedc01b41c5852631fc6288143026b057c08f87bf0269059662d829306d6064c0ca815f0082291c3fb814317a620bc63540418332064c0ca8165148e01044d641658332064c0ca8047008a266a074ccf50fda20bc5f4406581d20a4c1b580eb033206543c580650dde306c60084e30b7a20543f9853d183a0de433685f5012e1dfa032cc2b0f1603a40328c5b137216fc149836b01d6005c1ae834f02be16f4390852d23ba010c0e282af051a19a468c80d9098e264c253853d1b0101960cc819500ca26e4108878b05260dac1ae819306ae0d841a7819702ca057c38e91510a1e0ff46798bdd18da103c07e89ee87fb0a4c1fe8be7081e263a1fec017143222142078d1082cb005c6288c4118b22f44207888481d30dac0758199032a0b6438e91510f162f240748c01188a0194377821113720ff2074c36b00861c748a880010fe620542ea85dd022a159c3368199032a217c0b285bf00ca08444dc850f07ea03a2287cbf119f6286468d416590be0dac0218721223617542ee81150ace0d5c1b08c1b18260594115822904110596336829313762d042878c31183210d42758b370e060ebc0b2868e90bf0a4c1b580430e42446c2ea85dd022a159c33689d70bc60d740cc81950dde306c609820f045626ec5a08c311832480c27587030d4e1a3a3bfc3f51849053621a814c87fb310450c8bd083b7353425a8cce826b057c5d640eb8526064c0ca877f022a03ac09a82d9008604dc37980bd0046083c2d1822b13562e1c3d6823b03b6344a09ac77f07fa04d425a8d6e826b04d43bf80eb07fa217c2968d81104e101c44d8293099e134c2258c7691370dac5c141358efe03ac1fe885f06d60a4c05e81350046083c52e823b1a25217e0c98195081204e405e884b804635a2395c023173d0ff63bf884b07de03ac1b583fd081e1cac3bf86f301d60a4c1468c2b038a0a5468d43fd87de1bcc1b5819903261c9c6cd885f051a1cb43e58271038a30041498193032a226c0688a47018230120e2c199032a01941fe84db040a071244dc197033226540c989ef00da08ec504484b81d6212c146885f86d61caa425c19903261dfc075836b08221c9c1f786f305260654395885f01a226b4523804110962ac242fc199032a065c4ef89950082280c425c20503991c9e1498a5d1a4e18b43938193032a14b429d8139017a344a075c77f0526212c4d180eb1a121bcc16c8a5c8de717540c981950bba010c379813681d708ec4258d331a8e18b43bf89a3002e17541ae85dd069e03ac0e6828d055e217c2b28d37008614ec16c831d1815217e05e84eb114a0ed429691a681d706640c98d9b1892212c6998d470c5a1dfc4d185d50bce116c696843701d634dc05e88a50a5a4482075c5d50bba121429d856501d5212e204852d080e1dfc2af844b052634dc21a884a8eff0a4c2ea819903260d5c2ee834f05e2010c296856b080e083c21a822b10be33346a382e30efe31246cd92171a11217e1a7835705e217542ee80430ad6083c11d836b0456101c21a89dd10be0a4c622850f1991217e1f9829290972b8c696464590be2dfa31ec199032a18f226dc00909b626e231ec06109b7166c21844b5817a157c45243fd832a066437743ed876e06a2095c017197204ac04f83750bc6179c1fe83c10bf60fb40058007012e35021fecd1f052a005c1ae834f05560ff40c989111ae10ff61da815f0332065409586ef086a337461589fb1b3226cc31e8d6e8257347c00b8cb906ba0d840fd8017069e0aac2f186a706ea04ac1e083fd002e178c2ea8193032a2abc4e684fa82570d741b081fb002e0d3c1558295025608ac0e087ad07fa2ed44fd87ef0e590ff614a81931b1e33fc66e81d702be2a9a095c35d002e0d3c155802907fa04ac66e43fd841e0b64105809f06ea112c1fe85f5096a268c52e44b5870e4a121fec44b05b219b43f78a5c847306640ca835706c21424114412b8332064c14a884b02be226c03889a6813f0ecc1ba801706ba0d5c2ee834f098e0f042f786a9013e0a3415784eb0d1a1b6410c82d90a5a22c204fc375013e17741ab83c10bde1aa411c84b507fa0bbc1d0812a87fb1c0c36c412b8bee04aa149c017197108e63c5809f06ea085c2ee8357078217bc35485f90bee005c2f185d506ba064c0ca865f09f62abc11c89a309b614b41d882930db20b643228d1f14ba32ac1fe8cb48c8b005c6668c490b7a329a26dc5e306ba027c1ba865f078217e42ee821907620a4e1ae83610c961914105862509b647c211cc55d0525027e04f8017047122c68b98d808783005c2f185d513e1049e46e886a813f005c0cc8197141a00f404f812717ae2f845f68bdd1a7e2f4a093c01706ba0d3c155809f141a0d5c1b08821078222c40938ca31796327c4f08bc3096a1d5c65648b1941a005c1ae834f055620844588d1e824f06640cb8126916306640c9829513da2a9c4da806f16190f06410878b002e0d740cc834f032e311461d82ab052a049e4df89b5003227e204fc199032a1bbc0cb8a0d007a0dd43c580170326179c2ee8361013e001c09385fb058606c4206821123f610bc4fd83c111622f5c5e88bed179a2f4c5ec815f0286293c51d8605148922c60cc81950dde005c0cb88b11876315c6008c37187a076407e814313a922c60cc81950dde066c00b88b11812)) (q (ReplayFast.packedGroup 6 0x159403488330332065c4cc819313ea010421e867105260d741b0816d02d601bc0368a2b14160eb451186490c9628c451a8701115a2d1c5d086ab0bfe18044ff8a3304061a04075409d832e01040cc80170baa178c06884f9087a17742b2804305b20a4c0c98195023603f40748be9013a293208dc4cf190503a614980fd0182030c09440d18baa17742b2804305b20a4c00b835d032606541ab834f032e28bc5778a9501a22d9c15580e901fa03040618b4d0252369c14040e9a2e6320a034c293002e178c2ea835d03260d3c0cb84fb145e2bbc06882af16cd01962ea83570bba0d3c03280690ad6308a034c0e9008206540cc850900d2338408e8d5f06da1e2c1454069823a3564149806909ae1adc21a836d0e5a01040ca81990a1201948e184070a5a103408d80650bba0d5c2ed91410e861cb407485e3002e175408e84ff032a04ac64d8da10286013454b86350bd904ae03285dd06ae176c396812b144a3232095c5d5069e03a403285e10bc6005c08e84ff032a050c0b88a990d662a5a08dcc33144a3092034c11d199e0db40328ce50e5a289466d406581d204740328069199e276408d89e31641046e03280e900d2047466789d906da2cfc66a40698f1601040ca819900ca142408e8293032601a40af811b02d204ac4c588f282570194020819503321424034811b025605a6149836d09ae0a6468c411b808206540cc80650a1203a408e8d5f06da0a2a034c29300ca03a408e8c4b18be0db426b80010d6e10d45908b3d18a9019608e80410eb607ec0088065081a1e2c0348c5102d23162034c11d0eb603a4000881500d235cc6af8d9d086e18ac90e4069852604743ad82530e42477439687cb00d2000440a87ff0baa179c22d80e90bc6005c27f81df1a92354c31583ff02362ec20efc2930332064c0cb85c909ae077c4cb884f13e60edc00c803717cd094e08e80e9052633846678cd319b630f426b862b10f507ee08e80e90526094c6708ccf19a6135c35b843703f5094e020811d0eb603a4149838f0e42448c3c58253051730c462f8c97028601a2129c1df076e0f9c1c7829309ae1e2c08e875b002e1c8489180e90bc6175427f835d03260d5c1a7819705160abc1298714871f04743ad878b025506c6336849e82570474667898d00d2312a08ec041023a004c008834f002e03a41ae82af06ae04ac178820f24fa0832095c0410026065c0cc843d06e60d741b0809f13ee0e3c10183c103960fcc11c411d80820d5c1a7811d00860bc44fb8357069e047402182f1032e01040cc843d002e03a41ae82af06c204ac32d80410bf60dcc2f38361036208148fd87f50be904ae0cb8041033210f41ae836104060d5c1a7804305e21e2c00b80e9055e072c0958c5a823b0d3c00b80e906ba0abc0cb8041033210f41b985d5032a0d5c2ee8361023a15ac2b3866d07fa17d414285fb0406072c1f982df14b227e457f80c119210b7e4f28292847308e416f43fd913a010208ec11d0baa005c2f180e90aba13ec02083730bce0d8422583af079e101c8fd83870a6617d208ec34f01d2175430a85e10896193402085e706c247ec249811c847308e414943f390422fb45ee81d717c10b7e1498193032e32ba11cc23901ae03544f342398526064c0cb89fd01a22aaa0fdc78b187903a602083730bc607ec16f80e90472126c34d882484730b7c0208373233608e2074c2df06c2179c02080e90bee47ec1b980170bc617542ee86150ace2cdc34d844b09f10b7e1ab85dd0d520d3c021882305e108e602080e90bf60d5c2f183730baa17741a782df0d360bc42b5823904190b7e0fd804101d217dc1ae85fb06c2080c2f391fb0476193c0e3915b041d07ee00b835d069e0aac02080e90bee178c3538357139a308c07480410bee178c1ae86a70bde005c1a782ab0d26131c2fd836103f6179c8fd85d50bba27342b484eb1ab20a4c0cc819706da1edc35b83b7086a00f432883f30b8d03a602083730f7a010433580e8838b13ac1da4165800612541cf412998062fa2075c0410bf603a61b985f481b712a4914404181b603a40208d41004612d46c040db81d2010425a8d810326065402081390a5a350444d8c90808333746a080e9008203ac4e4840d0ade0edc1b5872123ba45048e282930252059461b815f0762036c21a801900ed059607489c9052603f406d815f18b5036e1db829316ae036a094c0411a82179c2ee843309b62fd2075c0411a82166c2f385dd086600fc26d843101d604a45fa40eb81d62f9209ac00b0e2d03ae6a081291ab103a62f385dd0856010204ec0d122e501060208d4080d30a4c8d1875f026901960cc819500c1010607580411efe0a4c20484070f1614b42ae843500ca315416f8c3c80cb0a4c1b58065000220ac1a7835706ba0d845ce925318cd019677d85bc8083010403280e9181a334c31e89b919b601a422b809c81d30194075835d032606541ab8361069e03a455785bf0e5503a60c98195155e209a032c04101d601942088cd303260654557884b104d01963c580eb0082019466e803f06d6064c0ca8ccb05de2abc108813713521fdc0118be90faa03a2032c193032a30f41778aaf026e008c62a404186d601948a087810f160714208816518b61044149836b0332064c0ca819702be010452387f7028632345e98c990016) (ReplayFast.packedGroup 6 0x5e00b8026847f005c11f4281802e163a135c0170d05094e00b86268473005c52d4237802e19fa119c01713b5080600b844683f7005c3bc41df802e185a0edc0170ee9071600b86e0835f005c11b4199802e08ca0cbc0172365065600b91588327005c2b6416d802e44720b5c0170a7105a600b851482a3005c8e4414d802e47aa0a3c017169d04ee00b8b30826f005c57c412b802e0c82094c017028d049e00b8d0e823b005c2dc411b802e17a2075c01706cd03a600b828881b7005c2c183670b5e16b434b868f075e0b2c30786a681a3005c1da85ad24de128c5328776813f148c18c86a7054603d204dc41d080d0216316853b013501a638683250fbd019602a927080c3005c2c184bd09d649bc2e583b480b702cc2358d60808303cc00fc2c90225005e2f38195032606642ea85e30082019400f801100c2103400b80bd155e0544296808506da000440a806907fe016c35e4069803e01940cc819500820044284805f0326005c2f385d50bc602f40a8852d010a0db439687cb026e0b641108c7f0f0e33ca02dc065008206540cc801f0022179c2ea85e30326005c05e81510a5a02141b68001102a0184206862b07fd005e0348041032a066400f801100be0884149809f00b60a5400b8c6f04fa33a202dc041032a066400f85090fde1cb43e580690526016c13984d305b206bc042401780ca01040ca8199003e1424008805f03260a341358017010a14b40e682050275027e02081950332007c284801100be1fbc39687cb00d20d7411091cf0526064c0cb886704e229241704069808206540cc801f0a121fbc008805f0442084464187db19e9010e3a68850802f0e842ea8065090a005c2f184f90526134c1b6872d0f96064c0ca819700860bbc0348ac300b609c457380c718fe14ec64d40438526064c0218ad90a5a1ca200fc5dd01a2179c217801f00ca12d4149836d00021ffc02085e3032606542ee8d8109a6036c29681392386000c0558435097e0e941db91ee803f03442f385dd085e01940c98195010a14b409c80bd000630ac068840d022a01040cc819701d2076c6be843d138e2fa404f8c55011e22cc39087f71b2a1cec1088cf5003e073c3b540e9810a14b41b8872d0f96470c2258193032a0194042852d02760b64149827314ba0a3410b8d0c81a3019408a80d101d20214075811b01b6268208dc0e9010a0db403280d1052606640c9819518360474413813702360b646008d9b14ba304a08ec0d1183603a40428065017a1e2c08e8c0081d703a404280d100ca064c0ca8139017a036c60e40e981a201940c981950a5a04ec09c840905de02f44ce8c1a81a31e2c06840db90ba0a4a068c0e90526034462a80eb00ca064c0ca852d027610241778c510a763182068c06501d201041498199032606540cb80db06de1cb439087cb0e760474042852d02760b6417781270a76326c6b2843d14ba09cc5fe8d27051a023c07e80d0824f03a46c0411d80ca0dbc00087ff07de209c0018041015610dc92340db80ca0a4c06d82ef1efe010c6b4852d01d7133c269808481b7036c042852d081235ba06dc06500820a4c0c9819506da000441580eb0a5a04e42048003015635a406d839e81d703ac20384350d6e0a4c2698d8081d70a4c6b484d300d103a603284b501d603a46b7811b80ca02f4452852d010a064c0ca8aaf0f5103ae0cc81931b360a4c03280bd114a14b4042836d032a04dc16c84b501d6297468840eb80ca02f4452852d010a0db48a0880f0326065455781991b3604dc16c8727082603ac35e840081d7064c0cc814c81d3019405e88a50a5a02141b68193032a2abc25a8c5118c218b4000881507fe104c62c409f80ca02f41498c8301fa2fa2042c0851ab2131c07481970082066421e801706ba0d5c1a782ab12e60a1404f40e9808225cc0cb8199087a0dcc00b835d06c20d3c11d81cd15ee17ec3ec409f80820d741b0820104721afc1f9409d8bf61f3a042c065010a12d40208195033214241498197013e10f44e4809d1066133c0748c1d011e03ac07e811a81d70a4c0cc8197116621aa074c28d00ca021425a809f139220cc0cb8041033210f404e81950a120a4c2678295183a344c04781cb039e03a407e88b3181e007a074c08500ca12d408d409f810a019425a80e8810b01940c98085032a2abc08d87ef052601041ae819906ae065c39080e90e7610f44fb809f013a0edc439828522d60a340e786bf03962082074c4cf1a99034600f81cf039502762678be8810b17542f38085013a1d6c22d8001112e35246b2862d0eb6019414986f305b21b1452e86f70656343204ec06900820a4c00b835d03320d3c0cb843d013a0dbc4c988e709d635cc1578299024d0276034806501a21bcc16c8d6f0082019405e88a5032e066421e9141101e0a4c04e8bfd10e60a3414a82171a4d02760cb8041033210f4149872d0f9618b420083ff086a103404e8bb1038a2fe204ec29301fa21cc146809d05260a5416f8c4509d627ca068c0650de60b641498c7f06de1cb452e87cb18de29ac139409d832e01040cc843d002e0d741b081c5076a072c51b83430f92080a042c06500d202f404e808500820dcc1498c7701fa466c5f2409d852602143ad8da51a1a0a544354069802e178c2ea80d109f2021404e80170baa178c06884f90bba))) (q (q (ReplayFast.packedGroup 6 0xa5414c81cb236e416a118c76b00a21ddc04b83b3098e13ac1188df9216e3cbc07e829904fa1dba118c051076613ac3b58777012e0bec11882950ae101460288299052a0a343b58097015617bc8499059216e072c0e686110c261a4432583b080a31de43b580510463025c05590931e5e1d7413e812f098e09bc0e787c50bd22a22028c0970ed61de43528bf3019e17e404b800500063cbc6fc827d025e200c1f68211042a16e4105820d1cbe0144118920b10b5138e27187fc8ef31dac3bbc0970bf240823bac1c520351dae04b90ae8b6f0ed42db833a8eb7008c53b474d86b60d4c11487418602083239fc54901d51cae216842f23f6162c53c470b8746141c1e243358b5a0cd4385858508061e3a394c20f0c360662393c24d147109960068264820b141408240db8bde036a34dc3730d35165610f85948bc7003c2f140c181821e3238fc36f108d076e10e81da8d3f168434f4539817a14e20a3c0bb028d009e2ac802688d719b4235432b800a0caa38bc4730f29144e008851283df002c0f7468388b20ec2186c30d0d05172e33585ca8b3716142cd44b5817a12d219ac52106691c261b787088b63000c14945718532416a163c2151431080e10181fd058e073226ac5b30b6a194a1b3c4750ca504162b8810486cb0d9c1b2906709a641ea1b2c4d509ae4182033c06706c91446288902e88df0dc43ab85ec88c704dc552418588da11bc2318b90826716c4198813303091a862ac91c287833adc0118ecc871f0e3c35083c08e2b16142d580ea8e1716142d691de8e0313ac1d746fd8cea1bce2ab80ea82d7053420e842102d605a48e146ef8aba1012374c94b118e11f419746e1800615b41d941878cd6129a040c5bb0102061a09ac21102690a7e1b583bb0fd60a7c2f646cd9f0618ac7c340658482082c03280868d3b174434e46bd814a1aea1f8c29507e11aae10686db0b22202a149c3cf052505261bc814880af0de402b80068d4307540ee8f1a8d3f0e8c22f84388d3b113c8f3469386da0dac80c438f9b9e0e3c6e2468d8dd2392a18fc70d063e2ad435046838d9a4832095c12b0ab20692340c5f9233d18ee20e80ea897f0dc45b243439a4a13d433585cb1a9e02ec25f8347068618ea33fc36d0bd9026e21f809a8ceb129c252865b89d2191625d80ea8c7b0eec26d8886852717dc1d983b1052617dc2b6463b844e483c05d9139028d189e05d84e1021603d230bc18d03161a7a30ac1cf0d7d0d8622a836080ff11dc03f45f18e821db22f4d1dd0e8d179e18c89b08bc72a442f88097000d17762ef91e28bb716c45ef45d586da05c22e5c00309d6172625385c78946160e1da926f0b5a160c11380ea8b7f19ac2758a3c8b731bc40ea83568b5f1c2c2cec83509b1166e2d6847101d5165610d91f901d1149e293865e8b1f09641ad834d02d915b62d982808ad717dc006875d13a211a491f85190b1616cc14980ea8acf0f3c27583b28acb148c19f45618a7a18ea1f6c26f15161cfa0ffc4a907d905be0ff816f1761153e33584a50946152426f80ea8a73157c211841d084212e407581390b7608f209cc13f02720c2c8e54533882e45ba03fc07f1485125624a81bc84cb00ec5ca81a8815f09940574515847e00a2287cccb1e2600a2059c2650165142628483bb170114264418fea89f718ac314871f1ff113e609c81870279136e2638bbb0701015e5ed856119960bbc02b813c854346b43f882a1100d12d62f7855f096a129a25fc4ed01a112f625e8faf09da430225ec4eb09de3e7216dc23b05b6085a25ac5ef0abe09ac252449580e20082068c5ef01a2129a249c3b524de0472235c55d0949115e32983b50dee2d4212dc25b24410fae05c8338864b167419286750dfa262434e433d87a20ec2197c25b01650c06178832f041505e619e85e0812712ec22584470bb217341d6809310aa0e7c57d800d0cda19ac204845b048217641d685cd0bae13fc22d817905f202dc327834d0bc105e60bc8082848b0a5c5ff40938976111c22583ad086a1f242ec85d70b9a17bc2fb84a507d602ec05580bd081213fc22d8093048a417c78b9063201e18ac13e8b2d02ea090440a81830f620c0404142459e763e84817827d1a7e42f41b7881c8127024c122868d1081112e1cc8397000617bc2524447893e12842f78acc85ab17dc8bb924d05aa22a44b9443185da03a2215c3152321106e2d881848183030450080c31651030606380c11409041624385990209061e1988186866b162c23c80ea80cb11f403242d78a560b5c32f40a188de0282183c307065e03a200bc0130392072c35f876b066a005a200c4b901d50ff663280290ac647620bcc17b02f202041f9c20f22ce0bc21aac35517610f9e29383db88e603aa1e0cf0703b23c321d2c27d052e37521c7c1d71b8d0d9e7c08f8b09a23e121b0c44501d50d760ea89bc866f0cdc0c24357908a41021a7d0b1191e43ea1a4c27d1eb1095613e8f5c82970d2420d814a8143095405043438b5a160c25c820101d6049c4e7401f81e603e4292801e865702ac2fa4147a42a0d1c2768147114e16b4144926f0a9a03aa190c1c1062f46d406f42e189a202ac00187c50f96448c414864485bf165418b92088557379c13e8dd2852711c41ed839a851716cc1cd847105010a262518a9d094d009e445854f01d5) (ReplayFast.packedGroup 6 0x56e4c080c50186256c0ad890a8e7f23bc35888f08e7b0dbc1b690be8c330db41b5909287eb20541fa45518aa2470a1fcc61907f1182657487f90c111ce63c487f28e63470c393c5530e7d1c5638a91c28e23479c0bc85e10ca20d345cc46fb85362efc5c4867c8c13076430446eb9bae37b403a8dd88dbf169c21c40f58cbe0b5c28e80f48ad347bc3dd839a82fb48c405184530b0a1d64045817d0ad11aee26887928d5f183c8d7468986e20dbc84c4501804a1402318c0e9033218c2319c0510bde346415d85bc8c63029c35d461180a217bc8d687f109b60ea2166c235059917a63168cde8b8710dc26545b980a2001a2bac0510ae90c6602891a106322cca2d7c4d1167915d627580d0831b189c51e418b83160634090457180a21f42243c48707f5144e02885ef109e2ef45ad44e590862fcc1b584e50f963d74279c27d24b644c2272d24317e5126e3d087ad0f811206004833887eb1fcc1fa44518022109c1cc43d98a3e1c521d1c03109010b36166830686c701545ae4315862a49f21acc2cf02250bfe2d083a30a0e16ba058c47d01610bee8b291fa83130db40c4836d0a161ffc1d58073226d0b7e2fb8ad50bbe1a6a15ec70306821e7434840df80a2462c2898c3911261484055c45101d5025e14b86ea80a3037c02885fb015640bc17f80df00a217ec58082ff01be025c63d82df05f60af2188c3cd09ba0eca17fc0df00a217ec055902f01be01442fd82bd05be18ac1b786fb15bd0b7e02885fb038a037c81c42bd80a2037c58b42a7889e03aa0e5c5d70a3e0d8c02c411f8c5a44d206fc0df036e047a0d3c4290731053e93083cd0219037e15380510bee02ac06f9081219e053c80180b91f723d641a4829504de1f1409791dd039e075470d926105fe131c3a3414f815601442fb90cf029e0714874414f815601442fb90cf012e18ac0a78fb91eb202ec13e8d21165a1ff20a7c36f00a217dc14a834922621cb410887cb0e71037e08f82a70156075c06f814f06e2072c69f85e9057a18ac55c80b9034d072e0a7837101562dc479d887722360f648dc414f950634fc71d8f5081bf075c15380510bee17ec08a814f01be0c440e583b7070e0f441e6838b03fa0d641438ef5021a09f461a8a5716061e6c16f873d160e18dc304435980a2075c2fd80bb050e3d4413e892311110c4605590c901763e820e5c3b3098e0d6424d8297062204bc0e5879e8937440405d8fc286b313ac2618fb4862330d418881cb8bde452443891570cfa0b6417186f7041a3d9436f85750db1037e0a781d7054e01442f780cf1a7e21dc14a87ad0f4a1eac88d877322a21cc48a488710d5e0d64338915705620b6417184e50766131c06f867d02be1bdc0e5849b0dbe3d92272c5f70bf60edc1c383d10c1207f458589250c6246e21acc6af03ae340402885ef000a000c1ac83b7070e0f2c1e883cd071613947198f6309d61c641da8857093d139673c8e13133e274a1acc7730766131c06f815f039613ac7b141cb83962704870414f890a045405f837103ae0a9c055835909ca0a3414b814f1e76436c2f48629068243720a7c2a703ae0d6402885fb050e0dc42fb9261076607f41db838709e609f42f48c3516061e6c318814e89e70dc42b8868914a513961b8812f0ae21bd21acc48506e20144055800306b20a5c4e5812f1eca3cec39384f309ca03ac2b88c710d12094421088aa8ae302ac79d83d98c56294a1acc4c706e201442fd80ab0bde0d642888f3b21b617a461a86290f421e7c86e882922921c0c246879104e10d661b884f51ec617a431581c521e50a9e153908300a217dc4449104854f01442fb8371023e441487d80bb1eba34fc7de411f8466047a118c28d0b85072e0558f752191047e78f80ab20ca420c08f862b06de0d6208fc1c520e103be6c8914303010146028836f012e02ac84f81c52125014631980ef054e014411883d9039602f404b8d3f16de057c14a872d2282468c20a87cb0f021dc411580d9041e0b6450b811e854f03bc05d80971f2d03be04b85b91a4216e4153876b0bf2025c0778aad0c2218ac2b840ef8b720a9c0e5811501dd0a9e04b85b900a20a9c04b8fe28d4b3f8405c8f948c23025c0558775203116e63088233012e16e4352900d03960dc456846a58b7218441b8809701561a9480c819d03950c5e0af83168d4b16e43088371012e072c35291350c5642c2352c0970eea06760eb819c8b7316e4319c233012e41622dcc6110b720dc46b845b9833616e404b80ab0c66424c04b81c5213d18ce30880970156424c309c2fb2161184604b8d67012e02ac84681c521320dbc119888920a918363158b44833b44cc61a40e584e203940ce45e98f3230d22dcc097195115c61b78097015617e4344901887db18ac2098cd8846303b411843d9812e3afa17dc62b09c503be13e80ee8397025c79740ef817e1dac11880971a422fcc596882b01de0ecc26387a7038a2cea077c0970bde00143078d2907b237e40e5828d01de1f9c1da8211042a08341058e5f00fe0bea0e5cb33039642dc82c82970e210f561b78af48487090c06642fb8006292a118c0970156424a028c0970156424c04b80510ed61ddc11883d90bde183c0028d2905f60f54067810d0c1a17e41438bf31bf23cbc13e80fd0fce09bc46d8a150f0a18cc39b42fb851a)) (q (ReplayFast.packedGroup 6 0x1dac040c5b30dde06a41b7836d0102108468a85ef0502003414390bf09da2bb405b80c08203085473840c186de40e205bc36f03ce094446d40818b6603ac26e873d0b6603ac26e84e10a3e147437781a900b2108c2058287015e100c1b6820d0416020412e813902c205548668e651e6e030481540af86da2d840b090ce80b304ec0158059016e04042d9811102da02bc2118421080618ec094816909c21bbc25285ef050200340e1825f04520d4c0d341c388060834105808104b204e43a68301034f46340fc40af80b202dc08085b3022205b401580af0a3604a4393809282db146432240af80b20b0c1cb92670bee07f402c85f7015d0446080802b00b202dc09d847308e20b0c088844b072e1144933855f0bee1d3452f816c82230404238802b016e123c204410180560164080851b0a3204443778369080e0e54003416d82da082c8b3834d0451044605b802b238612641b485f4820301640158101083a1c52080c407005503ee26e84e90c76037427484dd0c7610fc1d6865b0e4e112a06ec09b0e4e101205bc02b016707143c440af82760b6a056c051067102a6007833880b318640e2802a806301446ed402fa3f21782015c02f064602bc341876f015e00bc1b5836f064613ac27684c7076e0eb402c8df7006200ac5d785b680b30dac1b790a11f220a640e785d6805f1dbc01784dd0e7900be057873d0d0600bc05485d90ede02b430180af0e7a173402c83ad01660e245d780b681671dbc05484bb0e7a0f3c05685d900b200bc3b940ad815e00bc2fb85fb163e07f2054c76f015e1cf42748201147203aa02cc36d06de1dbc27690be805f00bc05780a900b2003428d851903950166057802f01521dbc02c865b0e790166056876f00b21cf2054c00d07ba02a401b40ad815a1dba017c76f0e7a13b401740af8ede073c1b7836b098e069c0f48323213a396426e84ed09d63e4485080af01f60b4c088829901ba1db43b891510f5634045df901b03c6414a057c1a7015e02cc3b781e906460dac1b784eb214213b47c881a71cb23adc0e78101075a0a640e18df7006e002c19d901a83870dbc1b5808f0eee22ca080c1e903da131c09d81e90ede0c8c27484eb06d60dbc2768f9102021bdc1fc864c82030c8c1b5836f2142073c37d905307620fe414c865102f2070c4b040af83d20dac1b7876f064613ac85084ed1f22069c72c842d1d6e04ec851909d1a6234d422e82d51bee02bc04788b3117e040420c844511820c5c37c85a7119e0ca445b431786de0db43be42d586460f4c22281ed87620c8a0f4c76f0e7a137427681e90cb600bc0f6843d08ee0cf20f6c73d0ede13b401781a7015e0dbc7698e0b1ce2079c04788b283d31dbc39e84ed03d2069c0e7836f098e016405781ed076e00bc7058e711e8e079c459836f011e3b5474d82990b2107b60f4873d0ede069c02c81ed072e1bbc0d484e909da137409d8317146e0b54248859b0cca03ac2c984f904661d340fc43178e7a1dbc0d380590352152a0f6c76f09da00bc0d485f7076248bc0fe81ed08ea0bea0f6c36f21d207b447688e10c0223aa0f6c36f03cf3eb470580fd1e8d016600683d109fe2954377839900b217bc68a41a78ede0dbc1b681e7034d07a61b7836d0ede079e27590be834f1dbc2f8860503ce02b639e84dd09da13a41e881a701d602b4017843c83cf17c430280090ede073c1b7836b098e0c8c8508eb709da3e4418b905303d232c40f681e7053235546c88fdf21362dd40af891b123a244430081c3122a1c5c328431786de0dac5d7829b177e0c5c7ef46058ede0dbc1b5836906da37ec6fb86050ce117c63b783690e7a17c43ba86718ce2069e00884bb034d19c600884dd09d203ac39a84508be31dbc39e84ed039e0dbc1b584c7076e181485085f11f21181627484dd06d200441e580eb0b72180e25d88548be30a642ebcf270b231f8c2f8916a8a9708cc0fe418386d61a24008800d0eb104ee0c1813b0edd0d5659580ea82c305844c3896f0c0a24ba0b0c161124e180449641618c0e180c4b6413b82c21374274813b01d6060c595877482770da433681610bea014427584ed09ba060c1b7836b098e17642a5813b0cea16348508f910dae1b7437b82d906a9150e0af8917116e01c44874491879612441cb44ff8796499c248c4711471030610a80c0830707140b0c4910f1219b43c5854b02c21b5c2c88d1c82c31e2c3c4866d0a96175c2e6849106de0dac1b8836d21163cd425d8bdb094a3f9c0018051017621541cf8f9d09fe39842c885930ce2050c36d890b120a24240c1854302c223ca3c5c7890cda1244592836d06de1e242ae90be8f130dc41b690c88f0f0f74075449186e20db424890c88ddf000c02891ee89231c0c2da86ef0006014405d849109fe146c8f784ad06451bbe1b7836d03f642fa1edc63b09761bbc1ed839a885710ac354477f86d60dc41b681c521190cee0978f26816f0cec05b8bd5069a2e923bcc433080d18ee210863a8eef03f4793477586d60dbc84f477386de01167a3839715da0e7c00883b70f920dbc022876120720dbc0ee90e88ec30dbc705404586de382c1b7903906de3eb41b780fd22d6238c46a873b0ec21e6c459819f008a39c23b7c36f0ed70dc4870475986de0dc47368e05011e3b322d5c5ab0b6610123a3c09301d5) (q (ReplayFast.packedGroup 6 0x234c03788e4812b11f4521406b805e055411e8bdf00d20dac0e2836d1d6a014c0358a4301f600bc0aa806906d607141b68eb5047a2f7c03587310a06014c6fa8b21212e3f7404080ff012a044448a891d0032234c29291c30a5a0b8c56d828d0cee069434a909482230dac1b8836d02ce01bc0af84d912d225e441c8805078617fc300825d12ed03fe0e2836b00d20db4017909101f63ad404081551642425c11e8fdd1a5e34ac1b888bd118222dc22f815f05fe1b8c90088cc80fb03ec017806906d607141b68eb50102014c6fa81551642425c11e8fdd1a5e34ac11583711cae023c45e88c1116e117c0af82ff0a62051437488b502b217148c3406b80a601a41b6836b038a37d407d802f02aa08f47ee837108ba11ec23e841f0102395c04788bd118222dc0e58507078616840af859d1001014e0aa802f00a611e40d3805308f200bc0aa8b21047a01a41b5836906da3f7484b806b03d2173c29491c305c602840ad828d1d6a2f7c3138f8f02be0354469406b80a611e401781550e620dac1b68069005e03ec0aa8b21212e08f47ee805308f20f948e182e312ce424412e830d1306261410286391275014e00a80fb005e055411e836f06d60db4100807d0e62140c029897512d6117c1e28801103210ec36f806b17be2462029c0fb005e055410083af06d60db403487311642425c11e8fdd00a6191c17180a1051a189c7c7829901fe4252050c22b06d60db4397811080a7080403e824100a501f62e781e880a703ec0178155047a0054034836b06da0ebc7ee80a100fa02341008b21212e08ac2f58eb5065e0d8c0ef80532122470c281852d030a25dc48b8079126e23fc3aa8639022e1b0a0c2c36f06d6084c2d0836f06e20db44b6891508c21b7c0af885880fb01f45ef40a186de0dac1b68259030a07e42d084391036207c3b1866103da25b4050806b17be08da12cc36f06d622f4460821388be084c34f423786de0dac1b6818503f216840378439122a084e40d87630e1508061b5836d00d203ec01783af02aa2c8484b823d1fba34bc695801506de11742e8847b08fa222c72b909103f208042e08439103e1984109850712da22f4050806b00de2f7c48a42139306231410980a084030dbc1b5836d040225ac1e28801103210ec109c06b17be0202100c36f06d60db42d0831708721b8c0a2881b0ec607b44b882bf11f907e61b5837106da25d44b489771182141c1e28801101220d433080a100d62f7c48b816702be13620f6c45f0e1507a6017873102a9069e1eb873082b716142a984330dda02ec53f41558efe01a60e28068811312e43934081918a25d4037891880d3108420e8423005e03ec206836d0f1208f4590806902aa470c90085530e4e140c25c808105b2083410781e901120694485815b130214a40d381a903da256a0d2c1790cd6153c028802c81130db40f485eb0e1a022448489010d6615ec6b190d91fe239ac0d2874f225902261b681e903f20224359830f050a25fc16780c311dd07a679f82e31dfd02261b681f90d6625fc0638958810312e4590823d06da020449c88f512660c0418781a71261020625c8b21047a07a4102830905e20d2c1a68331065a0a1411481a90d7e14a41d180f7011202020f4c1e911f507b63a691ce83d325941b681a7129e0c3c14282cf11be030c79d41a7818e3cea034c211005e1e24590823d083a108c1b691c302a20834900852d0e4e0b6428184b906020bcc185830f1cd20db40348f391fda40b40a1827d11f101a61b5837106da17ac109821520623f246778f0902864614484890111f21e043c186e3096609e43e388950ece09cc03486c4834b23fc48184610b420c5a017c44f038a18640e2842306da0dc407d8403084218ec01790c881a7151441f8767096500be0d384b907ce14a425081b1093e02ec05e866b0ba6114c0c08201005e05541b681ed03d2240c47981a511a2034c7d1420186da3cea0f4c36d03f207a4061897f0d6225f20fcce6b02863fc20f6c36d02b63cea0f4c73f11d1056e0ad88f083c7023c0ec82a88397232445e86011195070e00687dc834f12e437784a0834b240c4858673120d065688d89ba82d30584312908e81f7071407d8618822308ec82840fb883a108400e8129032a470a00bc01d032a005c2108129238502061b68fa11fde150c76440178e7a00741c2838700b20dbc52a808101f613b457680b721d201641b78e0b03ba0764060801720e102de1b781e711a9020600e851b06de0dc404084f10c764382057c1dd03b240cc00b906a810300741d681952386020400e83ad027606943884081803a0eb428d842901d616d48f3401d803a0e441c9856d07620204211873c810300742c58391072615b411b91c3085d007604083b10e7a02dc04091c30e4e14741ec855f0846108408880fb035201640aa80af06da0074105825d02c240ac7328215219900761b68937123e24e449a893d11ae23d422f82c10c0e007406184b6822305a43938238816f02041b8836d016e28dc86440b7884602040d4840d0e2a01641b8836d0a3a071486381a7205102060d4837106da020405b8111038a40a2088c5b30c7614740888423081a01640b481c5034f0dc41b685eb1cc6431410a81610caa2d841c689350c0e24f20b4c51d00b2102a088c37106da071486340b786de) (ReplayFast.packedGroup 6 0x22605981c50111034e335854f0aa6129205bc441054d022600b8409080e02dc23a87270c92082c5b086190bee0f7c0448396816f005c1b68619029a02dc86a40d185c609c205bc017081215241b682870a22005c4a989570c6e10ac4ac40ad88e60472055c4430155028606f849680db0dbc8368f43206a381c7d481d500d901f6035800d08d20cf41e880390bde014423b807d073101a6009897303f9006e02880d0803300643ba8019003500be05d917a8037005c317836b06e207141b6908d0142005c623822b19ee006c7ee92311d6a00bc82881e51f1e083c8b3807705e20cb4313402f86d60db45fd81c9039a1a4c0e7828d025e3c9200dc01b06e20dac0e2836d002e42346238fdd014248c475a822b19ee1024296820f22ce04cc178832d046641440f288991f1d006e00b836b06da0dc40e2908d188e48c42d5807700b20db41b58df51fba3ad41b8908d0a361474270802f03023e3c233815f122a22dc00d890c8033006403480b704561e2400b80a101a602b41cf40d3a2ce082c1078c470f920044114834d05e102de00b837106da432425c80768163000c028839a8143005c68e4077880e1024220872680d31cf400cc019038a1dba010c36f06e2071486f4019803208ac03b80210bde01441c584a3075a1942010c0770796005c03580190456008405b87c8808b19ac249868e8043005c115801d00ee0f2c1e88045018201ac010820303fa0d341ad83b5039a01a4049844701d6047405882af0cd61a3a034c3b5002e01ac00e81370b0616b403485e11081008600b822b003a01dc035802100320dbc05090e8818301ac2f286a70b9619ac165839f0d2e12ec24940a1802e0f2c1e8806b014202de25d80eb08aa1942058c0bb003e16ec90a40a1802e0074022806b00420204223839f02ca172c04d80410652193a04dc10d018202dc0ee8760808b005c035802106de13a4276816d008901de00b806b00ee0e5c595865b076500ae01583b280ef0064115807680fb12ec32d84630dfa0a241d74077802e01ac010801d06de0ecc2ba805901ad01ae25c83cd0dde29941cb40218136037439384490e8d006600c822b003a0082020c04101f101a62e58575073d0086115820b041e098c5b086670ba211d432983af0e020ccc09d85e0803308ac00e81c516560dbc1b8822b0042437c5b08b7505f6099c134809d01ce40cc56e821d0031008622c8a3916d247ea00ec0170bee093c1e7839707360b0c0088a3712e6089c02c924d03920be423a865b038a0dbc1b88e05206641ac22c81d500331d6445c401786de0dc41b6801900d2005c85d801d12e600741b7801906e2005c1b690bb00d24984035802080e317ec0f5406b802e00641b7837100d210a400e836d217601c41d983b508aa046a010c36f00320dc400b8e0521be01c40588759004200641b78371002e01ac034402180e202c400e801700321d64462806900fa0e14461850507120e1c1db836f06e239b47028ecd06da42ec206836b039e00843a28743238a01242be83b5086a049c03b88c70b3e0464069407d802e00641b78371003a0db41d990ba803b00641b7837106da005c85d806900e2016400e842708f611f492680e721be38143ac806b815e22e200bc069014201ac0778479079e005c03e40ef80d601a4038801906de03bc02c84eb003a109c23d847d249a039c7698e71245e03ea077c06b014202f4034801901de0e4c07b40fba1d2382c04781ca81ef0da4003407d817a01f423c8385079a1bcc25040ef817a01f425084a30aae17bc24880eb19ae495a00ec069002e0f3c00e40a180320dbc1b690bf00d202840778479079e005a077c01900d20284275805906de007423d924d01af48bc0b090e881ab19ac23880e3093e01441c286e0814301a405080d5029e0eca06ac0d500d2498400c807100d202841b780ef03ce0dbc4698fad02be3fe206ac07100320dbc76940a1a42a02ec27683b3070a0cd4250407180320dbc1b5836d00e2028422c908a814300641b7836d217e02840388471079e00744b940a180e211c400b801906de0db41af90be812b162c2004081826e06c2038c01906da0dbc85f807106bd01f62c2858b094101c6034806b146e2cac00b406d81fa2352035c0190e7901a600c8774805f0dac1b681688033006401780fb02aa2c8411e806906d60db4035807d041e459c10582f106c647e4196806d128625244a6890f128222ec33c80d700de3b0474c8d251d6901b607d802f00d20064035807d06d6055411e8b21041e459c178832d04160d8c03889751182245c4ae806d01ae226474c407180d20064035807d06d6082c1b1836d00e2071475a407180e601c445b407d80d60064017820f0266470a035c019005e022c00c802f02aa2c8411e806b02f60fca035c053041d0066120801880a736148e1401980d200bc07d815506d60db40e2823d1fba014c75a8095003211e41f491c30a52176c03588b702be3e3c05d80f280d703ec0178053012a01a41b581c506da3ad40aa823d0032470c2ed80811fba2c8484b82e308f20fa4294811101420dac1b6828d01aa03dc7c74019805e055400c8553238500660298095005e055411e8bdf0032077c03e401980d600bc0aa823d17be014c04a806906d607141b68eb51bea14ac07f8111003225a403789148223))))) (q (q (q (ReplayFast.packedGroup 6 0x8c37682811bbd0a8610982db089a0be2109c2db06020c4418a82130c3608741818fe5004e0a346ee81db01d2131c15181891ed1084e4188f6f00460e8424082c10a120a843d087cb14ce084a160c02309020a041608308862b3a8c0118281090236c2188c1c505f10c361e487630f2d0c261818de085f30be47ee430185ee0c0416d8303000203ac59e8bf7098e0a341a0900886030b6c17b82fa85ff02e48cd42fb838a3fba17cc7d31dfd0bde0148ccb062a0ff2032c45300ca48c211cc25d2099009e1bb91d30682273428e80270812109411c42c186ee0b048e942f3851a2fda16dc07505b6142c3ab825d17ee2cf414684c70682413203fc42300fe120216dc075038a40ba16ac3bd150233f426542d3898e076a165d1d3220109368d6849a8283186c00480a50dda2a7c05f82110fca068c16c879b041e1ca488d822b021205040de40a1802230e412680a08583244c2738026855307ec02882a8857f0a5c0d242a9a34a0aa2159c1b7071e07b47ad4177a35a20a40bb42af8a1616ba154c55d0cda347414582b2854f19b419581fa8533075c680417782ee22445bf428b883a162c2ae806c851316d45924281877a0a8424d427983aa2b941de849484d715743368d1d2386103421a8b5b176e1ada134d25f1eb5094e26b825280eb08dc03a41a780a2467a03ac07504d209ac07587cb034e3d42135c50b01d62cf437f8bf684d309a412e910084d3142c2d78f6304cf03ac4f541ff86ee07fa03ac1c500e909660ed8ddd068101d603a8231219d01d612c826906ee099c33491d3113a424c4898075004e139c7d0426984b2099c334889d1cd243548498acb1e21099e12e90da84c70a540b3415b842a056a03fc07f0161066631881990b110976075887484b702ec0fd4259846e071486442538536058211bc4ad00a207ea118c0eb1785084e92f8f0080cf0bdc033420781d6061a101c66d01b5080635b8afd196d07fe02891d283fb08c410b41f981d61f2a0a0c1cf028107b688d91230e0606fc0de828d04560d045a9865281ab003402887dc812713ac3358311076649bc1da883b026e035404980ac83d313ac03e84a283c7085400b41df842205620abc0eb02ad07761f180c2839b00041fa41cb89d619ac2e380e2839313d42618319067e0a8c3574017802e32920d8c0170c65069e00b84f2833b005c0ce4171802e05c20d2c01710cd061e00b8a24830b005c40b4183802e16f20c0c0171ae105b600b841482d3005c40e4167802e1bd20b2c01714b9058e00b8ea682c3005c68c415b802e2c9a0acc0172261055600b8640829f005c6bd4145802e21aa09dc0170e4104ce00b871c825f005c8a04127802e468a08fc0170e6d047600b85ec8003005c000411b802e1fda08cc01722d9044e1158b84822313d4261860f067d0436146810b89de0d0206ec3bd01ba270a07fc4d1099d03f6006926107a20a2c1d840fb802e058a04dc879013503e625780de81ef0b6410340f383aa2f02077c483007903ae00b872c81cf084488d8b150411026e34c809a81bf20b466f40dd8c221e8206dc4ed068e02ec2e340d79ff232fc80240cb88222d6a062c4d11091030e006803b021615a2060c3cf098502ce00985fb0b4a004c2fd80cb03fe2dfa057c66b1771026e891911b0752281c0df403186f200c2044c017023d020621a860880ff0f843c3407d8e060cfc291883a80df005c63485ec806f1494290803680db19b4219842f0972094c59240698776170a031c297052a3eba02ccb610c9d010600b91ba805f490409f402b866e03ca010c4a90ac1007633584a504d6061a00cd135002f0dac1b78089213e005c044873c802f008400c80170796111438040178042006433584eb002e01ac00e805101c6036c251401d804200642e584eb0ace005c035839f073603040224019802e0084035801906c20ed400b802100d6006427483548033005c0448021005601f403584bb0f92016400c835f08b228dc276810d0081006602c8017004212ec3e485d9011200ac03e806b00c6024c2a68d0b003219242ed924d003a00bc020c09b00d900be27680bb00810076089810d059200ba00cc0170f920224010802b00fa01ac00c801d1242251447b838f018e030c49f835911b1018e02c8017004212ec3e48089005601f40358019242a0434031801d124223644a2838f018a0a1c49f4063804212ec2ec85cd002e01ac0318973010205e48f340638b9a04ec0bc85d9146e479a02cd14f0057005c010808900b2498401583b500360d7c22a811b097601a41cf404589760112010c36b01121a241b7837106da42ec00b8369004200342dc8468804301bc21a836f06e202240598ecd06d61a241b690bb00323814031805912e60084119906b03fa078c2fd81eb1cd901a6119806880c70dbc04483711c0a0db485d806f06d61a2403180af00420074324924c80c702241b7837106da42ec03780b306d61a2400c89210c9201fc11d924d117241ac010818300c61d62037c0b300dd018e0448019002e0dbc1b880630422088460f903280df0dbc044837106da42ec1b58689067a3814766801907620ed45958a370276016401091e7015e16d4490892904b605e445c8d2500de0c9c48640b386d60224344836f06e20db485d836901da1c6422c82410d062cac24b8501010d) (ReplayFast.packedGroup 6 0x25a049ce2f00923c92034c093008619b403a813b2236050c0eb83a1086e213c10084c70c56128c254825d01e2027c0668f5700d221dc0f18eec819b03ac3d0813b0ea2049c8a4875304fa30d406681a504e2045c0dc807a81e319b40eb884f098e128c2548437040218ac093875306f21bb4078819d1ebd03c67ad80f11cf9075e09d911b0cda06c40eb824300c2433c43b819d1ddd018603084eb24c1090e09d911b048621dc0ce8ef6848743447dd80a1098e17220ebc1b1013e075c0ce82031e79075e10190d0836304ec88d8297178206940eb834882870004073c5ff07aa038e272919e8127010c03a81270276452404980e702c2027c0f681d71e863ea413e829501c609b2073c09306f2039c0a191d31f5a0a540d8825101c70b64071414384d6094c87940e786f21bb407384ef01d61e8409391491e8e09f40d18b9b1ce6085487740e78cda04542538555113a039c51e40938276446c336824302860a040498f9d10ee42f2140c13b223609ac43b90e88287090c04f813b2236080c86081432179090e336824305023e74135828b8aea0a72140c0a1098e1d7485f426b9de21ebc7d74243824e1d4c1bc80cf028e3cd4376827d1cc2458425484a3057e12f204fc4ef1a9e027c19f40e78f6600aa071c13b01ce0562049c09300c3038c275874b00c2128a109c5f7233d078e1b991d30d36177416f418b847e1624074415b8e0619a408386d90b0e1aa2021c04302b601d487081898a160f5487d415b808601d40ad8ed3111a31720adc043170e142c09d87ff102a06240ad84370d76170c29e80470c1a0edc1fd840d0e1212a41be818b03da075c0ea90ad24ce38620c5cbc3220d056e09d807502b609ac0f6415b970e1ab40ad8bc321d5056e09d871b1ad6056a0c4c0750086049c3af850b102a1ffc09d85ff0312213c21b86bb0b8614f430b8047099a132430683b707f61034384846509520df42bc818b032234f439181ed100a07541e44191a166062e2fb83968313049c3a9850b10562e1c3e586ad031219a444e909f1b123d1c1288242831343cc6b6815b970e21fc3e587ad09a203fc29a806e808f14f4450404380ea011c02190e1219201244e0849b1c2504961188ee2808f010c03a8757008e08c40928189220904963ab89eb1e85011e3ab80750bfe011c1ba812502b60626315811c82b71d5c3e587ad09ca025c094d1d3221904963ab807500e727ac7a3404986ea1bb2023c7570f5a1e840238373002217dc0248561095227441cf840d19b218ac3e08dfe80931f2c3d691d3012e4302023c001102a42fc86a8b932125010e03a8049008e010c7628ecd1db238a40398db907a215ac76b81d71a021e841d88813086a27a2039c1e31c51010e023804900ea01cc02190fb024a32fc7364125997e056c86f404386e617dc2b581251cf2085409484130086384a094c0171c09049670881d501d61eb48e98bc121f901ce03a90c7197e42ea023c04900ea011c03981250252389c65f8e2a82531d5c3d0812907da3b92094ced105323b3a092c075024e45f409281891c4d0496093917d0eae1eb43d0819080e73b0c71283ed1d8d011e02480750eae1eb40c58129008e01cc65f8e7e80e70dcc73781d710ee2f0471b82811ce5011e0008815024e1d7c3ab87ad0f42084c29e83ed220a075c613819f0456084410482d902460494023807307f50a060e491d284270dcc1098d0104d7075c874421382c2439c8e981c910ee3eaa094c12722fa1d5c3d687a106e617dc2b58191031236ac0ea91d3025106462b585f706e606248e98e0b03aa0b1c5e090ee831701d485f818b197e399a0c5c3ed21a906263d384c712e5058607587ad21d243cc0a1c1d7178103ce86d80f31c0104b68e98bc12181012603a8049025a396c84c90a502661d248978f28825b04b472c8e5d0c5611ba096d09f07da42c2094cbc11ce5048629e8127000215bc8be8815076e123413583fa80df0a5c5e09157173619f40e8831e809304a403a800100de0124736812d1ced012603a90e1082215bc5ad8001102a049c3af80eb0f4201240c583fb08be3d440a184b10242169c0b0404980ea43842088b5b0ade04cc3a480eb0f4214dc2978f51028601240c8846d02c314346c1827d0e4620140b0406f80ea049c8be81290312084c03792531c6501be0008815024e45f407584110ade0fec03783b704d710d426383ae8427049c8be8d890915062603a812722fa04cc3b280eb0f9614f40c48e31095e07fe13e8242831314f409987651b123d1c128916082c303ec45183c6825301d409987651e7609f40948e6101f2398a094d161095e432203fc66d0aba04a203ac075042601fa050c29502c101fe0fd807580fe01d4820408f811e0efc0ec922d026501d611b807f00ea0624050900083130bdc0c44043842a010c163418980ea062403f900103fe09aa094d1c308120a2c21086ef0252127a0ffc1fb055207fc12e8fe484d701d417d418985ee01d403f818904d640020c4c07500fe08dc0c4421380a212b20c4c1c51fd101fe18080a100fd05062698295031102867bf84250ac6319430d82ef23e600a203fc07f05b63f3a03fc301090a050405083010282108c2048559115601fc008888b1746186c904414185b60c0410982a105020ddc77e848504fa0504032428186ee)) (q (ReplayFast.packedGroup 6 0x332c287822b04223ea451482ff1c0d013603a801f01ae00bc03380930bee0dcc02680cd109e131c5da91d300970dcc025919b1c2903362fb837300ea474c8cf90e2809b0a5c02689c10199013614b85f716be0a5c3d5914904de09f402640938bfe0dec049814101b210dc2e189c1109e04ec3d684c9099a1d4458c807986ba070403d8079052205cc236830c81b317dc1b991d306e63ebc02582ff1c19024e0758092819b1eb45af40c99382024e3d6803e80cf024c0338075003e035c4e087a10f5a1f2c01f82ef1996143c0218268812700bc033806f8bee0dcc03a801f01ae27043d6803f00de15ac02591d31c4501be2fb837323a6436a033c075003e035c128806e809303ac3d685f706e6474c879803f852e2d7a017c03f005e3afc03a801f01ae1c3c02b8eda807f00bc03a801f01ae1ab46278c531d6e015c76680671d1100be03a801f01ae00bc02480c9007e270402589eb1e5a37243158c5d01250326665850f0c36084484d8f2710060a3414b90a10cd2145438186868123143c02b90de8093024403a801f01ae332c1088057005e056413e8f5102b2005c02480690a21012602482aa812301d400f80d7019a09f466580570422068c3cd87a10f3e446c3b491490192025c870827d199608440d187a110520bbc356806724a635d4296810680cf09f425780910f421f2c61a81a303a6074403340cd80ea007c06b80cd00ae3d02066c075003e035c6658251042201d400f81a30f421ab46408c7d1b1202463f8882907060e0424480910915019e13782710522019a017c02f00ea007c06b827d00dd02462cc85730a0e11942a3406f83be332a034c43701be00042e1884f102a0df4243402f805e01d400f80d7199608443468158805f01d400f80d7009600ba026d19f1e81012e6658211002d00be03a8f471ba601d400f80d7005e000407588150f5a1f2c0258437109e170c2638bb50052143c04b822b1e5632246428f4d02da10441dc80df020a0fea025c0eb0f5a012c0d880290a1e08ac7ad816d038219a4779828d0cb900be03a801f01ae03ac09d87ad0f961d44026804b086e0bbc014822b00f605748b1802e809b000440a85ff06ea48fc21a89e9012e1394255404b82661d2407587ad00021fcc7928c7518f200a4665841104560844026804b070606f40e0815905fa15f404881d30522052a023c37305fd010e33487031dd6056a010c0510939007e03a801f0042010c1188051000a474c4e087cb0f4206c4134404380a200148e981608043007c0d3801f00ea008402380431db60144002853d01fe01868e98ee6808f010c1e08ecd00a20014744827d008e474c76a404785c22e6a021c0430312170c1db8437000220543ff8051000a008c29e80470d7618341fd840d0e12474c2548190808703ac3e587ad0f42014400291d3012e497c7a44021803e01d4021806900c20144002802103aa03ac3d6806f0b622f048e98ec080df03ac3d6805117821274765402180c200842d88ebe80433b146da80211d6901a600f807500860184028800500de075407587ad00d216c45e080cd076a10d406c91d3215103662d88001102a1834858406982761cec000881501d61eb40ea806100a2000c84980690a7a158425486ef073e0edc206849507f501be00f80750086018403785b1019a1d746fc40cd93821f2c3d684c701421c7c7c984f5012e42a2037c9c1212601a42b084a913a23802034c7cb0f5a014400291d3012e432a010c02113a1018601185a32191010e001804300c23adc1498ec280c3010c0288005000601840ea80eb0f5a01a4149812c80d3014400291d317824282030c0430d5a000c075800102661f2c415876500c20a4c85d8dfb13a212a40ff8f3480c303ac43f87cb0f5a42646fb908b1a621d7426384cf014214d47c8806f09ea4282021c0230b4642ea015c4c7177622ba00fc01f00d2049200fc01f00d2010c066866d01d6036444e8ebd0c5619fa00fc069008601d40308ec903aa005408a80dd003e03ac3d087ad186a3a1443b8e8c803f19b41a384ed0aaa128c015801f24ee0d2c20d40dd9d9207543368213028e037407587a1186a3a1c0e68e8e81bb3a246038e9a80c301a4021807500c236d46d680dd153636ec69f8daf068609146e040dd9b6e19b41098db3039a36f2030c04306f2466c03480430cda01d406e8eb51d0e018413e8ec1052e05a41378e990f86051c8a88abb1d75037606680690086036633681cd1dc9033603480751da501a606e80d900d2010c33681b7000204ec07587ff22361e84073843704ba1e4c41e84c7094612a4066838f056606fc0d083bf051a0d041d240e78276446c33680e703aa045c43b819d1e76036c77a411781d61e8433683790bea30d432181cd1eb9039e0d8813b2236039c43b819d1b96370c1a18dd481cf19b46fe81e91c39037606c8069008601d4073813b02c203740ea81ec81cf04ec075816122361e8406e81d5186a3cd47a1834310ee3bc206ece07033a373206cc069008619b403a85ff01b2039c21b884f0402131c31584a3095203348cf82551ba2037464940e78276446c39d80010ffe17fc8cf8b3b04f2382a06cc069008601d400080e7024e1dc433690bf028e084c08b826b02be0a540f380d8822f19b427585bf0aca128a078c70306ce2e1204fc7330f0a) (q (ReplayFast.packedGroup 6 0x1602019c12d0066184c1a880e706ea002c0228e7e80fb006c83c40338066032c15a85e90036440a019c01b01961c141198033020a138a019c01b21563ae482a862d00fa42a40198f9302063492019c2950065032e09680dd0c26008c1ba86ed1c96211406540e78822048206ec12d01ba000c309853d0046005400d86e701ce367a06ec12d0c260d4412a80dc825b0494546801b21f5049600d90a6822f03ac3d088368037009400d411592c601440f541079e3e09f480a40fb88221f8433d40db8822322a00dc1c5003501f617180da8037006c07d90f304ba01f207bc07f22d101f600d807c81e70a34076c1f904e5036e0fc9156812f1e843e5819f01ee09ca03ec23320e101ae293861e80cf3ddc0018f8280c70dd42b885f4808b16e40f5403382be0b8c2a08ada803700cc00d80630cda0dd45dc806a8037018c019807d003218ac886862b04063ef4315919f053627043d6887f008a26ec5df800b0456073c00d8457098e0eb45e78144808b467c2fd85f91eba441485883f11c3d00ce03180670cd603cc06d8107006601144e08096806719ac06d84eb03960dec0838033009e0ed47e0843501d90416315862d2169019e033807c82030afc5e082750c29025e7cd81871f29019e4e087cb0f5a006404b8104808b159c02240638202080c03e800300ce3a5c8cf80630aea3aaa031c003188630fc0b682bf029e0594124831b05ea0ae4031406780fa0404001820300ce32fc7bc406787de00ac06b8115233e0144552852d03060b64033820e822b131c05041118c5618b482541078c5618b47e041058c5618b48884101803203fe315862d221d03ee335828a81e7060403e40ed8a8235fc1718811229221b434240dd83fa453a03ec23301b901ae1ba84eb0cd6474c03e80510945011633584eb008a14b424f82270976124c41d4045800220542758cb707fe10d420687010f9201ac182804481cf10441ba8df10dda394a071c62d2111037665f908281b30dd439240cd8e9204ca064c62b2105024e25c83da812311ec39540878222072203ec66900f901e633482bc80af0adc192404f8eb61a92001c19b000501260019040804b0dd438c84590d0609043288087041611fc012804f24e100fe03a9038805f000c810401f83b2053a001c2310006007c1a4803e805702f402b401784fa055a002c9c113d5000e00b800300a200148e9813b01d6446c3e58097233e4402001c0170006007c03a802b009200bc29e8561025e12a43c086ef076e132c21a824a809300ac00b802300a200148e98003003e01d4017853d01fe42da015c01700a20014001807500f216c4048804901ae02e466582110055024600b80790b623cea03cc0170046007c076909280c71f34116402fa49e035a001c01700a2001403a91d3000600bc87180bb00c62aa47a4402f8f5e3d1a001c051000a474c879805100060a5c01785b1217e05dc5fb402f8046427a015c803052a0a5c0154017802e493c00f402ba3a63e8a00bc02b042600ac0e180170bee0dcc8e980eb0f961eb4017809704fa03ec70a402f812e3d4a015c01f00f200ac017827d007f2b1c0ac402f8bfe190c8cf402b80f200fc03a802b0cda07342ff80e2805719b401580911c1500ae24d802f0fe200aa048c3790dda0de47a3827d0f5e056408085ff09ca474c8774079802e01d403c9099197e429203cc075002e438400f801701d600043d687cb102a025c87d91010c56103c381824117664872026c665045100fe01f804d00f219b48cf809100de37e2048c5ff039a139203cc04d002e384c037c0eb0935013600f8f892126007c7c4801f007e005c864866d0482082c2888211034643543d183f4807f01d400f90bf06ea001c12084590099005e03a80d7002e00fc29e85f706e6012428580ff07aa04a2024c5f706e6158438f87570952131c3d689d112e6474c079403f802e01d40e1803e802f01d406b806f002e142c2b0871f07aa42c428587f3102a1ffc29e8c5d1a96495200bc06f00ea035c00f82410416459c00b909306ea11640248718802f0904105821106a2005c70f8f8921a901be03a801f048205d410582d90422018612887e4809b082c8b380498fd2021a01fce0b0eae126a017c24d1091007e03a801f01ae00bc01f80490172013413e8061052a09bc3e18313199501862878e9e809b143c7464049807e01d400f80d7005e02e405e8051000a01247458e9d04fa0a5401491d304563b7409889ba809300bc011803f00ea007c06b80b900a200140268e871d3209f414a802904de474c11587c5032a3b0201fc075003e035c017804900a2001407587a10f5a1f2c01f823123a609a2024c075003e035c017806f005e0124030406f81d602e405e8cc11f69019e115816c809301d400f80d7012601bc02440618046014400291d3009703ac3d687cb012e42da017c075003e035c0258067005e317403c862b0a1e3b82017c04b005e013600f804d0bee0dcc030404d8d5a013203cc50f1d9d013614b80eb057e1eb43e5827b178207048ab81d106360b94116877b0fad012e033802f00ea007c06b804d00f202441d080c9109e131c5da81e3009501e6033802f06f601d400f80d70282033421b85c31382213c28387ad099a04ec3a880290a1e08ac03c40cd80ea007c06b802f00ce01340a083730052) (ReplayFast.packedGroup 6 0x382c8748135225903e62fd808906f243b406d8087810e03e206dc20721e902260448379022903460a490088113041400d8089197e4352044c10f011219b465f919f01a242c2044c01b0112040c84990dd01b63fba044c0891d05043e1bc85fb021e32fc088c0870251043e00d810f022243542fd8c5d010e18b40a49112822318ac2098c5d182243742a08fee821f3a0c00985fb06f218b40b191991c710416015801b020a022486e41058056040e07f8c5c820317bc0f5407f8bf601fa017d0af0a1604ec3ff8863223600ba03bc06d00ed015602a807a8093012407ec39f23de0f8431d40fb9256257c0dc89468127028c05881490d8101fe336807f012611aa059ce691cf202cc74040f9a3a643ca07bd1d3201103be7e2886f201502be1bc80ae81db09d40d586b8807f08fc01f40e7843e0b9a01fc03f0415037606e8ae881a7474c85b4041823e214c02040cb840a010a060cb8501e22d82022c0450b5d021e09d911b020101262e7804880b308fc02c820a80f7188c16b803c80ef07d41f1826480db17ec0fa81dc807f083c10d82eb01d1007e2c5806c800b3aa403b803f003e40a40e28004803f08cc80a803f205e030403a9039003e030403b8357000220ac245852d00ea158406b80290456332c177813b0ea2010c0438023027e057403d83f70031021e12e9022803f030403a9039003218ac0608087003e08e2043c3750bee474c077401f80ea00841ba91d3010e410c6f2801f1ef1030682780892072071401f902e810b0a8c34840698c520a7a01fc07720822b7c01f808500d24082042c077208208cc0609014807f00fc04240c180021ffc0428075074200fc42786bb098e078c826404f8b9e113c02740b18e0e1a72042c085003100de01b87ba814319bc44e4085a09e18a48234077814202c404280e70cd60cac1bc866b0bea030406985df083a01da060c4b9072201da058c08500360de411980b1202203ec33585f50656006406c81e30182032c26384ef09be3ddc09b829502be03c411583208163021400d8233016203b444781e2816303b433680f70c5602c2076c0d90031031e12e903a810b0214050c01b205d021607682a701da021407680f906f2474c11980c7202203042fe837923a604ec88d80fd098e13bc0508066818f03b407c837923a6213c28984c704b2031a07ec341067e0a343058113038103e600c823301f203ee81d825d202103e631580f7a02603be12e904881db08cc073866b00320364195801d0a9203bc076901701d6060416a8bf71efa37a41468d4f0c4e1312076c0e7003219ac19580d9003a14b4077808101da08cc31482e3202607947bc84ef0466404c335832b01d60b545fb8de5051a0632077d0250c52407a076c3451f99039e826825d15bd037639980dc81cb000406e40cb8e0619b406584a481bb1fcc3ff863c810b19b4195901b010a18ac80f40d9822240f4314903681ab188c16b80ee81a300043f9805109ca0eec26d87b6812712ec2ae80f70512024a058c80d1142213c2e1840d0a5a131c1db80b1094d021621b80848197208c2c68218818319b419580c0818f10442078e48818300ac0fd80d681730a346634035814a002401a406b80d61882055c5510ef1025e171853f00021d5c093882b0f961d7c04b9236800b001481940978246031c0684085909e0aec65b4081817a157c00e407d8c961aaa027c4072386156c31d404981561a82019c2e3006500be1df802e806714fc0b8402f8102201a002c00500364102002c02f0092039c00d800503aa03ac3d087ad0f962f0401980c11f6a0a54027403380363d4c13e80e4800b06dc1f7800500360224019402f81ce000c00d8125005e006c59a840f21f5013e3d681bb0456025a024c01b009e0124001808921f1013e0248003003600640ce862d1ea9012603e83ef000a08ec8a7821715ee0a3412f820905b203b2019cded0006385a010c03306ea00147fc80490016013c1e885fb03520b0c2c58020809f0124002801b01b2168c84f404981aa001481c8005019601240c78f468093001484f402183d60082002c0d50009008621785df08fa043a002c049000a008465d862d0c5603e47b040498036008400c802f8c5a18ac87f4021803600142d183750e4a0214002802f00360082017c01b0b460dd4392801b00910086001835701bd001601080fb010a00140058105005e0dd4437804f0a760c7408e402f8336006c07e90ab017218b4017404f84c63e6a017c2631f2500160108cbb0c5a40940028f32804303ec042803302060dd4017800b0052001c11580b90042013c315800b02c63e6414b80dc809f05b40274103810a000c1ba80510e4a408207ec01b06ea1c9480e40fb8066035a042c0fb0466040c1ba801b0b461bb403e8121000e002c07e80851e46063c80b40fd81fa3912090c07d06ea006c2d18ccb000e0844005801b0dce041c44f87a303464052081c23300663f5a07dc23320b10216316853b082203ec5ac808481fb063c71640e780362a1a019c03301ab035407e40dd830a2e340d2403380660374591909e81bb006c01990e08197006c8704033819614f401983d109ee0eca065c03307a20ec459583b3032610d400d823320f2032c02480dc819718b431580ca81bb32dc2a091028067009401940cba0ee012487f40458f0a)))) (q (q (ReplayFast.packedGroup 6 0x18941f280ad0b2e12a403b90371c8e406c5398f0a800f002430d821d031607dc03185f30cda08cc0438003000a09040528007006a00a404180e1017d022e809862b2021021e064907081033abc3158eac80ff057c03f8af1156618d4837407f8c56418c842843702dd018e2b880630c3608740c581f7233e17d411984c100fe04241648081000600141ab824101f5020627e86f106ca25ea03fc287046600d400280030de2041c4aa403b8006003c002817505da09048b38aa30cd21c0c5c280c10ca6199421a82290316076c35184c70d2200ec1d5407780ee01fc0078003000a0094817407f801e01dc001862b00fe40fc12e818101d641247bc810d17ed01fe03b8003001e00143158aa3048205d48b3802905b20bb47e7853d230241243818b850182194c332843504520b4c8af407780ee18b40078267209d01de3168f6480db1c6c43e4069840a027416687b8809f114c045404da0ee18a483e4049848205d45628453014605f45844047801e419400786f120b2003c84090870afe41e2022c20f23aa470a020d087055e4192019c2671e3900ae0268650804f03543104023848e0cc4041401d81761202007c00f038a00aa007c01d00463cec00e8f5d003a00cc1108151041608ac10682d90e5e0a3414b800f008218a42f18f31004e3cca019c01d0336011424281eb0bf600cc7a2834f01be341a022c101044200740cd80331e9e07ac02885f91a0e082c7ab822b01ba15c46e84033844207ac2fd921104160b641158221001e0074020862b0bc63c9a011c01d1e760074011802b1eba17e42fd8051003a012c02280471c65008e00e8f3b005600740198e331e5e01247a880230096011c7ae404b80160ce2023c0471ba5012600e8f2f1c6600ac7ae80471ba6002c1538f650c52098c77a80bb0671011e39c8532808b38bc6e48f2b011e0194743403783de002c105820d10d20c1c0da4033803a004c0a6841d006e3d440228d031ec63bd40248031008e007c01940499c660544108814d081a374c08d80651d2100de7ae801300fe081c7b24033812602c402d803701f900c60fa827707c601dc1688622805f107404a80fc805700747a38cbf1eb9007600e802b03d60144054401d8056071400e8031005e39a403490d4805f00c4015814d02a210842068211101639a401783fd009500be0188e69003a437401780331fdd00be015802f003a1214027403180560ddc00e802f0bf200c4024830300da474c8868087216d01b6015801d005e00c4024806d044a0202036c01d005e00c401585f9090a0ddc2fa80e70cde00fc0f986a30c3e188c2858663076e1ffc67380aa809300ac1bb8e7f1cbe0c0c25785a91d0218a49018e82807746b4179403180560074242802f029a054420682110076033468180311ede01b46ef811b00ca3a9201dc02b06ee007424280b324063a0c02780971c8100c6015848502a20534210880b006100be01d801d005e43540248069810e424a024c02b029a0544210840d0422202c024804b819a3fba024d0d507fa01a2017c03b003a00ac024802f220a2d54858402f803a00ec024804b0142021c015830306ee42dc06983a701d6481c09d802f0f962e140f68df901da032c0e7800b035902860408087895e3c42040d0b900663f8a025c01d00760124015807d08de142c31487f321720b748854049805605342068151042203342fd830306ee012407b9005040e402a024c02b02a20534210880b1a060ff404c8049220a3ef47728047011e387a024c02b02a2004c0a6840d042203346818377040e03ba01dc01d005639a473d803b16aa397a01dce7f06063a046148c2d1cf60ddc2fd814d02a2103410880b123a618ec74185030c5212fc08e816702aa21944408291051e1b8c372863f099a195c32c401f82a2086c10f818b029a108400985fb021207c44d7803b070a012200ec01d003e43ec2fc802b06ee0064314910304ba0b2a018c3fd009d007e057868104ba44341039112803b007473c90c921ee43ec00f8d51214d007e87d802b029a0544210840d0422202c066900107fa081c881401d80560074336855d03f63474934801f0062127a00ec04b003a4354034c20721b90076015819b00d20074040825d2219020620b8bef04ba442200ec0810cd60524028801d0a5a02840439004814303942ea82e32215021e59784fb053d01a673d8e7f00d23a0a025c02b010e424c025801300fd021e01582a7009700ac04380a1017a012c01585fb029a05442068211019a097406840bd817a157c623823d01ce04e490391cb065204f432782d9045608143978151052e42da050c1490bf642c410390b8810f397c73f85fb002605ac0a6807f010e3a0c720862905c604640a48e80809f02840a8821f029a00fc02781f30d46102c31d40438086083203ecf7f18ca158c177807d005101260248064819b0334896407180ca002c03840898aa60dfa043c0bd0abe14e425040718ff62132015c02b011201c42f1909e80e301c4015c02b010e02248708e71213e12bc78890ec8113021c01580190c5643ec1a780df2161021e04490ed01b617ec1b98086811317ec1b98cbb0c56044407f402b80560404044801b033642fc038909f03d601440728b1c80570224876808901f2427c738801b217e105c06d802b1ff204cc5408bef0e92) (ReplayFast.packedGroup 5 0xb242f391c6804f41a431490628037008400382330056006c00b8005004208cc019401b804202241198023003601c4014802f20c6415c5e283b7077641fc2fc80af03ea009a017c00704660084015c629211100a600585fb005e0532011c0071bde18a46f94021801e005c002826716f2008c00780208047001c7b24021802e007e1338004802f008400b801f004600a40c08f76805300840ba8aa30422005c16c80608047005c551821102ea0b640108233000e40444a88576802f05d416c80210466001c3168077202e005c2bb401f954609048b38021004621841308229014a007a011c021003e05d4003824122ce0bc4011834d154602941144021800e02640ba824108a6459c02782f102f6014a00fc007003e18b43158e20803f001c70786291c11001e119802b000e007c90881750052083410f820f047e086c6f8800b03e200848e382cf04fd00860148054803f001c014807d0056007c01080510bf617e40fd80310dd637aa018c1c5008e002c174870304ae081411f81f1035a0b1403c4021803e071401483770d5a474c11b82b106ca13f42fa8df10da21b5401b81ef040a008412b91c70bfe00c416882cf09821bc45d48a2d17562d8c5d3851700ad007e56281c50052096c02a81eb054a37c4005801f006e07bc023802103ea04244d7405580a2012c6f840458da21b3c36380448083420c10a8e52806b010483c402b800e08dc0038049000e00a40e280051e3e27ac5c390648053003c03a40078052001c0079071001e0322014c007073a00a401081ae8053001c0f0914e80430ba42184007800e0084001800504822a8c03b80c1018d0086119800d811600cc31582671e31001e11980071be2001c00180771bc5001e003889d001a17dc4e8824f07c619a42c5802102ea083c106823506c601ec0fb818b0c3610bc04885df0cbe1872010c007113a19a41f1824f0bee003417482ed0da200843278665012203a40fb80550415008617780d7000e227436582ed05d20b64334866d07c615ac2fb82330482081411f800503ee000c061808102fe1b3427e836500fd001e11980070cd21c0c0148005000600ac01a804305b20ba411f80210d46417c05c8690806b001c01480050466000c01580810c56010c11a823305d2062c01086a320c6223c19f402b8052083c5c286650e06194c07882e905da03a401086a308b6135419f40298e0619a4551824102ea459c0148b8505da19940c582290d46021435e40078466001c83880c9000f001c2168003000a2a8c12081750422459c014802b05da08a406b835b0b1e029c3328199055a01ac041864f00a21b2436980f502a6)) (q (ReplayFast.packedGroup 4 0x1f1488d8b11163a467a005c009001e000c03b8005004a409c0ba82d9000e40cc01d903b052e134404f806d22ae1ffc81a87c5018a2d2404d400984660024003800f01b21a2c005822b04fa1c4a005c2330012003c06c868b0416083c1088bc68013038c83a862920dd001e0048077000e08cc071800984660024838800f002e001400480eb00e50026119800b0042001c011801f009a002400e80288013001c010800b019e213400481eb004d002600380210016008c00480cf109a2a8400f804d096a006c0af802b0446447c8b3830b0456017c09d808d192900ae00380210016033c426801f009a12d43a08221004f00141338026803f00840058023003e15c40f540299f1a18a47c3401f80521214024801e8053001c01080279e3a18a4791401b9fb618a47ea400b8466006c0108049005e002c01980048017008411980230016001c0e28027003600a40a8814d0422103401586291caa3c8c83e80cd05063f6c1f58f8c8057394483b8f1d019a0a0c7ea83eb1f0d00a6010801b0466001c01181c5004e00a421a84cb0092110402d802b00620c3c1424031888209dc018803700a2012a018c21f0b2a0162015c3b7001607c401c40298016071420391c30b0a10cc2e8847908fa11ec11786510c9a0fac073803f02f207c48ff803d059e) (q (ReplayFast.packedGroup 3 0x6c0f981b305a21ed4205812b016e470a00dc151043e17ec0168045029a1ad420e91e704ae065c03491d4802f0024001800d000e0e8401a80410cd2227408b90808017000c00380150015003e0018009000e071400782d51e2d003e0088003001e001c0e2800905aa4182008c003046e0032007cee9000500361198009211218a4841400b80ca222c10e8423002202d402e4009800e01bc0078003000e0054032800480070024005800d0006021a006c39d04764634107818b05b2078407981c6801708cc0068003801206dc007800300ee002c00b828d052a0a5c033810b2075005e001800f000a05d416c800704e6) (ReplayFast.packedGroup 2 0x3208cc0038003002a01940068009000601f400081c520c900060088009001e001482a800f001a0024001800101d60abc59e87cb20b6131c1a0828d04e60b640214005801a000c0058017000a004c0a885fb029a086c10f84210316)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33083 : (runProg 6 (evenMask 217) (s33083,get4 s33083 0) p33083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 44] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h25 h50 h51 h57 h58 h67 h69 h74 h85 h89 h115 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s33083 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z3652,(R (R Z7471 u58 58) u122 122),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨Z1040,Z4953,Z1040,Z1040⟩,⟨(R Z1897 u5 5),Z6030,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2645,(R (R Z6853 u58 58) u122 122),Z2645,Z2645⟩⟩,⟨⟨Z346,Z3858,(R (R Z7620 u58 58) u122 122),Z346⟩,⟨(R (R Z1354 u74 74) u89 89),Z5142,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2074 112),(R Z6203 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3028,(R (R Z7034 u58 58) u122 122),Z3028,Z3028⟩⟩,⟨⟨Z574,Z4163,(R (R Z7830 u58 58) u122 122),Z574⟩,⟨(R u32 Z1533 32),Z5342,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2241,(R (R Z6392 u58 58) u122 122),Z2241,Z2241⟩,⟨(R Z3236 u55 55),(R Z7196 u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z772,Z4671,Z772,Z772⟩,⟨(R (R Z1736 u2 2) u50 50),Z5742,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2364 48),(R (R Z6642 u58 58) u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3445,Z7323,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3697,(R (R Z7528 u58 58) u122 122),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1127 85),Z5014,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1955,Z6078,Z1955,Z1955⟩,⟨(R Z2677 u115 115),(R Z6877 u118 118),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z378,Z3877,Z7746,Z378⟩,⟨Z1395,Z5186,Z1395,Z1395⟩,⟨Z2131,Z6240,Z2131,Z2131⟩,⟨Z3086,(R (R Z7065 u58 58) u122 122),Z3086,Z3086⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4259,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),Z5405,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2279 112),(R (R Z6440 u58 58) u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3319,(R Z7225 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4758,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1765,Z5815,Z1765,Z1765⟩,⟨(R u48 Z2406 48),(R Z6686 u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3495,(R (R Z7367 u58 58) u122 122),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z261,Z3739,(R (R Z7549 u58 58) u122 122),Z261⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5060,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u119 Z2006 119),Z6114,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2759 u50 50),(R (R Z6943 u58 58) u122 122),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z471,Z4019,Z7774,Z471⟩,⟨(R u32 Z1431 32),Z5240,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6290,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3125,Z7135,Z3125,Z3125⟩⟩,⟨⟨Z671,Z4375,Z671,Z671⟩,⟨(R u32 Z1627 32),Z5561,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2315,(R (R Z6558 u58 58) u122 122),Z2315,Z2315⟩,⟨Z3351,(R Z7265 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4848,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1834,Z5871,Z1834,Z1834⟩,⟨(R u48 Z2457 48),Z6746,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3542,(R Z7391 u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3794,Z7598,(R Z295 u69 69)⟩,⟨(R u96 Z1241 96),Z5089,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2038 48),Z6166,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2866,Z7001,Z2866,Z2866⟩⟩,⟨⟨Z539,Z4083,(R (R Z7800 u58 58) u122 122),Z539⟩,⟨Z1482,Z5266,Z1482,Z1482⟩,⟨Z2219,Z6342,Z2219,Z2219⟩,⟨Z3158,(R Z7158 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z736,Z4511,Z736,Z736⟩,⟨(R u96 Z1655 96),Z5679,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2340,Z6596,Z2340,Z2340⟩,⟨Z3397,(R (R Z7286 u74 74) u118 118),Z3397,Z3397⟩⟩,⟨⟨Z1017,Z4913,Z1017,Z1017⟩,⟨Z1859,Z5978,Z1859,Z1859⟩,⟨(R u112 Z2482 112),Z6791,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3617,(R Z7448 u118 118),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3660,(R (R Z7486 u58 58) u122 122),(R u65 Z62 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4970,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6038,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6858 u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z350 u69 69),Z3862,(R (R Z7631 u58 58) u122 122),(R Z350 u69 69)⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5146,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6211 u74 74),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3038,(R Z7045 u74 74),Z3038,Z3038⟩⟩,⟨⟨Z599,Z4183,(R (R Z7840 u58 58) u122 122),Z599⟩,⟨(R u96 Z1547 96),Z5353,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2248 48),Z6410,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3260,(R Z7206 u74 74),Z3260,Z3260⟩⟩,⟨⟨Z777,Z4720,Z777,Z777⟩,⟨Z1751,Z5746,Z1751,Z1751⟩,⟨(R u112 Z2378 112),Z6652,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3452,(R (R Z7329 u58 58) u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z182,Z3704,Z7532,Z182⟩,⟨(R Z1147 u118 118),Z5030,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1968,(R (R Z6089 u58 58) u122 122),Z1968,Z1968⟩,⟨(R u49 Z2686 49),Z6894,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z386,Z3881,Z7752,Z386⟩,⟨Z1406,Z5197,Z1406,Z1406⟩,⟨Z2136,Z6260,Z2136,Z2136⟩,⟨Z3103,(R (R Z7092 u58 58) u122 122),Z3103,Z3103⟩⟩,⟨⟨Z647,Z4283,Z647,Z647⟩,⟨(R u32 Z1581 32),Z5436,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2286 112),Z6448,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3323,(R Z7250 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z923,Z4773,Z923,Z923⟩,⟨(R (R Z1789 u3 3) u51 51),Z5840,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2411 48),Z6712,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3501,Z7371,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3760,(R Z7559 u118 118),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1206 32),Z5065,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2014,Z6130,Z2014,Z2014⟩,⟨(R u119 Z2823 119),(R Z6954 u118 118),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4035,(R (R Z7779 u58 58) u122 122),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),Z5250,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2191,Z6298,Z2191,Z2191⟩,⟨Z3135,(R (R Z7142 u58 58) u122 122),Z3135,Z3135⟩⟩,⟨⟨Z693,Z4399,Z693,Z693⟩,⟨(R u32 Z1642 32),Z5603,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2326,Z6570,Z2326,Z2326⟩,⟨Z3372,(R Z7270 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4863,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1844,(R Z5934 u118 118),Z1844,Z1844⟩,⟨(R u48 Z2466 48),(R Z6754 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3559,Z7402,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z299,Z3817,Z7604,Z299⟩,⟨(R u96 Z1247 96),Z5105,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2045 48),(R Z6176 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2930 113),(R (R Z7006 u58 58) u122 122),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z548,Z4103,(R (R Z7805 u58 58) u122 122),Z548⟩,⟨(R u85 Z1501 85),Z5284,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2226,Z6350,Z2226,Z2226⟩,⟨(R Z3181 u58 58),(R (R Z7171 u58 58) u122 122),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z740,Z4559,Z740,Z740⟩,⟨Z1659,Z5699,Z1659,Z1659⟩,⟨Z2344,Z6602,Z2344,Z2344⟩,⟨Z3418,Z7297,Z3418,Z3418⟩⟩,⟨⟨Z1023,Z4924,Z1023,Z1023⟩,⟨Z1866,Z6002,Z1866,Z1866⟩,⟨(R u112 Z2487 112),Z6805,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3632,Z7454,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3666,Z7493,(R u65 Z68 65)⟩,⟨Z1095,Z4985,Z1095,Z1095⟩,⟨Z1931,Z6048,Z1931,Z1931⟩,⟨Z2669,(R Z6864 u118 118),Z2669,Z2669⟩⟩,⟨⟨Z356,Z3868,(R Z7736 u118 118),Z356⟩,⟨(R u25 Z1371 25),Z5164,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2113,(R (R (R Z6222 u58 58) u74 74) u122 122),Z2113,Z2113⟩,⟨(R Z3047 u115 115),(R (R (R Z7050 u58 58) u74 74) u122 122),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z616,Z4207,(R Z7848 u118 118),Z616⟩,⟨(R u96 Z1557 96),Z5359,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2255 48),Z6418,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7212 u58 58) u74 74) u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4735,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1755,Z5764,Z1755,Z1755⟩,⟨(R u112 Z2388 112),(R (R Z6664 u58 58) u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3458,Z7354,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z186,Z3712,Z7538,Z186⟩,⟨(R u85 Z1175 85),Z5047,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1975 u118 118),Z6094,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2737,(R Z6909 u74 74),Z2737,Z2737⟩⟩,⟨⟨Z401,Z3886,(R (R (R Z7760 u58 58) u118 118) u122 122),Z401⟩,⟨(R Z1410 u89 89),Z5213,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2154,Z6270,Z2154,Z2154⟩,⟨Z3108,(R (R Z7104 u58 58) u122 122),Z3108,Z3108⟩⟩,⟨⟨Z657,Z4319,Z657,Z657⟩,⟨(R u96 Z1601 96),Z5480,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2305,Z6537,Z2305,Z2305⟩,⟨Z3327,(R Z7255 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R Z932 u81 81),Z4779,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5855,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2431 112),Z6733,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3510,Z7376,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z287,Z3764,Z7588,Z287⟩,⟨(R u32 Z1218 32),Z5070,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2018,Z6138,Z2018,Z2018⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z6966 u118 118),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z518,Z4051,Z7785,Z518⟩,⟨(R u96 Z1452 96),Z5258,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2203,Z6316,Z2203,Z2203⟩,⟨Z3144,(R Z7147 u118 118),Z3144,Z3144⟩⟩,⟨⟨Z706,Z4431,Z706,Z706⟩,⟨(R u96 Z1647 96),Z5652,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2330,Z6580,Z2330,Z2330⟩,⟨Z3384,(R (R (R Z7275 u58 58) u74 74) u122 122),Z3384,Z3384⟩⟩,⟨⟨Z990,Z4903,Z990,Z990⟩,⟨Z1848,Z5958,Z1848,Z1848⟩,⟨(R u112 Z2474 112),(R (R Z6759 u74 74) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3566,Z7410,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z310,Z3829,(R (R Z7609 u58 58) u122 122),Z310⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5122,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2058 112),(R Z6184 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2999,(R (R Z7013 u58 58) u122 122),Z2999,Z2999⟩⟩,⟨⟨(R Z559 u67 67),Z4119,(R Z7811 u118 118),(R Z559 u67 67)⟩,⟨(R Z1515 u89 89),Z5301,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2232,Z6366,Z2232,Z2232⟩,⟨(R Z3207 u122 122),(R Z7180 u74 74),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z746,Z4583,Z746,Z746⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5705,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2349 48),(R (R Z6620 u58 58) u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3427,Z7305,Z3427,Z3427⟩⟩,⟨⟨Z1029,Z4929,Z1029,Z1029⟩,⟨Z1873,(R Z6010 u118 118),Z1873,Z1873⟩,⟨(R u113 Z2509 113),(R (R Z6815 u58 58) u122 122),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3639,Z7460,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3680,Z7522,Z159⟩,⟨Z1121,Z5001,Z1121,Z1121⟩,⟨Z1944,Z6066,Z1944,Z1944⟩,⟨Z2673,(R Z6869 u118 118),Z2673,Z2673⟩⟩,⟨⟨Z366,Z3873,Z7741,Z366⟩,⟨(R u25 Z1376 25),Z5182,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2121,(R Z6228 u74 74),Z2121,Z2121⟩,⟨Z3052,Z7058,Z3052,Z3052⟩⟩,⟨⟨Z622,Z4231,Z622,Z622⟩,⟨(R u32 Z1573 32),Z5376,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2269 112),Z6428,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7219 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4746,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1760,Z5785,Z1760,Z1760⟩,⟨(R u48 Z2402 48),(R (R (R Z6678 u58 58) u118 118) u122 122),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3488,Z7360,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3721,(R (R Z7543 u58 58) u122 122),(R Z190 u67 67)⟩,⟨(R u85 Z1186 85),Z5056,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z1998 u55 55),(R Z6104 u74 74),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2749,(R (R Z6929 u58 58) u122 122),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z443 65),Z3987,(R (R Z7767 u58 58) u122 122),(R u65 Z443 65)⟩,⟨(R u32 Z1424 32),Z5224,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2164,(R (R Z6282 u58 58) u122 122),Z2164,Z2164⟩,⟨Z3115,Z7130,Z3115,Z3115⟩⟩,⟨⟨(R Z666 u69 69),Z4343,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1605 96),Z5524,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2311,Z6544,Z2311,Z2311⟩,⟨Z3335,(R (R Z7260 u74 74) u118 118),Z3335,Z3335⟩⟩,⟨⟨Z941,Z4814,Z941,Z941⟩,⟨Z1819,Z5862,Z1819,Z1819⟩,⟨(R u112 Z2435 112),Z6741,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3527,(R (R Z7385 u58 58) u122 122),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z291,Z3771,(R (R Z7594 u58 58) u122 122),Z291⟩,⟨(R u96 Z1232 96),Z5076,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2022 119),(R Z6150 u118 118),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2853,Z6993,Z2853,Z2853⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4067,(R Z7790 u118 118),(R (R Z533 u3 3) u9 9)⟩,⟨Z1466,Z5262,Z1466,Z1466⟩,⟨Z2211,Z6328,Z2211,Z2211⟩,⟨(R Z3153 u117 117),(R Z7153 u118 118),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z721,Z4463,Z721,Z721⟩,⟨(R u96 Z1651 96),Z5661,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2335,(R (R Z6590 u58 58) u122 122),Z2335,Z2335⟩,⟨Z3392,(R (R (R Z7280 u58 58) u74 74) u122 122),Z3392,Z3392⟩⟩,⟨⟨Z999,Z4908,Z999,Z999⟩,⟨Z1854,Z5970,Z1854,Z1854⟩,⟨(R u112 Z2478 112),Z6780,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3613,Z7421,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3852,(R (R Z7615 u58 58) u122 122),(R (R Z323 u3 3) u5 5)⟩,⟨(R u25 Z1310 25),Z5135,(R u25 Z1310 25),(R u25 Z1310 25)⟩,⟨(R u112 Z2067 112),(R Z6199 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3018,(R (R Z7019 u58 58) u122 122),Z3018,Z3018⟩⟩,⟨⟨(R Z564 u67 67),Z4139,Z7822,(R Z564 u67 67)⟩,⟨(R u32 Z1522 32),Z5306,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2237,Z6378,Z2237,Z2237⟩,⟨Z3223,(R Z7187 u74 74),Z3223,Z3223⟩⟩,⟨⟨Z761,Z4639,Z761,Z761⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5720,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2359 48),Z6626,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3436,(R Z7315 u118 118),Z3436,Z3436⟩⟩,⟨⟨Z1036,Z4940,Z1036,Z1036⟩,⟨Z1892,Z6022,Z1892,Z1892⟩,⟨(R u113 Z2552 113),(R (R Z6845 u58 58) u122 122),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3645,(R (R Z7465 u58 58) u122 122),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R (R Z7476 u58 58) u122 122),(R u65 Z21 65)⟩,⟨Z1041,Z4957,Z1041,Z1041⟩,⟨Z1899,Z6032,Z1899,Z1899⟩,⟨Z2646,Z6855,Z2646,Z2646⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3859,(R (R (R Z7624 u58 58) u118 118) u122 122),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1355 u89 89) u122 122),Z5143,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u112 Z2076 112),(R Z6206 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3031,(R (R Z7035 u58 58) u122 122),Z3031,Z3031⟩⟩,⟨⟨Z588,Z4167,(R (R Z7831 u58 58) u122 122),Z588⟩,⟨(R u32 Z1534 32),Z5343,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2242,Z6396,Z2242,Z2242⟩,⟨(R u119 Z3248 119),(R (R (R Z7199 u58 58) u74 74) u122 122),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z773,Z4679,Z773,Z773⟩,⟨(R (R Z1737 u2 2) u50 50),Z5743,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2375 112),(R (R Z6643 u58 58) u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3446,Z7324,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3699,Z7529,(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1129 85),Z5016,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1957,Z6080,Z1957,Z1957⟩,⟨(R Z2678 u115 115),(R (R Z6881 u58 58) u122 122),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z379,Z3878,Z7747,Z379⟩,⟨Z1396,Z5189,Z1396,Z1396⟩,⟨Z2133,Z6242,Z2133,Z2133⟩,⟨Z3087,Z7072,Z3087,Z3087⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4263,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),Z5414,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2280 112),Z6442,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3320,(R Z7226 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4763,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1770,Z5816,Z1770,Z1770⟩,⟨(R u48 Z2407 48),(R (R Z6702 u58 58) u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3496,Z7368,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z262,Z3756,(R Z7552 u118 118),Z262⟩,⟨Z1191,Z5062,Z1191,Z1191⟩,⟨Z2007,Z6115,Z2007,Z2007⟩,⟨(R Z2760 u50 50),Z6944,(R Z2760 u50 50),(R Z2760 u50 50)⟩⟩,⟨⟨Z472,Z4023,Z7775,Z472⟩,⟨(R u32 Z1432 32),Z5241,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6292,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R Z3130 u57 57),Z7137,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z676,Z4391,Z676,Z676⟩,⟨(R u32 Z1628 32),Z5592,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2316,(R (R Z6560 u58 58) u122 122),Z2316,Z2316⟩,⟨Z3352,(R Z7266 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z967,Z4854,Z967,Z967⟩,⟨Z1839,Z5872,Z1839,Z1839⟩,⟨(R u48 Z2458 48),(R Z6748 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3553,(R (R Z7395 u58 58) u122 122),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3800,(R Z7600 u118 118),(R Z296 u69 69)⟩,⟨(R u96 Z1242 96),Z5095,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2039 48),(R Z6170 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2872 119),Z7002,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z541,Z4087,Z7801,Z541⟩,⟨(R u25 Z1485 25),Z5267,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2223,Z6344,Z2223,Z2223⟩,⟨Z3166,(R (R Z7160 u58 58) u122 122),Z3166,Z3166⟩⟩,⟨⟨Z737,Z4512,Z737,Z737⟩,⟨(R u96 Z1656 96),Z5687,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2341,Z6597,Z2341,Z2341⟩,⟨Z3399,(R (R (R Z7290 u58 58) u74 74) u122 122),Z3399,Z3399⟩⟩,⟨⟨Z1018,Z4915,Z1018,Z1018⟩,⟨Z1860,Z5990,Z1860,Z1860⟩,⟨(R u112 Z2483 112),Z6798,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3618,(R (R Z7450 u58 58) u122 122),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3661,(R (R Z7487 u58 58) u122 122),(R u65 Z64 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4974,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6040,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2665,(R (R Z6860 u58 58) u122 122),Z2665,Z2665⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3863,Z7733,(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1359 u74 74) u122 122),Z5147,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6212 u74 74),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3041,(R Z7046 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z600,Z4187,(R (R Z7841 u58 58) u122 122),Z600⟩,⟨(R u96 Z1548 96),Z5354,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2249 48),Z6412,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3264,(R Z7207 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4732,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1752,Z5749,Z1752,Z1752⟩,⟨(R u112 Z2385 112),(R Z6654 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3454,Z7330,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z183,Z3706,Z7533,Z183⟩,⟨Z1148,Z5031,Z1148,Z1148⟩,⟨(R Z1971 u118 118),(R (R Z6090 u58 58) u122 122),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u49 Z2687 49),(R Z6896 u118 118),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z391,Z3883,Z7753,Z391⟩,⟨(R Z1407 u89 89),Z5202,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2138,Z6262,Z2138,Z2138⟩,⟨(R Z3104 u122 122),Z7093,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z650,Z4288,Z650,Z650⟩,⟨(R u32 Z1582 32),Z5453,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2287 112),Z6533,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3324,(R Z7251 u74 74),Z3324,Z3324⟩⟩,⟨⟨Z927,Z4774,Z927,Z927⟩,⟨(R (R Z1791 u3 3) u51 51),Z5842,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2428 112),Z6723,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3503,(R Z7372 u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3761,(R Z7560 u118 118),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),Z5067,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2015 119),Z6134,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2833 119),(R (R Z6956 u58 58) u122 122),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4039,Z7780,(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),Z5253,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2193,Z6300,Z2193,Z2193⟩,⟨Z3138,Z7143,Z3138,Z3138⟩⟩,⟨⟨Z694,Z4403,Z694,Z694⟩,⟨(R u96 Z1644 96),Z5624,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2327,Z6571,Z2327,Z2327⟩,⟨Z3375,(R Z7271 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4875,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1845,(R (R Z5942 u58 58) u122 122),Z1845,Z1845⟩,⟨(R u48 Z2471 48),(R Z6755 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3560,Z7403,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z300,Z3823,Z7605,Z300⟩,⟨(R u25 Z1255 25),Z5110,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u48 Z2047 48),(R Z6178 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2933 113),Z7008,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z550,Z4107,Z7806,Z550⟩,⟨(R u85 Z1506 85),Z5286,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2229,Z6352,Z2229,Z2229⟩,⟨Z3182,(R Z7174 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z741,Z4567,Z741,Z741⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5700,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2345,Z6605,Z2345,Z2345⟩,⟨Z3420,Z7299,Z3420,Z3420⟩⟩,⟨⟨Z1024,Z4926,Z1024,Z1024⟩,⟨Z1869,Z6004,Z1869,Z1869⟩,⟨(R u49 Z2500 49),Z6808,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3633,Z7455,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3668,(R Z7496 u118 118),(R u65 Z71 65)⟩,⟨Z1111,Z4986,Z1111,Z1111⟩,⟨Z1934,Z6050,Z1934,Z1934⟩,⟨Z2670,(R (R Z6866 u58 58) u122 122),Z2670,Z2670⟩⟩,⟨⟨Z359,Z3870,(R (R Z7738 u58 58) u122 122),Z359⟩,⟨(R u25 Z1373 25),Z5173,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨Z2115,(R (R (R Z6223 u58 58) u74 74) u122 122),Z2115,Z2115⟩,⟨(R Z3049 u115 115),(R Z7051 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z617 u74 74),Z4211,(R (R Z7852 u58 58) u122 122),(R Z617 u74 74)⟩,⟨(R u96 Z1559 96),Z5360,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2259 48),Z6422,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7213 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4741,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1756,Z5770,Z1756,Z1756⟩,⟨(R u112 Z2389 112),Z6668,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3460,Z7355,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z187,Z3715,Z7539,Z187⟩,⟨(R u85 Z1177 85),Z5048,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1976 u118 118),Z6098,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2738,(R (R (R Z6914 u58 58) u74 74) u122 122),Z2738,Z2738⟩⟩,⟨⟨Z403,Z3975,(R Z7761 u118 118),Z403⟩,⟨(R Z1412 u89 89),Z5216,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2157 u58 58),Z6272,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3109,Z7106,Z3109,Z3109⟩⟩,⟨⟨Z660,Z4327,Z660,Z660⟩,⟨(R u96 Z1602 96),Z5505,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2307,Z6538,Z2307,Z2307⟩,⟨Z3328,(R Z7256 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R Z933 u81 81),Z4786,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5856,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2432 112),Z6738,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3512,(R Z7378 u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z288,Z3765,Z7589,Z288⟩,⟨(R u32 Z1219 32),Z5071,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2019 119),Z6139,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z6968 u58 58) u122 122),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z519,Z4055,Z7786,Z519⟩,⟨(R u96 Z1456 96),Z5259,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2204,Z6318,Z2204,Z2204⟩,⟨Z3147,(R (R Z7149 u58 58) u122 122),Z3147,Z3147⟩⟩,⟨⟨(R Z718 u74 74),Z4435,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1648 96),Z5657,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2332,(R Z6582 u118 118),Z2332,Z2332⟩,⟨Z3385,(R Z7276 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z991,Z4904,Z991,Z991⟩,⟨Z1851,(R Z5962 u74 74),Z1851,Z1851⟩,⟨(R u112 Z2475 112),(R (R (R Z6761 u58 58) u74 74) u122 122),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3579,Z7415,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z320,Z3830,Z7610,Z320⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5126,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2061 112),(R Z6194 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3005,Z7014,Z3005,Z3005⟩⟩,⟨⟨(R Z560 u67 67),Z4123,(R (R Z7815 u58 58) u122 122),(R Z560 u67 67)⟩,⟨Z1519,Z5303,Z1519,Z1519⟩,⟨Z2233,Z6370,Z2233,Z2233⟩,⟨(R Z3208 u118 118),(R Z7182 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z747,Z4619,Z747,Z747⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5706,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2350 48),Z6622,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3428,Z7306,Z3428,Z3428⟩⟩,⟨⟨Z1030,Z4931,Z1030,Z1030⟩,⟨Z1874,(R Z6012 u118 118),Z1874,Z1874⟩,⟨(R u113 Z2518 113),Z6817,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3641,Z7461,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3683,Z7523,Z160⟩,⟨(R u85 Z1122 85),Z5002,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1946,Z6070,Z1946,Z1946⟩,⟨Z2674,(R (R Z6871 u58 58) u122 122),Z2674,Z2674⟩⟩,⟨⟨Z372,Z3874,Z7742,Z372⟩,⟨Z1380,Z5183,Z1380,Z1380⟩,⟨Z2122,(R Z6230 u74 74),Z2122,Z2122⟩,⟨(R Z3075 u58 58),Z7060,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z628,Z4239,Z628,Z628⟩,⟨(R u32 Z1574 32),Z5381,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2273 112),(R Z6430 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7221 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z883,Z4751,Z883,Z883⟩,⟨Z1761,Z5787,Z1761,Z1761⟩,⟨(R u48 Z2403 48),(R (R (R Z6680 u58 58) u118 118) u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3489,Z7361,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3724,Z7544,(R Z191 u67 67)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5057,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R Z2000 u55 55),Z6106,(R Z2000 u55 55),(R Z2000 u55 55)⟩,⟨Z2750,Z6930,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),Z3995,Z7769,(R u65 Z447 65)⟩,⟨(R u32 Z1425 32),Z5230,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2167,(R (R Z6284 u58 58) u122 122),Z2167,Z2167⟩,⟨Z3119,Z7131,Z3119,Z3119⟩⟩,⟨⟨(R Z668 u69 69),Z4347,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1606 96),Z5537,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2312,Z6546,Z2312,Z2312⟩,⟨Z3337,(R (R (R Z7262 u58 58) u74 74) u122 122),Z3337,Z3337⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4821,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1821,Z5865,Z1821,Z1821⟩,⟨(R u112 Z2436 112),Z6742,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3528,Z7386,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z292,Z3773,Z7595,Z292⟩,⟨(R u96 Z1235 96),Z5077,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2025,(R (R Z6158 u58 58) u122 122),Z2025,Z2025⟩,⟨(R Z2862 u55 55),Z6994,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4071,(R (R Z7794 u58 58) u122 122),(R (R Z534 u3 3) u9 9)⟩,⟨(R u25 Z1472 25),Z5263,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨Z2212,(R Z6330 u118 118),Z2212,Z2212⟩,⟨(R Z3155 u117 117),(R (R Z7155 u58 58) u122 122),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z723 u74 74),Z4467,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1652 96),Z5668,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2336,(R (R Z6591 u58 58) u122 122),Z2336,Z2336⟩,⟨Z3393,(R Z7281 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z1001,Z4910,Z1001,Z1001⟩,⟨Z1856,Z5972,Z1856,Z1856⟩,⟨(R u112 Z2479 112),Z6784,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3614,Z7422,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3854,Z7616,(R (R Z326 u3 3) u5 5)⟩,⟨(R u25 Z1312 25),Z5137,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u112 Z2070 112),(R Z6200 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7024 u58 58) u122 122),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4147,(R (R (R Z7824 u58 58) u118 118) u122 122),Z565⟩,⟨(R u32 Z1523 32),Z5309,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2238,(R Z6382 u118 118),Z2238,Z2238⟩,⟨(R Z3233 u55 55),(R Z7188 u74 74),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z767,Z4652,Z767,Z767⟩,⟨Z1712,Z5727,Z1712,Z1712⟩,⟨(R u48 Z2360 48),Z6632,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3437,(R (R Z7317 u58 58) u122 122),Z3437,Z3437⟩⟩,⟨⟨Z1037,Z4942,Z1037,Z1037⟩,⟨(R Z1893 u5 5),Z6024,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u113 Z2558 113),Z6848,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3647,Z7466,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3656,(R (R (R Z7480 u58 58) u118 118) u122 122),(R u65 Z32 65)⟩,⟨(R u85 Z1070 85),Z4959,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1919 u69 69),(R Z6034 u74 74),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2647,Z6856,Z2647,Z2647⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3860,(R Z7625 u118 118),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5144,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨Z2083,(R Z6209 u74 74),Z2083,Z2083⟩,⟨Z3032,(R Z7037 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z590,Z4171,(R (R (R Z7834 u58 58) u118 118) u122 122),Z590⟩,⟨(R u32 Z1535 32),Z5345,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2243 48),Z6398,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u119 Z3252 119),(R Z7201 u74 74),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z774,Z4687,Z774,Z774⟩,⟨Z1749,Z5744,Z1749,Z1749⟩,⟨(R u112 Z2376 112),(R (R Z6644 u58 58) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3447,Z7325,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z180,Z3701,Z7530,Z180⟩,⟨Z1133,Z5019,Z1133,Z1133⟩,⟨Z1959,(R Z6082 u118 118),Z1959,Z1959⟩,⟨(R Z2679 u115 115),Z6892,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z380,Z3879,(R Z7749 u118 118),Z380⟩,⟨Z1404,Z5192,Z1404,Z1404⟩,⟨Z2134,Z6244,Z2134,Z2134⟩,⟨(R Z3099 u122 122),(R (R Z7079 u58 58) u122 122),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4267,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1579 32),Z5416,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2281 112),Z6444,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3321,(R Z7248 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z920,Z4768,Z920,Z920⟩,⟨(R Z1787 u3 3),Z5834,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2409 48),(R (R Z6704 u58 58) u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3498,Z7369,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z263,Z3758,(R (R Z7554 u58 58) u122 122),Z263⟩,⟨(R u119 Z1193 119),Z5063,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2009 119),Z6118,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2821 119),Z6946,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z475,Z4027,Z7776,Z475⟩,⟨(R u96 Z1440 96),Z5242,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6294,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R Z3131 u57 57),Z7138,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z680,Z4395,Z680,Z680⟩,⟨(R u32 Z1629 32),Z5594,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2317,Z6564,Z2317,Z2317⟩,⟨Z3353,(R (R Z7267 u74 74) u118 118),Z3353,Z3353⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4861,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1840,Z5883,Z1840,Z1840⟩,⟨(R u48 Z2462 48),(R Z6750 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3555,(R (R Z7396 u58 58) u122 122),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3810,(R (R Z7602 u58 58) u122 122),(R Z297 u69 69)⟩,⟨(R u96 Z1244 96),Z5097,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2041 48),(R Z6172 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2873 119),Z7003,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z542,Z4091,Z7802,Z542⟩,⟨(R Z1490 u21 21),Z5272,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2224,Z6346,Z2224,Z2224⟩,⟨Z3167,(R (R (R Z7164 u58 58) u118 118) u122 122),Z3167,Z3167⟩⟩,⟨⟨Z738,Z4527,Z738,Z738⟩,⟨(R u96 Z1657 96),Z5692,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2342,Z6598,Z2342,Z2342⟩,⟨Z3412,(R (R (R Z7291 u58 58) u74 74) u122 122),Z3412,Z3412⟩⟩,⟨⟨Z1019,Z4916,Z1019,Z1019⟩,⟨Z1864,Z5994,Z1864,Z1864⟩,⟨(R u112 Z2484 112),(R Z6801 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3619,Z7451,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3663,Z7491,(R u65 Z65 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4979,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1924,Z6042,Z1924,Z1924⟩,⟨Z2666,Z6861,Z2666,Z2666⟩⟩,⟨⟨Z353,Z3864,Z7734,Z353⟩,⟨Z1360,Z5152,Z1360,Z1360⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6214 u74 74) u118 118),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3044,(R Z7047 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R Z613 u74 74),Z4191,(R (R (R Z7846 u58 58) u118 118) u122 122),(R Z613 u74 74)⟩,⟨(R u96 Z1549 96),Z5355,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2253 48),Z6414,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7209 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4733,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1753,Z5752,Z1753,Z1753⟩,⟨(R u112 Z2386 112),(R Z6656 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3455,Z7331,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z184,Z3708,(R Z7534 u118 118),Z184⟩,⟨(R (R Z1172 u21 21) u55 55),Z5036,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z1973 u118 118),(R (R Z6091 u58 58) u122 122),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u49 Z2698 49),(R Z6904 u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z392,Z3884,(R Z7754 u118 118),Z392⟩,⟨(R Z1408 u89 89),Z5203,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2141,Z6266,Z2141,Z2141⟩,⟨Z3105,Z7099,Z3105,Z3105⟩⟩,⟨⟨Z651,Z4299,Z651,Z651⟩,⟨(R u96 Z1599 96),Z5459,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,Z6534,Z2295,Z2295⟩,⟨Z3325,(R (R Z7252 u74 74) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R Z930 u81 81),Z4775,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1796,Z5849,Z1796,Z1796⟩,⟨(R u112 Z2429 112),(R Z6731 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3505,(R (R Z7374 u58 58) u122 122),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3762,(R (R Z7564 u58 58) u122 122),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z5068,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2016,Z6136,Z2016,Z2016⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z6962,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4043,(R Z7782 u118 118),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5255,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2200,Z6310,Z2200,Z2200⟩,⟨Z3141,Z7145,Z3141,Z3141⟩⟩,⟨⟨Z695,Z4419,Z695,Z695⟩,⟨(R u96 Z1645 96),Z5638,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2328,Z6574,Z2328,Z2328⟩,⟨Z3378,(R Z7272 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4878,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1846,Z5954,Z1846,Z1846⟩,⟨(R u112 Z2472 112),(R Z6756 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3561,(R Z7406 u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z308,Z3827,Z7606,Z308⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5117,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u48 Z2048 48),(R Z6180 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2936 113),Z7009,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z551,Z4111,(R (R (R Z7809 u58 58) u118 118) u122 122),Z551⟩,⟨(R u85 Z1507 85),Z5287,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2230,Z6362,Z2230,Z2230⟩,⟨(R Z3184 u58 58),(R Z7178 u74 74),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z742,Z4575,Z742,Z742⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5702,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2346,(R (R Z6617 u58 58) u122 122),Z2346,Z2346⟩,⟨Z3422,(R Z7302 u118 118),Z3422,Z3422⟩⟩,⟨⟨Z1025,Z4927,Z1025,Z1025⟩,⟨Z1870,Z6006,Z1870,Z1870⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6811,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3635,(R Z7456 u118 118),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3670,(R (R Z7498 u58 58) u122 122),Z141⟩,⟨Z1114,Z4987,Z1114,Z1114⟩,⟨Z1936,Z6052,Z1936,Z1936⟩,⟨Z2671,Z6867,Z2671,Z2671⟩⟩,⟨⟨Z360,Z3871,Z7739,Z360⟩,⟨(R u25 Z1374 25),Z5178,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2116,(R (R (R Z6224 u58 58) u74 74) u122 122),Z2116,Z2116⟩,⟨(R Z3050 u115 115),(R Z7052 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z618,Z4215,Z618,Z618⟩,⟨(R u96 Z1560 96),Z5362,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2260 48),Z6424,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7214 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4742,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1757,Z5775,Z1757,Z1757⟩,⟨(R u112 Z2390 112),Z6670,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3462,(R Z7357 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3716,Z7540,(R Z188 u67 67)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5050,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1977,Z6100,Z1977,Z1977⟩,⟨Z2743,(R Z6916 u74 74),Z2743,Z2743⟩⟩,⟨⟨Z404,Z3979,(R Z7762 u118 118),Z404⟩,⟨(R u32 Z1419 32),Z5217,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2159 u58 58),(R Z6274 u118 118),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3113,Z7128,Z3113,Z3113⟩⟩,⟨⟨Z663,Z4331,Z663,Z663⟩,⟨(R u96 Z1603 96),Z5508,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2308,Z6539,Z2308,Z2308⟩,⟨Z3331,(R Z7257 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R Z934 u81 81),Z4787,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5857,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2433 112),Z6739,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3514,(R (R Z7380 u58 58) u122 122),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z289,Z3767,Z7590,Z289⟩,⟨(R u32 Z1221 32),Z5072,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2020 119),Z6142,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2840,Z6970,Z2840,Z2840⟩⟩,⟨⟨Z522,Z4059,(R (R (R Z7788 u58 58) u118 118) u122 122),Z522⟩,⟨(R u96 Z1457 96),Z5260,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2205,Z6322,Z2205,Z2205⟩,⟨Z3150,Z7150,Z3150,Z3150⟩⟩,⟨⟨(R Z719 u74 74),Z4444,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1649 96),Z5658,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2333,(R Z6584 u118 118),Z2333,Z2333⟩,⟨Z3386,(R Z7277 u74 74),Z3386,Z3386⟩⟩,⟨⟨Z992,Z4905,Z992,Z992⟩,⟨Z1852,(R Z5964 u74 74),Z1852,Z1852⟩,⟨(R u112 Z2476 112),(R Z6762 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3589,(R Z7418 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3831,Z7611,(R (R Z321 u3 3) u5 5)⟩,⟨Z1307,Z5127,Z1307,Z1307⟩,⟨(R u112 Z2064 112),(R Z6197 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3006,Z7015,Z3006,Z3006⟩⟩,⟨⟨(R Z562 u67 67),Z4131,(R (R Z7816 u58 58) u122 122),(R Z562 u67 67)⟩,⟨(R u32 Z1520 32),Z5304,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2235,Z6374,Z2235,Z2235⟩,⟨(R (R Z3210 u118 118) u122 122),(R (R (R Z7185 u58 58) u74 74) u122 122),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨Z748,Z4627,Z748,Z748⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5707,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2351 48),Z6623,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3433,Z7310,Z3433,Z3433⟩⟩,⟨⟨Z1031,Z4932,Z1031,Z1031⟩,⟨Z1879,(R (R Z6018 u58 58) u122 122),Z1879,Z1879⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z6839,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,⟨Z3642,Z7462,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3684,Z7524,Z161⟩,⟨(R u85 Z1124 85),Z5007,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1951,Z6074,Z1951,Z1951⟩,⟨(R Z2675 u115 115),Z6872,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z375,Z3875,(R Z7743 u118 118),Z375⟩,⟨Z1385,Z5184,Z1385,Z1385⟩,⟨Z2125,Z6234,Z2125,Z2125⟩,⟨Z3077,Z7061,Z3077,Z3077⟩⟩,⟨⟨Z634,Z4243,Z634,Z634⟩,⟨(R u32 Z1575 32),Z5389,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2274 112),(R Z6432 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3317,(R (R Z7222 u74 74) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4755,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1762,Z5788,Z1762,Z1762⟩,⟨(R u48 Z2404 48),(R Z6682 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3491,Z7362,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3735,Z7545,(R Z192 u67 67)⟩,⟨(R u85 Z1188 85),Z5058,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2002 u55 55),Z6110,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2754,Z6933,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z450 65),Z4011,Z7770,(R u65 Z450 65)⟩,⟨(R u32 Z1426 32),Z5235,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2184 u74 74),Z6286,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3120,(R Z7132 u118 118),Z3120,Z3120⟩⟩,⟨⟨(R Z669 u69 69),Z4359,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1607 96),Z5540,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2313,(R Z6551 u118 118),Z2313,Z2313⟩,⟨Z3339,(R Z7263 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4828,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1822,Z5868,Z1822,Z1822⟩,⟨(R u112 Z2437 112),(R Z6743 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3531,(R (R (R Z7389 u58 58) u118 118) u122 122),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z293,Z3774,Z7596,Z293⟩,⟨(R u96 Z1236 96),Z5078,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2030,(R (R Z6160 u58 58) u122 122),Z2030,Z2030⟩,⟨(R Z2864 u55 55),(R Z6996 u118 118),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4075,(R (R Z7795 u58 58) u122 122),(R (R Z536 u3 3) u9 9)⟩,⟨Z1476,Z5264,Z1476,Z1476⟩,⟨Z2217,(R (R Z6338 u58 58) u122 122),Z2217,Z2217⟩,⟨(R Z3156 u117 117),Z7156,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z724,Z4483,Z724,Z724⟩,⟨(R u96 Z1653 96),Z5669,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2338,(R (R Z6592 u58 58) u122 122),Z2338,Z2338⟩,⟨Z3394,(R (R (R (R Z7284 u58 58) u74 74) u118 118) u122 122),Z3394,Z3394⟩⟩,⟨⟨Z1005,Z4911,Z1005,Z1005⟩,⟨Z1857,Z5974,Z1857,Z1857⟩,⟨(R u112 Z2480 112),Z6787,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3615,Z7444,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z334,Z3855,Z7617,Z334⟩,⟨(R u25 Z1315 25),Z5138,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u112 Z2071 112),(R Z6201 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7025,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z567,Z4151,(R Z7825 u118 118),Z567⟩,⟨(R u32 Z1531 32),Z5312,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2239,(R Z6384 u118 118),Z2239,Z2239⟩,⟨Z3234,(R Z7192 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z768,Z4655,Z768,Z768⟩,⟨Z1723,Z5738,Z1723,Z1723⟩,⟨(R u48 Z2361 48),(R Z6634 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3439,Z7319,Z3439,Z3439⟩⟩,⟨⟨Z1038,Z4946,Z1038,Z1038⟩,⟨(R Z1894 u5 5),Z6026,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R (R Z2574 u118 118) u122 122),Z6850,(R (R Z2574 u118 118) u122 122),(R (R Z2574 u118 118) u122 122)⟩,⟨Z3649,Z7467,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3658,(R Z7481 u118 118),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4969,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6036 u74 74),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2648,Z6857,Z2648,Z2648⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3861,(R (R Z7630 u58 58) u122 122),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5145,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨Z2084,(R Z6210 u74 74),Z2084,Z2084⟩,⟨Z3035,(R Z7043 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z591,Z4179,(R Z7835 u118 118),Z591⟩,⟨(R u96 Z1546 96),Z5350,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2247 48),Z6400,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u119 Z3254 119),(R Z7202 u74 74),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z775,Z4711,Z775,Z775⟩,⟨Z1750,Z5745,Z1750,Z1750⟩,⟨(R u112 Z2377 112),Z6648,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3451,(R Z7327 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z181,Z3703,Z7531,Z181⟩,⟨Z1138,Z5028,Z1138,Z1138⟩,⟨Z1963,(R Z6084 u118 118),Z1963,Z1963⟩,⟨Z2680,Z6893,Z2680,Z2680⟩⟩,⟨⟨Z385,Z3880,(R (R Z7751 u58 58) u122 122),Z385⟩,⟨Z1405,Z5196,Z1405,Z1405⟩,⟨Z2135,Z6254,Z2135,Z2135⟩,⟨(R Z3101 u122 122),Z7082,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z645,Z4275,Z645,Z645⟩,⟨(R u32 Z1580 32),Z5417,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2285 112),Z6446,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3322,(R Z7249 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z922,Z4772,Z922,Z922⟩,⟨(R (R Z1788 u3 3) u51 51),Z5838,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2410 48),(R (R Z6708 u58 58) u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3500,Z7370,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z267,Z3759,(R (R (R Z7558 u58 58) u118 118) u122 122),Z267⟩,⟨(R u119 Z1194 119),Z5064,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2010,Z6120,Z2010,Z2010⟩,⟨(R u119 Z2822 119),Z6951,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z478,Z4031,(R Z7777 u118 118),Z478⟩,⟨(R u96 Z1444 96),Z5247,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z6296,Z2189,Z2189⟩,⟨Z3132,(R Z7140 u118 118),Z3132,Z3132⟩⟩,⟨⟨Z690,Z4396,Z690,Z690⟩,⟨(R u32 Z1636 32),Z5597,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2319,Z6566,Z2319,Z2319⟩,⟨Z3359,(R (R (R Z7269 u58 58) u74 74) u122 122),Z3359,Z3359⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4862,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1843,(R Z5887 u74 74),Z1843,Z1843⟩,⟨(R u48 Z2465 48),(R Z6751 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3557,Z7398,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3813,Z7603,(R Z298 u69 69)⟩,⟨(R u96 Z1245 96),Z5104,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2044 48),(R Z6174 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2892 u118 118),(R Z7004 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z545,Z4099,(R Z7803 u118 118),Z545⟩,⟨(R u85 Z1500 85),Z5280,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2225,Z6348,Z2225,Z2225⟩,⟨(R Z3180 u58 58),(R (R Z7170 u58 58) u122 122),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z739,Z4531,Z739,Z739⟩,⟨(R u96 Z1658 96),Z5693,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2343,Z6600,Z2343,Z2343⟩,⟨Z3417,Z7294,Z3417,Z3417⟩⟩,⟨⟨Z1021,Z4921,Z1021,Z1021⟩,⟨Z1865,Z5998,Z1865,Z1865⟩,⟨(R u112 Z2485 112),(R (R Z6803 u58 58) u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3620,Z7453,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3665,Z7492,(R u65 Z67 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4981,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1930,Z6046,Z1930,Z1930⟩,⟨Z2668,Z6862,Z2668,Z2668⟩⟩,⟨⟨Z354,Z3866,Z7735,Z354⟩,⟨(R u25 Z1362 25),Z5160,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2110,(R (R Z6216 u74 74) u118 118),Z2110,Z2110⟩,⟨(R Z3046 u115 115),(R (R Z7048 u74 74) u118 118),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z614 u74 74),Z4199,(R (R (R Z7847 u58 58) u118 118) u122 122),(R Z614 u74 74)⟩,⟨(R u96 Z1556 96),Z5357,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2254 48),Z6416,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7210 u74 74) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4734,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1754,Z5760,Z1754,Z1754⟩,⟨(R u112 Z2387 112),(R (R Z6662 u58 58) u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3456,Z7353,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z185,Z3710,(R (R Z7536 u58 58) u122 122),Z185⟩,⟨(R Z1173 u55 55),Z5042,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1974 u118 118),(R (R Z6092 u58 58) u122 122),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2736,(R Z6907 u74 74),Z2736,Z2736⟩⟩,⟨⟨Z400,Z3885,(R (R Z7756 u58 58) u122 122),Z400⟩,⟨(R Z1409 u89 89),Z5211,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2145,Z6268,Z2145,Z2145⟩,⟨Z3107,(R Z7102 u118 118),Z3107,Z3107⟩⟩,⟨⟨Z656,Z4303,Z656,Z656⟩,⟨(R u96 Z1600 96),Z5466,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2304,Z6535,Z2304,Z2304⟩,⟨Z3326,(R (R (R Z7254 u58 58) u74 74) u122 122),Z3326,Z3326⟩⟩,⟨⟨(R Z931 u81 81),Z4778,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1812 u115 115),Z5852,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2430 112),Z6732,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3506,Z7375,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z285,Z3763,(R (R Z7565 u58 58) u122 122),Z285⟩,⟨(R u32 Z1216 32),Z5069,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2017 119),Z6137,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6963,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z512,Z4047,(R (R Z7784 u58 58) u122 122),Z512⟩,⟨(R u96 Z1451 96),Z5257,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2202,Z6314,Z2202,Z2202⟩,⟨Z3143,Z7146,Z3143,Z3143⟩⟩,⟨⟨Z697,Z4427,Z697,Z697⟩,⟨(R u96 Z1646 96),Z5649,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2329,Z6576,Z2329,Z2329⟩,⟨Z3380,(R (R Z7273 u74 74) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z989,Z4900,Z989,Z989⟩,⟨Z1847,Z5956,Z1847,Z1847⟩,⟨(R u112 Z2473 112),(R Z6758 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3564,(R (R Z7408 u58 58) u122 122),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z309,Z3828,(R Z7607 u118 118),Z309⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5120,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2050 48),(R Z6182 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2942 u89 89) u122 122),Z7010,(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩⟩,⟨⟨Z554,Z4115,(R Z7810 u118 118),Z554⟩,⟨(R u85 Z1512 85),Z5298,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2231,Z6365,Z2231,Z2231⟩,⟨(R (R Z3205 u118 118) u122 122),(R Z7179 u74 74),(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨Z743,Z4579,Z743,Z743⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5704,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2347,(R (R Z6618 u58 58) u122 122),Z2347,Z2347⟩,⟨Z3424,(R (R Z7304 u58 58) u122 122),Z3424,Z3424⟩⟩,⟨⟨Z1027,Z4928,Z1027,Z1027⟩,⟨Z1871,Z6008,Z1871,Z1871⟩,⟨(R u113 Z2508 113),(R Z6813 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3637,(R (R Z7458 u58 58) u122 122),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3672,Z7500,Z158⟩,⟨(R Z1119 u21 21),Z4992,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1943,Z6062,Z1943,Z1943⟩,⟨Z2672,Z6868,Z2672,Z2672⟩⟩,⟨⟨Z365,Z3872,Z7740,Z365⟩,⟨(R u25 Z1375 25),Z5181,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2119,(R Z6226 u74 74),Z2119,Z2119⟩,⟨(R Z3051 u115 115),Z7054,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z621,Z4223,Z621,Z621⟩,⟨(R u96 Z1561 96),Z5368,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2261 48),Z6426,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7218 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4745,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1759,Z5776,Z1759,Z1759⟩,⟨Z2399,Z6672,Z2399,Z2399⟩,⟨Z3463,(R (R Z7359 u58 58) u122 122),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3719,(R Z7541 u118 118),(R Z189 u67 67)⟩,⟨(R u85 Z1185 85),Z5053,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1990,(R Z6102 u74 74),Z1990,Z1990⟩,⟨Z2748,Z6924,Z2748,Z2748⟩⟩,⟨⟨Z405,Z3983,(R (R Z7766 u58 58) u122 122),Z405⟩,⟨(R u32 Z1420 32),Z5223,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2162 u58 58),(R Z6276 u118 118),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3114,Z7129,Z3114,Z3114⟩⟩,⟨⟨(R Z665 u69 69),Z4339,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1604 96),Z5511,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2310,Z6542,Z2310,Z2310⟩,⟨Z3333,(R Z7259 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z936,Z4789,Z936,Z936⟩,⟨Z1818,Z5859,Z1818,Z1818⟩,⟨(R u112 Z2434 112),Z6740,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3515,Z7382,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z290,Z3769,(R Z7592 u118 118),Z290⟩,⟨(R u96 Z1229 96),Z5075,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2021,Z6146,Z2021,Z2021⟩,⟨Z2852,Z6992,Z2852,Z2852⟩⟩,⟨⟨Z531,Z4063,(R Z7789 u118 118),Z531⟩,⟨(R u96 Z1458 96),Z5261,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2209,Z6324,Z2209,Z2209⟩,⟨(R Z3152 u117 117),Z7152,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z720 u74 74),Z4455,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1650 96),Z5660,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2334,(R (R Z6589 u58 58) u122 122),Z2334,Z2334⟩,⟨Z3390,(R (R Z7278 u74 74) u118 118),Z3390,Z3390⟩⟩,⟨⟨Z993,Z4906,Z993,Z993⟩,⟨Z1853,Z5966,Z1853,Z1853⟩,⟨(R u112 Z2477 112),Z6766,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3594,(R (R Z7420 u58 58) u122 122),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3832,(R Z7613 u118 118),(R (R Z322 u3 3) u5 5)⟩,⟨(R u25 Z1309 25),Z5133,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R u112 Z2065 112),(R Z6198 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3009,(R Z7017 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R Z563 u67 67),Z4135,(R (R Z7820 u58 58) u122 122),(R Z563 u67 67)⟩,⟨(R u32 Z1521 32),Z5305,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2236,Z6376,Z2236,Z2236⟩,⟨Z3211,(R Z7186 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z749,Z4635,Z749,Z749⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5712,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2352 48),Z6624,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3434,Z7312,Z3434,Z3434⟩⟩,⟨⟨Z1035,Z4939,Z1035,Z1035⟩,⟨Z1885,(R (R Z6020 u58 58) u122 122),Z1885,Z1885⟩,⟨(R u113 Z2551 113),Z6840,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3644,(R Z7463 u118 118),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3688,(R Z7526 u118 118),(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1126 85),Z5013,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1954,Z6076,Z1954,Z1954⟩,⟨(R Z2676 u115 115),(R (R (R Z6875 u58 58) u118 118) u122 122),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z377,Z3876,(R (R Z7745 u58 58) u122 122),Z377⟩,⟨Z1394,Z5185,Z1394,Z1394⟩,⟨Z2130,Z6238,Z2130,Z2130⟩,⟨(R Z3078 u58 58),Z7062,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4255,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),Z5404,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2275 112),(R (R Z6438 u58 58) u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3318,(R (R (R Z7224 u58 58) u74 74) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4757,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1763,Z5813,Z1763,Z1763⟩,⟨(R u48 Z2405 48),(R Z6684 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3493,(R Z7365 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z247,Z3737,(R Z7547 u118 118),Z247⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5059,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2004,Z6113,Z2004,Z2004⟩,⟨(R Z2757 u50 50),Z6938,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4015,(R (R Z7773 u58 58) u122 122),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1430 32),Z5237,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2185 u74 74) u122 122),Z6288,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3121,(R (R Z7134 u58 58) u122 122),Z3121,Z3121⟩⟩,⟨⟨(R Z670 u69 69),Z4371,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1608 96),Z5541,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2314,(R Z6552 u118 118),Z2314,Z2314⟩,⟨Z3341,(R Z7264 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4839,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z5870,Z1828,Z1828⟩,⟨(R u48 Z2456 48),(R (R Z6745 u58 58) u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3540,(R Z7390 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3793,Z7597,(R Z294 u69 69)⟩,⟨(R u96 Z1238 96),Z5083,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2035 48),Z6162,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2865 u55 55),(R (R Z6998 u58 58) u122 122),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4079,Z7797,(R (R Z538 u3 3) u9 9)⟩,⟨(R u25 Z1478 25),Z5265,(R u25 Z1478 25),(R u25 Z1478 25)⟩,⟨Z2218,(R (R Z6340 u58 58) u122 122),Z2218,Z2218⟩,⟨(R Z3157 u117 117),Z7157,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z735,Z4488,Z735,Z735⟩,⟨(R u96 Z1654 96),Z5671,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2339,Z6594,Z2339,Z2339⟩,⟨Z3395,(R (R Z7285 u74 74) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z1015,Z4912,Z1015,Z1015⟩,⟨Z1858,Z5976,Z1858,Z1858⟩,⟨(R u112 Z2481 112),(R (R Z6790 u58 58) u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3616,Z7445,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z336,Z3856,(R Z7618 u118 118),Z336⟩,⟨(R Z1333 u58 58),Z5140,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2073 112),(R Z6202 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3026,(R (R (R Z7028 u58 58) u118 118) u122 122),Z3026,Z3026⟩⟩,⟨⟨Z573,Z4159,(R Z7826 u118 118),Z573⟩,⟨(R u32 Z1532 32),Z5340,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2240,(R (R Z6390 u58 58) u122 122),Z2240,Z2240⟩,⟨(R Z3235 u55 55),(R Z7193 u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z771,Z4667,Z771,Z771⟩,⟨(R (R Z1735 u2 2) u50 50),Z5741,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2363 48),(R Z6636 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3443,Z7322,Z3443,Z3443⟩⟩,⟨⟨Z1039,Z4947,Z1039,Z1039⟩,⟨(R Z1896 u5 5),Z6028,(R Z1896 u5 5),(R Z1896 u5 5)⟩,⟨Z2628,(R Z6851 u118 118),Z2628,Z2628⟩,⟨Z3651,(R Z7469 u118 118),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33083 ok33083)
