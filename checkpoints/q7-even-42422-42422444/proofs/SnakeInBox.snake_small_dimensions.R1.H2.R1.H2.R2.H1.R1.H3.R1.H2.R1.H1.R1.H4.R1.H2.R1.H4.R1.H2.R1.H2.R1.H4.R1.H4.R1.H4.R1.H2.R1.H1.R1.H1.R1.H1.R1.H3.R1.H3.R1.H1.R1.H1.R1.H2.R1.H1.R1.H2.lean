import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s23246 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 1080973872671359048) (lf 1204363) (lf 1204363)) (node (lf 16174686353) (lf 891795194289332246) (lf 16174686353) (lf 16174686353)) (node (lf 1761493) (lf 129753513033766) (lf 1761493) (lf 1761493)) (lf 3293511)) (node (node (lf 113811198713999) (lf 6862900447727854010392) (lf 113811198713999) (lf 113811198713999)) (node (lf 34638576115755) (lf 747672308289945608) (lf 34638576115755) (lf 34638576115755)) (node (lf 136355549880520) (lf 7748515307749944885286) (lf 136355549880520) (lf 136355549880520)) (lf 3187075)) (node (node (lf 1270064576834289691) (lf 7379481342685233922078) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 5167980613) (lf 882783596853755918) (lf 5167980613) (lf 5167980613)) (lf 69827109511255) (lf 981874339165716504)) (node (node (lf 10920940896786848227336) (lf 963864886713696300) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 129756131049612) (lf 84672461881366) (lf 129756131049612) (lf 129756131049612)) (lf 3408145) (lf 1134999476013858856))) (node (node (node (lf 40133852274697) (lf 963886879429279828) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339772796951) (lf 14093918290) (lf 31339772796951) (lf 31339772796951)) (node (lf 50033349713947) (lf 15570108466) (lf 50033349713947) (lf 50033349713947)) (lf 3162451)) (node (node (lf 96766755192972) (lf 7822230218754297856024) (lf 96766755192972) (lf 96766755192972)) (node (lf 8389107757) (lf 639588114242846732) (lf 8389107757) (lf 8389107757)) (node (lf 139104396091597) (lf 9076743931454231822374) (lf 139104396091597) (lf 139104396091597)) (lf 734172510832263184)) (node (node (lf 8043618172539944263826) (lf 810740300359565352) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 113263121064130) (lf 747680004065902612) (lf 113263121064130) (lf 113263121064130)) (lf 66528440295481) (lf 927831143905607708)) (node (node (lf 1342130966965354539) (lf 8043744285419708792884) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 5436465225) (lf 7453232285785140805654) (lf 5436465225) (lf 5436465225)) (lf 3391773) (lf 810743601377476654))) (node (node (node (lf 13624369291) (lf 5756068777307456864272) (lf 13624369291) (lf 13624369291)) (node (lf 855785096552431766) (lf 1098993765584617505) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6376087639) (lf 135253218738246) (lf 6376087639) (lf 6376087639)) (lf 3490145)) (node (node (lf 47830836387863) (lf 6198817663272125448220) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341883) (lf 84671790792716) (lf 8523341883) (lf 8523341883)) (node (lf 13577380161132188794928) (lf 945864778902454322) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 918823943845543952)) (node (node (lf 17044242358287) (lf 954855488435683368) (lf 17044242358287) (lf 17044242358287)) (node (lf 15638012103) (lf 15570108436) (lf 15638012103) (lf 15638012103)) (lf 16913416378) (lf 918841536971112478)) (node (node (lf 34637770743847) (lf 9150548930943806783542) (lf 34637770743847) (lf 34637770743847)) (node (lf 1744981) (lf 7305793441184017317910) (lf 1744981) (lf 1744981)) (lf 3244331) (lf 954862087988478004))) (node (node (node (lf 918828892453707914) (lf 6862900443329807499280) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639513) (lf 82472499068936) (lf 8120639513) (lf 8120639513)) (node (lf 1990851) (lf 91262820892710) (lf 1990851) (lf 1990851)) (lf 3457393)) (node (node (lf 1253401) (lf 7822194192156302082076) (lf 1253401) (lf 1253401)) (node (lf 466977) (lf 134149814779916) (lf 466977) (lf 466977)) (lf 66528305913909) (lf 783715955561054232)) (node (node (lf 270353) (lf 7527109346167288709164) (lf 270353) (lf 270353)) (node (lf 927853687049044106) (lf 134148203560980) (lf 927853687049044106) (lf 927853687049044106)) (lf 1056895) (lf 878300894658461736)) (node (node (lf 7583703087) (lf 693631310643806220) (lf 7583703087) (lf 7583703087)) (node (lf 65427317907539) (lf 111061009776666) (lf 65427317907539) (lf 65427317907539)) (lf 3359035) (lf 981884785264377910)))) (node (node (node (node (lf 1597587) (lf 109962102554696) (lf 1597587) (lf 1597587)) (node (lf 168229171806259) (lf 11140382753) (lf 168229171806259) (lf 168229171806259)) (node (lf 1745097) (lf 13153894442) (lf 1745097) (lf 1745097)) (lf 3539273)) (node (node (lf 783713206245908618) (lf 8043492068447412797464) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11584834534455803985946) (lf 9002758780282980319240) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 7315742795) (lf 7453376409769309945894) (lf 7315742795) (lf 7315742795)) (lf 3416479)) (node (node (lf 120407194837147) (lf 7379535385880762466334) (lf 120407194837147) (lf 120407194837147)) (node (lf 954875284611965122) (lf 9529802766) (lf 954875284611965122) (lf 954875284611965122)) (lf 1684415537923154006) (lf 89620399243288)) (node (node (lf 128105521160359) (lf 7896026217641687826484) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523139599) (lf 107762206408726) (lf 44535523139599) (lf 44535523139599)) (lf 3211543) (lf 878300894926897196))) (node (node (node (lf 110511187435657) (lf 1080980471888609364) (lf 110511187435657) (lf 110511187435657)) (node (lf 65425170161715) (lf 16375513121) (lf 65425170161715) (lf 65425170161715)) (node (lf 14698504347) (lf 108864805060676) (lf 14698504347) (lf 14698504347)) (lf 3293523)) (node (node (lf 14161207443) (lf 7822239225953552613400) (lf 14161207443) (lf 14161207443)) (node (lf 12685107357) (lf 76968632680460) (lf 12685107357) (lf 12685107357)) (node (lf 138554573168844) (lf 108856349179946) (lf 138554573168844) (lf 138554573168844)) (lf 756694357259911184)) (node (node (lf 15944730714125) (lf 7379535391378320605224) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453701) (lf 945838390622994452) (lf 44535120453701) (lf 44535120453701)) (lf 16712130805) (lf 1116982328255512604)) (node (node (lf 59927477723179) (lf 7527109351664846848054) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583965201) (lf 82466727870486) (lf 7583965201) (lf 7583965201)) (lf 3490079) (lf 918829992434565166))) (node (node (node (lf 42333143965709) (lf 6420151563962208682000) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651826838) (lf 630578717978099720) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523604055) (lf 134153975529546) (lf 8523604055) (lf 8523604055)) (lf 3195235)) (node (node (lf 1252047977422454807) (lf 7379409283991684235292) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228243487) (lf 8559982881516640485388) (lf 4228243487) (lf 4228243487)) (node (lf 16175177905) (lf 9076897070334237114436) (lf 16175177905) (lf 16175177905)) (lf 954870333050617872)) (node (node (lf 86441664369572614550765582) (lf 6862999537914772619308) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 13490495625) (lf 91262283989012) (lf 13490495625) (lf 13490495625)) (lf 2072701) (lf 963859941058854942)) (node (node (lf 97318524477583) (lf 900822188511789114) (lf 97318524477583) (lf 97318524477583)) (node (lf 46734814781461) (lf 9076680872263355498518) (lf 46734814781461) (lf 46734814781461)) (lf 3506477) (lf 1116991674574110772))) (node (node (node (lf 43432789811215) (lf 7895918111459421437968) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622839) (lf 91268592222216) (lf 16711622839) (lf 16711622839)) (node (lf 1908841) (lf 945847186716180518) (lf 1908841) (lf 1908841)) (lf 3178869)) (node (node (lf 10330428900450345582600) (lf 7822338307344378200092) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564857) (lf 7748380185467472363532) (lf 1564857) (lf 1564857)) (lf 1675405039931916340) (lf 819744752580083736)) (node (node (lf 161631296618535) (lf 7896107278036934131756) (lf 161631296618535) (lf 161631296618535)) (node (lf 59928820162635) (lf 115454224252948) (lf 59928820162635) (lf 59928820162635)) (lf 3219847) (lf 878304193193394216)) (node (node (lf 3288670225) (lf 9530515470) (lf 3288670225) (lf 3288670225)) (node (lf 65427317907527) (lf 134150754304026) (lf 65427317907527) (lf 65427317907527)) (lf 3375425) (lf 954865386523361338)))) (node (node (node (node (lf 565257) (lf 954875284275494988) (lf 565257) (lf 565257)) (node (lf 11363464596172608782356) (lf 409633) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1646745) (lf 15570108458) (lf 1646745) (lf 1646745)) (lf 3293515)) (node (node (lf 927837191354310794) (lf 6641602569237720039448) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1548349) (lf 1044909887320375304) (lf 1548349) (lf 1548349)) (node (lf 68727060930637) (lf 7748542329347709157414) (lf 68727060930637) (lf 68727060930637)) (lf 3359103)) (node (node (lf 120407060603019) (lf 7896161313535881281566) (lf 120407060603019) (lf 120407060603019)) (node (lf 1630279) (lf 111060204470286) (lf 1630279) (lf 1630279)) (lf 136905775538359) (lf 756694358065217564)) (node (node (lf 1044936280432255142) (lf 837768495193604148) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 52232104501263) (lf 127553416003606) (lf 52232104501263) (lf 52232104501263)) (lf 3408153) (lf 918828892922937388))) (node (node (node (lf 109961364504713) (lf 116561319805012) (lf 109961364504713) (lf 109961364504713)) (node (lf 65425170161703) (lf 1062940778772611105) (lf 65425170161703) (lf 65425170161703)) (node (lf 8389369947) (lf 129755526299716) (lf 8389369947) (lf 8389369947)) (lf 3424597)) (node (node (lf 46731190542357) (lf 7896044216647034552344) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091061) (lf 945832893064839180) (lf 16980091061) (lf 16980091061)) (node (lf 16174932143) (lf 1098986069003108394) (lf 16174932143) (lf 16174932143)) (lf 783715955024183312)) (node (node (lf 85837127663781805736280076) (lf 900812292907139112) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259986953) (lf 747682203089190932) (lf 57729259986953) (lf 57729259986953)) (lf 136905641238713) (lf 783715955963707422)) (node (node (lf 130304812884109) (lf 7822320307239519846454) (lf 130304812884109) (lf 130304812884109)) (node (lf 185823505580115) (lf 1107967979624415254) (lf 185823505580115) (lf 185823505580115)) (lf 3309863) (lf 1116988376039227438))) (node (node (node (lf 95117487743115) (lf 6420169578360718196752) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825655849) (lf 78074452492296) (lf 3825655849) (lf 3825655849)) (node (lf 8523603999) (lf 134154512400466) (lf 8523603999) (lf 8523603999)) (lf 3342691)) (node (node (lf 100615985504407) (lf 7895918118056491204636) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325103) (lf 9395585036) (lf 12819325103) (lf 12819325103)) (lf 2007283) (lf 734172511369134104)) (node (node (lf 855771350710796430) (lf 7896017206044386557996) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1663051) (lf 909818389160312852) (lf 1663051) (lf 1663051)) (lf 16980549869) (lf 1116982328389730334)) (node (node (lf 12819226791) (lf 8043744288718243676218) (lf 12819226791) (lf 12819226791)) (node (lf 12544308438262509879316) (lf 9076743922658138800150) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3522863) (lf 837769597188259894))) (node (node (node (lf 1216014782356914191) (lf 6420169582758764707864) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416524441) (lf 108860778528776) (lf 12416524441) (lf 12416524441)) (node (lf 66527500509225) (lf 1107976775717437478) (lf 66527500509225) (lf 66527500509225)) (lf 3252619)) (node (node (lf 12416393353) (lf 9298113862040845713436) (lf 12416393353) (lf 12416393353)) (node (lf 1515697) (lf 945832893065019404) (lf 1515697) (lf 1515697)) (lf 139104933028021) (lf 900809545872900120)) (node (node (lf 95668787273890) (lf 7896125292435443646508) (lf 95668787273890) (lf 95668787273890)) (node (lf 59928551710733) (lf 1044942872669356052) (lf 59928551710733) (lf 59928551710733)) (lf 3449251) (lf 918841537642201128)) (node (node (lf 11879702697) (lf 1044913185855119374) (lf 11879702697) (lf 11879702697)) (node (lf 14430134471) (lf 8707610884998695272474) (lf 14430134471) (lf 14430134471)) (lf 3506497) (lf 918844286085726280)))) (node (node (node (node (lf 1170973287853948936) (lf 112161125810252) (lf 1170973287853948936) (lf 1170973287853948936)) (node (lf 134153036562613) (lf 13288128545) (lf 134153036562613) (lf 134153036562613)) (node (lf 51133398278219) (lf 13153894450) (lf 51133398278219) (lf 51133398278219)) (lf 3490125)) (node (node (lf 97316511015053) (lf 6715425574329711493144) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094074925) (lf 9076707886164538376200) (lf 4094074925) (lf 4094074925)) (node (lf 13429788193594314408012) (lf 9076707902657212792870) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3506559)) (node (node (lf 102815008776331) (lf 7379508369780556333096) (lf 102815008776331) (lf 102815008776331)) (node (lf 179226167279687) (lf 134149948997646) (lf 179226167279687) (lf 179226167279687)) (lf 1117028513516011702) (lf 819744752848519196)) (node (node (lf 1044936280432255112) (lf 918833288486420532) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 13893197967) (lf 747680004334469142) (lf 13893197967) (lf 13893197967)) (lf 3244315) (lf 1080958479508570156))) (node (node (node (lf 10403029131) (lf 119859854688346) (lf 10403029131) (lf 10403029131)) (node (lf 105015642742935) (lf 945863679390810145) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820701) (lf 115462009143366) (lf 6241820701) (lf 6241820701)) (lf 3375457)) (node (node (lf 46732801187861) (lf 8043681219631762702360) (lf 46732801187861) (lf 46732801187861)) (node (lf 9298010295745849426076) (lf 82472767504396) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1687726) (lf 891820483057057842) (lf 1687726) (lf 1687726)) (lf 837759150552727568)) (node (node (lf 12617752730) (lf 8043699242826365239336) (lf 12617752730) (lf 12617752730)) (node (lf 12101532530700077006856) (lf 13153894420) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 16980533467) (lf 837759151492251678)) (node (node (lf 129754989961356) (lf 918834387998048310) (lf 129754989961356) (lf 129754989961356)) (node (lf 8043744303020015894674) (lf 945838390623223830) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3424553) (lf 900818892459933748))) (node (node (node (lf 112711552966797) (lf 7895909104260166680592) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639449) (lf 9126969352) (lf 3825639449) (lf 3825639449)) (node (lf 761889) (lf 135255500439656) (lf 761889) (lf 761889)) (lf 3342697)) (node (node (lf 819742003801809042) (lf 711654511487467548) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819226783) (lf 111060070252556) (lf 12819226783) (lf 12819226783)) (lf 1990867) (lf 756694357796782104)) (node (node (lf 104464276177038) (lf 7822239236948668891180) (lf 104464276177038) (lf 104464276177038)) (node (lf 1486246157188956235) (lf 1107976775717404692) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 139104597409980) (lf 774711505823563816)) (node (node (lf 1450033) (lf 8043735291414593568844) (lf 1450033) (lf 1450033)) (node (lf 134704470319301) (lf 10335109146) (lf 134704470319301) (lf 134704470319301)) (lf 3309875) (lf 927841589735833654))) (node (node (node (lf 96216999387275) (lf 702645113209454616) (lf 96216999387275) (lf 96216999387275)) (node (lf 1531963) (lf 129751499767816) (lf 1531963) (lf 1531963)) (node (lf 1621361843598065704) (lf 945847186716246054) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3424633)) (node (node (lf 50031738724379) (lf 7527046288075924013086) (lf 50031738724379) (lf 50031738724379)) (node (lf 1663171) (lf 945832893065084940) (lf 1663171) (lf 1663171)) (lf 1117027414004367540) (lf 954852741401444376)) (node (node (lf 31338833174537) (lf 8043735273822407524396) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886871693) (lf 1044946171204288532) (lf 130305886871693) (lf 130305886871693)) (lf 3383707) (lf 963862690173468712)) (node (node (lf 11879686289) (lf 115454224113684) (lf 11879686289) (lf 11879686289)) (node (lf 14430036119) (lf 108862791794726) (lf 14430036119) (lf 14430036119)) (lf 3162439) (lf 954873085252239432))))) (node (node (node (node (node (lf 1335435) (lf 1117002669690388552) (lf 1335435) (lf 1335435)) (node (lf 32439284441139) (lf 10335035418) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761481) (lf 134151559610406) (lf 1761481) (lf 1761481)) (lf 3342663)) (node (node (lf 96217938911371) (lf 7526983234382605828120) (lf 96217938911371) (lf 96217938911371)) (node (lf 34638576115739) (lf 7453232278088559411208) (lf 34638576115739) (lf 34638576115739)) (node (lf 136355549880488) (lf 8707745999584586399782) (lf 136355549880488) (lf 136355549880488)) (lf 3219847)) (node (node (lf 87421711769747) (lf 7527055295275178770462) (lf 87421711769747) (lf 87421711769747)) (node (lf 5704851525) (lf 1044913185855012878) (lf 5704851525) (lf 5704851525)) (lf 69827109511223) (lf 1080953530968047640)) (node (node (lf 97318121824393) (lf 981879285223211052) (lf 97318121824393) (lf 97318121824393)) (node (lf 129756131000460) (lf 91269531746326) (lf 129756131000460) (lf 129756131000460)) (lf 3440913) (lf 92369916510248))) (node (node (node (lf 40134926016521) (lf 963886881576763476) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424767508531) (lf 15570108449) (lf 65424767508531) (lf 65424767508531)) (node (lf 12765570287955625000986) (lf 15838576690) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195219)) (node (node (lf 96766755192968) (lf 7896017195049270280216) (lf 96766755192968) (lf 96766755192968)) (node (lf 8389107741) (lf 78074720927756) (lf 8389107741) (lf 8389107741)) (node (lf 139104396091565) (lf 9076861025044543668262) (lf 139104396091565) (lf 139104396091565)) (lf 878287698908119056)) (node (node (lf 8043618172539944263818) (lf 6863008542915004121128) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117661167575234) (lf 82466727706644) (lf 117661167575234) (lf 117661167575234)) (lf 13872528070710259515448) (lf 954852741669879836)) (node (node (lf 1342130966965370923) (lf 963869284760207412) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 5436448841) (lf 7748380190965030502422) (lf 5436448841) (lf 5436448841)) (lf 3473693) (lf 819750800632234030))) (node (node (node (lf 1155085) (lf 5829855753602429288464) (lf 1155085) (lf 1155085)) (node (lf 1107989974287311014) (lf 630578715964833800) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6376087631) (lf 115462277578826) (lf 6376087631) (lf 6376087631)) (lf 3514795)) (node (node (lf 47832447000599) (lf 6346391615862070296604) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309039) (lf 6125012663782550487052) (lf 4228309039) (lf 4228309039)) (node (lf 13577380161131920359472) (lf 1044943972181000242) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 918841536031588368)) (node (node (lf 86441664234464075638292494) (lf 8043744278822639026216) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 13490512009) (lf 15838576660) (lf 13490512009) (lf 13490512009)) (lf 16913219770) (lf 927831144039825438)) (node (node (lf 25841409253391) (lf 963870384271835190) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995625029) (lf 7748515298953851863062) (lf 51132995625029) (lf 51132995625029)) (lf 3260715) (lf 954870335466537012))) (node (node (node (lf 918828892453732493) (lf 7379409277394614468624) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639157) (lf 7305586267904576503816) (lf 12416639157) (lf 12416639157)) (node (lf 1990819) (lf 882796790993469478) (lf 1990819) (lf 1990819)) (lf 3482023)) (node (node (lf 13745439023113) (lf 7895981168451274506268) (lf 13745439023113) (lf 13745439023113)) (node (lf 401441) (lf 135249326424076) (lf 401441) (lf 401441)) (lf 68727329169461) (lf 878297595049787416)) (node (node (lf 1368227) (lf 7896044227642150830124) (lf 1368227) (lf 1368227)) (node (lf 981896882577490058) (lf 135247849406484) (lf 981896882577490058) (lf 981896882577490058)) (lf 1056893) (lf 819747502097350696)) (node (node (lf 3288703017) (lf 9395511308) (lf 3288703017) (lf 3288703017)) (node (lf 65426781003847) (lf 115459056353306) (lf 65426781003847) (lf 65426781003847)) (lf 3391803) (lf 1116992774085738550)))) (node (node (node (node (lf 106663500726410) (lf 109964250038344) (lf 106663500726410) (lf 106663500726410)) (node (lf 1482805) (lf 11141128230) (lf 1482805) (lf 1482805)) (node (lf 2040021) (lf 13288128554) (lf 2040021) (lf 2040021)) (lf 3195211)) (node (node (lf 927828394321764490) (lf 8855148807692109463576) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685107355) (lf 9076545756577952743432) (lf 12685107355) (lf 12685107355)) (node (lf 7315742763) (lf 7748524314949199642662) (lf 7315742763) (lf 7315742763)) (lf 3441021)) (node (node (lf 102814874558611) (lf 7527109338470707314718) (lf 102814874558611) (lf 102814874558611)) (node (lf 112163609419970) (lf 9529868302) (lf 112163609419970) (lf 112163609419970)) (lf 1684415537923153974) (lf 107212585287704)) (node (node (lf 128104447402121) (lf 819754096684089396) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523106831) (lf 108861718052886) (lf 44535523106831) (lf 44535523106831)) (lf 3277079) (lf 819749701120606252))) (node (node (node (lf 110512261177481) (lf 1117009266760155220) (lf 110512261177481) (lf 110512261177481)) (node (lf 30239992635415) (lf 16509747233) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410617757850) (lf 111063828348996) (lf 120410617757850) (lf 120410617757850)) (lf 3342675)) (node (node (lf 14161240211) (lf 7896026202248525037592) (lf 14161240211) (lf 14161240211)) (node (lf 16980091067) (lf 76969169551372) (lf 16980091067) (lf 16980091067)) (node (lf 138554573168812) (lf 115454224252970) (lf 138554573168812) (lf 138554573168812)) (lf 878294295977984016)) (node (node (lf 85835946946058649289785356) (lf 7822320299542938452008) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259987013) (lf 1098960780235292692) (lf 57729259987013) (lf 57729259987013)) (lf 16712130793) (lf 1134996726765027356)) (node (node (lf 59926403964941) (lf 7822257256844736544822) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 882787994900447254) (lf 1728595) (lf 1728595)) (lf 3522847) (lf 927837191689322542))) (node (node (node (lf 42334217707533) (lf 6862873421732043227152) (lf 42334217707533) (lf 42334217707533)) (node (lf 1107989974220062870) (lf 7231754255613330292744) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6376054815) (lf 135253487173706) (lf 6376054815) (lf 6376054815)) (lf 3228003)) (node (node (lf 1252047979033067543) (lf 7526983236581629083676) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341871) (lf 9002704739286475030540) (lf 8523341871) (lf 8523341871)) (node (lf 132507057856689) (lf 9076897071433748742214) (lf 132507057856689) (lf 132507057856689)) (lf 963859940119330832)) (node (node (lf 87421577519247) (lf 7379508371979579588652) (lf 87421577519247) (lf 87421577519247)) (node (lf 128106595131529) (lf 91262820859924) (lf 128106595131529) (lf 128106595131529)) (lf 14020102025498824769596) (lf 963877533244899358)) (node (node (lf 11879702695) (lf 7896125300132025040954) (lf 11879702695) (lf 11879702695)) (node (lf 64327135158293) (lf 8560181045397803286550) (lf 64327135158293) (lf 64327135158293)) (lf 3522861) (lf 1135006073083625524))) (node (node (node (lf 43433863553039) (lf 7895963147455695224848) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622761) (lf 9127149576) (lf 12416622761) (lf 12416622761)) (node (lf 66528037642313) (lf 1044926379994726438) (lf 66528037642313) (lf 66528037642313)) (lf 3277173)) (node (node (lf 101715094462601) (lf 8043699236229295472668) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564849) (lf 8707610877302113878028) (lf 1564849) (lf 1564849)) (lf 1675407238955171892) (lf 878301993096364056)) (node (node (lf 161631833489447) (lf 8043681230626878980140) (lf 161631833489447) (lf 161631833489447)) (node (lf 59928551710789) (lf 134148203626516) (lf 59928551710789) (lf 59928551710789)) (lf 3252619) (lf 900812295390167080)) (node (node (lf 7583703081) (lf 882783596853862414) (lf 7583703081) (lf 7583703081)) (node (lf 65427317907479) (lf 135250265948186) (lf 65427317907479) (lf 65427317907479)) (lf 3408193) (lf 963872585778118714)))) (node (node (node (node (lf 172045) (lf 963882483530252364) (lf 172045) (lf 172045)) (node (lf 93091568025198314593337364) (lf 1056818) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2039961) (lf 15838576682) (lf 2039961) (lf 2039961)) (lf 3342667)) (node (node (lf 82209907429036952849072140) (lf 6715389545532692463640) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124085) (lf 8560181037701221892104) (lf 4094124085) (lf 4094124085)) (node (lf 68727060930605) (lf 8560199068592405823526) (lf 68727060930605) (lf 68727060930605)) (lf 3383707)) (node (node (lf 120409073885339) (lf 7822194198753371848744) (lf 120409073885339) (lf 120409073885339)) (node (lf 47834058006599) (lf 115458251046926) (lf 47834058006599) (lf 47834058006599)) (lf 136905775308983) (lf 878294296783290396)) (node (node (lf 1044931881915957384) (lf 7896107282434980642868) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12322848423588720590862) (lf 129752439291926) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 3424537) (lf 927836092177694764))) (node (node (node (lf 109962438246537) (lf 1117010366271782998) (lf 109962438246537) (lf 109962438246537)) (node (lf 65424633159703) (lf 107756703334433) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869853) (lf 134153572876356) (lf 6241869853) (lf 6241869853)) (lf 3424599)) (node (node (lf 3556974613) (lf 837753102030815256) (lf 3556974613) (lf 3556974613)) (node (lf 12684992669) (lf 1044912086343385100) (lf 12684992669) (lf 12684992669)) (node (lf 1966286) (lf 945866977925742634) (lf 1966286) (lf 1966286)) (lf 878297594512916496)) (node (node (lf 85837127663781805736230924) (lf 7600977385056530694184) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729796874309) (lf 11140382740) (lf 57729796874309) (lf 57729796874309)) (lf 16712114361) (lf 878297595452440606)) (node (node (lf 103365905588364) (lf 7896107283534492270646) (lf 103365905588364) (lf 103365905588364)) (node (lf 185823505596499) (lf 882787994900512790) (lf 185823505596499) (lf 185823505596499)) (lf 3326247) (lf 95668451393582))) (node (node (node (lf 95118293082253) (lf 7379400270195359711248) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655833) (lf 7231763262812585050120) (lf 3825655833) (lf 3825655833)) (node (lf 778333) (lf 135254024044626) (lf 778333) (lf 778333)) (lf 3178857)) (node (node (lf 100615985488019) (lf 8855148809891132719132) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819325087) (lf 9395650572) (lf 12819325087) (lf 12819325087)) (lf 16443662547) (lf 878287699444989976)) (node (node (lf 87421510402190) (lf 810742499382820908) (lf 87421510402190) (lf 87421510402190)) (node (lf 50033081294923) (lf 945847186716147732) (lf 50033081294923) (lf 50033081294923)) (lf 16980549821) (lf 1134996726899245086)) (node (node (lf 11745419407) (lf 963872583295090746) (lf 11745419407) (lf 11745419407)) (node (lf 12544308438262509764628) (lf 9076843001849941131286) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3162419) (lf 900819991971561526))) (node (node (node (lf 1216014783430656015) (lf 6862891440528599253016) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622825) (lf 111059801817096) (lf 16711622825) (lf 16711622825)) (node (lf 1621361844068098120) (lf 882796790993535014) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3277175)) (node (node (lf 101165338640520) (lf 954848891365916700) (lf 101165338640520) (lf 101165338640520)) (node (lf 104466222612656) (lf 1044912086343565324) (lf 104466222612656) (lf 104466222612656)) (lf 136905641074869) (lf 900827138058944536)) (node (node (lf 100066833784994) (lf 8043699245025388494892) (lf 100066833784994) (lf 100066833784994)) (node (lf 100344827939109294114897932) (lf 1044943972181000212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3482023) (lf 927833893154439208)) (node (node (lf 11879702673) (lf 1062927584633036814) (lf 11879702673) (lf 11879702673)) (node (lf 16577650899) (lf 11140415526) (lf 16577650899) (lf 16577650899)) (lf 3522881) (lf 918844288233209928)))) (node (node (node (node (lf 1122313) (lf 112163273293900) (lf 1122313) (lf 1122313)) (node (lf 16376070325) (lf 13288611910) (lf 16376070325) (lf 16376070325)) (node (lf 51133398212635) (lf 13288128562) (lf 51133398212635) (lf 51133398212635)) (lf 3359055)) (node (node (lf 97316511015049) (lf 6862999526919656341528) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094074909) (lf 9076743914961557405704) (lf 4094074909) (lf 4094074909)) (node (lf 13429788193594314407980) (lf 8560235097389424853030) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3539327)) (node (node (lf 120409073901723) (lf 7527082322370501181480) (lf 120409073901723) (lf 120409073901723)) (node (lf 179226167328839) (lf 135249460641806) (lf 179226167328839) (lf 179226167328839)) (lf 135805928128694) (lf 900809546141335580)) (node (node (lf 32438747504683) (lf 7896161325630509187124) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893165199) (lf 747680004871340054) (lf 13893165199) (lf 13893165199)) (lf 3277083) (lf 1116987276527599660))) (node (node (node (lf 13624254603) (lf 1117024659922944112) (lf 13624254603) (lf 13624254603)) (node (lf 135802505322663) (lf 945863682545041476) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369933) (lf 127556637229126) (lf 8389369933) (lf 8389369933)) (lf 3408225)) (node (node (lf 5704687637) (lf 900803496814116888) (lf 5704687637) (lf 5704687637)) (node (lf 1564735) (lf 7305586270103599759372) (lf 1564735) (lf 1564735)) (node (lf 1974385) (lf 909834881834975282) (lf 1974385) (lf 1974385)) (lf 878304191582781456)) (node (node (lf 103364630364300) (lf 918826691416653864) (lf 103364630364300) (lf 103364630364300)) (node (lf 13490512069) (lf 13288128532) (lf 13490512069) (lf 13490512069)) (lf 16980533435) (lf 878304192522305566)) (node (node (lf 1433647) (lf 7896161326730020814902) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 1044917583901769750) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3506473) (lf 900827139937992756))) (node (node (node (lf 774704907479523466) (lf 8043483056850111528976) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8120639541) (lf 74769609424904) (lf 8120639541) (lf 8120639541)) (node (lf 663585) (lf 134156257230956) (lf 663585) (lf 663585)) (lf 3244397)) (node (node (lf 963857191877664914) (lf 6715389547731715719196) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 860289795624386718) (lf 115458116829196) (lf 860289795624386718) (lf 860289795624386718)) (lf 2007157) (lf 878294296514854936)) (node (node (lf 270367) (lf 8043600165833586163756) (lf 270367) (lf 270367)) (node (lf 1486246157188972619) (lf 107756703268884) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 1720445434923499582) (lf 878296496611885096)) (node (node (lf 3288719405) (lf 9298113888429124780108) (lf 3288719405) (lf 3288719405)) (node (lf 16443416773) (lf 10335174682) (lf 16443416773) (lf 16443416773)) (lf 3326259) (lf 954863187500105782))) (node (node (node (lf 113809185431691) (lf 6346391613663047041048) (lf 113809185431691) (lf 113809185431691)) (node (lf 33539064487979) (lf 134149546344456) (lf 33539064487979) (lf 33539064487979)) (node (lf 136905372803241) (lf 1044926379994791974) (lf 136905372803241) (lf 136905372803241)) (lf 3449251)) (node (node (lf 50031738740763) (lf 7822194193255813709854) (lf 50031738740763) (lf 50031738740763)) (node (lf 1728707) (lf 1107962482066341900) (lf 1728707) (lf 1728707)) (lf 1135041812513849524) (lf 954870333587488792)) (node (node (lf 57727112241161) (lf 9298113870836938735660) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886822541) (lf 1044950569250865172) (lf 130305886822541) (lf 130305886822541)) (lf 3211535) (lf 981877088682983464)) (node (node (lf 16174686381) (lf 134148203487252) (lf 16174686381) (lf 16174686381)) (node (lf 16577650839) (lf 111061815083046) (lf 16577650839) (lf 16577650839)) (lf 3211591) (lf 963880282359513160))))) (node (node (node (node (node (lf 1597579) (lf 1135017068199903304) (lf 1597579) (lf 1597579)) (node (lf 168228903354419) (lf 10335821850) (lf 168228903354419) (lf 168228903354419)) (node (lf 2040023) (lf 135251071254566) (lf 2040023) (lf 2040023)) (lf 3424585)) (node (node (lf 113810124955787) (lf 7600770210677578252312) (lf 113810124955787) (lf 113810124955787)) (node (lf 32439015923739) (lf 7748380183268449107976) (lf 32439015923739) (lf 32439015923739)) (node (lf 131957033337000) (lf 9002893904764476096550) (lf 131957033337000) (lf 131957033337000)) (lf 3375485)) (node (node (lf 87421711769739) (lf 7822203200455068467230) (lf 87421711769739) (lf 87421711769739)) (node (lf 5704884293) (lf 84671925010446) (lf 5704884293) (lf 5704884293)) (lf 66528440148023) (lf 1116982327987077144)) (node (node (lf 128104984289447) (lf 6863008549512073887796) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695823) (lf 10066673686) (lf 1695823) (lf 1695823)) (lf 3457297) (lf 783720904101576748))) (node (node (node (lf 40134926082057) (lf 981901277938794580) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424767508519) (lf 15570313320) (lf 65424767508519) (lf 65424767508519)) (node (lf 14698569931) (lf 16375513138) (lf 14698569931) (lf 14698569931)) (lf 3227987)) (node (node (lf 96766755176584) (lf 810731504266543128) (lf 96766755176584) (lf 96766755176584)) (node (lf 12685107381) (lf 9395404812) (lf 12685107381) (lf 12685107381)) (node (lf 132507057627309) (lf 9076897053841562697766) (lf 132507057627309) (lf 132507057627309)) (lf 734173610343907344)) (node (node (lf 8043618171440365453450) (lf 7379517376979811090472) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117661570228418) (lf 882787994900283412) (lf 117661570228418) (lf 117661570228418)) (lf 13872528070710259417144) (lf 954870333855924252)) (node (node (lf 1417261) (lf 981883683269722164) (lf 1417261) (lf 1417261)) (node (lf 7583965257) (lf 8707610882799672016918) (lf 7583965257) (lf 7583965257)) (lf 3490077) (lf 837765199141748782))) (node (node (node (lf 1946296333) (lf 6198790635077291409424) (lf 1946296333) (lf 1946296333)) (node (lf 1107989974287310998) (lf 76974940848136) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8523604059) (lf 127556905664586) (lf 8523604059) (lf 8523604059)) (lf 3539297)) (node (node (lf 47832447049751) (lf 6420178592157042720796) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 693631311247785996) (lf 4228309023) (lf 4228309023)) (node (lf 111225898279994892218925104) (lf 1108000964973576242) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 927831143100301328)) (node (node (lf 86441664369572614550798358) (lf 963862687690440744) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 128106595147913) (lf 16375513108) (lf 128106595147913) (lf 128106595147913)) (lf 138554707230906) (lf 954852741804097566)) (node (node (lf 11142112670088899674126) (lf 981884782781349942) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 64327672045651) (lf 8560172038198548529174) (lf 64327672045651) (lf 64327672045651)) (lf 3309867) (lf 963869287243235380))) (node (node (node (lf 1171471) (lf 7526983229984559317008) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 84671522357256) (lf 12416639145) (lf 12416639145)) (node (lf 1597603) (lf 891803990382428198) (lf 1597603) (lf 1597603)) (lf 3506545)) (node (node (lf 10330428900450345598996) (lf 774704906270769180) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 96718788214909369626001440) (lf 747674506776330252) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1675407239156768852) (lf 810737553325326360)) (node (node (lf 1368103) (lf 837764097147093036) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 107756703334420) (lf 981897982089117834) (lf 981897982089117834)) (lf 1056889) (lf 878301994170105896)) (node (node (lf 3288702993) (lf 675618011645919246) (lf 3288702993) (lf 3288702993)) (node (lf 47834326425623) (lf 127553684439066) (lf 47834326425623) (lf 47834326425623)) (lf 3506491) (lf 100066497904694)))) (node (node (node (node (lf 106505) (lf 927853684363739212) (lf 106505) (lf 106505)) (node (lf 64325524299827) (lf 344097) (lf 64325524299827) (lf 64325524299827)) (node (lf 1745049) (lf 13556596778) (lf 1745049) (lf 1745049)) (lf 3244363)) (node (node (lf 927837190414786698) (lf 7895963151853741735960) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12819325083) (lf 1044909887320309768) (lf 12819325083) (lf 12819325083)) (node (lf 7181262891) (lf 8707755006783841157158) (lf 7181262891) (lf 7181262891)) (lf 3506557)) (node (node (lf 120407060603027) (lf 7822257243650597011486) (lf 120407060603027) (lf 120407060603027)) (node (lf 116561655931074) (lf 107761669537806) (lf 116561655931074) (lf 116561655931074)) (lf 1684412239320891446) (lf 734173611149213724)) (node (node (lf 128105521160329) (lf 7379535397975390371892) (lf 128105521160329) (lf 128105521160329)) (node (lf 43435743043599) (lf 111060741341206) (lf 43435743043599) (lf 43435743043599)) (lf 3293463) (lf 837764099630121004))) (node (node (node (lf 110512261243017) (lf 1135023665269669972) (lf 110512261243017) (lf 110512261243017)) (node (lf 65424633258023) (lf 882796790993436705) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241869909) (lf 115461874925636) (lf 6241869909) (lf 6241869909)) (lf 3375445)) (node (node (lf 115459056910483) (lf 8043600154838469885976) (lf 115459056910483) (lf 115459056910483)) (node (lf 12685058221) (lf 882782497342128140) (lf 12685058221) (lf 12685058221)) (node (lf 131957301805228) (lf 127550328553514) (lf 131957301805228) (lf 131957301805228)) (lf 774708755769425936)) (node (node (lf 85837127537679366701088780) (lf 7896107275837910876200) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 40136939708425) (lf 1107967979624251412) (lf 40136939708425) (lf 40136939708425)) (lf 16712130745) (lf 774708756708950046)) (node (node (lf 11068532865974057410572) (lf 7896044233139708969014) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 50033618231379) (lf 891795194289405974) (lf 50033618231379) (lf 50033618231379)) (lf 3211559) (lf 954858789453594670))) (node (node (node (lf 42334217805837) (lf 9297843639466133225488) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515577) (lf 8559919828922833928200) (lf 1515577) (lf 1515577)) (node (lf 8523604047) (lf 127557442535506) (lf 8523604047) (lf 8523604047)) (lf 3260771)) (node (node (lf 1252047979033116695) (lf 7600770212876601507868) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341855) (lf 9076491715581447454732) (lf 8523341855) (lf 8523341855)) (node (lf 132506990739632) (lf 9076897073632771997770) (lf 132506990739632) (lf 132506990739632)) (lf 1116982327450206224)) (node (node (lf 105014032031895) (lf 7527082324569524437036) (lf 105014032031895) (lf 105014032031895)) (node (lf 15638012041) (lf 882796790993436692) (lf 15638012041) (lf 15638012041)) (lf 14020102025498287898684) (lf 981874339568369694)) (node (node (lf 11879702671) (lf 918836587021303866) (lf 11879702671) (lf 11879702671)) (node (lf 64327135043605) (lf 9076689879462610255894) (lf 64327135043605) (lf 64327135043605)) (lf 3359023) (lf 98966986276916))) (node (node (node (lf 43433863667727) (lf 5829873772398985314328) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622745) (lf 9127215112) (lf 12416622745) (lf 12416622745)) (node (lf 66528037642281) (lf 1062940778772643878) (lf 66528037642281) (lf 66528037642281)) (lf 3309941)) (node (node (lf 10268893321) (lf 9298077833243826683932) (lf 10268893321) (lf 10268893321)) (node (lf 1548473) (lf 9076545758776975998988) (lf 1548473) (lf 1548473)) (lf 139104933028083) (lf 837759151089598488)) (node (node (lf 161631833538599) (lf 900814491930394668) (lf 161631833538599) (lf 161631833538599)) (node (lf 42336231399437) (lf 891820483057057812) (lf 42336231399437) (lf 42336231399437)) (lf 3350935) (lf 900827139132686376)) (node (node (lf 7583703057) (lf 891790796242821134) (lf 7583703057) (lf 7583703057)) (node (lf 65426780905495) (lf 7231871359099246788634) (lf 65426780905495) (lf 65426780905495)) (lf 3440961) (lf 1116994973108994106)))) (node (node (node (node (lf 565261) (lf 1117004868713644108) (lf 565261) (lf 565261)) (node (lf 11363716799950966136852) (lf 13153894433) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1117010369560772760) (lf 16375513130) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3391821)) (node (node (lf 82209907429036952849055752) (lf 7822194189957278826520) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124077) (lf 9076689871766028861448) (lf 4094124077) (lf 4094124077)) (node (lf 62129722466349) (lf 8707773021182350671910) (lf 62129722466349) (lf 62129722466349)) (lf 3408255)) (node (node (lf 102815008776339) (lf 7895981175048344272936) (lf 102815008776339) (lf 102815008776339)) (node (lf 1468220762757857351) (lf 127552879132686) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 136356019716310) (lf 774708756574732316)) (node (node (lf 1044936279962468488) (lf 900818889976905780) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13893198023) (lf 134150485868566) (lf 13893198023) (lf 13893198023)) (lf 3473689) (lf 954857689941966892))) (node (node (node (lf 109962438312073) (lf 117658683949142) (lf 109962438312073) (lf 109962438312073)) (node (lf 101717107859607) (lf 108856349179937) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820749) (lf 135253084520516) (lf 6241820749) (lf 6241820749)) (lf 3539291)) (node (node (lf 5704458261) (lf 7822320290746845429784) (lf 5704458261) (lf 5704458261)) (node (lf 16980091053) (lf 1098955282677137420) (lf 16980091053) (lf 16980091053)) (node (lf 1966254) (lf 1098993765584617514) (lf 1966254) (lf 1966254)) (lf 810737552788455440)) (node (node (lf 103914386186381) (lf 7822338313941447966760) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259970569) (lf 344084) (lf 57729259970569) (lf 57729259970569)) (lf 16712016057) (lf 810737553727979550)) (node (node (lf 129754989985965) (lf 8043681236124437119030) (lf 129754989985965) (lf 129754989985965)) (node (lf 133605361344659) (lf 891795194289471510) (lf 133605361344659) (lf 133605361344659)) (lf 3375401) (lf 819754099167117364))) (node (node (node (lf 112710479126669) (lf 7600761199080276983824) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639543) (lf 7305550239107557474312) (lf 8120639543) (lf 8120639543)) (node (lf 778321) (lf 129757942218856) (lf 778321) (lf 778321)) (lf 3211625)) (node (node (lf 118208171532435) (lf 9150296715071022415900) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819292335) (lf 107761535320076) (lf 12819292335) (lf 12819292335)) (lf 2023667) (lf 734173610880778264)) (node (node (lf 104464276209814) (lf 7379517379178834346028) (lf 104464276209814) (lf 104464276209814)) (node (lf 1486237360290627659) (lf 1062940778772611092) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16980484285) (lf 89620801896478)) (node (node (lf 12819226767) (lf 981886981804605498) (lf 12819226767) (lf 12819226767)) (node (lf 14295916741) (lf 9076897045045469675542) (lf 14295916741) (lf 14295916741)) (lf 3195187) (lf 900827140072210486))) (node (node (node (lf 1216014783430770703) (lf 7379400274593406222360) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622809) (lf 115457848393736) (lf 16711622809) (lf 16711622809)) (node (lf 1621361844068098088) (lf 891803990382493734) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3309943)) (node (node (lf 1269787) (lf 6420241643651337650206) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 1098955282677317644) (lf 1614019) (lf 1614019)) (lf 1135043461982863572) (lf 918841536568459288)) (node (node (lf 100067236438178) (lf 918828890439909420) (lf 100067236438178) (lf 100067236438178)) (node (lf 130305886871749) (lf 1062958370958917652) (lf 130305886871749) (lf 130305886871749)) (lf 3514795) (lf 954855490918711336)) (node (node (lf 16174686383) (lf 270356) (lf 16174686383) (lf 16174686383)) (node (lf 14430134423) (lf 11140481062) (lf 14430134423) (lf 14430134423)) (lf 3547567) (lf 927851485340483656)))) (node (node (node (node (lf 2751602697) (lf 954876383787122766) (lf 2751602697) (lf 2751602697)) (node (lf 16376103093) (lf 13556596769) (lf 16376103093) (lf 16376103093)) (node (lf 52232909905995) (lf 13556596786) (lf 52232909905995) (lf 52232909905995)) (lf 3440975)) (node (node (lf 97316510998665) (lf 7379508360984463310872) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107765) (lf 8707908112678497615880) (lf 8389107765) (lf 8389107765)) (node (lf 13429734148749316948012) (lf 8707809049979369701414) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 734170311808974864)) (node (node (lf 6862900449933387776138) (lf 7896017203845363302440) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 118211393167559) (lf 9002893891570336563214) (lf 118211393167559) (lf 118211393167559)) (lf 2039929) (lf 900827138327379996)) (node (node (lf 58827831894059) (lf 9298113875234985246772) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813011087502) (lf 7231871356900223533078) (lf 113813011087502) (lf 113813011087502)) (lf 3293467) (lf 1135001675037114412))) (node (node (node (lf 10403045515) (lf 136350381621368) (lf 10403045515) (lf 10403045515)) (node (lf 135802505322647) (lf 1098986069003108385) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241755165) (lf 129755660517446) (lf 6241755165) (lf 6241755165)) (lf 3440993)) (node (node (lf 1237015) (lf 918817895323631640) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 7748308127873434304524) (lf 4228341815) (lf 4228341815)) (node (lf 62129722695761) (lf 945863679390810162) (lf 62129722695761) (lf 62129722695761)) (lf 900809545336029200)) (node (node (lf 12617752716) (lf 7896161319033439420456) (lf 12617752716) (lf 12617752716)) (node (lf 128106595147973) (lf 13556596756) (lf 128106595147973) (lf 128106595147973)) (lf 16980336827) (lf 900809546275553310)) (node (node (lf 26941189349415) (lf 954863185017077814) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929206032956583854226) (lf 1098960780235522070) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3522857) (lf 918833290969448500))) (node (node (node (lf 918820095555379338) (lf 6346391609265000529936) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3825541145) (lf 882780298318872584) (lf 3825541145) (lf 3825541145)) (node (lf 12987084340327048937504) (lf 135255768875116) (lf 12987084340327048937504) (lf 12987084340327048937504)) (lf 3285391)) (node (node (lf 963870386017198226) (lf 7379472334386467536924) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516129) (lf 127552744914956) (lf 516129) (lf 516129)) (lf 68727597867093) (lf 774708756306296856)) (node (node (lf 270365) (lf 819749698637578284) (lf 270365) (lf 270365)) (node (lf 120410416455883) (lf 115454224187412) (lf 120410416455883) (lf 120410416455883)) (lf 1720445434923302974) (lf 783718705078321192)) (node (node (lf 3288719401) (lf 1080980467258097748) (lf 3288719401) (lf 3288719401)) (node (lf 134154714497220) (lf 107762474844186) (lf 134154714497220) (lf 134154714497220)) (lf 3391797) (lf 963870386754863158))) (node (node (node (lf 96217938927759) (lf 6420178589958019465240) (lf 96217938927759) (lf 96217938927759)) (node (lf 33539064487963) (lf 135249057988616) (lf 33539064487963) (lf 33539064487963)) (node (lf 132506789159081) (lf 7305793449980110340134) (lf 132506789159081) (lf 132506789159081)) (lf 3473785)) (node (node (lf 1270046982769180699) (lf 7895981169550786134046) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1613893) (lf 9076680866765797359628) (lf 1613893) (lf 1613893)) (lf 1135043461982617780) (lf 963859940656201752)) (node (node (lf 10920724719606218145800) (lf 954857687458938924) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 129756131049668) (lf 1099005860212703252) (lf 129756131049668) (lf 129756131049668)) (lf 3244303) (lf 1080956280485314600)) (node (node (lf 11879653521) (lf 882787994900373526) (lf 11879653521) (lf 11879653521)) (node (lf 118211661586583) (lf 115459861659686) (lf 118211661586583) (lf 118211661586583)) (lf 3227975) (lf 963880284506996808))))) (node (node (node (node (node (lf 1335443) (lf 1135017070347386952) (lf 1335443) (lf 1335443)) (node (lf 168229171789875) (lf 891797393312587802) (lf 168229171789875) (lf 168229171789875)) (node (lf 1761433) (lf 409642) (lf 1761433) (lf 1761433)) (lf 3490121)) (node (node (lf 113811198828687) (lf 7822131139562495524888) (lf 113811198828687) (lf 113811198828687)) (node (lf 11584834534455804051482) (lf 8560036922513145774088) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136355079848104) (lf 9076680881059448520742) (lf 136355079848104) (lf 136355079848104)) (lf 3391869)) (node (node (lf 102815008792731) (lf 9297942726354516951070) (lf 102815008792731) (lf 102815008792731)) (node (lf 1459212463857270853) (lf 91268994875406) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 69826975031351) (lf 1134996726496591896)) (node (node (lf 101716168335497) (lf 7379517383576880857140) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523139655) (lf 10066739222) (lf 44535523139655) (lf 44535523139655)) (lf 3490065) (lf 810742501865848876))) (node (node (node (lf 92919001391241) (lf 1080980469741125716) (lf 92919001391241) (lf 92919001391241)) (node (lf 34638307680295) (lf 15838576673) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698569883) (lf 16509747250) (lf 14698569883) (lf 14698569883)) (lf 3277139)) (node (node (lf 10403111059) (lf 6863008534118911098904) (lf 10403111059) (lf 10403111059)) (node (lf 12685107373) (lf 747674506507747340) (lf 12685107373) (lf 12685107373)) (node (lf 139104127393965) (lf 107756703334442) (lf 139104127393965) (lf 139104127393965)) (lf 878288798419763216)) (node (node (lf 8043618172539877081226) (lf 7896026211044618059816) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1646665) (lf 891795194289242132) (lf 1646665) (lf 1646665)) (lf 136905775554793) (lf 963859940924637212)) (node (node (lf 59926672416811) (lf 7379535399074901999670) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436416017) (lf 9076545764274534137878) (lf 5436416017) (lf 5436416017)) (lf 3359007) (lf 900815593925050414))) (node (node (node (lf 24740957921293) (lf 6346364587667236257808) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107986675685179542) (lf 6124949611188743929864) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6376087583) (lf 129755928952906) (lf 6376087583) (lf 6376087583)) (lf 3162467)) (node (node (lf 1252030385236410391) (lf 6862900449926877265948) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8523341879) (lf 7748326142271943819276) (lf 8523341879) (lf 8523341879)) (node (lf 16175177961) (lf 1108019656671526962) (lf 16175177961) (lf 16175177961)) (lf 954852740864573456)) (node (node (lf 86441664369572614550798350) (lf 981877086199955496) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15638012101) (lf 16509747220) (lf 15638012101) (lf 15638012101)) (lf 16242131130) (lf 954870333990141982)) (node (node (lf 11142112670088899641358) (lf 7896107285733515526202) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 64327135158341) (lf 9002893895968383074326) (lf 64327135158341) (lf 64327135158341)) (lf 3326251) (lf 981883685752750132))) (node (node (node (lf 25840603766799) (lf 7822131135164449013776) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639129) (lf 8559982879317617229832) (lf 12416639129) (lf 12416639129)) (node (lf 16241934498) (lf 909818389160345638) (lf 16241934498) (lf 16241934498)) (lf 3539313)) (node (node (lf 10330428900450345598984) (lf 7822320292945868685340) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564861) (lf 747674507313201164) (lf 1564861) (lf 1564861)) (lf 1675407239156768820) (lf 878300893584719896)) (node (node (lf 30239724216359) (lf 7822320301741961707564) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 111055640870932) (lf 1679437) (lf 1679437)) (lf 1056881) (lf 837761900606865448)) (node (node (lf 7583703085) (lf 9529729038) (lf 7583703085) (lf 7583703085)) (node (lf 65426781003799) (lf 129752707727386) (lf 65426781003799) (lf 65426781003799)) (lf 3350935) (lf 900827140340645946)))) (node (node (node (node (lf 172041) (lf 954875282128011340) (lf 172041) (lf 172041)) (node (lf 64324987412501) (lf 1056810) (lf 64324987412501) (lf 64324987412501)) (node (lf 2040009) (lf 14093533226) (lf 2040009) (lf 2040009)) (lf 3260747)) (node (node (lf 927837191354318991) (lf 756688308737998872) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 104466222637210) (lf 1098953083654062088) (lf 104466222637210) (lf 104466222637210)) (node (lf 1941613) (lf 9076689888258703278118) (lf 1941613) (lf 1941613)) (lf 3539325)) (node (node (lf 102814874558603) (lf 9297996769550045495326) (lf 102814874558603) (lf 102814874558603)) (node (lf 116561924366530) (lf 108861181181966) (lf 116561924366530) (lf 116561924366530)) (lf 1684415537855774774) (lf 878288799225069596)) (node (node (lf 828759099802173576) (lf 7896044232040197341236) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 52232104534031) (lf 115458787917846) (lf 52232104534031) (lf 52232104534031)) (lf 3326231) (lf 900814494413422636))) (node (node (node (lf 92369178460297) (lf 116559172321364) (lf 92369178460297) (lf 92369178460297)) (node (lf 65424633258007) (lf 891803990382395425) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241869901) (lf 127556503011396) (lf 6241869901) (lf 6241869901)) (lf 3391829)) (node (node (lf 29139004497941) (lf 819738703521300504) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058205) (lf 909804095509004300) (lf 12685058205) (lf 12685058205)) (node (lf 138554371571884) (lf 945863679390810154) (lf 138554371571884) (lf 138554371571884)) (lf 878296495001272336)) (node (node (lf 85837127663781805736280084) (lf 8043681228427855724584) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729796874311) (lf 10334978068) (lf 57729796874311) (lf 57729796874311)) (lf 16712114409) (lf 878296495940796446)) (node (node (lf 130304007577741) (lf 8043618185729653817398) (lf 130304007577741) (lf 130304007577741)) (node (lf 185823237144659) (lf 945838390623158294) (lf 185823237144659) (lf 185823237144659)) (lf 3260711) (lf 963865988708352046))) (node (node (node (lf 86321394720907) (lf 5829873768000938803216) (lf 86321394720907) (lf 86321394720907)) (node (lf 3825655861) (lf 9076428662987640897544) (lf 3825655861) (lf 3825655861)) (node (lf 6375989279) (lf 129756465823826) (lf 6375989279) (lf 6375989279)) (lf 3309923)) (node (node (lf 100615582834835) (lf 7822131141761518780444) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819325111) (lf 91268860657676) (lf 12819325111) (lf 12819325111)) (node (lf 16577896691) (lf 9076897078030818508882) (lf 16577896691) (lf 16577896691)) (lf 1134996725959720976)) (node (node (lf 105014032031887) (lf 7822230229749414133804) (lf 105014032031887) (lf 105014032031887)) (node (lf 1044945627757707400) (lf 891803990382395412) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 114852675792886373586534460) (lf 981891931754414110)) (node (node (lf 105015105872015) (lf 954865384040333370) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544200348022960848916) (lf 9002956946363166375958) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3457327) (lf 107214464335924))) (node (node (node (lf 1215997190170869775) (lf 6346382606463792283672) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16711622837) (lf 107761266884616) (lf 16711622837) (lf 16711622837)) (node (lf 62129453998121) (lf 1098969576328478758) (lf 62129453998121) (lf 62129453998121)) (lf 3211639)) (node (node (lf 12416393367) (lf 8043735265026314502172) (lf 12416393367) (lf 12416393367)) (node (lf 1548465) (lf 76969169731596) (lf 1548465) (lf 1548465)) (lf 139104933028053) (lf 878304192119652376)) (node (node (lf 100617059377319) (lf 7822338316140471222316) (lf 100617059377319) (lf 100617059377319)) (node (lf 59929625469003) (lf 909834881834975252) (lf 59929625469003) (lf 59929625469003)) (lf 3375365) (lf 918826693899681832)) (node (node (lf 11879702701) (lf 909805195020738574) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672278) (lf 7748380193164053757978) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3473729) (lf 102265521160250)))) (node (node (node (node (lf 565269) (lf 1135019269370642508) (lf 565269) (lf 565269)) (node (lf 12617973941) (lf 13154394180) (lf 12617973941) (lf 12617973941)) (node (lf 1794139) (lf 16509747242) (lf 1794139) (lf 1794139)) (lf 3457357)) (node (node (lf 79724190736521) (lf 7895981166252251250712) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124061) (lf 9002920909869565952008) (lf 4094124061) (lf 4094124061)) (node (lf 68726792233005) (lf 9002920926362240368678) (lf 68726792233005) (lf 68726792233005)) (lf 3441023)) (node (node (lf 120407194820755) (lf 7527055300772736909352) (lf 120407194820755) (lf 120407194820755)) (node (lf 179225630408775) (lf 129751902421006) (lf 179225630408775) (lf 179225630408775)) (lf 136356019716278) (lf 810737553593761820)) (node (node (lf 8560118009301034123400) (lf 7896125296833490157620) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 113813078204559) (lf 135249997512726) (lf 113813078204559) (lf 113813078204559)) (lf 3490073) (lf 963864889196724268))) (node (node (node (lf 9597722763) (lf 117660831432790) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669479) (lf 891820483057057825) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369941) (lf 111063962566726) (lf 8389369941) (lf 8389369941)) (lf 3318163)) (node (node (lf 46732801155093) (lf 7896107267041817853976) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091037) (lf 1107962482066096140) (lf 16980091037) (lf 16980091037)) (node (lf 16107815086) (lf 1108019656671526954) (lf 16107815086) (lf 16107815086)) (lf 819744752043212816)) (node (node (lf 10537353356) (lf 7896125290236420390952) (lf 10537353356) (lf 10537353356)) (node (lf 12101532530700077023240) (lf 409620) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 1121531563521933496) (lf 819744752982736926)) (node (node (lf 129754184654988) (lf 900819989488533558) (lf 129754184654988) (lf 129754184654988)) (node (lf 8929206034056162730178) (lf 909809593067388950) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3408169) (lf 837768497676632116))) (node (node (node (lf 112711552868493) (lf 7822122127965194256400) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639465) (lf 8559928836122088685576) (lf 3825639465) (lf 3825639465)) (node (lf 778273) (lf 134155988795496) (lf 778273) (lf 778273)) (lf 3309929)) (node (node (lf 118209782210711) (lf 9297870667660967264284) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 108861046964236) (lf 12819292319) (lf 12819292319)) (lf 16577880275) (lf 878288798956634136)) (node (node (lf 104464276209806) (lf 7527091331768779194412) (lf 104464276209806) (lf 104464276209806)) (node (lf 1486246156383649867) (lf 1098969576328445972) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 139104664527037) (lf 107212987940894)) (node (node (lf 855780697969049742) (lf 7896161336625625464904) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16443416787) (lf 91269800181786) (lf 16443416787) (lf 16443416787)) (lf 3277107) (lf 918834390481076278))) (node (node (node (lf 87420906365067) (lf 9297861658262689251352) (lf 87420906365067) (lf 87420906365067)) (node (lf 9150418326558640242840) (lf 127552476479496) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1621357445551554600) (lf 909818389160411174) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3342711)) (node (node (lf 32437673631771) (lf 7379472335485979164702) (lf 32437673631771) (lf 32437673631771)) (node (lf 1630403) (lf 1107962482066276364) (lf 1630403) (lf 1630403)) (lf 1135043461982863540) (lf 927831143637172248)) (node (node (lf 1384489) (lf 7896161321232462676012) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 1098987168514752532) (lf 112713566560397) (lf 112713566560397)) (lf 3547567) (lf 954870334661230632)) (node (node (lf 11879686313) (lf 107756703195156) (lf 11879686313) (lf 11879686313)) (node (lf 16577650887) (lf 107763280150566) (lf 16577650887) (lf 16577650887)) (lf 3178821) (lf 954873083104755784)))) (node (node (node (node (lf 22541666230281) (lf 963883580894396494) (lf 22541666230281) (lf 22541666230281)) (node (lf 1499191) (lf 14093533217) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 14093533234) (lf 52232909905947) (lf 52232909905947)) (lf 3539279)) (node (node (lf 79724123619464) (lf 7527082313574408159256) (lf 79724123619464) (lf 79724123619464)) (node (lf 4094009373) (lf 9076842994153359736840) (lf 4094009373) (lf 4094009373)) (node (lf 13429788191944845393964) (lf 9002956955159259398182) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 878285499884830736)) (node (node (lf 8043492070650799079562) (lf 8043591156435308150824) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 963883583378350274) (lf 10066509844) (lf 963883583378350274) (lf 963883583378350274)) (lf 66528440393833) (lf 918823944650850332)) (node (node (lf 1342130966160048171) (lf 954862085505450036) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 5436465229) (lf 7305658333195195957270) (lf 5436465229) (lf 5436465229)) (lf 3326235) (lf 94568939765804))) (node (node (node (lf 13624270987) (lf 138551552360572) (lf 13624270987) (lf 13624270987)) (node (lf 135801968320663) (lf 1107993268392067105) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369885) (lf 134153707094086) (lf 8389369885) (lf 8389369885)) (lf 3473761)) (node (node (lf 30238650343447) (lf 954846692342661144) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341807) (lf 9076473701182937939980) (lf 4228341807) (lf 4228341807)) (node (lf 13577380161132188991536) (lf 1044942872669356082) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 900827137522073616)) (node (node (lf 1302559) (lf 8043735271623384268840) (lf 1302559) (lf 1302559)) (node (lf 110514274869385) (lf 14093533204) (lf 110514274869385) (lf 110514274869385)) (lf 16913416410) (lf 900827138461597726)) (node (node (lf 26941189349391) (lf 8043744286519220420662) (lf 26941189349391) (lf 26941189349391)) (node (lf 8929206034056095482002) (lf 1107967979624480790) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3195179) (lf 918841538447507508))) (node (node (node (lf 918828891648401546) (lf 6420178585559972954128) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8120639529) (lf 891787497707831304) (lf 8120639529) (lf 8120639529)) (node (lf 2900074) (lf 135256305746036) (lf 2900074) (lf 2900074)) (lf 3441009)) (node (node (lf 963870386419851410) (lf 7527046286976412385308) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499745) (lf 129751768203276) (lf 499745) (lf 499745)) (lf 68727597867061) (lf 878296495538143256)) (node (node (lf 270361) (lf 7379535393577343860780) (lf 270361) (lf 270361)) (node (lf 8043708269824413548682) (lf 129749620178964) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 14093889002893308837950) (lf 810740302842593320)) (node (node (lf 3288719377) (lf 630578723279699976) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 108861986488346) (lf 1761367) (lf 1761367)) (lf 3424565) (lf 963877534855512118))) (node (node (node (lf 113810124972175) (lf 6641539518842936737816) (lf 113810124972175) (lf 113810124972175)) (node (lf 33539064422427) (lf 747672307753074696) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904835670185) (lf 7453367402570055188518) (lf 136904835670185) (lf 136904835670185)) (lf 3506553)) (node (node (lf 1270064576834273307) (lf 8043555122140730982430) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 46734412161093) (lf 9529622542) (lf 46734412161093) (lf 46734412161093)) (lf 2023543) (lf 963877532842246168)) (node (node (lf 89464347826477860678582280) (lf 8043744281021662281772) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 112713499443340) (lf 1108019656671526932) (lf 112713499443340) (lf 112713499443340)) (lf 3260687) (lf 1116985077504344104)) (node (node (lf 16174686377) (lf 882787998994300950) (lf 16174686377) (lf 16174686377)) (node (lf 1108003719927611542) (lf 127554489745446) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260743) (lf 981894683016511560))))))
set_option maxRecDepth 524288 in
private def p23246 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9e414286830c6e2f9c33786110c5216b420b861b17260f9c286851f0a8e134462d45ad87660d6c1f383851bd62e4a00cc22d1c16117c32486830b5a0064687828517c605b413c845f0c9619c432d864f0c6e184432486830b5a06ec0cd8e1503862c4c01e81bb06b20d6c1b8838515b605ac0bd8cef14e9006622f86490d0616b41168d0f0032385e0cd816c8c9b00dc04b805e8033343c13c822d08be193432e85d7040a117c32586710b82067c0dd865b0032385620b849b8a86152424d8e13897612d2708cd9f1c1f0bdc7074d9f97162f7c30dc0a70296367a192c325171615be6f58bde8033070c22f864f0c6e18a430886490d0616b41d983b106b20d6c1f083e3073e0dc41b583930c361a4c2b7816b02f602ec00c4e0f87360c92705c22d08be343c324864d04f60a04341865d0b5a175c102816d037a382c0b54e0d873637aa705ca23144a095c17285ed0cf616e40c08e09801e2d026f5c03d1bd533a61f28ce89c0f02a41224cf399e60d6a702c4d50a7d380e67285d49c03147c2864dff863637f628685ff0ce719743394dfb882e0eca69ecd3d0bb537e6300831a9bef029c0a580de9beb087c6814df387c6346e68d83b29be318dc31483b29bdf345c0b54ded8456340a6f5c14b012137a61c2835a9a7f34fc0b64de7845a34ea328c65108bd37961ef831a9bc7123466c4de18386336a673c45f19ce0c5a6efc15d016209740744ddd804207940238dbe898b159c0f5846f0989376e10080a28987159c2614dd9854615321b9c2ff07460dca6dcc15b073e01b431ac45d1b7205222d5c56508b9108e0a284230c6a16aa099c15d053e011c0994dd78ac610dc271854e86bf00ec1af4dd5815637126e9c0b1087236da12fc25f0301161e33286430b0d37460b184668d1b10fc151854f025e169634686430b49373e267846681ab03540054dcd85ee119a6e5c2f7072e0d922bbc5770b5537260ae80e90b4204ba6c6cd8d0a7d36de0af8db69b8f029c6e2c0390015164e33d85929b87034c0054dc18bda0b926dfc15f01d202542c9867b0b0535fe6bf81309b7b098429180e91b7719fc2cbc6430b2d369601f800a89bf137c6d24db98b4e18e22c2c45d0b2619ec31e45738ae6161231ac5770c69169e34985a69b6f03a42d081329b6b17546d9c6830cdd36c61d78d13040936be1a5830a9b5b339c22f4dab842a17742c846478c8e117a66cc45f19b20d5a2d0c5a10d121642330c5730cc116f62bb85bc9b53029c0054da783da0ea42624da5853a153a343c6890d0d368e26c84669b4302ac0054d9f807a049a69dcd1702d916ce2d98d3b06313676115856887fb0ff40874d9b815600f4005411985a604640ab410f85ee0c92085c10f0216002a6ccc03900bd190622e864107a5365e26b84669b2b0aa416782f28cf30b5433c4d8b9b1610aa669c2f105d2334a6c9c4d108cd048e17382168243048c00081209b230bd46c2835d08120c3a6c7c22f04662b9a6c6c4d5048917ae2f582e499b7117c66d819e9b1713641dd4d8985ea0c326bccd7905c9361e0b1818e82eb058c0ba4d8586760e726c1c22b16b1360626a85149a2315dc322467982de09022c4cd110b1115c62b886789aff11742d086890c750f3e2168441079d084615e8210879f0eb422e83cf0c8318ec317c6890c5d15d62ba864108b935f622485070af3117431c85790d22157a30ccc410b930f946294497854210ec24b81ad06e6172432186189af7093c28382e50abe35e62f48d778d261a426bac35d085535ce341858884230a4c127820305ca35cc10845dd8d1217726b9c5dd0d1217aa6b8c1010c4a166633885988bbf19ec2ef4d6f89aa119a6b6c203166d35ae1c683169ad30b3c1474d67876634c669885889acb166c2e1c65d0b85358e246819e96bf12342448b5e9ac312340d045c58b8a06826afc48b188d357617a84669ab734c42d64d598c1a18926abc57d0bf934ce1f28d33063115f6338857c9aab1a4c2f0431f85ee0c7a2afc5610abd354e34485a09aa3159c26182e50cc2198c2f74d4f800a0c926a6c6930c35352e68b81689a93192422f4d478b5e162e32e858a8c0318dc30045c78386068a2b6c56d0b8d3516246835b1a8717140d14d418ada16ca69fc5b31a7b0c6c69dc56d0c0515ee341857a9a5f0e3469745698ad205b269cc5fb063534de1f18d35863634ce1d985fb8bf634c634186229a5f12242b5460d8ce21832696c3c71a3934ae17c8377061d34a609480fe9a4f08b41f18d149a4b12f42394d23840e348668983b09a3f18dc3144d1b9a36117a68ec45f0762346e32686278cba189a68cc2851a05345e22f85ad0d06192268ac3b30412344e31486370bb1344634185d49a1f08b4681c45f1a0608222b4c5ad0ad217541044d0d845a0822685c64d08bd3426681845e9a0f122467b4cd999b21832682c20f08be081c681c64d1a0319742eb4cff99ba068267ec36719ed15ae2b5835a8b8b171467dc6370c2133e61b5835899ef0d642b5c56b0c1933d618d8cf399ca182a2fbc6810bed33c601b8cef812e0232676c23302d533ae01b800a99d3117c18d8ce78c92339634185fa99c7117c66d81a299c319c42e0456b8ad6337e325845e99bb117c66dc5c119b319c43254cd782da16fc66ac6830b59334e0b181d699a30e940f5846f0985) (ReplayFast.packedGroup 6 0x139c28f83cb0a1a08bc58f44e7972a2d1411786708927058c6c28a250a3e143410f817315a605dc10184750926139a62bc171096a27760ff84cc8b57337c3258ce108be33ec6a4864902c60f8c1f389dd171616ac0d58ad718ae06ec0d18e1317be0a1460d4e13814e36146bdcc29002e2cea62bcd490c92117c67d8cdf19c2192c1f189dd0b5606a40d38a191436342c680816302ea05c410f81771836288c1028d030a3e14841408c3f0bd634942ee8c29002e08522d5c163033e06ec0b881771446147c61f8d2518520dac2d549dd87be337c3258ce108be33ec6a486490646043c193838506b60d5c1d6849b092a11cc23b850102ee05c4258840913b928966928dc515c1288e70984748447117c67d8d1f04462f94210866906b60f7c1f18385021e30ea111cc2102c6117c68f8d7b18760f8c1d98419083a105c1d78d0b1a02337c3258cfb144a288c70f81a70352315c617836b06ae0e141c385430aea08a411182e498af349462b83cb1681387e22f8cdf1a3e338432581a1033e09e40dd85e09c3b087c0ba4d7b82c6117c68f8e1b03562d046bd83af07920f2c6178d2518ad35ee1f38d7a9c37337c3258ce108be33ec24dc1a1033e09e40dd849a9c2b19a41ad8de987be0e140874de788420c84191838507be37761ad8d590cd1376621086691ab217ca6ebc1d302e10e260cf8357093a06ec1c44dbd8796083c6d84daf884219a414286251a2a338410f81a3037605d26d4c327070a0c826d3c0171681361601c82f5001535ee5c8866f15b9349617a8d929a23147c668cd491b661432623c3c7075d282e2ba86988a87082413c85430966152425d84989413087c28646939bd6186c0dd82790345173e2e785ee8d2311cc25d84b28d1f147c1e584e88923147c272849108e506fe1a883ab037d1a361c283568d13347c1d74683807a36a2340c357064e19ee1b3830a8cf3138c1034671817602d41028589019519be17b8dc68cd71084142835b0412176c309449b893612e420b8de88cd310841d94663871a0c6a32ec3b30cb7105c2a34655858e35ea211c15b0845194e1d38ddc8c8715946de463784ca19e2303c15d0d190dce21a83728beb158c6ec44df8aca137a292c5650a4904c60ae8130825f0574097412b82ba04aa096c15d025915762b0855c8ab715842ad45238aca148a04ac1610129024e0b08092897f159c25f40e982be03a2072c15f01c9039e0af80e68a97158c2a5454f8ac6153a2a6c5630a9913062b384c08ba317d42e845cb8bea172a2f3c6430c0d16a632185a88bb7179c2ed459f8bce167a2c7c5e70b1d167631b859c8b1b18dc2c646178cc6185a2e7c6630b9d18ce33d86328c6319ec31846058cf6181230ac6890c29178e34485e28c9f1974335459b8cba166a325c6710cb5192634186548c7f1a04334463d8d02194a22fc64f08bd117631f845c8c7718f422e46398c7611722f8c63908b90b962f882e48bdf17bc172464585ea33aa0a1c15b028505160ad8144828f056c0a3414982b60522262c3a509890d7e17c835e8c530a746eb46118ace369a185c2f506150d8617c8360861f0bd418743bb85f60eea1dcc2fb07710ede17d83b68be712341ac45ed8ace3342184c2f506110c8e17b832286430bdc19043bd85f60ef21dfc2fb077d0d9617c836482e3058c0b8436385f20d8a0b9c16302e517a617a8dae8b9b0b942f685b98cf616e22e1c2090b8606822e0c5490a8916ae24e8357071312ec1c284b684f70b9422e8d110be506fe5058bff17fa28245fa8c0108be1924327864b0d0618dc338866f0c2218a42e081bf0346067c13c827b05020a140d38bd71b0a0ebc1d9842d082e10742d5822f04462e0c1728c470be62c1c2fa8645071211722d5c50d0a3e151c2688c02837f117c32786370c52184432486830cde19545048a0b1bce08a411181bf034e06a417285e90be61a4c2fa86910b9a19140e38d25075e0ecc216841d0aba14242d5838987120da41ab41bf845e2e0c111822908be192c338865b0b82193c31b86290c221924341866f0caa282450581a104f209ec1428bd7188e2c1c0df82e50bd217cc34985f50d2219143478d25075e0ecc216841d0aba142428f85ab0a960da424f4d259412282c1ef83e107c614145fc82f7021e0c8c1c2832706b6349420c845c988f311c6fd861a9bcf06ec22f864b0ce2196c32786370c5218446818279033617846c2c3df07c6311c5fc82f7021e0c8c1c2835706d636145fb4c4787be0f8c7078bf88b5b006460e8de7038606ec6218c471622343c22f82790336193c32586370ce218a432d85ad0bc338541d945ad87be0f8c7078c36803300646118c1f0b5a2844509845f0c9e192c31b86710c2218a42e0819f0346069c0d48d3b0462089417285e90be61a4c2fa85e10c8a0a1c21083b307620d641f0843506d211726fbc2e5050e35542f445ad838607040de8c211616117c32786370c5216b41d9842117b6386c10f8233170e029c0a58df7080e036270dc45f0c9619c42e086490d0619bc5098a110a1e1434290851f1c3613446124e1b882e10742a3855d04f21a440d08693035238662f482e48b5b0f7c1f18e0f1835006600c85ac9c170b942fa85f28b5b08b462a8c4f0b5a34ea2ebc2090346170e2e185d68b5b070c58b81bb045a117c68786490c9e)) (q (ReplayFast.packedGroup 6 0x30a41ef8323091e0d041114a1b801e29da1f0cd59076108a6114801d091e088c6b081ab1c1a39841f04599801e29ea1f0c1631b3e2b5c60d8daf1bba2f7a114c01d091e088c6b081ab1c1a0bd40b183e307ce0f8418a8a1b15ae371c60d8bdf0842341c210836706de0c3c1e083b10c4a18ac2cc8ce10c1a176c114835a9c1b0cf472c832107be38c26fbc45f19be33ec670864b071135866b08e1e9bbb0bd46e38b8b1c6a2cea6cfcd25187d358600e848f0446058c1ef83e31cb20c5460d845f19be33ec670864b03420e24142837117be384c56b4d55839606160c281709a770f2c1d74cef83160d1419184070069336e2108ddc99af0d2c6c4454b8466033224ec49d093206a42a545f1867e36221c7c33d06420e1433d835686d32fdc192c017166506fe119816c80e735cc066401d837e395c1928073003a08cc69d41c1845a175a00ec1c100e600740d481a708be337c67d8d1f19c219a40d1827906d20e3c6fb8c29161e0dac7238d9e871f117c68f86691a9233547348321068a05b41168231044a0a1c6aa838f0bcb005c0088a58871f285c50a8e1886d3117c68f86691a9236cc66a857b1c2205b41c7822d0462089414385e50bc616a434a81450aba01bc28481610aca17aa0e0c073003a06a41f183df08be337c67d8ce1034609e40e08e6d18522c3c1b58359082e10846cf41c19a9233541f183df02da08b40e08385021e306a0e0c45f19f60d6c2108e1080e700740d481ab034e070c0e0807306d208cc6a4845f1ae636cc68f80cb019a143c286866902be098422881470ac217862d482e486d300740d580730352069c6fb801d035601cc0e181bb08be347c334836918522e2c5878bdf1cbe0e146f543699cd212e2039c1c303760f7c1f18e6d15ae30a458780371cbe0da41c28cef14e1007600e823319ae0f9c0dd80728adf0e1409f809080e7117c66f8d1f19c2192c2f082791ac1007600e8cdb03760f8c735401d803a336c0dd81c300e630a45c58b0f06d6397c6ec83850add01ce0e181bb08be337c67d8d1f19c2192c334838906d62e245868e0d17b900761ef83e10be20c8c0878e6d068a0e140e18e5f033e29bc2df857b19aa01cc00e81688be3337c67085f09cdb043c734c3850736397c5864325837e395c1928e689cd71a246a443258352069c73183251cd637de6a4845f19be339466a8d1f19c20c6c3348385097206ec0b681a3045a08c41128a13142237da735cc1b045a306c70bcd491a06335470b4e69837e395c1928e1e8d13339432d831a8ceb1a2433a4e678ae21a5a731c33d1cb63962708cd4908be15ec66a8cfb00ea05b41ad82c5045a08cc20e8287028a33762d485e4864b0bd41ef83e307ce0f8472c8e1119ba398c185836707c60f9c1ef8d4908be335467d83570be60e1421083250336306c116816c9ccb070c0b64e639cb217c622f8cdf19f6192c2f84e1187be39641f1834b06d229c2192c5c703462c3c0dd832499af335c0cf436987c6003c59d417986de0da46a6816d02d607040bc827a9a9b08c4112827a8be3286450d81a1033e0e2413c81c306de0da458785f11a9a0e4c1ad84170842384272cc33d0645395e72c8e5717f2398c5fb8d4908be339468f83af06060c62731ce571cb22fe4730cdad093636241e08e3a9cbb36b418c4e579cb206fc72b8321070a397c72e8bf69cbf0dac66c4e5d9cae0c84718c3851c62117a72dc4011b1138c667d8d1f06ae0d9c71883089cb306fc1f18bf907be0c8c72bc345067a39565348e5380222fda728c26701b506fe1d5848f06a216b40df4e4f864e0f046c44e4d97ba005c5974e4b8a1a11c40b54e49864e38c46c44e47882e0d62722c50d0a12390e2b082c71417282c2ae4e4187660d4c18d45c186620c6224fc1a1093e09e42e04e3f87620d9c1e0830e88eb143423a8db9843e05dc0b94229850a082408081a3045236e2274c51f09d138f62d58e289c771a2422f4cf5871a33d41ab4e3986160c3c19383c1063238de2fd83ae9c6b08bc6de4e3382960222718c3c1075d38be0ba8171029e38b613282449c57108467b45ab851616aa714c4d10a8d38861c28cd8960b081405b83ae8d1b083c10245ab851a0bca290c2b70279139e27484bd8c7e174a24dc3270631124e10584f886670cb418c431587c60f9c5c542238446191c31f8cdf19c2117c68f8cfb1a9236cc324857b19ca058c2d58669093638840d381a918ae06ec0e981a309ce087c15e817302ee11d428f852106662fa45828bdf1a4a0c5469743338a4205cc0bb81a90356069c24983b3062b159420e8419062a12f423b832b0666286413d44bd8aca12f218acc29142a2c3413d838d065e0c5223ac4750976125434684b289270bd424944e784f2143c28682c10a3e0ecc20e84e69c4316ac70f465b870a12e224dc22308be347c2d586690c8e18fc66f864b19c233ec6a48db30c92058c24d8c570376068c13c8e211c52147c5f484d11a4a2f741b5865b06b138a6286821f02e605dc23c8475064e125434683209c4306ac17b84931c41389e60c8e25802e2cda710c279075e3884711c3c707962ce2710c3b3082e0ebc2a384d1144b30cc1e48b44897b12f413d815b02c201bc4f344e78a1e143432e85610aba1484268869b1452382a249c1631a4a124c05383af09ce30941e58b3689cf) (q (ReplayFast.packedGroup 6 0xc6a6fbc32b19cd142628f85089beb0f1c71d4deb81a605526eccdd90a1d142e2858dd98ce6342a684cd090409348669082049bab352432484789ba300ec1bc83609b5310342038d8a9b370b640ab4d5189b2109c05583bc9a9b0c9c2424d2f85aa341e13382429a0b07cc0524cff83763872348c1bb03361a4267cc3e30635288e00b8b209443380c10241c1850a070250bc6870bd528560dd821f0bad27a60d58cfe93cf08b40b5469385a60a3a348cdf502e91a2621380ab04451a06152828e8cf708bc104464b899a0bbc2ac45c785f637522d7c2fb1b3516b60aa80908a97074425a4543845a081224fc3c716ad127666f845f0c1a1804123449b8ce616ba24cc3e31cc112465f68017166111d62108cf88887376433483670c460c2c672849a88470f9c2a5441b87c60c621fecd790ab9045608a800a87d3108466f845f0c1a347c70a43bf896e0804046438f864e0f7c191438989b2058c17d8466803b00741c3c011001e2ce200eca6f002e296200cc01d09b20bec6e8801886df151c29f827f85561562112c18b0069007600c801d044a092e6168231802e2cfa112c163003a0bd46928c5119be117c670860d0c9618041fe8adb046231341c78c39044a0e141c68b1303a612e2118c51f1a9236cc3248cdf0c1a33842be8163046206ec0e981a3033e2c4c23a83df049630e41f6838d1a5e2e3c03a8dc701f62f8a125c10f06460e141938357092a11ca123c38d044908c60b88177144508a612582e9048d0896340831682f30a146864019845205e472f8019071a0e1c13f84d919be18341b58359082e110c1c2845f0c02192c670849f034e06a41128e171c4908961188225045a0dbc055838886df08b411982250462105c1b5822307be0c64195836f077e1a4c5c343bf845a08941188389942628445ed841b04f50dbe4f489e704f635442188498803308a40bc8e5f070a00642488d4919aa108a13fc1790452337c325860d19c2006400e8c3907fa2b6c72f838d16260e1c50f8a2119be18341b58359082e110c1c2864b19c235241c4827f034e06a41198d4d171e106c3498be284ff0e34589838519aa05b40dd8cf1037b004453a4179845200641b7849d185205e405580a917ba2e242d68c1882f305e41168c1882f3117c3008d07161a337c670860d0c960ff456a8a15142e352466a816d077e06ec0de83df07d2088c20b84270be60d6c5ee838519e229bc0bc827f0352068224ec229093a35242e38007015602a4692854304660fb41df4543963e2e545c08543170d171e22f86010b8e36a21dfccd5077e05b22e3c4d9064e0c641ef83d5077516b61198d18893b08a400c849c8a870a14682449d9b52352466a83471876306c116816b02f60d245384491845a306a1b7c01d06de30b21fec1ab06e20e221b7c2290032007461c836f1a92337c306832719aa0c2c60f8367045a0d5c0b68313077f06ec344436f88be180400e8319062e0fb41c2838d171e2c4c60f8d4919aa08b40b681bb1bd634645f1422980322fe41b4801d17fa337c306822909b2362433d8bf507b20d645998c03082e341413c85468453117c3008327068e2ffc11483df063108a619386470c7e35243248cdf0c1a00745fe84d9077e105c21385f317ae08a41dd80a917062fd41178d1884530f041ec8491180500666fb801919be192c306836b1cbe0d6420b8d0b1a020e1400b8b37045a150a00ccdf70032352466a801d04520dbc1fe8b89088f08cc211c16d037612e21b7cd4919aa337c3068ce10afa0e14734835706b6070c2e3836f02da01d4118823301f6111c211422999be18341148e20863b003c5a2422986ce383466f860d071e0d9c24e8d490c920c9c19f831d0d22147c70d849508ee05ec1148a7a863b0e1418e835b082e0efa24ece0d067e286c5a04019803a30b4247835119be183400c8357070a0c8419e85ac80330d9c24e848f003137de6fb83689c2729a40078b329bef00745fe8df717fe337c3068d490c92386c7098e2186ae0e1470fc33b0641384e1b384951c1a0c9c239851f0452300a706c3d5061137de19e8da987aa3622683c38d1a5e0c6c20b83df044528161b3830e877f136417d83be893b0cf418543bf84460c1e003846684530f64187422389b20efa00ec2291a0e38346ec801d02c6123c11184691cbe337c22f8df70c1a192c68f81a706b2107420c83af078e0c1c5018a0517d2364c17b8bdf070e18e422e86870cc2130c24e43079c1a08a422f8cdf0c1a0d6420b801d091e088c6838d1f002e0c1c1d783c7167633d46d440998132016a6d4cd55168a2bfc71e81d3031205c2183c16305ee005c18383c70bef364c5a24307875e1894310860d0bee0d5c6d483069c232ce46eec00f14dd08a61148d071c1a00746ee8c2919ea2c340e98e6a9bbb08a46ee801c9bf30e346fc4e0d84520dac7068c2908be347c3008d071c81383600e822906d6377624782231672003c6778a6e9b3f082c1024d079a0e0f8c114801d091e088c6cf83151c5630a400a8bdf014e35546148ad7007237741ac8417002229c40c5817102e6074411a82f30b5604d40924ddd97be2b5c01c8d551852123c1a886130ada0044538818b02e205cc0dd81d1046a067c17981a5026a0df40304d9f9a0e0f7c710810e9ac330640088a6c9a0f007411483e306d6) (ReplayFast.packedGroup 6 0x3d6e1428f5a8d23070c2b441a3850a068434881a29f2b10ac2a34f4b81ea3d2a7c9c2d302a933ce1c68cf30cc52e067c980ab01522e027c9cbe3014e2e3a7c8cc2d01522e227c7cb89014e2f7230bcb8d014e2f8222ec61708b93e3659080a916a52cc65988b209f1703d4056456f837615ba039c07304113e261f286689f0f033407d82089f0b18bc6dd80e69f072c7c0548b3e9f0308ac5994f7f86563c927bec0ab167d3dee62780a9172518c631883d09ef30f1c71e4aaf802e00545574f77802e2cf2558c01515613b7e0098b3e9563005c5584dfd9bfa3b7a6f2c3851bc93dd60098b369edb3db456a4f73878e3a822fdcf250bf63a827b8c48b13d13dbe568801518113db60098b389c6f0f941e38e371e493dae568801316693da6050802e9ecf005400b8aa496c30f245b04b7d87922df2598c0a716613d960bf85bd0ccd2d861e38b609ec704042ce85d89ec310242068e409ebf147c1f6822f1bfd3c2e1078f0a9ebb08ac7324f5b838636727acc01716893d5e214836480e33cbc0a080709eab0e147984ef787c608b40b58ef70b613d4e0ba826502e13d460fe8f3e80e701cc2ea4d479a8e108a7a7c097005d3d3604b805a9e9702f40564b7d878e2df26abcce51e5d01c66ab807083430a140d04f49963e3d1e0538b2e9e8b0324066825301d1180e301862b1bf53d067a08bda9ba70a5c6e943fb87f636027a1c32b14ed3d060538b869e7f05c40ba826503313cf6610817b17e93cee59d800f14e13ce60078b1e9e6f003c53a4cdb8912336a79ac0f3005d3cce0f982f29e5b00047964f31837633c2797c3e5063534e61f28d391d413cb604b8cf101163cae16c81549e53005c58f4f27879638ea792c3e506313c8e7718b0c81e703cc20880329e4304e402d4f1f87be3bca78ec2ad03693c6e15282189e330f8c2a18d139a260eba78bcdb51c013c5611d81d102e93c4e155828e9c5b05d471681709e233a1402f4f0f8a3e386a786c2a902713c2e14282069e130b440ba4f07830e05ca782c2d909713c0e0f980a289d704d417941af836206bc17944bd897a13aa780c421050a348a77fc42106b134c669880ca9dfb0e543094efb86823be61fc83229def180468f8dfb86360e146fd83649deb0e140dc4ee986563ba2111c4250445356e6ad83ae9de70d141914ef19ae6032a777c3e106b13b161f28ec49ddb087c1ef8eea9d030e540dc45e182be178232ac5610ca9398616782449cbf056c7304d7f887a35fa335c4891cbd190e246866a8bdf0af42f7436180760d822f5c2930bd513060af864283db07b4260460784b23a020cac5630c0d064e0ca82f1032539fe0d58e7e9dd7135428d4357891a0d5a2fac43f0be93b0616b8ec0861b0bd41864ee9878e3b9e20d8ee587c638da771c01715fd3b8626384828b0f0bac178824089830ea4049858709813b7e1f68318898707bc0eb41e183c2130a2f7c293049e17ba76ec1f105aa05bc0eb4edb85e23b6617782168c5f098429243d3816203a41e9862f0b213b5e01d83628c93147c3244ed587c638e2769c4a109653b4626384b48b4b0e641b244c183da1302098c5a502613b3e01d837906c5168e2d180949d9b09646e94e1787c634fa319c4511c2d0fbe31d863307dd3b2e2b985ee8bc302fc12985e102910d861bb8e2b06c60d84764cd910615388e1f18d3a944b388c51248c982ba05840ad884f00522322763c15f02b60f940644ec586563972761c4dd0a453b0606b81549d7f00d40514ebd86ea0d8a75dc23f19853ae615682169d6f13542a345c589a215442a2437183560dc42e24eb5867e0c8a111c4d9044610041de4eb387ce3452758c52709ed17162f9848d0b893abe07285931b81051e22882cd028d3ab6135826302e506e61a28320836f06dc17781b89d57100c01a42c980ce0b240a44ea984c2148a753c40908020c8a1b0c03f072e0d82752c6870b6d3a8e1cc8360847308e40ba4ea187ca0eba74fc1f301020282186c40f08160c3274ec4b309723a6e0fa84cc9d330c3c204830a8c270c84201810e8b3f167c3094cc383a605d265fccc3065a32fa32bc517080a146a23cc51f0cae11e274bc42504453a560c581709ab30d6c6ac83b29d270aa408981389d230b5c06b81589d1f07dc15382f29d1b0f9469a4477865611dc18b86578c02195a745c42506c53a26169811b02a93a1e01b80970c9a0174742c2b302713a0e259808109693a0605780e48bd70af412785ea83cf079c260408f811e023406b82d7007a055273fc48b033d39f61ba83608cb305ec23c865902d539ee201841101b939e61a384869cef109426c836300020ef273ac37b061539ce26384b29ce3018402e8e6f83f2028a736c4c7095915ee2bd8d7300ea37a40664189831239ae11b8172843b2ee41e38bb284370874176821a9cd303b4720466d9a3e19b2730c451059a15e272ccd770ab9395e0558427023d006624480189c8f118c29f811b0a81390604b80309b730f9c71d45a38ae6168a324c6491b6611e46dc850c8cfb098429284c30cc219f271ec421076138d609f81bb012138c601d800a9c5700ec1bb83609c4300846df4ce7871a339a70ec3e31c75386e1178cd09c2f0b342ae4d7f82ba0a7c0268d7e9c2b18fc3234d3f845a34fa6a1cd4306ad383624685d68cb3350432c4e039c6e)))) (q (q (ReplayFast.packedGroup 6 0x3cc46ce427d81ea0eac2158eb684bf154429f407384be0f9413e801100e616dc13f807386ca004400a827d04be0f942fb807314fa0c0c5354365802209f412f83e506ca14c42dbca73153229aa298c36504ff005413e825f07ca062c141821f0a623e24606828504fe0822298c6230c5635cc2ed80cd019608240708285005e2b4404b814116110d9613e832585f238a2039cff105f2058c141800b043e00ec5688aa3050a0504039430381f60c0a13fcea10bb109f6234825f042b0c94008801707ca08ac75085b10bb205b40b58209040a077413e8257030216ec2db85970bba08547b9867b0c45097e2fb827f04be058c00a801106ca0bdc0058cef14fa291401d85cd14b50d96008801704be09fc620836509a214c452f4365987e0d9460545cd85ee173252dc22f07ce2a3c1e38dbd1a260a1452d4a8f951e351454b4a99891a36ba298c0bd031605c414182d5048a3ab429884f907822d3a544c2f90b9b058c6c94365878e0c0e1428d128507062c0b9425f84fe02f4114825f06ca1734117830305062fec6f48bf285070bdc07a80bd09a2119c309815305062c1a181c22f07ce0bdc008801508d23eec77e8d9315120a142468d131f620c0c3e94a89981a19a43118d731ff1173600b8b5904563bf42e64365817a08a41d583ff18820f9c11787df0fba364a141c1410e6d097e13f846915120f1c5ba801700220d941f3822f1a260ebc141827d050a188c3158d7319aa36cc2ed80cb1fce081412c825f16910d961e38365153218ac2ed860f04120a145b14a99878e3de41d78f1f153117366258de9182d0d965ac822b16c60a1410485d91a3e0d9212fc50f0a1a06fc0b5856103ba173412f4b7595120f1c13f8c41169f37c46894a8984fe30fc0088b4f16ea33345448c96999b3eec65bcc49091a30525bacca5199a32dc1158de8969f00447408a7a8c1f08ac60243e185ee364a13fc3e102c6135413f80111b9a29c40c5817102e606ec10f8c0b08eb0a1470643e184fe005c0088de708ea0f845f9848d08d23f1c53443e189aa08ac1f08421045634842a88de9182511d623a822b169d11d626a84211a4215445ba83e186d6122423a83e10c1e0f046808d9f1f5d34867ef8eb10782082c6904de7802209fc7fa8ff708422a247bc86250c1a2fcc246835b1dea29a2544ca8918de0d142468de69fef08ac00880151fee3de4311862b1ae6176c10482851ff32b445358ef3068a0f7c06680cb028203847208b089fef08ac6f48c149feb2fe4115827f187e3de431585db041237c61428c0a84ff37c413f4ff3802229ca714c1631add09fe13f8c369be30fdc2958d8084ff3bf407a827f0a4e360420084d50a4e145c10f8d8107be3ebc7ef820b056208146b48e291be2176213fc2f909aa35bc0b18c3f078e2fe4605822b050a00541048ad70bb2347c1d884170a7e151c767827e9a9f38c456b4365872a0ec41d7841707be353c1b24ff182c6369617c8da49fdf058c0054fed802a2a8a758c4cf1d613fae2a884ae9ccb08b47324fab898e1202778c34d1cd117de00b85f6895715442554df586563b9a6a6c3851c0517de7d58ef10012001c59a85f707c60f1c6fa83af0916188c5a18ce51c060c641c2832b0966131c5a0431799ca335418b8d4d02d13bc600480071ade2d1a0cecb35045605b40ce82088cf703a477840fb87ca08bc1818ea11a663c942ec85ff0cf6162c07d80cc9b5736ac0744fe997be029c5c541cf8476073c0ba4fe782b6057c0634fe5864e3c927f1c3e3075d3a863008d1f1e4a0c0c7504fe1802e2cd27efc4cf0a4e13d27d5cfab16753ace1178eb29fb712347ed4fdd87ca38ec6a48ce506063c927edc42119ef33dc68e4fab87563eaa7ecc551095133de1828cf69f5736e47124f8b898e12126dcc0171b7135360bb8d4c9b733f6405e8f8b1b723eaa7eccf831b73005c6dc4fcd84ca090a7d4c01114f936e67e68fc5168e36e459a8f49168e08b46f48fa89faf00d401881fd03213f5631183ae9f9b005c7e68fc51fa9023e04784c70ad93f565a38db99b722cd27e9c009000e364a6dcc009000e119c7d4848d09a20bf46dc4fcd802e3f327e8cb83014e2f5a7e6cefd1f9a2d445988b491f9f12341f44fcd9e922cf46a28b349f930a147e44fcb8aa213ea7e4c22d0d2115ee0a0857a9bd3108414286431bd234521f0c42107c23bfa7e3cde71a8a0d145ff4fc580123f0e0038d6e9f8307e478e4fbf847e02b26f8c4171be13ef627a82b1042d356e0df83e71ab53eee1f3822f1a16340c2c58627084603ec1d944938a3a124a7dccbeb014e2e5a6dcca251b713ede1e386749a270f9c689867a9f6b005c5a84fb3899e3eba7d8cc45068a29ca2bbc5770d353ebe29384f89f5b149c28a4fab9efa2f8a7d4cefd16792ba600a8ae88adb0e6c0e984b6834719442b681a29f4f083c61f45d38ba618fc2744d45891a0a142108daf07be043c1c2864319fe35127d2c2351e0d3e8e1078d0896bb0f345ae4fa188523b3a2cfc48d166904062f9859f02013d8e7b182089f3f0bac0da4d179a2e39927a8c42906c5023e707839b03a6330c6eb8f9f1ea2023a7cfce0f0736074c6618dd7011e00ac1904cf1873633c233ac3e7045e19d47004f9d87ee3e6e1a183229f330b540eb4f978a3e0f9c70d4d719ae20ec2309c3970c25) (q (ReplayFast.packedGroup 6 0x58c12040f380b2013c08580d104ce0b5c506816102aa0564083813519d61aec17980f303ee07c4357819b0d65042e06882d70215013e02c82d702be05840278097006e1a7c34e800b01a6042e0818154809f016416b810b013a013c179813502ad013e506805902160274559804f00a63a4416b815f06a6040c0d6835f0016171c17b86ff040a075c50c8a1f046e08d41f28315172d0d7e66982ae86a7027416b8a0d02be054406982351f3206b41028b4f055f1b740cd86e0840b1b7c0cd86e2835b1bb4377800a8217016416b8a0d02be05845ac802f108e3b74424819b1096041c0ab405982be01640ad81611086081402a888300a621ec1da86d70daa04340858889110206b4442835f06a62872102c15b02be016436b86d5076a283426b84fd10f6125409e82a9055e081443f44fd856606ca26bc16102b6057c02c8843141a07e40f9887b10fa066c44083b502b6057c02c86d70daa042a1dcc2d51e6505f60fc81b280b301640be4205821a27d45138a11041e1714514417d93ea004c4f14111892a05f4752854c821b0444086800a80b30ed4133840700b20ee4506816102b6081435286a71b8e042c07988610c6e066c42f4205876a099c2038059077204d4506815b012e009c014809d00aa365417982d5040a1cec0cd8732840b056c50685cb09ae087c102840d09f908160ad83c105fe0c244f5872f0e62371c102472f838605c4516420582be056c4fe89f7146602ec10243b9807205840ad885d0e5a1cbc47e802900aa171c00588f711f2043420688ff11f60c2451e4059876a00e4203816102b6016402988650d4a1a9c4348dc708221034431830913f6219c17f89fd14720f941918a36876b0ee41da815f02c2056c09b8097108602243a38267019e18dc079474782c2056c35286a700151cfe3a3874500151ce639e873f0015172e484819b120113f6486819b1209135e481819b121512560d589e287730ed401b8136876b172c24a8029004e3a1450681370086013c04e8055076a0ee41738138892f1ce439d800a877306ec1338d9508b60b8c0ad82f3056e0ee40cd890b1212125c48743b984ce056c396872f0016033c52043b5892a04dc02a809d009e172c0148e8502b604e417382b7055e0ee447a81d7081a23ec18484d7076a27e21dcc1390b96125409b8055013a013c021802908b60b8c0ad82e7056e0ee44818901120e125e18084968773075c20684070646056c18484d7076a27e448887471fde033c7df8a1f062a28aa1dac163080e099c17d83b91fde0ed423344d7882613f21dcc3b9076e135c703449582c2056c24a8aa110c1199e51881c313e5172e0ad815f1542220424aca0d14060a1450841e785520a3a0d6ca0d02be056c0d6819b10f906b60b0815b02be210c74f804300aa220c22d82e305be057c0ad84b1111612540f386670b9606b25a7c097169d2d660178265152d2d3e16b8dc302a129060b88240947b0bfc1d68a3893f70bec6d049f993f628e44fc83cd148127ee4fd89f7079628f24fdc3c7079227ea54bc2b305e607dc54b4ab3820e2a861548d68952f07e40174a8f8aa215022c4cdb319aa33941f1822d1c96106a11cc1d1047108161028589018d297e18a83e51881296e1f38d670199127e24f8c81190a0f2c5a6449f94b6127c5a94a5b879a0f2464f467b87fe100c190465582aa022231ec29304ae38622fdc2ef027117e603f81528bc3080405045dd85aa07d417945bb880636222dbc4870afb12040ff8d868a6314cc20980dd01b6130616b824288e70a9410b43d384d609bc24343a982c62fca1c5c2b104310b161bb830a833b0f1c5ae4075802e005403a82c507160f943018fdd1a82176c0ce438b802e3bf459d42c580760104560427f858a178213ec4490ca9088621c83d2842b158472f41df85f2368a07dcf59186503260208f5080e701047ab407180ea09f41f2807306563dfc00b85fb1c6e34cc2fc85fd0bfe0f0c07d841f084218f42be858b1a0200547c3821f044209fc008807119862c42039c07504fa0f940398215188a2a64608407584fa0f942fb82f904fe058c03a832b1efe005c2fd8e371a6617e42fe85ff078603ec20f863d0afa162c68080151f0e00441108ff100e238c455040719d8e0f940a0807101923d141c584c10b2611cc2b3863a80eb09fc0b182f900e617dc00a8017001600ec559407187ca050403880750192077c2608dbf075211ca13fc27d07ca08541958f7f002e34cc2ff858b1a023e047c34215842a09f62db827f0a6209f46a285cd189216dc13f853104fa351417b816300e631147db8d6f189516de13f82f70bee14c40b1800b00760054298827f00e62b740b182f70b9a2b847db8d6f15c509f62db827f0a62058c00a80730bee30346088ad10842167c58481410b9a30541e38fb71ae2305c13c827c8b6f09fc17b85f70a62058c005801500762b422cfc2f719d515a600b8b488a6309fc008853114d629a41428f5b1bda2944246861314e514c613f80150a623bf42b48421002e167c67b456997f630341158f5b050a15a458881bb19e114c65688acf050a3d6c6f68aa3091a184c56c4365802e2a9a13fc27f186e3f6c605427f802a17dc13f816305f2353a13fc27f17f10c0e17c8d6e84ff0054008827f161e3d6c605427f98162b5c53882850732) (ReplayFast.packedGroup 6 0x165c33f8ec31d521e7426d838a867301fc76c80a2866f118c0b1851504510c5636e879b0f2a118c3c384f909c202dc5a242e382c6064c3ac8471004a2a1c54f822d152103e607c8dc885c3052c06d42df8baa188c582410387c617542ec8ce51a3e040a0c3cd2b1c560f046a641838306061c17942dd856e04e2124ca6d14f6083c52c422589a60f640df420585f6368a0f0c66b189d071e1c68e02837f16ec1dd41ad8fe21fcc2334181878e3bba0bfc01114d50546200831e8277108c71a81be826f10341124119807e169208ac48d06b5044617a8d6e821712346a14105807e3a8a081ce49083503f61e08e0281e702bc45a40d38b6605b2068c55109ed033e1ba830a818f0bd47e1409b867a3622042c4171ab1020e28f865880f700fc0484079880a102c1dd406f830607240b84059880e10341dd405185d2048a027c2d701ba054a016c0dd02a900a6028826700b20b5c068824100a2016406882d70052099c016802702a100b6027805100b20344133816102ba0b5c11a802900de00b4005840d10ae05542d78117080e216c42c8077875a287a016c16500a2016406882d700520194133804f08b60b8c16e845702ba05840418085007a01dc4288a4110aa3b0442c802d10a60c4c1c981c70ba2187a037c6a3004e01f40b8405980520144027815d02c2056c427870f0e1a009c02c80790016375c06782d504ce090202cc15d009e056c0288161109e009c4608029012e1c34464870f141a116c17182e108ae006c46280c70c3a034c02c84ff00de375c04d88cd00f6002c067822880df1c34387806504ce0cdc30485bd02fe05941c988cd00f6002c067824905ce0b3c0be88c70336230a02cc0c70d16056c0ae804f0036014401488c902c2213c04b802711820164469845b08b20b8416f840d119e01bc19c82fd05fe232c20988d50706123c25088d709ba153a037c5e70cfe01ba063c15b02ba013c00d8051005223240b0884f004e230407980c7119903ce2dc815d02b61c343878161109e0b8c170807b0016033c069817f01e6059427f822881e715c40ae815b05c201be292806e818f1814027815d02b601440b0884f004e2304464845b0036026c069833681370c4c063402980a2013c0ae816102b6006c014809b109e232401385e11182234c02cc46f00b216e432f85ec80b30b8c17081808053014402c8051009e05740b0815b109e232401388c10052034e238806f88262352014c15d009e056c0288161109e009c460809d0052034c1ef806f070a283400d80f302ca3e6446281c313e23bcc4f68485098e199c24580fd13d617a4162836719b227ba07ec2e305c203f42dc818081fb27c40ae815b0e1a1c3c1c2845b05ba115c34b865f03c2234c26388d90cce157c1f6866b13ca27bc0678e3081e705740ad88c105c60b840bf85b51aee05740ad82dd08ae157446c406f80de034e0ae815b009e014402c80c7880e2342037c3df021e0144027815d02b6026c46488cd062627b4506805102c2013c0ad815d109e009c069870d0e1e087c037857f0b16166c0638dc7140e28d414280fc818f057c0ad80c71401034e0dd81c302e228ba04dc05100b30b5c068815880a3013c0af815d02b621b416b805902b2013c02c815d02be056c43686d102c2210436980d30016026c43781f900a2028204dc15f02ba013c36886d302b621b40698a0d00b2002c0b0884101e602840f9809a81e705740af804f0da21b4c0ad886d00b20b5c6e38156813721c40cd811910e501660ae815f009e1b440b0884102b621b436980771b8605740af804f02c221040ad886d00fa21c4506805910de066c43982d7013603cc17982ab1d123632079c15d02be013c0b0884102b621b403e8871141a0164437819b10e601dc36886d305da04546b4405982ba057c0b0804f1082025c02c82ed021501660ae815f009e056c43682d702c2210404d82f3056a21dc04b845905be0b7422b824509fe06dc247854d0d0a35dc2af8878809f016402780f3020604da079c0f3009e283422c82e305c20b7c0af816100360c5409d8165020a0adc10281ad108e2114088884c835b06b408282a9076908160d68105055204ec18a80f300b228340af816102de135c1a941ad820a0aa4177831501e6013c506815f02c2081476e81ac840b03cc0278f688277013c02c82d7092a0814275813b02960902275c205062a03cc02c8a0d02be058415483b50d3e1a741a9808300150ed618a80f300b20ed450644d780ee0aba102c31501e6013c506815f02c2041417782a91f3206b60508352820b016424a831501e6013c16b8a0d02be135c09d82f3020a06b410281f303e200ba24ac31501e6013c02c8a0d05e20bb41328f69092a135e083813a892b00bc1dac07d00ee057c157c1ad040b0814157800a86a72124423819b10950c56079804f00b20b5c1598a9702170bc40d940f380b20b5c13380d1048203cc15982f3030607bc52040f380b20b5c13380d102160d4c0278241020a03cc0b083150d5e3fba18ac04f0a422834027805902160d4c18a810506be0b5c13380d1046a002a1afc2f905ea0dfc2574353809e04da18ac495144d054603e8a4081e7009c068826705ae03cc1dc8a4081e7034413382d705de290403e80a0809f016416b804f04ce034411a80f3012e02742758150846b))) (q (ReplayFast.packedGroup 6 0x9f214bc449075a314c50f8507134e0b0443240f991aa161442584f1119a213414b815d0c76225c48a897f12c6009407c463b8ac2112446883a3112618ec44a89130b26009407448d592ba254c4c1898112ea25944b6897d04060eb417f8cbc8b0b1614466c95512ce252c4b4895f119e25aa2c2c561119a225c4bb891512e225fc4a8815f004a10d41d184450b0a134a466c8cd11a1224e1d1856105fe10d4469889312b6057c1e748d3889215841638507147e15e2466c13d00862332468c96f12e6255c4b0894d119f0eb428382031989233622485610746232c4ac889512f20b1c283815f085e15e2465c3a313f211761b9843508b913c646d88df11ba239442588e311c20b1c1d189f90ac235f210cc26f09e20862464c2cd0abd231e20184051f5523162688fca84bf134412f44e99c2a13a22d1c1e50b4519e62a486271a0213547028541082e09e433c83b0918739ec19148c187c637fc18d8e0309c22882448c4b3097207d47cc4677845e05042c7ce01019a163c33b488b8476195a444c32b110b1234673488383a2315a440c23f1dd5181e28f83ed045e37f2031c063095e366416e4099806e02622f5c5eb002e00540088a428bd717ac52e800d155917ae009800f1495091e3008cfb048d178e1178a5a8b4300fc6e542878526080c2f585e3050d04be057829b0c0e1684097487f9de6100466b45d3841e174c2a14137869604dc66b487d85ce0bbc0eb487b9d4e362243cc0811e0521de28f8dd490e7098c12182e70431210e1ba8104823f047c4218124810708b4041487185de0bc410c486f87f23e6a436c38508ed21a6214836e909f112442745a78b4e0512433c1ff04ca0bca2d1c133008e168a432c56105260ff2262c4c5004611bc7b24863888a0b1c281855f1cce1492096c0b1087204b2423c021108d21860f980a08cbf1b4c32f8b2090bf083c5f4485d85560bca42dc3a7004209640578dbe90b301240578a4290af11341d085748c830bfc3204855868e3622429c445141521461cc8380909f14042af484d909a2244058894e909b02e405788949097212c42688e9085a23aa426c42f086a23ba425c439087a10cc4ec4849817e211e12980e687df0eb422083ee908b113c31a484385a60562420c0370c9a0acc02e47f3987a2b5c0d58c0a89a7096426947f1816e0e9c12c8e208e7739f475e8d91019d1cce1bb8e988e5f36b420d443184660fb406543b58862057c05b84e307691cb60b18b828d671c0c39d86f08d471bfc396869c8cbf08bc6c1449f800e058c1348275093e197c3518a6d0a5a101439980dd14c11a8e13982750d45197e13a82730cbe1a8e20780348cbf09a413787b5093e1fc20f5c1eb03c61e62157c00700060aba29ac65f0dd1127e3f9801b0d4614cc231800704e609a413a852d080a103c20585351b120eec24f80250d65127e0b18f3d0dd21be4397849e828f1a642d48146900b08b45c347f38d4609bc13a86e5004a103c3dc46bb82960362351c6a304e609a413a8405081e00d435d47f18a66092235dc6d9000e037435d8a608f9708b43cecbb507c62ee2351c01b04e609d436c800704d21014207840b0a6a037435d876b06463624351832d06622f123a3c0210ed51cee2378a768e6708bc1158a8a8e5f05ec1168c588e5b008c3784721966605ec5a0470f82c629a2386ca711e8629ba37fc01f004a1af2371c29b025518c63af87b90e2e1f0401286308dbf32fc198833519711b4e115822d16591b3e3b180250fa51a8e35186bb004a29c235dc76301861de2359c7f70d5f02dc2d946a78d4e1f7405f87488d4f030406187368d472f045e5833514c51a7e1018b228d171c6c39383130e411a0605b80af0e4519fe0408cd28ccf2e7c5d383e31745197e36c81670dc118c63728dd30f6d187e3c580530e310a5e14b829f0536252230ec93d086a24da302c28108a21812304c1631f99181614285ed828a15dc2af45238896114441a425b89c2096c29145e7859e341a2e8c463000e17422f0c40107ea35440aa45d18812100c1dd45cb891a305a2e3c37b061d1716003816301b634bc06f410188420a14080447f82c6006c010801f0f721d7c23f81928b7b0eb451d83ce8b7302e405b86d08b6b118c10d826d1f7901d60b18b3716662ce458f8075167d15f60b18193082209c42be45b382c62ccc59c8a5916820cd40bd876a869f0d3c23585b514de29c419585b28b6b058c235817b17ee0cd42d9c80308da2002235c77d0efe11ac3b545a583ee361a2cdc03108c6058c78e81b505da0ad40c786cf100a13dc3e5878100460922027c04f02ad15fe5a181ab1549153e5128c2d18a20f3459f419d833a32bc1e58b5a89d72d8465842a7854e06ca26bc4a5036d134e05b80e8892b0ad4251845783f606d2211c04700921e421dac441075a18c431d4393800601747e0806087170b4c340433982c62cac5ab822b16d50b8e23181631d4e1e5419c84050806101c1fc83f70f360c843c786dd04520e6c3c582e31d5600c40fe819105d209ac0ac878709f21cb427080b7017e2caa19ccea708c6001c0b187970646103c1a184110f36064c36e8759062a0ce473d85190f1614141a9c0c3172d0ce619184110dba103c3cd82610686043c7538795000e058c1318337017a036c16b824309fe0ce4356801f01ce) (q (ReplayFast.packedGroup 6 0x1aac36d871304b20882108c40f0816104c002805f0a4203cc0cb8035080a0aac17d82f508c214a429689f90a361774167817105e607d40ec87610ee208443ad417382e607d43b086ab0eca1b6c389824f0443008411042118d560c2410841f585ea0bdc19a4023800a017c01982f505ee14840cb80f303ea0bfc38680230d850f3e19a81f481e700cc3dd876d0d7e03cc00f86f2847b07ec25184cc83eb1ddc17f877082871164202840b0826103c0a1844908a608f43fc86f30fce02dc22a83cf03e9115637987fd0012037427687d4847b114c224814308b2103c2098455006a07d411e44ed81861a7a11ec17305ea0bdc19a870d047a1b6a269c2f505ee0cd43bb41f58a6607d422c4455879e1122229c44904260f3e0ff83ce88970b5c093421388b2104c10c86e7081e1eec17a82f7006a1d84012870c83eb112c0b881f505aa084a225c405001214c411444498286086422c840f0826102c17d82f50a6e09cc13484490a9e1f0a224c03505ea0bdc12484490dbe08f437582030ddd112617d82f50a9e1fe211ec2f505ee1b7c012876904061d920a1c459081e104c20584050a5214b432584a10285065e01a87250ff21bec40887c30eee1b24012885882870bec17c84610a8e10ac07a865709fe002417b85550bba12e41ce84c900ca0b8417982bb05ae050c0ad815f0dad00a627f82fb08c20bdc17c81ff05e63bac15d82d5059e222c11e82d70972151c0cb839d085600a403280f50287050c224883708961d5a224c45508a60854224874a8287002400284d309e213b4411873f1062050c37d44f1801200143fe87391016050c37944ed886a0bd41d182ff09d620dc3ab870b018227fc31a44eb8ac215e2269c8130dea1d0440d8143818223242bb814288b301dc10cc2b10431059e250837c80f30cd43fb407780ee058c24f82e508c6001c03c816701c21014205840f0a520eec6c4803508b2116c124845d8a9e1f0222dcd89004a153c3fb44599b12001c23183bb085f153c3ba43cf8aa213321b9c6ff14b109f605780b10f81059e209807702c6127c17286e50db2059c100802f04fa092420786a282cf01dc03c849508c60dcc32b870909fe144c0b384490df90dce2668077093e01e41b9823d0aaa0bca1b9c4630cad0b960ff819084fb14a403c4213899a155c1794167893e058c20982350b0e1b9438486dd05760b5416b81910ac20a6437086d50db2076c0ad855f04ae35e203cc495093e118c00381630826102c2028537081e01e429884db045210bc1c284b10882059c37e86e50dd21c2436e86e10a0e0a640ed8a2b04f9059e0b182291b1212540af81670fb61e5441087c1105e1eb414c81db04f9059e0af816304520c8c24a8167106a1e5c3ee87c50f5e0a6412980b703b60dcc32f85df0425059e0af81630452125425d816701861e2c3d187b50fca0a640ed82cb04b202dc2b0844905ca0f3c2cb87d709a6128426681ff0d9d059e0af81630452199c0b3878b0f461ed43f2829903b60b2c12c80b70ac23aba0b3c459016e1f343d0850702ce2f245e98477179911663698b228883058c11488090fee1ee43e986f10ff602dc0618507165910be2a88e9c87430e842b0844d08b90cd61fe870d066a0cb461d43fd94de30bc0bd8bf681e7296407988e7016e21d2079c0b901e50f3e1d184350c810dce2b082cb1b810c26025843507461fc41b9888f0c2a1584224863884232454446891d042221aa14bc56107f90a56139819084f72fdc5ff832b17f1084602587f0833b06742758cb480ef35bc03b41e396d22dac1e38b6481f30eb459f407780ee14dc276846680ef152428e82f105da093413a826f04e609a4266848f0942128c23384ed081e1014205853b0612136429c80f900ee0a5c1088991124226544cc89a51316267c4d18295057a078c1d1842f05fe11041d68a3b04f5084622c8211136e26e44e289bd115e0f3c4e144599276251c4a08931128a223c1e7c3a305fe02dc2de421183c60f3c10889cf139227544e989cd075a0bfc616421184060af45098c19184a0a1c10883cd01ea02bc16e88f2879f22ec45e88b3117e080c17f8c18852f057c45788a51166080c5084077852e13c422c83cf00ee141c515407782be22a403b88ac879f0a64224856108b6078c13e8575135e26a44d588a707460bfc05b83ce8aeb15841608e590c79116e2b0845b0aba1a6434d8e0b03b615d42c2842f086a24fa2c2c939085a24d22bac5610aea215c1d189330962245a22dc2c1058e248a22cc4490ac218742ae869908b2161448f891b085e0e8c2ba445982be116422d8899113e228417f88d28b0b078c224861d0aba1a6c2b08e0b052a226c01285848c3b0b0416389848b0b11242b0855d0d2e1a6c2c98e0b01ce0a54061898489e315842c281e309e226844cb88a3131e111421783a302be0b0414a827a8b0b158449389370c3a22344a182c70746057c42944f18532078c27889ad137e22ac160844502be2192278c561058e13c44e889cb1162111421783a302be09ea278c2031832309460f83c7075e19b427242978ac20a5c4d9899313ae22dc4e3892d02be02dc0f18210852f15842248297130e263448c889d058e0a540f1815f07f90a5e14b8929124a24ac467892e852f0a640f18585052e26c427888b48b0b26d445c84f182be) (ReplayFast.packedGroup 6 0x10d41f1800701b6118c02c8c1e88971e7c280879a886b0fb45c343c3843a05240f383fd02c60f0c11484350646112420784368893140428287e4886f20f428387e2886b058c1148bb5086a03143f2850108261f8a1e1c00701b60f3c60d421d82920ff42318007043a10dc2e280df01b61ebc13382e10a821fac1e78ca903360f0a21bc83502c608a43ee8503086a0ca4419443582c62ed41198c748653103c191421d83ce20d40a483fd000e0ca474b821c8787096c3cb421d82c60f0c11487dd0a0620cc2058413081e208437e87fb1b1202fc5d9821d06562ef42978bba8787118c00383c301b50ca641a814903ce0ff423180070652036c02c83c3881a104420985b51042362427c854e86530b342b0815b08c6001c0b182290fba140c419840b0826103c1dd88210dfa1fec6c480bf17662edc5d48bb905fe0f0c194848d19ea211466c42c184d63c6a0a4c3fd184e0ff40a482c0879f104419142c1968e003c00b8a7d186a0d246c4414983ce0ff4003844902920b0406f87e50fba1f441e7860517610b061fe800702c60b04114414987fa001c0a4843501bd052622481e707fa052422483fd02c608a40f387dd079f103406241498a46058c11487e511921a642d482cd174e2ec41e7814901ea01940e184370f4511261fe8007043e037c5cb81630c1d10de0b182d110fa0a3a0f3c3fd0eaa079c3a2843708921d240b182290e6e141c5cb874902c608a439b85070c1d11263a4816304521cdc2838bbf0d4e103436a443783ce1d1400382c1881a036a12dc4950969079e3aa874907fa118c003816307820eec12d81e70a8e1d341d682c1045210d672882e085831d24003816301be1cdc2838cc5194208ac5e8425b8eaa1d241fe8463000e15043a9825b093e0b8406f87370a0e0b0426d84e31e361cd2160c3c108c60b0423984fa85c3058c170425b8ea60f043a48463000e058c27a875109ba140412d82c10bce037a160ccc702c632941148bd504561cda12dc00702c6036c36a82290d4e2f520f3c00708c60f041dd87490eaa0ff40b180030a7a125c16081e70ea2140442786970ae2164c12d8735086a036c36a82290d4e3aa41308bd10796039221ac3c10b69079e3aa80070e920ff40b184350a0e079c39b443584321cd400380030a7a125c1fe843501be1cdc1018bbf0d4e104c36a4435800e0ff40b181e783ce08a21fecd81093e118c28d8007086a0b541fe44359b02127c231851b000e10d417383fc886b10d46c08023896a008c29384c70ab110d66c0849f08c6146c0038541059e0ff611a81e78826036a089c11303cd0f3e29182cd0bd90f360b1877d066a20021e4c5670aca20ea1dac16306690e8623381b30ede1dcc3ba876b0f06010c1d043a385a21502184c2d30236055a170c2cf048504a6526812914cd0ae63908a58818b04fc1ef86a7018a1ba2159c3e704661f72137c8c50aa213442a084f5054a09bc10b42a18c5e36ec072423b897a081a11bc23b046e0bca14ec375019e1024187429595c2083c552429194462e72134c037012e195204dc33d0902102c04d425981163cac046423d85f6365a110c2d902b10846628820f183d07d659381f5165905be0b78b2b178e0f245e7416f847a2ca41e68bc280ab2e545c3820f163d00a61398029080a088429b821100aa05bc775423d87960f1c592421183fe0a5202ac2730a6e07fc02a8273042101562888054844307fc266840b1189085603f81588427084c4bd82991339084e150829d129d08460ba819083eb0f8c594419589c602e40ca417382e607d421b843911d907d60b988e9087e276a0b9c435087610f447840f382b6057c4fc888680ab119c0b18190805307fc266827300460be423082fb00aa129420584fb082614dc207840501e605cc2158029032f0a2c2a04173801200140b982b30272365422582f282e713fc004846109f60bec17a8005091e212c0b981f513f2065c41b880b107e1f3c40d88390e16158c1d183b4832f002400281970422157c27586950d0e084c31488070746205a109c7bb07461efa108c2bb05820b34747849683eb002400287f9102220c439f83a30429065e22284510e9d05ce16b8e8f0322049411f8154818301f46cd405588c207fc2668023095e030402a8143881613ea02ac27303320a5417a846105f2104c29b840f0062222c1bf82f300aa0ae2060c2730332006c1b3829505ea0bdc17c80c105e60a44154840b0826103c1bf80431c820e740a186f30f761c7476687f88287118427d82fb05ea050c2a787c30e4a02bc37d414385ea0bdc17c814316022dbc5b68b5b071a378a0a1c2fb05ee0be40a18b7316f62de45818b7d071a20720a1c2f706562cea079c4610cae14da011c1430556008c13981ff052a0bcc060c2cf1e11008e22c8009081e104c205840502860be417a8167047a0bec00280350046080475f80a500c20b74749810705c203cc3fc86f30ffa1ffc39c80c1075a2e3a079c02304021164209840f1d7e375c01a840b05f20bd40b382f7079e008c10084590826103c01a8ebf1bae102c10984d305ea2ce41fe80b70db5008e209840f08b200d410c840b02860aac17c82f502ce08f4002805f004614840cb80f302e607d42948211091e192a0b9c03505f60bd40b984db0a9d07d613485dd0a6e05c426d81f50ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f424380350646085425e84bf0db21de43b587730eba1aa401082ba897f03443518a7704921f2423887b8897b009c1ce80c90942125a10ac2f11d7e0ba40b181d7093e121c01a848f049a112c35181eb0d66039c2ca8661096e0e7406783cd042a12fa225c487006a1b643b5846b0d52008453b40d188c603421e1c49f05920844013846302c6125c28a85510452086c13b42c98d12084424f82e9004e001c132826b01ba125c08384370aa20d4c20483dd061605642508481078601fc1644353800e0374231851908920d4c38286e50df21ba4270845306710d4e1a987e30f6a1f6c27080b716fd112600380dd10661f7441087c509c216e419c434f81861f8c3da87db09c202dc5bb8b2b07da2dfa159c39900e5052600380dd08c614640b186fd0e0a1b9437c86e903ea13842828ccb199e0f940a4421184220bb42248026842b120c1a7421185da0bc40da849f004e118c0018211042a098c15984970ab213e41ed8409006a121c25e84cd00b6112c35183830096291225ec07f1d7d0ace10a82630422127c23184bd09f2102415944bd804e0bb42ac849688a716e434086f8842b001c06e82e9004e0564229807d042a12e2229c02705d2001c016821500e6127c10882ed05e206d4001805b0702012c1598409061e118c28c8437156e005c57e42b3893e121c74e42158422127c00380dd05d2009c0ac807f005e000c17682f1036a016c04384630a32058c21b82150706012c5768abf156e293c0718534842b0bc424f8e79099a12d2108c2e9004e001c13280dd097a085408782ed05e206d40018027000e09ac25e84d300c2099406e8463093e14641748163005a05643448073012e0df40c9885507b6136c02ac4dd02c601541088bf50566307a108c05502c6114c10882b3166513760b187c50f6a079c0fa421182c6084402a820f0566300a26dca7d001e2d1a269c2f1014a02840c6807d00fe133425b44bd800e099406e8463093e146417682f1036a0ba4013800300b6134c0ac88510979134e00182ed05e206d402d82e9004e134c1c0807302a9134e00182ed05e206d402d8463093e146425ec04b086e2b8a251c04b15c5125e17682e908c6150429f811b051d0ea61d486f688e7118c74781f70a820ad4179442385ce3e7a025c04b08461e42237c57f1551112609c810788c604240838546886f112421b88328893112441a85030fb9115622a883b08de200a22ac46d08e22002225c48308c614543c1877f0d521de436c846b0ed614040108a9e8543098415043a98dfa1bc41d486dc886b1c543c380af0db9108e02584230e29012e02580470869012e350804b0e3d0f3e2318109079d10d6360842388460134356442f8d5a008436e43fd8e2a1a2c3f943d18ef21d643b983a90ed50f0e0b183c2879f041c2a243c384e200c40c943a986261fca061c0c302b50ca600c8a788247001c06e86cb0d6e1aa434e80c302450b2603e84b6850f0af41434227844e3b2a10ec22b184d01ae05e816303ea087430c406980d21cc403586a480d301b403486b085770c4c0358a54851307cc0eb421d85660fb461c420b88c6104c28c8323172e3104231800700b217220fac66703ea323c1f28ca083eb0f9c1f68c8a83cf08b4119879c82b7058c33387cb172d05265de822d17a905160b18fd68247058c5308b8302f62e4207bc487085e01e623184f91b12058c2a78078818b058c58a817b160d009e1fe8149043a009c062816304521f74117822d1705031606281e7004e20d4166821d0a460ff400380bd01be036c13382e1092e1faa062c1e7004e20d41668149043a148c1fe800702c60ea411687dd045202f406d826705c2090c3f582e7018a1f14149814501ea03dc09c8726818b058c13381230485009e0a483fd000e058c01380c50452036c1e7815b18160f8c6074145828a3374144415b82c60ff40628007078608a2062c149004e079c00380df089210dc20580c482870f8c1f38bac818b118c00383bb018a0f8c1f38329175903165d784130189009e10e814903ce148c1fe8163004e08a4224843703ea0aec16685070592056c26d81430a7a13bc3f087db075a10b472c862d07a202dc20986e88287058c1148449086e0aec28382c90416056c23181428593141c2248437093e11cc3da42bb82c608a43f2822d045e1cb20fac14907fa058c0138229089210dc10e84630a8208640fa87e50fde080c3e641f582920ff40b180270452112421b84630652150410c81e7000e141c0ad84ef0776104c0b182290fb61ed406286e9016e07d20adc1630452118c0038413081e03142058d89077605bc3ed4027843a05240f3852307fa118c0038163017a171406f80db04ce0b84121854105760b9c17584350aa206d42258455004e086424b87b6804f11540ad84970f4a1e340ed82990c660a5c34c82570b521d9c1648d87004e1ae224bc285028a16a434c855c88ab1fbc3d9819b0f3d112e22584550a021fbc0cd87b288ab1fb40cd87b0886b058c1fe800701be036c133824305d60aec17085c5017a08740a481e70a46056c2098873086a11540c784a30ac214043f687b10efe0a1424b44a382b61fbc3d9883d0f060a142b2849783ba169c31e44599f4e2cea22ac00701da036a229c211167d10d63e685010f910f0e06d846300b108760a4821d0786) (ReplayFast.packedGroup 6 0x1034231841309f210446c480ed0afa03da011c06b0d12009c07880990296066c1ce84290046104c208840d01da15f42da848700f21dd43bc87110ebe1dec05c80f88047000c0788007004e02640a5806b03360e7421481250516053405e80f500ea11940b180dd048613fc6c08e050046103c205852b0a52086403b8edd077200c46c483cd011a159c0fa87c50f721f043e386b5074e078a0fac16308a6092415c801f0e2210e415d419b804e02640a68075000e058c19188c3081e057e6c08242813303c4344807508c6058c04c83231d4e0d0419d83430822103c0c9833701c613e40af845d06a6114c59f82b907ce05bc3ba40e388c6066a04cc0f100ea118c04c8411081e1024071819b9f7a086a071c16300ea009c108814f04821a2423184f9029102660b18075004e03c4108814f04823bac0cd800301e201ac013821100fe016c3448075000e03440fa840b1b120954092828b042e026402582b306fd0266018800300b6058c04c80e304ba1374229865f15550956035802701e2084403f81f50816362403a80d1033600c4001805b070a1a240b1841708520dfc025809901c609546c7825d8e321e2c3e987db0d6e0e9c05884390042168a12acabd1a6e2aea108c06b000e000c1ce8429023d07d6013807501a210dc0cd8415078203c403583850d12000c02d803101c62e5c00681f484171b4436e80470d3907d654d8d391529038e04c8abf149e038c55b419b81e21a2420981619b0201562068463082616d427c8075004e03440af80550415057e23184f910661f7439388210f8a02e4087c4e1067103c608380268133058c37e86e9033607d2046c16102be1a72035c06b081e102c6c4841302c6009c078814f00ea052c12080730d12118c083851b1c8e086404682ef056a154c15585550a6e0df404c847b09650266087800300c20ea401a83d1014a097422d804b049218c2046c40f0816362403a82f3011a02641bf82110aa212b426585368423023410c840b081e104c2ac852f028a0842046c00303f207bc046421182c6064c087809907a20ea423683fc83cf154c0cb406b80ea01ac259815b88c612540fd81438b561502035c163004e03c40a780750296090421b810700d620cc3ee8727106a207c3cb856504aa0574163844d053e157c34b869b0ae2382c29281d908d2050c74e406b81e2009c03a814f00d608440a1c4630b560bcc061c5550a8101ae013810708c6058c078814f00ea052c120851900e6043c34480f50006030c1c0809900b616ac03e806b0285030e087816308c614640fa8437000601840f3815b009601f4061879b0e52013440a40c380060184087816303ea056c2b2825501861e4c38a87850f221e7c226815d05860e7c21e85788187043c3f982710d16104406186d084e3057414f804d101a1ea440c844d0586076c14b41e78fc61f643f287190f161f5c2b2844d073e35fa0cdc1e702b72afc1158afa8287118c28c810f02b61f443d1878b03362ec40a18bae82b7043c231851902b50526231851902920d3c2244211800607341df41e3885a0fba078c46302c603c4448851a825f114c13e86e481e3009c083868900ea03440778f0502b103be0878463000e037473d8413081a03b46c4857d0b6a121c27c80790ef21d7c3b587730e221dd418980b908b2078a068c163098101d603a841101a21a2403a80ef01e2127c1388487064609b4206807881df01d4138877904ce1d8c24f877f0a0a03bc10540d180ea0ba401380ef02a901d624f82ed05e20ba40138007042201d4349802d04c60994068812f006a0b2473a80a5042a0c5635186a90e8e1b62164c49f00ea009c174800705da00b4132812f090e00d4191826302720b2436c875f0e2202bc2d942c982c60ae41da86f10f7202bc38d4215890e09243e4875f0f721edc5368471151a0a14533419582c61b7c79e876a825f084403a802705d20bb4349815708c6174424b8547085604146ba8ed281cf2d1c00b8c3480eb084401380750aa2125a03ac21b042a0b2434482110812039c18a845d004e041c03a401f8df21dd400f86c680eb01d410882c9042a009c24f827701ce0c5434480f502c6000c02d8061025e052c0ca412f8812114c247849f049a0bc4174816303ae028c0b9801b0942153c109882d025a1c8c21f8dc880eb08441648215004e127c13b80e7062a102434482ed05e2118c0b1813d08ba114c03a837f0a2a08a40a580a100960a5455540758d1203d4214840908a6153c37c8723104a10cc03a80bd025d0c56204849f05da0bc40b18e79061e0d2418a837b014a04f41e186e50ebe1c5c236c27d05710f0e0b1845305721dfc3ba86a90e2213840238ab481cf0854204821105da0bc40d985c7093e0b2413b816301ce06566c0822881cf0854013849f0592102434482f105d2058c0a581d701ce05ce24181630a9e1dd441587ad104e11b45ff8c1103862c52073c027029602f417682f10366010c10a840901ea08442478003092a12941e781731ce2006c073812d8dca1be436881950e0d039e24f824d01ce16443438d5307861c5c09687c0878704bc39484df0e550aee36c875f025e1c4210ac6890422127c17682f1000e0f0c06e8263082a034410a81b31cea0f7210ac49f0422001c1e180dd04c6009c17882c902963afc174816303ae)) (q (ReplayFast.packedGroup 6 0x17402d8087008e012c0fd84a5036a133417684050b4a121a043c0030042016c02e8059010e152410c84a71db6166a043c023011a0254200804588c613d410d4021808a086c02280590062034402a809300420864043848701733b6c266402180420114046c38b01ed011602c805500460114023804b80d600c40b18405090201240c98276808f10040114045804610040118463008a101427c4045808e01140d2805500b20974129806b166e0234018846302c602e417382e905a6063c2a085590942012c14a8630817300840118155017a01140d2804700aa016412e806b006210141b9806b04a603942c88d53034a02e459b803102c603bc0c98469029103be018848707861d7a046c02100b200c4011846305d6055404681ff1df2100420285e1090e009a046c2f100b2008c200802300d61014024c03102c6026424382b90895011601080590062008c0228049011a0bac0fb81fb02aa121477c8401080a178403c844a808b011c010805900621e3c3568715085e03bc06887590f1e086c02280b10f2a13cc243879b08e204a2077c715086a01160228a428127008c200826e811b118c0db81b3054e030a023c02100b200c4046805502c61ba4378869d0da2011c36e81b7091e0124372824f0536024c0d982a705da1554376818f0e0e0af436c85630bea07a450b409383b207dc0f781fb0db214d4262870280930ab476d81b2808f1bc434e83a70da200c404680470126034436c86a304a20122068c16304d63b6c0c740938d3a1b4402381e5034a1bc41d38031011a1b9452286a30db203446c382e905da127c0ab86930e0a01943768565012615cc2f740d185de07c434982af0dda080c57740218046101401040af80621e3c3c3842f0491025610c8e468093277c04a402181ea0164018805502c6034407780490132064c0ff82ed04d611a40d981230042200c37887d30e361af43dc8047015e2cdc0998aa68043015402c80f501a203bc0248031013209ac0ff82ed0366048c01087050d9a1ca407c87c903ca216a010c05500b200c407a80d101de012404c824d04d6058c0c9846903fe0bb40d98123026202342b2812f00421a7437281e5050e1bb408d870110c61c22010c16300421a8435a80af166e05265998133845608b415041318dd21adc38c87b5015e194a097c70f14da1594046812f0d3a1b441d38094825f08ac1168f84824700c43c78435085e2962024c031011a1dfc3b1876b0db21aa4388856504c200841d380950eb201240db409582c60a7c0f28047012a291c1138a488093123c24a84a50f021dbc21d82a30bea012409840ef81a2016401884630d46291407780f908e21c6c35e8049008e06b426b878e81f31b343948049008e205426b879a81df01640188177090e1a8c53b40d180b200c402a8481010e123c06886a301af115453b40d182c600c424081930ec61dac36c86a908d61df40108611150e2a44332822b0b2e211a043c163006212040c981b7010e1dac36c87590d5211ac3888021008e2932043c1b7090200c40b186a303d629b4522820b08aa2a1c5468a9d03561e6c3c787990f160e94116867c80eb058c01884810326008c2548fd9095a15540d9887108960ae4200806b88a604bc38b40598806008a02ac0230806008c06b816304520b5c120826704c609947558513005b121c231840107ee0fcc013c4f900ed008e0b1802700ea01640168413081e102c011832305ae090c2958529010d008e02c8023004e118c003804f01ba3e4c09980f8805b009c03a8d8101a20164011800701de086c02a8411081239ec016806b05ce04e40a440ef804e01d46c080d100b2008c231800701de048c2a98693042e13e4206804f02670e647ca412388c6001c27a84f7081a085c173802c81df118c00380f901ba03bc20682dd09e9015601380751b02034402c802300aa03e4077813905ba0aa407b40f99e0a055207bc4630a81015623180550a82015401380751b020344011846508c6001c1698157005a0e646d4853e80ab008c01382dd00aa0b4c789405584360c8c01380751b02034402c802301ee10546c4805501da15f4243821500f206543b1876704061d7a07bc0590046118c1ee830b1aea151a02cc02300ea009c231800700060eec02c83d70816360406880dd005a3e4c17382d9096a10dc2a081390ab212e424a84a100c217e425140f188b2306a05cc82b0e521b343cd8439026502660b18d87032607fc2404087828a01de0b181931b12153c3fb83b50ee901ae231802700463e4c2a3815308ca001c75386131b15008e0138107004601d4013846300ee01ac20784091d7213e46c080d1086e0d4a035c02700d60c8c03b8099081602e4108808700ea008c0ad84b4817301d4013800702c605340af80dc81330c8c03b802300d601d40138463000e058c20a8099029a052c06e84c3073a090c06484290a5212d4252836e813301d4191802708c6058c108814f0482146c011807500ee01ac0138323042201fc01885a5082a026429b815b09090266011807500ee01ac0138323042201fc01885a502c6053c12080651d72105407a84630a5e09bc27d8123036e0ad4021844105e60e9c0ec80930b02160c6a985930132114c15c86e30e21026637287c10e2e1d7c23f8dde80ef008c03a8eb908220c8c209868902c2) (q (ReplayFast.packedGroup 6 0xbb4132828f01b2145c72b83fe80ff12e403a839900460084013801f0092021c2018e5b080a00cc20081631b0e064472088c706fe017402a82e1059e01f61fd823480ab118c00380d90a2e015203ac4b900460084013801f00920b0404384031cb6016c202803308c6058c00180a100c201d417382e90322231c2ac807c80eb009c001801f004600840248403010e101401982c11cb6016c0508061008612d46ed84b90802118c0b1807505e6064415588c700fb14fc1ae837c80eb006c013802100060bb4126818d051e133407a8e57091e128409680c101d1016e20184050802118c00381630006016c01880af0132064c13288c701b2145c1c1807f00aa203a024c0230806101c20284630a8e150400380030042047400f8027080200cc03e809f01b201d40588049085502c6010802308c6001c111835d0089027e0b182650c120644173808c80fb008c2018407080a007c013800307f60fcc03b86370856099425c839906ba361c030809f006101260038463037e000c20283f107e60fd4024807500fa059c741805a80eb058c114821b00aa01d43f44055800601840b182290436015403f878b0f36043c3c3407f82c608a410d8b370cbe1ed438c804d052901d63e08d6d0fb5017600180610f2a1c8c407804d08dd01260b1839d097212cc43e8cd3011a0b92019c2f103fa07fc024401f8436007a016c1470c65007e01184030042008c03a805d05de007c10080331cb61004203802d062a092402b401f80ba0bbc03a80210046396c2008407005a015c2028035000e092401080d9004601dc1ff867b073605cc2a781f3003d00b60108023080200b46a8813880bb008c203805c80ef118c28b405d80ea01dc010802300ba0bcc0168079856e016203bc49f04ed017601180770802017203bc035096610142418069096a21e418a8a7680bb01d4231865705ce001c010807501b2008c202805d02720a346a882db096219ea03ac023080a121c03a807905ce1004203805d006a04e46a8807680f3008c2008023080e00d420284871b1201e43af86d90d5e1dd203cc023080e01d40b182b900f201ac6a882dd00b101d60b183f707f208a202ecd89006a121c03585b280af001c06c87350f6a1f0437280bf02dd015610d87bd0fae043c40a402d800e101c06c802c80a71484257402d8802101c10d806b080a058c7558487005a0ae404a8762808b1014203851701b219ea013c0230806008c20080070042021c022803500ba051413280d9004e09ac126805500a6015c03a801b034a118c0b1806b00fe145c04ac65f166d01fe021861f0fae1ba43da843d053636da03ac405004501760228023080a121c0c688c7084611ca022c163008a064c2d2805d05da127c7d58456808b008c0228405090d0116013807510f203147418055004e014c03a80450e22057443c805703f2008c2328463099a123c0d88401074101160138879018a075402a805303f2008c0b1807f092a13340d7849f0802101c022806b057101fe741802680eb009c7378055004e014c02b80210046058c0018091080210142038075090e01fc15c806b008a086c1c984951fb101fe18587110eea1b643b5876f01620bfc5b88a5d06620e6c5b6405d82c6064c2d2849f0901009e0108003004e06ec04480230806101c018840500ea121c18a807f00ba025202fc05f14a1025654681c314ad01fe0118407080600c403a8315080a121c0b18a8700bb01a40118403080a101c0188075090e01542318003092a07ec26684a50a7e1504749805c80d3115423540278046100c2038031080a00840018075004e01a403f809508aa12c404580c480d3008c2038403006201d418a8405090e29da013c02308061014203803100ea121c0108003070a022c062875d00d2025401340c588c6058c26183a3092a12ca04ac7a70f6211c43ae407f8ee61d74258846a80eb100c202816303261694463848105da115a033c6330ab61d44281873680b3118c29f81130a8101560338055036e01642528023080e00c4202807480fb396c1bf4067836e0154253846303f2019a03ac1630902064c225831501ad01562318055092a07ec033c2a70a81017e03487430d8a019c3d54055836e12a415a807f004610142038403027a01d2013c0c514ad008602f802700aa008c2318405012a109c072814d004201f4068805f0971039628b867a818316446a980ee812b017c01080c10971017e03e80270612008401184630006027c02f81530182055c1fa82e70a8204e46ba825b00c1017e011802100fa027c2018e5b004e000c2148109073a0fe402f8221096a12540b38060804f01f4010802308c6001c00180950806100420283bd01ee047c07283f90146376c76d8481004d03de083809481cb008c010807d01ca027c04e80f7080e3aac2028401012a118c0038003023e04941fc82ab0b560e741358ecf09f2156207bce470129027e203809e81df0114035846309ea153c109812b0e450396010807d08c6151c16980d10971027e050809f03fa3aaa068c1630511025603e846302ae0b4c2a3408d918e156203fc2b502f901f6010807f00fa12e2010c021010f101c011405f9c8e118c7c9854080970f4c2db404780061254250805e80430084083802105ba00841e784631e1a1502010c0590062015401180030042) (ReplayFast.packedGroup 6 0x1ac60c420185f207ee2fb817283f3126461341c987320722079c0f3148a003c55241f588be347c30083e31bf507ce17c81e883e302dc62941ef83b6307c0d98c1903d717dc04c41ab891606ac6f041e9816e30d20f2c0b715c5078e00a8ad083bf3b7c56d41db9eea2b4a0eccaa303af004c57f417982e63bc405640bf817e176c0bc40a39ce217ec05141c985f23cb40b941c787323a72098c1311fc503561ba842501a906de2458498809f0fe4076804e83630e5c04c8343036100ce1cb803306760c7a0dac349058906ce1bb8e2b1d923b5a0d8ce691e5906a61f180fd81fa09ba0d3c0a902b9055667f8ce280eb39340888074829b37e422f40759c9a05345f0815517d60bd45ec8bdb091a043c5f48b2f10be0f2c2748be5026e01d20aace4d02aa2f8a0c2c1c9030903be00f856d01de375a0d0c1a50376358a0cdc283142a3a520cac3851ce5064668e83c119fa0c3a0b4ccd519ca05ac0b4821f03763bac6f284b882c30bd40b0414d9c9a04440a64003800608f20c7c0031b8904460018110821b000c086418d8006167a0bec00303bd05d6001830282e7000c6754171800616ba0b7c0031b09059e001868282c7000c33741618006373a0afc0031b8d057600186448017000c005415b8a3a13920a6c14d17ad055e001846682930f8c0a44151800634920a6ce4d17d605340aa8be317ca0bd40878be902a22f6a0aac4d902a7000c6ae414d97d62f840828be317b608b40a68bdf07c62f6c17a810f17d236f4597414d829a21fc532833d1cea0034560414586ce05120a8c045165d05365ec801917cd05261bd8e38828f0f1c70e4145834a39b209dc45f0c020f8c19941399f16103c770413387c60cc423c85c08263393c20d412f847e0a0a096c3e31a2104ae0018da48133000c04c412980262cba092cb2f0247004c5604031881a102401840d589b20e0c1ec836e8117000c04580d504b1047e295834d0901046e1168d1681b70dec743404f809e036a089c3e7000233946b98cd506360e1409d410580060812052c22f021100ce01f85a1072e100c01984291c5604142f88259014a341417585ac821f000c6c941099e2e1a32083c3271ce904161cb83f9063d03e61ec826e81ef0e5470f40f38026003452c40ef88fa2772074c48b03560682072c23319da126c28740e395c20f1c56a40df867a007a06cc0971081035e43b838f1a210346209840501b903361f18662818b083c59f40c1983a2f846218071171902ae0558222817f0f8c30140b987ca033205bc0031add02c61528d68815f0b4442e40a1807a024204fc379020902760c1817081330be471840958a3e142a049c00d14e101de03b8b3a811b2b8c0098b46810f004c569408180262b6a03fc2df019501f60078a6c80f3003c539407780262b5a03ac00f14c901ae1bb810480d305d47a98f3f05d60912033c3770191017e0a085e280bb02ec1d7405b80060f8202cc2d71bd5015e222855c80ab08fc06f40519d6a0cfc72d404b89aa21a2024c3c7038d011e19d887a808b0f2c2e94033872e0542014c0bd14bd009e23d80288047133c7d6402180120c1a00fc39b0641001e29384cf09ea0ac47d9400382c6118c01183df000e10042028407080613e40018385003e06ec76d805101c612c40eb826b0cfe0f4c131851700d20e6c7558315153e2a1c5488d3f1525007e00384630046101420084f50aa613e400f826b042d007e25a8023080a100c2438463000e100427c80930171000e25c8023000e1014231840109f213d42a9800300ca00ca001c0230042009c0038093080a118c20084f909ea154c0228403080e000c1e982168007396c1ef80031d5609ac0a2400382c6000c0c98047012206ec74d83c900d231540b181930642007c1908163187629dc5ff8c11185e06a40d3832d0e7a1fd437880d3089e09fa023c1630326376c0348b14808b100c203840502c6000c04580310096064c18a805f0067334c10b401f8eb20ed43c740078066086c0118401080e01ac2018d89080a009c0108463000e016c09c813d1aa203cc024805501b2011402b83ff0736007c174824d19a6016425a8559008e376c463801b05c60a6402e806705960b3439840678ac2019c34b869b0b26382c0ed87310f462124370405d8e1202dc417401f800e118c0118021080200cc10d840700d6016c09c8d5100aa011409e8403080a007c04c81450062027424082f30b5612c416d40558092007c011846304ca182417082eb013e1502024c0330436008c200840700d6016c202801f08c6058c1fd80770b0e09946ca8191011a1502019c01f0046058c019805b00aa101402483fb00ee15642c38265118e064202ac03300aa016e173807880ab008c2018407003e058c0248559118e064c02a84b3028a00c433f84b480ab007c01180490ab2123c201840708021014019802103fe128409c813d1aa2010c04f8d89000e036402a87370fc61f4c3f287db0fae11442b288ca80ab058c04a40498066118c29f8e930a8100ce024801f0046101403a82d10066099403e8608806701d40118021004e007c02482c1010e100c72d805b05a20344040840500661004231800702c6000c02282231cae0a3c1768d8703223904463837f00aa017203ac0230042007c0248405010e118c0038003097201d41cd807f05d2)))) (q (q (ReplayFast.packedGroup 6 0xc441138af90002025c0454109802a088206bc0d7009e04140a08db9031a0fa42468f6e81af013c082825d1b7206340828ab080bf0dac0e1810a809f042402f8efb00be035c07a81410bee013a0a0c3e9091a302206bc25b020a31340178bfd048a303a02fc10500be3bcc1ef81b9070a0d142028fab01ae050466d8e2500e22e4a0a0c1e101af30b466d8c3080bf017c06b8e251f9e01c45c240d780b6041460f8105171e04146288c531626287c62680d7091a303a06bc141045e163c1f58d4901ae02546848d030af607760ee857480bf016c082805f036232f202fc25d07d212345d5842100be30d46178b0d07ce19da02fcb1d00be332212ec1051859096e0828c1e84b32d9c00b8cba84af08bc68484931c3509561cd86511a82111a122c48d0345049e122814f024d05560aa8d0284a7005456142519f6a31fa127c099041504a60948248849b176c7854249955e30aa123cff3185508fe7bb8c2a83f73f8460441f380fa2cda0f7cb33041e300a0f5cf291711075e528800f15fd0716540800f169506fe00a836483573ce453041a59f5230d206bc22f01ad026e263809a8327077415f829304ae0712098cb9702622e4a04ec2f3039602720c8c3270c9105ee00c8b16826300645c24113815206fa05dc1ef170100be607802f091a307c05d8b130356042617b80b6817700bc17b8e0f07be07c460f848d005e08b4688805b18a100be1258c1f18720444629802f181d02d60eb8c4e805f12340178b1303f63992017c22d006600bc68c8074805f002c016c033005a310c0198c1d048e2cf2016c02d005e36e405a8009016e3f4c05d8b39168e2d14028822d0a3e296432c832710f502ee7e98009016e003c11f805114fa011453d40b5805a00bc6dc8b3f185a018e007805114e900be016802f001202dc03180bb16762d1c05a8f48817700b40178009016e018c2fb8109017607bc05a8c28817700b40178009016e018c08481131fd216240f5862301763f8a089c02d005e044c05ac58907c602d2089c1f3161e3f246054109801202dc2fb8fb9186a10842e58190816b188c33440638bee02f4115802907fe018c00d80b316762d1c59c85890c4608ac0f581031a1a0a4c09885ff0b1619cc2188e010a1a09846d540b38ce236c41d780b31a61018e0b280bd045200a411584690326249c0bd82b914e229f433885891fa900be0178b81005a002405b8c5300c63f246074063805a002405b8c53045a2cfc00b8c2d00262b6c0078a751626025c607848d050a00642e18c4f034a0dec031402f805a02f41158b3f002e30b461c800902ca02dc62983ff04520fb4084867118a20f6c4dd402d805a307c2fb8b371832014403e402d983e306c0168f410bee306400480b7184e0f8c2218c06805b307c60d8f4b166e0f9405e800902ca02dc613822907fe00b4066838d0bfe380c2c580b5086100b61198b3700262b4c0078a6d07ca02f4585802d0226025c0bb86231e6a00bc7f1826d01762622123c009006602dc7e98c4b008a312211fc5f7001202dc7e98c35008a30ca0f9c0090002081411680e5181501fe2ff8ce50b1601fa0d0c0971e6a0ba4176865503423c82072c421050a11d4321856f1ec500b61f380e5005a07ca11ec421032108d604b8f34838b173c0e2400b807a002a113ccc1031a2be2110cca9031a2bba05fc2f5017d067e2468212828b0e3426381c3091a0c5c2df860b033e05141ab400b85ea002a024c3e30091084e6d680cc825300e409441fb848e16c20f9cd4719d907ae0818542837f13641ea81be83af122424e41c7871a3a320d8cfcf194d05e610f816d03760e7425c415b82b63602094c2f7001503de2688a8e806705f401940d589b210940008e8b01aa16ec1db4033825200cc07b809f038d00ce07b8129006606c4616817905662f8a0d8c347058905e601982f901ee04a407a8179037906ae08d8c52825300cc07b81b3049503de0ef803380660acc0d580f7006603241bb8073070a04a46048b0d1832070c70b81f2835703dc01980c906ee084c094c1eb01ed00ce07b8033025206ac0358bdc835703dc17c81fb025303dc0d980331c9904966c882c481ef03dc1598033024903de07b803304163dac0948aa31582070c03980c9070a0dd45698e1703622b8a094c1d7041604a4064837500e60e140208f6b01ee0be40e182211c2e06ac064837503623172110cc231cfe02fc2df8d57170d04a60198128842b005461440f7841603dc03b41ef8bee3e3a0dac22d118106c60b0804a817f029c0054033875603d40da8033017e0eac17c80ad02e502fe1d581b503de00cc0d880bf007e0be4005801d0bee03b47a781771dee07ca05fc0f5017e00720d8c3ab036a01ac01940bf85f205cc0d885f7185100ce1d581ef036a00fc0198f6b017e0882105cf671ed900ce1d581b500ee3d9c0198f6c83b330a40388b8a836b082c10a81d906ee38ac76b8385082e34dc0ba81b509b507660ec81ef1ed63f24110c1750119086656f80131685085610581ef042a00ec10c80bf05f202dc0f58c34843307ac604421583de0be47b782191f9202dc10a42199fda2c3210bcc31002a2b7a10acc35002a2b8a105c1ef041608047e4821084273bf4614421185f23bf4102420b9dfa2c3a102c0b71881080677e8c0a83df07bc60f81db0402) (q (ReplayFast.packedGroup 6 0x5ba047c20f0d1d01860278d6080a7014c6034059800238ac1bb812506c5014e60580531812080409485e480a7302c0288226807b0fb4052402b8712001a014c0591fe1001e0478029183e00a461c80070052002405b8fd31986087c02c81d3181e310c628848d0346314c5f18b81014e3df405083ed0d1a0e1469e4029800e00a460d8c07001202dc7e980591986087c0e98c1d184a309c2468053007900a6003802b1816330c10f8009016e3f4c02c8001186e30fc0728fe9167600a46de402b801202dc7e98cc3043e00ac60a8c1707c636f459a402b801202dc7e98cc3043e01640008061052a06b4015828501ca08246da81268057330c10f81d31ea601646eb800100ea029c0a58e611c5a028404482e7070a025c01580b11b12082a058c3c1027a048420b83b10c4618946d9860d022a049a030c5f7052e068c03a8061144a387461a4061814e04c41f2849918be36f45a3405599f6347c77f84211c7d01361f2845f1c7618040594027849a18aa003c007183e001c6078dd702ee074c0038ff11872009c25a84bb09720e140888c2d08ee06f4626402798861234661821f18a60064627827103a63d4c6eb8cc309a2055c2a88027000a030c0a5808903fa050a003c1d3009a001c7f88c1b180e30742468055183201846128147184e3aec25a8b87098e3b146104061983a301c24681d31bae330c13780270782030c13140559986087c0e982f502a202dc6128c2700a704b47688c20809b001c7f88c1d180e375c0e9803d09aa315c0a9818b1ac100f66118019184d001e7f8804d000e01d40e98cc3043e30dc605865b0c85009e26880f70aa202c425a802709ed001e0038ff1007a074c6eb8f530186052c0294007809a3fc40038075186e04342108c0b187a0a1454c837107be2b5c0ae81d9185201541b5813f0201001e0268ff1007a074c6618dd71ea6043426a81cf096a07fc4338c570b56054c714854106fa001c15b82b50562018407887f30f11043661b80ff851e302a061c4d5039e074c6618dd7096a3d4c26488670b56030a034c28b0b5608dc7834053811207f42d5811d1da201a4005809706fe13f4029406f8aaa065a026cff103a6375c0bb813b052a0134608806f09aa12d40a984bb097221b4604406f852a01346088c0d1986087c60b83e300de01d421086691a2a188c13c8db301ee380460a406f9bae074c7a98295009a305c07f806f182200f400585ab0296302408e80891bea025c1bf819d09fa3faa07fcc1102ee066453584c903ee04cc2558c14809b330c10f8dd703a6013426a81cf1d7612d40a98867099212e42aa8f3f070a1504145807504d2190c124404d9986087c0d6810d00ea013400282f501ca30ac6258c4504fa37d2026c2850412176467d859d0baa36cc0878173024e108454c848d0be603fc1f1804d0b85049e6258c4518920f8c700410d80de074c7a98cc3007a16ac093814b0112047404b810d09fa14841af414b83a6052a0d6ccc3043e074c7a98dd7033201a426481f700ea12dc25583850c8606b214ac1d31da106b662588c1189104ee0e98ff1052a315c6068c130912330c10f8dd703a63a54535813b182e135425a815308fa3024196836b06fa06b209dc299182a054409d8c0885330f8c70e8d0909c2334214ac29503a6315a026c04d15c50a5e2468d5e852b074c7f88e95003a074c74a82f502ba02dc14a800d15b22b8c00c8ade852b29cc1948a7c850f0f8c32e414b829638ba0c4c18905e5081e027801c837301440f94117840e348c2ec83c119f606e2059c3c11fca362203dc3e5016501660e98cc302320e6403d811700b1042e655810b196506161438c1e800f001c2008022800f073c0c28189000e0bca034cdd703a600f479f806903fa38ca050ce2f01410a4e00c8c5282f705ec58d413182622e32147cc41003230f2111c223051b01ac06a428995fe2c6458a808b16350a1e0858c4280f330dc59e804f00f109fe0f583ed01cd06f674a81bc84fb0f041e3826f189109de0098ab884e331447d18b3e84db30242fb8c0e84d719ac60942639c3a309a130c48d0939097617a816701b5096e1ba83d51ced033e1f18375019d02fe02080be80ff08ac79283e500fd09661e2832f0ce6107c72240cf819e0c3c19383c11dca0c620c6c18d185d095660e803317e9089e535800f166905fe0bf8c088443003456b41b9940a0d620b7c16f00e9049e01e861b024d05be0b780f281df03bc53a41b1821e3142085c105167e0d440858f3681df003c59f408f811e03ba027c0510362013c09481418bee3062027c04f028201d20d8c12904b5022e1e5808a82530144027810b17c204146158db90251042e028804f0362042a0c7c18f00e9042e60481b902160bdc05b848d186a0bdc08d8b0d04aa059c5c441b9809e01d2085c10b0372088400a82f7020a36e40c783648443013c085849083732fdc085c04f021606c603a81051b720bdc0c78f66831b005456e410b9f3a04146778c09091a30d461785cd021630ca0a0c2f7031e082a085c54f1672022e10784e8809f0144045804f04b1042659e801315b1022e045804f185601c44378b8c81af139c103408b820a310c027c051009d00be0178c4c809f013c06b808b03620fa42fb8311091a0422045c04f01ae03d40828cbd002a383c1cd810505ee) (ReplayFast.packedGroup 6 0x32dc0da8c1680770bd401d838d016e01bc009806880df2b840da8ae280d32d140da8b46807700cc0844039807200ea02bc1111881014e60c866b184500ee109872f18560cac622403981ca117a00ac389002a389c0298015161600e460e8c07091a307c1098111184d00e600a81b303b5005600a8ee3071200545898b09161a00ec09b8039162900ee00a81d68073005401c8b11091a014c0a8811116322c6c70e8d49021a37ca01cc0151e460e2400a8b131612054401c80a101e500e609b829d064a2c5c2458288806337dc62c4015871200c412580530062024c01d80730bee179400b801505063a546aa81d100e2021426a806f00ae04bc11b80690a8e150405f8417056e056408e803904922b840588180810b024c0298031007601cc00b8b3d00a60e3407385e5012a09aa038c283043e014c03a8071010a04bc0608b85071a190a042cb3d071a10843218d37182d01ce0298031012600ec615838d18121234039801d033604bc13c8b891d6e0f94042405789aa149c02b80a30a2d01be26a84c71da201bc2a5812080e700ec6158041981212341098c34807700ec11882f90bee01cc0208fee80e717dc2f28017002a02640648095165e2b7c142848b033500ee5448c2d00762f74039838502ea30d41f1854f1c0500ee17c803b012a055c26380c30bd500ee604828505f230c4245819b0bd600ec0fa80b70349024e0188053013a03146d380530062027407180c5017603ec04988891fc1024e621827d012637d462540fb80a6031400b80bf1bee0e3459e40c5985a30ac604848d071a33a410980c50299038e04e803100a601d407180171682014c018809d00ea038c07d8c431112303a07dc0530656005c03a8b3d071a10846b585fd0bfe18343138355060a38f2071cc2d18560e3421081c71a6a34dc062cb8907be220461a40bb813a014c01885e5185e29bc6158c090662221204ec031013a02ec7d0820a8177014c17c810f006202ec00b80c5189a3144558832b01320c947c1860718a5031600a82f90bee02640c680e31bea079205dc05305f202740878031185a02ec05b8c3519f20e146e8820a817717fc680803117ba30246198f0b1671027617c803100a60c4404e80f500e60e14127820b02be02ec7e9832507ba153c10d80fb07fe09fc4cd8d390189027608080310192027400b8130820300c4064848b1862313c2fb8099042d03261368c090132078a04ec1a317b900c6064813705ea014c0a88031016e041414e810104723e9404e8555022a06bc1bd84ae822b014c018829d021209847b5410182020e341308c17182a30447af8b848203310c6248c4518962e3433a8e4f0c0d00c61c480c9026e014c0a88031022202fc22f8d490c0236cc080849d143a312462281251895040608a8c0e817f0a5c0938c0c8063032409b888303660c9408080bf1c5a0d2443080308203032409b8053064a06cc0a881290202004c7b5813183462cba094cf6b09160862064c3890191049e14b84891825032606480ee822b310c62781110525032602980f301420444064837b1cea3b541938c4b110a305a064c05301e6028417a80c902be01d40888129024e003c08a4129981a0a5c0d140c980a603cc05082f501920dec05b830f1daa0f046258b97071a34e2064c05302a203cc05081110192014c0888127001e2d7c24c84da824f29e453e801914d503266068c4918962e3414b822f053102861bb803b01920282092c3e30e5e38740968cf90a120cbc1e283911c85024e26a809281cf123410980e6822b2d7c24e4101820204540d18acc822b342c6a481a30c4e19cc6728ac7159227845658fe3083633e41f1851f078a0cbc1c88e44820328345788af7158a2bcc57a8df31c3a0f8c685872f0a3e096207fc42506dd00c60188d8881cb18040ca8cf88147355411b40a181463c4473840619dfa013a029c0531836028477e80608143014c0dc8c1a80a70284029805982a235ea02bc4d103cd014e0508053071230e2029c0a100a6016461b810117be03fc0728c29022a015a090c1cb031104562f28095831604e202bcc3f091e30ec02b8c4109aa024c2f24057878e12342748d0b0a3e0834696864f09ca10642a6868502aa35dc140820300ae0252072cc3f022a30ec09b8a7101ca088208ac2f51c52310424686470c7e023c59d410d87820eb40c88d8881ff02840298059187e30dc2468c3d01fe044461483c706d6060420b8e051d6e152413c8459047504061228c3681cb0d1c73a40939e2a01bc0c18e6b01390166050805301ca0e2461c85f7185201640498151187d024e56b82f91c52310400080930e76035461d8c3d1872122c4f48f97050a3fa2072c0530142039407bc2f9021d039604c8ad7042a0394049cad7026e024a072cad705f230ec7f7804117be0a140728f711879039661f8375061e08441e0851f08b2035a061cecf06f214e425440b386ea0322050c0a11dfa04a40828db91c22014c0508efd1cc63f4c082818502520bdc05980c31a8a01d405380b701ca0c7470481ab1f2e136a072ca7714fa29ec7cb8a6081870bdc6228c49016e312c7cb81a30c2d02ce2468078814b04440bd40a1820a3bf40c2805301420292058c36d06d62b7a052cefd02520bdc2f582471a8a063a050c10501423bf40c240a180a6014477e80791a8a))) (q (ReplayFast.packedGroup 6 0x3264648804f0092322463f8c47078e17dc3118db300c63eac28e8a0901a1010664b8c910082013c0248c8918fe0f1c034404199222e8464b8c991926147c0278c77045232241ff822f1dd227041868c7e804f011424580270082019c02d8099015602cc6404067993a02ac5f8405b80b62fbc2128ecf04a5016e0558fa115d10106022848b004e016c02080871906019c5f840879f420262020c045004e016c020808701330a745f64087816600ea020c48b19062fc40a88041010e328a02dc5f7013206fa013c05b004e17dc050402780b6011424580271906122c04381751945021e2458efd191a0f8c0c3809d15d5009e17c810f00b6011414e8c851dfa31f417c80b7190e31cc5a680271c45016e022805b02fa122c6408a85193a054c0a8837509aa327c18785e918f232841e08c9b050a147c0438b5280b7016c050c12b004502760098b5480b7016c0828a8480b7008c02d811901ea02f40e4842515d1016e00b8f8c808b29fc022856918c501160228c6900b6319c2448c6d1692008c0b880db0141016e0228c6900af088c0d98056808b0144632815118de0114633848918da054c26a8c61009231ac638805b1c462d2202dcc710c4218fc0478b488093335c1a5840b1f550116399809c8043001c5f94003808a01240018c0f141e2834011806506a235246858ce50c4e028c60b84d502d2008402d821f04563bac28b8b8507be0c6c33483b3070a01d420b84b90d763adc70281cd04ea02ba02dcd4919aa340c02d8d088147342c6808d4919aa08b46f983e31a1e279c2a1816d083a07746ec4003808a283c506802300ca000c60b822d1a1e34246f78d4919aa016e0c9816c8093008c02283511816012470783df03f6054459a8f27182901161a880a318160124027817f00b63054011811101be2cd460b80451821028e0518105181d028e0528fe10146302404982f502a202dc60a8b35182e0f2c03940a39fc230240a98b3509aa028a052c351017d028e60b805d87c616242ea862300ba150a02acd0d1d66176402a8fe88143004c572409d95ca004c5a44095891a00cc61b4093806630442468c44810f083c06b407d8022318a03dc1f7046901e601b8b371dfa013c03e40379c4a00da039c3e300d306547014037804601a401b8c191836307c00480b703f101a660c82f500d22cda01bc07318320a3401b81da80e72cdc17d806982e6021a01bc1a7006e2cdc60e807d02e201a2037c0371e9901a62468cdf19c23a1c0d0836702ee378c7aa8d4a80c70c9c773405f806e025c0ea8089029e3c8202cc22b00f5015e06a822509b2096c07f40538b96312a025c22b172d0126082810a808302cc025403b837e2fda01cc00717f900ae015801480630d440274007800e0052011c02300620414589403180463c8c01182f500622c3c57f803b016e2c6c00980388077008c5848015160e00cc0528b1080730524551403180463c8c011805103ad008e01881050046092c61c8063167d00c600a803100462fe41b480511c2500c6011803100b23bf40188151040d00c601180311836302c0e18033186e30fc6bd8b3b00ee03c417a83cb1e022f7c0af8b8b1ab6015a018c0310066081a018c0330062008c03c4031806600e40188489091a00cc6098cb7009e301c0888e7514d6026c60b832701063042018c031006600e602780f2806300cc027803102c608f403a40318ca235040f982271eba06aa011c105002a00c40118bfd09a200cc621838d02a600e2011c041071a00ec018801502a22fdc0118c050cd60f8c07e8c008047005401d8031008205445fb838d062219ac600826f04be0f0420b8e0307620f7c311802319ca09ec6b54041806200ec00a80f717f500ee018803b00820e34029849d009209bc1e08e0307c60e3461a8c171bee051462c4049871a084c024405386a2123405f81a9182d012661a866b18b90106018803b071a012402980710081014e0b0841704be3adc13c8c071832017c6114049806200ec0b080b10082105c75b8279029a3bb46814041871a0d44188835b19e6182c1ef8cd502f23baa01dc033183a00cc0188c0d09a200ec625822d1cca1a442d882791a3e0a1a01dc0310066058411f4031820a005401d803117fa00cc621838d007330b40f08033188601bc01740318062005401d8368806300ec00a8033012600e402980410062123465b8049182d00c6018838d017e028c109866b1869014e1c6805300d20514603406980e2025201cc093071a00cc01d8073013a01a433580a1006300e40188145182d01ce04980330076005403980b5028a07ea05ac095016312340fd4073871a02fc2b5845f029a33641d6860100e635ac1808c3281473174618804918b5028662e81b518b5027661981b5186900c61c68213006230d204ac31108be35240a6860102d20f7c6b581771b020c9c19a84130069024e019803b185602160198f7680e7342c71d864f0cf20f7c0ad403b820a005401d8bfd0066310c01780b500df0514607403b802a00ec5f98111180a01bc0cf8bfa80df033c0db8c00807701bc019803b183a044424e848d017e052460b4071891a301a037c03300763074088808d07c603342ff8627184a34ec59b403b80760e34019811100d2127201dc03b006630340e1811118960f8c116811b01a6041c14b4069891a) (q (ReplayFast.packedGroup 6 0x3c00f8015801217dc59c4001801a004c115802102da05ac00a81770376004c00483e5001a08ac2fb80010c02163418c8f2f0172032c1938385027e01b40708025012200d4529402199aa00f200fc01f001e00242fb8c2900c23772007c00d00120084009802900fe398c011800f14e2335c7b08076801f003c014c0211cc62cec004801307ca0112010c3271cc600846c483c10012004c0398b3a80433624731801f1e7601dc7b08022803f00340048059002500360048013001a007c0108003195a398c0208ca88043003400483ab0042001c63d4021802600240088c61003e398c0208070801b003400fc141001100660098041001100360048019002e007c0088c7517f60d845738051001a2a02008c0110011007e00483ab000e005c63a80170062071200cc0410025005e00483ab005900260828c1f0012004c01c822b167e016c0d84013802600847c88021002e3e0a009c01f0152004c0108b3f004601ac04040138042007c0548009167e310c0118c0f0052004c56d825d1ef600640f84029803e02a407780218042011c01082071dfa008600f80a90052008402b8029809200cc2fb8029009e3f445fa8b3300462fdc142806b108604645678c01082e03a46b28d28809f0124019802917f617dc7e88bf517ee0a14210806702a207ba019c0090006013c029828500aa00cc7e980b700ba317c625820f0842019a02ec1031a19015602a8033167901560298003050a00242108d27016e2d1a029c01f1e8e013c00f80a700ea008c0358122809f17dc00f80a717ba17dc02780331855013e00182850bee00242108d2703d101262fb8c29009e01246058fe9005201c461b8421050a002402a8204809f00a45fc4049805200cc5fc4029803e02a4003401f83d604147e2801f1726014c0b2804f009200a45c68019172d014e0248053000e2fea029c01f00a6001c5d2405380a6001c5cc40539f8a00640038ba6809f2e6c0018ba8803f041400f80ac809301240118b1f00d609da024c03300560a4201fc421007d00de2108064805f3bf45fd40278062395200fc01f004e0444082802b17ea00e45fc8c051666054404d8c0300d22ffa00fc05302a2008c0138111016600bc5a28b471676013c00f809b14b20c9c0418b40805f041408881510046009c0178c5318be31041e5806f1c1d00be059802702a200bc61f804f0b3100be116805a804f044408280b3004e054401b802f18862cf46248c4b0796083c78c402f804e008c0828151006e044401782f502ce01743698b45168e017c0a48b41009203ca02ec05900262e5c0a48ab8805f00bc02480ee806f0c4401b8c06804f00ac0828111004e0124709402782a2300c013863f17ea008c01c8bff180a023c02e80f51662002a039c3e5009501761f6805c80e3000c63a406f87be012a001c00300f10156001805480d3000c0454037800600da033c003022d01960018df280c7000c12b405f800604b202ec0031e1d016e0018fa2809b000c7cb404b800638ea020c003009900160028172807f000c68d4005807e010401180051cd2103c1fd404180460014076809705f6001c0048f4f1c82100c06e804b0082090a025c00901d6099406e404580063972021c0031bdd001600280430046118402580450a2d012e13982751e9d010e17d800705ee0ffc114804b0086012c17d800704522e3c17d82f707fe2e2c1f188050fbd012e5cb82fb000e08a417b83ff00b6012c620405b85f6314a025c3e5043a1f7a021c2fb05ee08cc3ef83ed07ce30e2002c00300b60be4011804300ea001413481bb00ae014c14285d70382012a002c0430046025c17d8461000a0be40ea80891f263e52021c023012e0014021814f03aa0222021c023008606bc02e82f505f20df406c405d8046010c03d82f28087025c03282fb05ea0be4021864d00de04d411a805f05e607fc1be8f61091e12ac2a786c903da20a202dc2fb000e1184002805d00c6008c04b8089029e016a031c05d0046118404b82690082195a02ec02305f6001c23081d500b7090432b40578052014e0018079180d00fe17d8007007d011613382651e9d010600282d505ae022201fc2f506d100f60018d48804f000c32340158006117a008c3ab000d000e01580110082009c0018e528023000c013800f0079000e013801b00460044001809f007e0e6473e85ea8007005459e848d00062cda020c29d002100f65a8848d1691005600780268023005401e848b017e009c008800d008a01046414045806602fa020c73315d5005600a80be807b010405f8057071200cc01e4041817e00cc010403d80fa009e0208027006602fc01e8029091a29cc0828c43008a0f041378cb719ae0f1c6154045806600a424680bf020a310c0278095098e01cc08f8052807b009c019803d008200a42468095009e29ca020c041004d00f6013803d008305940388254807b009c0498033017e00a4246804118560bd405b8b3d18960174621811301f22e3401e8cb6808300a42468084805300cc0018c0c802b00a400a402780560114246848b004e2a0c64a81050082123426a815304a101066488c9900820f8c02d40418082054412840419932324464b80411926018c63f805118ee32240338e2316a1019e64c8c910c4218fc0478b5080c7325c774805b809e3222020c041192e) (ReplayFast.packedGroup 4 0xb0222002c0008047000d00060828023001e00140ef80090622008c007801b0006002c00680130022000403a8285000a1084693808c80270414011800b001a000403a802b0072301401b8bfa802304140058c4318962cf41f1822d1b7a0544624400f8026002e0058023003a00147b3400b870e29bc00780228013089c00482fd002a008a004cc09004600247b54007802201da001c1050006001c5fc8105000e00340018017180a04140038bfb07c6002c000803f00e9005e0018105000e31e2001c003002e0014535401780063daa005c02b001500560028f6e8027008c00480f28023008c0028f3a801f0014105400b9caa001401d40018002002a006c00102550016000800480130574000c015002200040178001002200540138009002200540638c0480130054008800f001a0024009804d1806134400b400f802a00241d58007001e2ffa00bc01300120f9c006804b0782018a000c0150002008200ac0170002003c61d8017002a00640078a1a8033006400680130456010a00ac051002900660b2800f057200040308b3a802b005400485f71bba000400485f700c230a2000c02b003e0064000401f80320da2007c01f0012004c020801f1cc6003c010c01117f1007e0088369001f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23246 : (runProg 6 (evenMask 217) (s23246,get4 s23246 0) p23246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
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
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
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
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h18 h50 h51 h57 h67 h74 h82 h85 h89 h108 h110 h114 h115 h119 h125 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u44 := (R u108 Z2242 108)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u108 Z2473 108) 112)
  have u104 := (R u112 (R u108 Z2481 108) 112)
  have u128 := (R u112 (R u108 Z2482 108) 112)
  have u80 := (R u112 (R u108 Z2483 108) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u125 (R u119 (R u113 Z2718 113) 119) 125)
  have u55 := (R u119 Z2787 119)
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s23246 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4574,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1247 96),Z6257,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R (R Z7496 u18 18) u82 82),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,Z3649⟩,⟨⟨Z336,Z4926,Z336,Z336⟩,⟨Z1477,(R Z6807 u89 89),Z1477,Z1477⟩,⟨(R (R Z2675 u114 114) u115 115),Z7590,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3866⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5225,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u2 Z1725 2),(R Z7043 u74 74),(R u2 Z1725 2),(R u2 Z1725 2)⟩,Z3005,Z4102⟩,⟨⟨(R Z1015 u18 18),(R Z5498 u127 127),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z7293 u18 18) u82 82),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3393,Z4306⟩⟩,⟨⟨⟨Z159,Z4650,Z159,Z159⟩,⟨Z1363,(R (R Z6375 u18 18) u82 82),Z1363,Z1363⟩,⟨Z2313,(R (R (R Z7516 u18 18) u82 82) u89 89),Z2313,Z2313⟩,Z3697⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4984,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1534 32),(R Z6884 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2774,Z7616,Z2774,Z2774⟩,Z3978⟩,⟨⟨Z667,(R Z5351 u127 127),Z667,Z667⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7175 u74 74),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z3061,Z4158⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5638,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u48 Z2035 48),Z7324,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3452,Z4370⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4733,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1407 u89 89),Z6641,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2402 48),(R (R Z7537 u18 18) u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3762⟩,⟨⟨Z519,Z5057,Z519,Z519⟩,⟨(R u32 Z1576 32),(R (R Z6932 u18 18) u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2864 u55 55),(R Z7698 u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4014⟩,⟨⟨Z735,(R Z5402 u127 127),Z735,Z735⟩,⟨(R u108 Z1852 108),(R (R (R Z7209 u18 18) u74 74) u82 82),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R (R u125 (R Z3153 u117 117) 125) u127 127),Z4220⟩,⟨⟨Z1159,Z5695,Z1159,Z1159⟩,⟨Z2136,Z7353,Z2136,Z2136⟩,Z3521,Z4442⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4773,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1432 32),(R (R Z6765 u18 18) u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u113 Z2518 113),(R (R Z7567 u85 85) u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3829⟩,⟨⟨Z565,Z5095,Z565,Z565⟩,⟨(R u32 Z1637 32),(R (R Z6956 u18 18) u82 82),(R u32 Z1637 32),(R u32 Z1637 32)⟩,Z2962,Z4066⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5455,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1920 u117 117),(R (R Z7235 u74 74) u85 85),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u48 (R u32 Z3274 32) 48),Z4264⟩,⟨⟨(R u32 Z1210 32),Z6041,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2201,(R (R Z7403 u18 18) u82 82),Z2201,Z2201⟩,Z3589,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4586 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6349 u18 18) u82 82),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 (R u108 Z2279 108) 112),(R (R (R Z7502 u18 18) u82 82) u85 85),(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,Z3660⟩,⟨⟨(R Z347 u67 67),Z4932,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1490 u61 61),Z6815,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u49 Z2687 49),Z7597,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3875⟩,⟨⟨Z648,Z5258,Z648,Z648⟩,⟨(R Z1759 u114 114),(R (R (R Z7083 u18 18) u82 82) u85 85),(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R (R Z3020 u51 51) u57 57),(R Z4118 u127 127)⟩,⟨⟨Z1024,Z5592,Z1024,Z1024⟩,⟨Z1981,(R (R Z7310 u18 18) u82 82),Z1981,Z1981⟩,Z3424,Z4320⟩⟩,⟨⟨⟨Z185,Z4660,Z185,Z185⟩,⟨Z1373,(R (R Z6389 u18 18) u82 82),Z1373,Z1373⟩,⟨(R u125 Z2341 125),(R (R Z7522 u18 18) u82 82),(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3704⟩,⟨⟨(R u65 Z447 65),Z4995,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1548 96),(R (R Z6905 u74 74) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7634 u85 85) u89 89),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3986⟩,⟨⟨Z676,Z5363,Z676,Z676⟩,⟨Z1819,(R Z7181 u74 74),Z1819,Z1819⟩,(R u108 Z3081 108),Z4178⟩,⟨⟨Z1104,Z5654,Z1104,Z1104⟩,⟨(R u48 Z2050 48),(R (R Z7332 u85 85) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3465,Z4386⟩⟩,⟨⟨⟨Z262,Z4737,Z262,Z262⟩,⟨Z1411,(R Z6720 u89 89),Z1411,Z1411⟩,⟨(R u48 Z2407 48),(R (R Z7543 u18 18) u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3767⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5063,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),Z6940,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u119 Z2870 119),Z7766,(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z4024⟩,⟨⟨Z749,Z5432,Z749,Z749⟩,⟨(R u108 Z1859 108),(R (R Z7215 u74 74) u85 85),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3158,Z4230⟩,⟨⟨Z1180,(R Z5716 u127 127),Z1180,Z1180⟩,⟨Z2145,Z7360,Z2145,Z2145⟩,Z3533,Z4458⟩⟩,⟨⟨⟨Z309,Z4778,Z309,Z309⟩,⟨(R u96 Z1446 96),(R (R Z6793 u18 18) u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2628,(R Z7571 u85 85),Z2628,Z2628⟩,Z3842⟩,⟨⟨(R Z591 u44 44),Z5158,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 Z1644 96),Z6964,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2970 u50 50) u57 57),Z4074⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5467,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1927,(R (R Z7241 u74 74) u89 89),Z1927,Z1927⟩,Z3320,Z4272⟩,⟨⟨(R u32 Z1218 32),(R (R Z6115 u18 18) u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2206,(R (R Z7408 u18 18) u82 82),Z2206,Z2206⟩,Z3614,Z4526⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4596,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z1328 u18 18),(R (R (R Z6357 u18 18) u82 82) u89 89),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u112 (R u108 Z2286 108) 112),(R (R (R Z7506 u18 18) u82 82) u85 85),(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,Z3668⟩,⟨⟨(R Z352 u67 67),Z4953,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1519,(R Z6833 u89 89),Z1519,Z1519⟩,⟨Z2748,Z7605,Z2748,Z2748⟩,Z3880⟩,⟨⟨Z653,Z5292,Z653,Z653⟩,⟨Z1765,(R (R Z7087 u18 18) u82 82),Z1765,Z1765⟩,Z3029,Z4126⟩,⟨⟨(R Z1037 u82 82),(R Z5607 u127 127),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1995,(R (R Z7314 u18 18) u82 82),Z1995,Z1995⟩,Z3433,Z4334⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z4672 u127 127),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1378,Z6429,Z1378,Z1378⟩,⟨(R u48 Z2351 48),(R (R Z7526 u18 18) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3710⟩,⟨⟨Z472,Z5006,Z472,Z472⟩,⟨(R u96 Z1558 96),(R Z6910 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u119 Z2823 119),(R Z7649 u85 85),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3994⟩,⟨⟨Z695,(R Z5381 u127 127),Z695,Z695⟩,⟨Z1828,(R Z7189 u74 74),Z1828,Z1828⟩,Z3093,Z4198⟩,⟨⟨Z1141,Z5665,Z1141,Z1141⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7341 u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3505,Z4410⟩⟩,⟨⟨⟨Z276,Z4754,Z276,Z276⟩,⟨(R u32 Z1418 32),(R (R Z6734 u18 18) u82 82),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2411 48),(R (R Z7549 u18 18) u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3774⟩,⟨⟨Z544,Z5067,Z544,Z544⟩,⟨(R u96 Z1600 96),(R (R (R Z6947 u18 18) u82 82) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u125 (R u113 Z2924 113) 125),Z4050⟩,⟨⟨(R Z771 u80 80),Z5437,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1871,(R Z7219 u74 74),Z1871,Z1871⟩,(R u125 Z3189 125),Z4242⟩,⟨⟨(R u119 Z1192 119),Z5738,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z2159 u44 44),Z7381,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3543,Z4470⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4907,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1456 96),(R (R Z6797 u18 18) u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2648,(R Z7576 u85 85),Z2648,Z2648⟩,Z3854⟩,⟨⟨(R u108 Z611 108),Z5176,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u96 Z1652 96),(R Z6975 u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2985,Z4082⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5475,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1934,(R Z7251 u74 74),Z1934,Z1934⟩,Z3333,Z4280⟩,⟨⟨(R u96 Z1232 96),Z6145,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u108 Z2217 108),Z7418,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3618,Z4554⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u18 18),(R Z4618 u127 127),(R (R u2 Z61 2) u18 18),(R (R u2 Z61 2) u18 18)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z6365 u18 18) u82 82),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2300,(R (R (R Z7512 u18 18) u82 82) u89 89),Z2300,Z2300⟩,Z3677⟩,⟨⟨Z382,Z4979,Z382,Z382⟩,⟨(R u32 Z1530 32),Z6861,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2755 u50 50),Z7610,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3885⟩,⟨⟨Z658,Z5342,Z658,Z658⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7092 u18 18) u82 82),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R Z3049 u115 115),Z4142⟩,⟨⟨(R Z1041 u82 82),(R Z5624 u127 127),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u119 Z2019 119),(R Z7320 u85 85),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3445,Z4354⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4708 u127 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1403,Z6541,Z1403,Z1403⟩,⟨(R u48 Z2361 48),(R (R Z7532 u18 18) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3758⟩,⟨⟨Z478,Z5016,Z478,Z478⟩,⟨Z1570,(R (R Z6918 u18 18) u82 82),Z1570,Z1570⟩,⟨(R (R u119 (R (R Z2839 u115 115) u117 117) 119) u127 127),(R Z7688 u89 89),(R (R u119 (R (R Z2839 u115 115) u117 117) 119) u127 127),(R (R u119 (R (R Z2839 u115 115) u117 117) 119) u127 127)⟩,Z4006⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z5385,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R Z1844 u44 44),(R (R (R Z7205 u18 18) u74 74) u82 82),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u125 Z3137 125),Z4210⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z5679 u127 127),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2131,(R Z7346 u89 89),Z2131,Z2131⟩,Z3510,Z4430⟩⟩,⟨⟨⟨Z293,Z4762,Z293,Z293⟩,⟨(R u32 Z1425 32),(R (R (R Z6750 u18 18) u74 74) u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2464 48),(R (R Z7555 u18 18) u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3800⟩,⟨⟨(R Z559 u67 67),(R Z5072 u127 127),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1606 96),(R (R Z6951 u18 18) u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u125 (R u113 Z2936 113) 125),Z4058⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5447,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7225 u74 74),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R (R Z3210 u110 110) u128 128),Z4254⟩,⟨⟨Z1201,Z5797,Z1201,Z1201⟩,⟨Z2170,(R (R (R Z7399 u18 18) u82 82) u85 85),Z2170,Z2170⟩,Z3560,Z4482⟩⟩,⟨⟨⟨Z329,(R Z4920 u127 127),Z329,Z329⟩,⟨Z1466,(R (R Z6801 u18 18) u82 82),Z1466,Z1466⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7581 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3860⟩,⟨⟨Z628,Z5213,Z628,Z628⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6985 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2996 u114 114),Z4094⟩,⟨⟨Z997,Z5489,Z997,Z997⟩,⟨Z1960,(R Z7266 u74 74),Z1960,Z1960⟩,Z3341,Z4290⟩,⟨⟨(R u96 Z1241 96),(R Z6205 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u108 Z2224 108),(R (R Z7492 u18 18) u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3642,Z4564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4578,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1255,(R (R Z6293 u18 18) u82 82),Z1255,Z1255⟩,⟨(R u112 (R u108 Z2273 108) 112),(R (R Z7498 u18 18) u82 82),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,Z3651⟩,⟨⟨Z340,Z4928,Z340,Z340⟩,⟨Z1478,Z6810,Z1478,Z1478⟩,⟨(R (R Z2676 u114 114) u115 115),Z7592,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3868⟩,⟨⟨Z645,Z5226,Z645,Z645⟩,⟨(R u2 Z1727 2),(R Z7047 u74 74),(R u2 Z1727 2),(R u2 Z1727 2)⟩,Z3006,Z4106⟩,⟨⟨Z1021,(R Z5502 u127 127),Z1021,Z1021⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z7307 u18 18) u82 82),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3394,(R Z4310 u127 127)⟩⟩,⟨⟨⟨Z160,Z4652,Z160,Z160⟩,⟨Z1364,(R (R Z6377 u18 18) u82 82),Z1364,Z1364⟩,⟨(R Z2318 u61 61),(R (R (R Z7517 u18 18) u82 82) u89 89),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3699⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4985,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1535 32),(R (R Z6887 u18 18) u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2775,Z7625,Z2775,Z2775⟩,Z3980⟩,⟨⟨Z668,Z5352,Z668,Z668⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7177 u74 74) u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R Z3075 u44 44),Z4162⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z5642 u127 127),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u48 Z2041 48),Z7325,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3455,Z4374⟩⟩,⟨⟨⟨Z247,Z4734,Z247,Z247⟩,⟨(R Z1408 u89 89),(R Z6714 u74 74),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2403 48),(R (R Z7539 u18 18) u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3763⟩,⟨⟨Z522,Z5058,Z522,Z522⟩,⟨(R u32 Z1577 32),Z6933,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2865 u55 55),(R Z7699 u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4016⟩,⟨⟨Z746,Z5403,Z746,Z746⟩,⟨(R u108 Z1853 108),(R (R (R Z7210 u18 18) u74 74) u82 82),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R u125 (R Z3155 u117 117) 125) u127 127),Z4222⟩,⟨⟨Z1160,(R Z5697 u127 127),Z1160,Z1160⟩,⟨Z2141,Z7355,Z2141,Z2141⟩,Z3522,Z4444⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4774,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1440 96),Z6770,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2519 113),(R Z7568 u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3830⟩,⟨⟨Z567,Z5096,Z567,Z567⟩,⟨(R u32 Z1639 32),(R (R Z6957 u18 18) u82 82),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z2965,Z4068⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5458,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1922 u117 117),(R (R Z7236 u74 74) u85 85),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u48 (R u32 Z3280 32) 48),Z4266⟩,⟨⟨(R u32 Z1212 32),(R (R Z6045 u18 18) u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2203,(R (R Z7404 u18 18) u82 82),Z2203,Z2203⟩,Z3591,Z4502⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z4588 u127 127),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1307,(R (R Z6351 u18 18) u82 82),Z1307,Z1307⟩,⟨(R u112 (R u108 Z2280 108) 112),(R (R (R Z7503 u18 18) u82 82) u85 85),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,Z3663⟩,⟨⟨(R Z348 u67 67),Z4933,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u125 Z1502 125),Z6816,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u49 Z2688 49),Z7598,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3876⟩,⟨⟨Z650,Z5259,Z650,Z650⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R (R Z7084 u18 18) u82 82) u89 89),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R (R Z3021 u51 51) u57 57),(R Z4120 u127 127)⟩,⟨⟨Z1025,(R Z5597 u127 127),Z1025,Z1025⟩,⟨Z1984,(R (R Z7311 u18 18) u82 82),Z1984,Z1984⟩,Z3427,Z4322⟩⟩,⟨⟨⟨Z186,Z4662,Z186,Z186⟩,⟨Z1374,(R (R Z6393 u18 18) u82 82),Z1374,Z1374⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R Z7523 u18 18) u82 82),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3706⟩,⟨⟨(R u65 Z450 65),Z4996,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1549 96),(R (R Z6906 u74 74) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7636 u85 85) u89 89),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3988⟩,⟨⟨Z692,Z5375,Z692,Z692⟩,⟨Z1821,(R Z7185 u74 74),Z1821,Z1821⟩,(R u108 Z3086 108),Z4182⟩,⟨⟨Z1105,Z5656,Z1105,Z1105⟩,⟨Z2083,(R Z7333 u85 85),Z2083,Z2083⟩,Z3467,Z4390⟩⟩,⟨⟨⟨Z263,Z4740,Z263,Z263⟩,⟨(R Z1412 u89 89),Z6721,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2408 48),(R (R Z7544 u18 18) u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3769⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5064,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),Z6943,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2879,Z7794,Z2879,Z2879⟩,Z4026⟩,⟨⟨Z761,Z5433,Z761,Z761⟩,⟨Z1860,(R (R Z7216 u74 74) u89 89),Z1860,Z1860⟩,(R Z3181 u61 61),Z4232⟩,⟨⟨(R u119 Z1181 119),Z5719,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2146,Z7364,Z2146,Z2146⟩,Z3534,Z4462⟩⟩,⟨⟨⟨Z310,Z4793,Z310,Z310⟩,⟨(R u96 Z1450 96),(R (R (R Z6794 u18 18) u82 82) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2645,(R Z7572 u85 85),Z2645,Z2645⟩,Z3847⟩,⟨⟨Z599,Z5160,Z599,Z599⟩,⟨(R u96 Z1645 96),Z6966,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2971 u50 50) u57 57),Z4076⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5468,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1930,(R (R Z7245 u74 74) u89 89),Z1930,Z1930⟩,Z3322,Z4274⟩,⟨⟨(R u32 Z1219 32),Z6129,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2208,(R (R Z7409 u18 18) u82 82),Z2208,Z2208⟩,Z3615,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4600,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1330,(R (R (R Z6359 u18 18) u82 82) u89 89),Z1330,Z1330⟩,⟨(R u112 (R u108 Z2287 108) 112),(R (R (R Z7507 u18 18) u82 82) u85 85),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,Z3670⟩,⟨⟨Z377,Z4954,Z377,Z377⟩,⟨(R u32 Z1520 32),Z6850,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2749,Z7606,Z2749,Z2749⟩,Z3881⟩,⟨⟨Z654,Z5320,Z654,Z654⟩,⟨Z1770,(R (R Z7088 u18 18) u82 82),Z1770,Z1770⟩,Z3035,Z4128⟩,⟨⟨(R Z1038 u82 82),Z5611,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R Z2002 u55 55),(R (R Z7315 u18 18) u82 82),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3434,Z4338⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4682,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1380,(R Z6493 u89 89),Z1380,Z1380⟩,⟨(R u48 Z2352 48),(R (R Z7528 u18 18) u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3719⟩,⟨⟨(R u2 Z473 2),(R Z5011 u127 127),(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u96 Z1559 96),(R Z6911 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u127 127),(R Z7660 u85 85),(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u127 127),(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u127 127)⟩,Z3996⟩,⟨⟨Z697,Z5382,Z697,Z697⟩,⟨Z1830,(R (R (R Z7202 u18 18) u74 74) u82 82),Z1830,Z1830⟩,(R u108 Z3094 108),Z4200⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5666,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7343 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3506,(R Z4418 u127 127)⟩⟩,⟨⟨⟨Z287,Z4758,Z287,Z287⟩,⟨(R u32 Z1419 32),Z6738,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2456 48),(R (R Z7550 u18 18) u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3793⟩,⟨⟨Z550,Z5069,Z550,Z550⟩,⟨(R u96 Z1601 96),(R (R (R Z6948 u18 18) u82 82) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2927 113),Z4052⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z5442 u127 127),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1873,(R Z7220 u74 74),Z1873,Z1873⟩,(R u125 Z3191 125),Z4246⟩,⟨⟨(R u119 Z1193 119),(R Z5742 u127 127),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z2162 u44 44),Z7386,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3553,Z4474⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4910,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1457 96),(R (R Z6798 u18 18) u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7578 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3855⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z5177 u127 127),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z6976 u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2988,Z4084⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5476,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1950,(R Z7259 u74 74),Z1950,Z1950⟩,Z3335,Z4282⟩,⟨⟨(R u96 Z1235 96),Z6149,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u108 Z2218 108),(R (R (R Z7489 u18 18) u82 82) u85 85),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3619,Z4556⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z4620 u127 127),Z141,Z141⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z6367 u18 18) u82 82),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2304,(R (R (R Z7513 u18 18) u82 82) u89 89),Z2304,Z2304⟩,Z3680⟩,⟨⟨Z385,Z4980,Z385,Z385⟩,⟨(R u32 Z1531 32),Z6867,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2756 u50 50),Z7612,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3886⟩,⟨⟨Z660,Z5343,Z660,Z660⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7093 u18 18) u82 82),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R (R Z3051 u115 115) u127 127),Z4150⟩,⟨⟨Z1044,Z5632,Z1044,Z1044⟩,⟨(R u119 Z2022 119),(R Z7321 u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3446,Z4358⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4710,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1404,Z6543,Z1404,Z1404⟩,⟨(R u48 Z2362 48),(R (R Z7533 u18 18) u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3759⟩,⟨⟨(R u2 Z479 2),(R Z5020 u127 127),(R u2 Z479 2),(R u2 Z479 2)⟩,⟨Z1572,Z6923,Z1572,Z1572⟩,⟨Z2840,(R Z7689 u89 89),Z2840,Z2840⟩,Z4008⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z5389 u127 127),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u108 Z1846 108),(R (R (R Z7206 u18 18) u74 74) u82 82),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u125 Z3138 125),Z4212⟩,⟨⟨Z1148,Z5687,Z1148,Z1148⟩,⟨Z2133,(R Z7347 u89 89),Z2133,Z2133⟩,Z3514,Z4432⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4763,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1426 32),(R (R Z6752 u74 74) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2469 48),(R (R Z7558 u18 18) u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3813⟩,⟨⟨(R Z560 u67 67),Z5090,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R Z1624 u127 127),(R (R Z6952 u18 18) u82 82),(R Z1624 u127 127),(R Z1624 u127 127)⟩,Z2946,Z4060⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5449,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7228 u74 74) u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R (R Z3233 u55 55) u61 61),Z4256⟩,⟨⟨(R u32 Z1203 32),Z5800,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u108 Z2176 108),(R (R (R Z7400 u18 18) u82 82) u89 89),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3561,Z4486⟩⟩,⟨⟨⟨Z330,Z4922,Z330,Z330⟩,⟨Z1471,(R (R Z6803 u18 18) u82 82),Z1471,Z1471⟩,⟨Z2672,(R Z7582 u89 89),Z2672,Z2672⟩,Z3861⟩,⟨⟨Z634,Z5215,Z634,Z634⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6990 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2997 u114 114),Z4096⟩,⟨⟨Z999,Z5492,Z999,Z999⟩,⟨Z1969,(R Z7272 u74 74),Z1969,Z1969⟩,Z3384,Z4294⟩,⟨⟨(R u96 Z1242 96),(R Z6221 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u108 Z2225 108),(R (R Z7493 u18 18) u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3644,Z4566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4582,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6295 u18 18) u82 82),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R (R Z7499 u18 18) u82 82),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,Z3654⟩,⟨⟨Z341,Z4929,Z341,Z341⟩,⟨Z1483,Z6811,Z1483,Z1483⟩,⟨(R (R Z2677 u114 114) u115 115),Z7594,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3873⟩,⟨⟨Z646,Z5228,Z646,Z646⟩,⟨(R u2 Z1730 2),(R (R Z7068 u18 18) u82 82),(R u2 Z1730 2),(R u2 Z1730 2)⟩,Z3009,Z4110⟩,⟨⟨Z1022,Z5587,Z1022,Z1022⟩,⟨Z1977,(R (R (R Z7308 u18 18) u82 82) u85 85),Z1977,Z1977⟩,Z3395,Z4314⟩⟩,⟨⟨⟨Z161,Z4654,Z161,Z161⟩,⟨Z1369,(R (R Z6379 u18 18) u82 82),Z1369,Z1369⟩,⟨(R u125 Z2338 125),(R (R (R Z7519 u18 18) u82 82) u89 89),(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3701⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4990 u127 127),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1546 96),(R (R (R Z6903 u18 18) u74 74) u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2776,Z7630,Z2776,Z2776⟩,Z3982⟩,⟨⟨Z669,Z5353,Z669,Z669⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7178 u74 74),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R Z3077 u44 44),Z4164⟩,⟨⟨Z1095,(R Z5646 u127 127),Z1095,Z1095⟩,⟨(R u48 Z2047 48),Z7327,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3456,Z4378⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4735,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R Z1409 u89 89),(R (R Z6717 u18 18) u82 82),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2404 48),(R (R Z7540 u18 18) u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3764⟩,⟨⟨Z531,Z5059,Z531,Z531⟩,⟨(R u32 Z1578 32),(R Z6934 u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2866,(R Z7716 u89 89),Z2866,Z2866⟩,Z4018⟩,⟨⟨Z747,(R Z5407 u127 127),Z747,Z747⟩,⟨Z1854,(R (R (R Z7212 u18 18) u74 74) u82 82),Z1854,Z1854⟩,(R u125 (R Z3156 u117 117) 125),Z4226⟩,⟨⟨(R Z1172 u55 55),(R Z5701 u127 127),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z2142,Z7356,Z2142,Z2142⟩,Z3524,Z4446⟩⟩,⟨⟨⟨Z300,Z4775,Z300,Z300⟩,⟨(R u96 Z1444 96),(R (R Z6779 u18 18) u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u113 Z2520 113),(R Z7569 u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3831⟩,⟨⟨(R Z588 u44 44),(R Z5101 u127 127),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1642 32),(R Z6959 u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2967 u50 50) u57 57),Z4070⟩,⟨⟨Z936,(R Z5463 u127 127),Z936,Z936⟩,⟨(R Z1923 u117 117),(R (R Z7238 u74 74) u89 89),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u48 (R u32 Z3283 32) 48),Z4268⟩,⟨⟨(R u32 Z1215 32),Z6105,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2204,(R (R Z7405 u18 18) u82 82),Z2204,Z2204⟩,Z3595,(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4590,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1314,(R (R (R Z6353 u18 18) u82 82) u85 85),Z1314,Z1314⟩,⟨(R u112 (R u108 Z2281 108) 112),(R (R (R Z7504 u18 18) u82 82) u85 85),(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,Z3665⟩,⟨⟨(R Z349 u67 67),Z4946,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u125 Z1508 125),(R Z6823 u85 85),(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u49 Z2700 49),Z7600,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3878⟩,⟨⟨Z651,Z5261,Z651,Z651⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z7085 u18 18) u82 82),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R (R Z3023 u51 51) u57 57),Z4122⟩,⟨⟨Z1035,Z5598,Z1035,Z1035⟩,⟨Z1990,(R (R Z7312 u18 18) u82 82),Z1990,Z1990⟩,Z3428,Z4326⟩⟩,⟨⟨⟨Z187,Z4666,Z187,Z187⟩,⟨Z1375,Z6409,Z1375,Z1375⟩,⟨(R u48 Z2349 48),(R (R Z7524 u18 18) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3707⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4997,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1556 96),(R Z6907 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7637 u85 85) u89 89),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3990⟩,⟨⟨Z693,Z5376,Z693,Z693⟩,⟨Z1822,(R Z7186 u74 74),Z1822,Z1822⟩,(R u108 Z3088 108),Z4194⟩,⟨⟨(R Z1121 u18 18),Z5657,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z2084,(R Z7334 u85 85),Z2084,Z2084⟩,Z3500,Z4394⟩⟩,⟨⟨⟨Z267,Z4749,Z267,Z267⟩,⟨Z1413,Z6725,Z1413,Z1413⟩,⟨(R u48 Z2409 48),(R (R Z7546 u18 18) u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3771⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5065,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1582 32),Z6944,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2892 u104 104) u128 128),Z7815,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩,Z4038⟩,⟨⟨Z762,Z5434,Z762,Z762⟩,⟨(R u108 Z1864 108),(R Z7217 u74 74),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R Z3182 u61 61),Z4234⟩,⟨⟨(R u119 Z1184 119),(R Z5724 u127 127),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2156,Z7368,Z2156,Z2156⟩,Z3536,(R Z4466 u127 127)⟩⟩,⟨⟨⟨Z320,Z4904,Z320,Z320⟩,⟨(R u96 Z1451 96),(R (R (R Z6795 u18 18) u82 82) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2646,(R Z7573 u85 85),Z2646,Z2646⟩,Z3848⟩,⟨⟨(R u108 Z600 108),Z5163,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u96 Z1648 96),Z6969,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2973,Z4078⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z5472 u127 127),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1931,(R Z7248 u74 74),Z1931,Z1931⟩,Z3328,Z4276⟩,⟨⟨(R u32 Z1221 32),Z6133,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2209,Z7413,Z2209,Z2209⟩,Z3616,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4610,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1333 u18 18),(R (R Z6361 u18 18) u82 82),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u108 Z2292 108),(R (R (R Z7509 u18 18) u82 82) u85 85),(R u108 Z2292 108),(R u108 Z2292 108)⟩,Z3672⟩,⟨⟨Z379,Z4959,Z379,Z379⟩,⟨(R u32 Z1521 32),Z6854,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2750,Z7607,Z2750,Z2750⟩,Z3882⟩,⟨⟨Z656,Z5321,Z656,Z656⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7089 u18 18) u82 82),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R (R Z3046 u115 115) u127 127),Z4130⟩,⟨⟨(R Z1039 u82 82),(R Z5616 u127 127),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u119 Z2015 119),(R (R Z7317 u18 18) u82 82),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3436,Z4342⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4690 u127 127),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1394,(R Z6497 u89 89),Z1394,Z1394⟩,⟨(R u48 Z2359 48),(R (R Z7529 u18 18) u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3741⟩,⟨⟨(R u2 Z474 2),Z5014,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u96 Z1560 96),(R Z6914 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u127 127),(R Z7670 u85 85),(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u127 127),(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u127 127)⟩,Z3998⟩,⟨⟨Z705,Z5383,Z705,Z705⟩,⟨Z1834,(R (R (R (R Z7203 u18 18) u74 74) u82 82) u85 85),Z1834,Z1834⟩,(R u108 Z3098 108),Z4202⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5667,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2128,(R Z7344 u89 89),Z2128,Z2128⟩,Z3508,Z4422⟩⟩,⟨⟨⟨Z288,Z4760,Z288,Z288⟩,⟨(R u32 Z1420 32),Z6739,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2458 48),(R (R Z7552 u18 18) u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3794⟩,⟨⟨Z551,Z5070,Z551,Z551⟩,⟨(R u96 Z1603 96),(R (R Z6949 u18 18) u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u125 (R u113 Z2930 113) 125),Z4054⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5444,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7222 u74 74),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R u125 Z3193 125),(R Z4250 u127 127)⟩,⟨⟨(R u119 Z1194 119),(R Z5746 u127 127),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u108 Z2164 108),Z7395,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3555,Z4476⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4911,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1458 96),(R (R Z6799 u18 18) u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7579 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3856⟩,⟨⟨Z618,Z5208,Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6979 u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2993 u114 114),Z4088⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z5480 u127 127),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1956,(R Z7260 u74 74),Z1956,Z1956⟩,Z3337,Z4286⟩,⟨⟨(R u96 Z1236 96),(R (R (R Z6177 u18 18) u74 74) u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u108 Z2219 108),(R (R (R Z7490 u18 18) u82 82) u89 89),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3620,Z4558⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z4624,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R Z6369 u18 18) u82 82),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2306,(R (R (R Z7514 u18 18) u82 82) u89 89),Z2306,Z2306⟩,Z3683⟩,⟨⟨Z391,Z4981,Z391,Z391⟩,⟨(R u32 Z1532 32),Z6869,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2757 u50 50),Z7613,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3974⟩,⟨⟨Z665,Z5346,Z665,Z665⟩,⟨Z1796,Z7134,Z1796,Z1796⟩,Z3052,Z4152⟩,⟨⟨Z1057,Z5636,Z1057,Z1057⟩,⟨(R (R Z2025 u104 104) u111 111),Z7322,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3447,Z4362⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4726 u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1405,Z6557,Z1405,Z1405⟩,⟨(R u48 Z2363 48),(R (R Z7534 u18 18) u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3760⟩,⟨⟨Z512,(R Z5028 u127 127),Z512,Z512⟩,⟨(R u32 Z1573 32),Z6925,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2852,(R Z7690 u89 89),Z2852,Z2852⟩,Z4010⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z5397,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨Z1847,(R (R (R Z7207 u18 18) u74 74) u82 82),Z1847,Z1847⟩,(R u125 Z3141 125),Z4214⟩,⟨⟨Z1149,(R Z5692 u127 127),Z1149,Z1149⟩,⟨Z2134,(R Z7350 u89 89),Z2134,Z2134⟩,Z3515,Z4434⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4769,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1430 32),(R Z6754 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 (R Z2471 u44 44) 48),(R (R Z7559 u18 18) u82 82),(R u48 (R Z2471 u44 44) 48),(R u48 (R Z2471 u44 44) 48)⟩,Z3823⟩,⟨⟨(R Z562 u67 67),Z5092,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1630 32),(R (R Z6953 u18 18) u82 82),(R u32 Z1630 32),(R u32 Z1630 32)⟩,Z2958,Z4062⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5453 u127 127),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1899,(R (R Z7231 u74 74) u85 85),Z1899,Z1899⟩,(R (R Z3235 u55 55) u61 61),Z4258⟩,⟨⟨(R u32 Z1206 32),(R Z5849 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z7401 u18 18) u82 82),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3564,Z4490⟩⟩,⟨⟨⟨Z334,Z4923,Z334,Z334⟩,⟨Z1472,(R (R Z6804 u18 18) u82 82),Z1472,Z1472⟩,⟨Z2673,Z7588,Z2673,Z2673⟩,Z3862⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5216,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1712,Z6999,Z1712,Z1712⟩,(R Z2998 u114 114),Z4098⟩,⟨⟨(R Z1010 u18 18),(R Z5493 u127 127),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z7280 u74 74),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3385,Z4298⟩,⟨⟨(R u96 Z1244 96),Z6253,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2230,(R (R Z7494 u18 18) u82 82),Z2230,Z2230⟩,Z3645,Z4568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4584,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6313,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 (R u108 Z2275 108) 112),(R (R (R (R Z7501 u18 18) u82 82) u85 85) u89 89),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,Z3658⟩,⟨⟨Z346,Z4930,Z346,Z346⟩,⟨(R Z1489 u61 61),Z6812,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7595,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3874⟩,⟨⟨Z647,Z5233,Z647,Z647⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7082 u18 18) u82 82),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z3018,Z4114⟩,⟨⟨Z1023,Z5588,Z1023,Z1023⟩,⟨Z1978,(R (R (R Z7309 u18 18) u82 82) u89 89),Z1978,Z1978⟩,Z3397,Z4318⟩⟩,⟨⟨⟨Z184,Z4658,Z184,Z184⟩,⟨Z1371,(R (R Z6381 u18 18) u82 82),Z1371,Z1371⟩,⟨(R u125 Z2340 125),(R (R (R Z7520 u18 18) u82 82) u89 89),(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3703⟩,⟨⟨(R u65 Z443 65),Z4991,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1547 96),(R Z6904 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2780,(R (R Z7633 u85 85) u89 89),Z2780,Z2780⟩,Z3984⟩,⟨⟨Z670,Z5357,Z670,Z670⟩,⟨Z1818,(R Z7179 u74 74),Z1818,Z1818⟩,Z3080,Z4166⟩,⟨⟨Z1099,Z5653,Z1099,Z1099⟩,⟨(R u48 Z2048 48),Z7330,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3460,Z4382⟩⟩,⟨⟨⟨Z261,Z4736,Z261,Z261⟩,⟨(R Z1410 u89 89),Z6718,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2405 48),(R (R Z7541 u18 18) u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3765⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5062,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),Z6939,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u119 Z2867 119),(R Z7730 u89 89),(R u119 Z2867 119),(R u119 Z2867 119)⟩,Z4022⟩,⟨⟨Z748,(R Z5411 u127 127),Z748,Z748⟩,⟨(R u108 Z1858 108),(R (R (R Z7213 u18 18) u74 74) u82 82),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R (R u125 (R Z3157 u117 117) 125) u127 127),Z4228⟩,⟨⟨(R Z1173 u55 55),Z5711,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2144,Z7359,Z2144,Z2144⟩,Z3525,Z4450⟩⟩,⟨⟨⟨Z308,Z4777,Z308,Z308⟩,⟨(R u96 Z1445 96),Z6787,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R Z7570 u85 85),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,Z3832⟩,⟨⟨(R Z590 u44 44),Z5150,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 Z1643 96),(R Z6960 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z2968 u50 50) u57 57),Z4072⟩,⟨⟨Z941,Z5466,Z941,Z941⟩,⟨Z1924,(R (R Z7240 u74 74) u89 89),Z1924,Z1924⟩,(R u48 (R u32 Z3284 32) 48),Z4270⟩,⟨⟨(R u32 Z1216 32),(R (R Z6113 u18 18) u82 82),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2205,(R (R Z7406 u18 18) u82 82),Z2205,Z2205⟩,Z3613,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4594,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1317,(R (R (R Z6355 u18 18) u82 82) u85 85),Z1317,Z1317⟩,⟨(R u112 (R u108 Z2285 108) 112),(R (R (R Z7505 u18 18) u82 82) u85 85),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,Z3666⟩,⟨⟨(R Z351 u67 67),(R Z4951 u127 127),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6826 u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2734,Z7603,Z2734,Z2734⟩,Z3879⟩,⟨⟨Z652,Z5266,Z652,Z652⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z7086 u18 18) u82 82),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R (R Z3025 u51 51) u57 57),Z4124⟩,⟨⟨(R Z1036 u82 82),Z5602,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1992,(R (R Z7313 u18 18) u82 82),Z1992,Z1992⟩,Z3430,Z4330⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z4670 u127 127),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1376,Z6413,Z1376,Z1376⟩,⟨(R u48 Z2350 48),(R (R Z7525 u18 18) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3708⟩,⟨⟨Z471,(R Z5001 u127 127),Z471,Z471⟩,⟨(R u96 Z1557 96),(R Z6909 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7645 u85 85),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3992⟩,⟨⟨Z694,Z5377,Z694,Z694⟩,⟨Z1824,(R (R (R Z7188 u18 18) u74 74) u82 82),Z1824,Z1824⟩,(R u108 Z3092 108),Z4196⟩,⟨⟨Z1137,Z5658,Z1137,Z1137⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7336 u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3503,Z4398⟩⟩,⟨⟨⟨Z275,Z4751,Z275,Z275⟩,⟨(R u32 Z1414 32),Z6729,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2410 48),(R (R Z7547 u18 18) u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3773⟩,⟨⟨Z541,Z5066,Z541,Z541⟩,⟨(R u96 Z1599 96),(R (R Z6946 u18 18) u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2921 113),Z7830,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4042⟩,⟨⟨Z764,Z5436,Z764,Z764⟩,⟨(R Z1867 u104 104),(R Z7218 u74 74),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3184,Z4236⟩,⟨⟨Z1191,(R Z5737 u127 127),Z1191,Z1191⟩,⟨(R Z2158 u44 44),Z7380,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3540,(R Z4468 u127 127)⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4906,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),(R (R Z6796 u18 18) u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2647,(R Z7575 u85 85),Z2647,Z2647⟩,Z3852⟩,⟨⟨(R u108 Z601 108),Z5173,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u96 Z1649 96),(R (R Z6971 u85 85) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2984,Z4080⟩,⟨⟨Z967,Z5474,Z967,Z967⟩,⟨Z1932,(R Z7249 u74 74),Z1932,Z1932⟩,Z3329,Z4278⟩,⟨⟨(R u96 Z1229 96),Z6137,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2212 u44 44),Z7416,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3617,(R Z4550 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4616,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z6363 u18 18) u82 82),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2295,(R (R (R Z7510 u18 18) u82 82) u85 85),Z2295,Z2295⟩,Z3675⟩,⟨⟨Z380,Z4960,Z380,Z380⟩,⟨(R u32 Z1522 32),Z6860,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2754,Z7609,Z2754,Z2754⟩,Z3883⟩,⟨⟨Z657,Z5331,Z657,Z657⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7090 u18 18) u82 82),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R (R Z3047 u115 115) u127 127),Z4138⟩,⟨⟨Z1040,Z5619,Z1040,Z1040⟩,⟨Z2016,(R (R Z7318 u18 18) u82 82),Z2016,Z2016⟩,Z3437,Z4346⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4692 u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1395,Z6533,Z1395,Z1395⟩,⟨(R u48 Z2360 48),(R (R Z7531 u18 18) u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3756⟩,⟨⟨Z475,Z5015,Z475,Z475⟩,⟨(R u96 Z1561 96),(R Z6915 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z7685 u85 85),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z4002⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z5384,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R Z1843 u44 44),(R (R (R (R Z7204 u18 18) u74 74) u82 82) u89 89),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R Z3100 u128 128),Z4206⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z5671 u127 127),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2130,(R Z7345 u89 89),Z2130,Z2130⟩,Z3509,Z4426⟩⟩,⟨⟨⟨Z289,Z4761,Z289,Z289⟩,⟨(R u32 Z1424 32),Z6742,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2460 48),(R (R Z7554 u18 18) u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3799⟩,⟨⟨Z557,Z5071,Z557,Z557⟩,⟨(R u96 Z1604 96),(R (R Z6950 u18 18) u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2933 113),Z4056⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5445,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7224 u74 74),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z3202,(R Z4252 u127 127)⟩,⟨⟨(R Z1195 u85 85),Z5768,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2165 108),(R (R Z7398 u18 18) u82 82),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3559,Z4478⟩⟩,⟨⟨⟨Z328,Z4919,Z328,Z328⟩,⟨Z1463,(R (R Z6800 u18 18) u82 82),Z1463,Z1463⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7580 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3857⟩,⟨⟨Z621,Z5212,Z621,Z621⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6980 u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2994 u114 114),Z4090⟩,⟨⟨Z989,Z5488,Z989,Z989⟩,⟨Z1957,(R Z7262 u74 74),Z1957,Z1957⟩,Z3339,Z4288⟩,⟨⟨(R u96 Z1238 96),(R Z6193 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u108 Z2223 108),(R (R Z7491 u18 18) u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3632,Z4562⟩⟩⟩,⟨⟨⟨⟨Z158,Z4626,Z158,Z158⟩,⟨Z1360,(R (R Z6373 u18 18) u82 82),Z1360,Z1360⟩,⟨Z2308,(R (R (R Z7515 u18 18) u82 82) u89 89),Z2308,Z2308⟩,Z3688⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4982,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1533 32),Z6872,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2759 u50 50),Z7615,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3976⟩,⟨⟨Z666,Z5347,Z666,Z666⟩,⟨(R Z1812 u115 115),(R (R (R Z7174 u18 18) u74 74) u82 82),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z3054,Z4154⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z5637 u127 127),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u48 Z2032 48),Z7323,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3449,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4732 u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1406,Z6561,Z1406,Z1406⟩,⟨(R u48 Z2364 48),(R (R Z7536 u18 18) u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3761⟩,⟨⟨Z518,(R Z5041 u127 127),Z518,Z518⟩,⟨(R u32 Z1574 32),Z6930,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2862 u55 55),(R Z7691 u89 89),(R Z2862 u55 55),(R Z2862 u55 55)⟩,Z4012⟩,⟨⟨Z724,Z5398,Z724,Z724⟩,⟨Z1848,(R (R (R Z7208 u18 18) u74 74) u82 82),Z1848,Z1848⟩,(R (R u125 (R Z3152 u117 117) 125) u127 127),Z4216⟩,⟨⟨Z1151,Z5693,Z1151,Z1151⟩,⟨Z2135,(R Z7351 u89 89),Z2135,Z2135⟩,Z3519,Z4436⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4770,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1431 32),(R Z6755 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7564 u18 18) u82 82),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3828⟩,⟨⟨(R Z564 u67 67),Z5093,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1634 32),(R (R Z6954 u18 18) u82 82),(R u32 Z1634 32),(R u32 Z1634 32)⟩,Z2959,Z4064⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5454,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1919,(R (R Z7233 u74 74) u85 85),Z1919,Z1919⟩,(R Z3236 u55 55),Z4262⟩,⟨⟨(R u32 Z1209 32),Z5955,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2189,(R (R Z7402 u18 18) u82 82),Z2189,Z2189⟩,Z3566,Z4492⟩⟩,⟨⟨⟨Z335,Z4924,Z335,Z335⟩,⟨Z1474,(R Z6806 u85 85),Z1474,Z1474⟩,⟨Z2674,Z7589,Z2674,Z2674⟩,Z3863⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5217,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1723,(R (R (R Z7039 u18 18) u74 74) u82 82),Z1723,Z1723⟩,Z2999,Z4100⟩,⟨⟨Z1014,Z5494,Z1014,Z1014⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7290 u74 74),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3386,Z4302⟩,⟨⟨(R u96 Z1245 96),Z6255,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2241 u111 111),(R (R Z7495 u18 18) u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3647,Z4572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23246 ok23246)
