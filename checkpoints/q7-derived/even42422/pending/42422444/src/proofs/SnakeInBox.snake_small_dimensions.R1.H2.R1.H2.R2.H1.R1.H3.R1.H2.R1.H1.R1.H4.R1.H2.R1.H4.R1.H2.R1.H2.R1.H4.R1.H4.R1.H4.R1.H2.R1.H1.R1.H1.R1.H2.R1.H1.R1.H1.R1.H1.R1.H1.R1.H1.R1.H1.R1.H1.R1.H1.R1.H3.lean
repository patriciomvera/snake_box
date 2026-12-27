import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31819 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116982328255512604) (lf 90117) (lf 90117)) (node (lf 65424633258007) (lf 918836583665713182) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108004270019068054) (lf 9002902897670079692812) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204578824383) (lf 137452107808836) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 113261375774858) (lf 927837191689322542) (lf 113261375774858) (lf 113261375774858)) (node (lf 16980091067) (lf 8043699249423435006004) (lf 16980091067) (lf 16980091067)) (node (lf 9298154428528259072156) (lf 8781713106670514438158) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3260709) (lf 9224471024023693590598) (lf 3260709) (lf 3260709))) (node (node (lf 981886983818403978) (lf 1135019269370642508) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 179226167328839) (lf 14093918290) (lf 179226167328839) (lf 179226167328839)) (node (lf 69826438324271) (lf 1062934181702828058) (lf 69826438324271) (lf 69826438324271)) (lf 3359055)) (node (node (lf 127555698294953) (lf 756690501989810204) (lf 127555698294953) (lf 127555698294953)) (node (lf 130855776862350) (lf 1098953083654029320) (lf 130855776862350) (lf 130855776862350)) (node (lf 113643749955257345633878072) (lf 107756703334436) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 3539325))) (node (node (node (lf 40134926016521) (lf 116559171977246) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825639465) (lf 7527046293573482151976) (lf 3825639465) (lf 3825639465)) (node (lf 14564384921) (lf 84671925010446) (lf 14564384921) (lf 14564384921)) (node (lf 3293443) (lf 134155988795496) (lf 3293443) (lf 3293443))) (node (node (lf 116560313417880) (lf 1116991674574110772) (lf 116560313417880) (lf 116560313417880)) (node (lf 8523341871) (lf 88520082333708) (lf 8523341871) (lf 8523341871)) (node (lf 1810649) (lf 1044917583901655062) (lf 1810649) (lf 1810649)) (lf 3457327)) (node (node (lf 8117414157133615939724) (lf 1117010366271782998) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5302231051) (lf 1126029660020228204) (lf 5302231051) (lf 5302231051)) (node (lf 16040960177) (lf 135250265948186) (lf 16040960177) (lf 16040960177)) (lf 3408225)) (node (node (lf 61026184060967) (lf 8043537106642709839900) (lf 61026184060967) (lf 61026184060967)) (node (lf 185823505596499) (lf 8707745983091911983112) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827377979451) (lf 1108013059601661988) (lf 69827377979451) (lf 69827377979451)) (lf 98966985670672))) (node (node (node (lf 122891) (lf 92369916067880) (lf 122891) (lf 122891)) (node (lf 9150418326558640242840) (lf 6862972516317008347180) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8255135771) (lf 107761669537806) (lf 8255135771) (lf 8255135771)) (node (lf 3408145) (lf 1098986069003108402) (lf 3408145) (lf 3408145))) (node (node (lf 117659959230615) (lf 1135014320695902262) (lf 117659959230615) (lf 117659959230615)) (node (lf 1056817) (lf 9529729038) (lf 1056817) (lf 1056817)) (node (lf 16712016041) (lf 137449020801046) (lf 16712016041) (lf 16712016041)) (lf 3506491)) (node (node (lf 1335331) (lf 774704900767711248) (lf 1335331) (lf 1335331)) (node (lf 5167947789) (lf 8781289765007005958152) (lf 5167947789) (lf 5167947789)) (node (lf 1675407239156768852) (lf 8560181047596826542106) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3244397)) (node (node (lf 3288703017) (lf 7600896313666168111132) (lf 3288703017) (lf 3288703017)) (node (lf 14832804051) (lf 82472767504396) (lf 14832804051) (lf 14832804051)) (node (lf 1144052860663447770) (lf 127550328553510) (lf 1144052860663447770) (lf 1144052860663447770)) (lf 819744752580083736))) (node (node (node (lf 112711552966797) (lf 918828892922937388) (lf 112711552966797) (lf 112711552966797)) (node (lf 137451571470490) (lf 7896134299634698403884) (lf 137451571470490) (lf 137451571470490)) (node (lf 6241820749) (lf 8560172033800502018062) (lf 6241820749) (lf 6241820749)) (node (lf 3293467) (lf 9224317900536851087428) (lf 3293467) (lf 3293467))) (node (node (lf 50029859676187) (lf 116559171977288) (lf 50029859676187) (lf 50029859676187)) (node (lf 1613893) (lf 1318948) (lf 1613893) (lf 1613893)) (node (lf 68726792233005) (lf 8560181045397803286550) (lf 68726792233005) (lf 68726792233005)) (lf 3211591)) (node (node (lf 31338833174565) (lf 119852807815184) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898083468) (lf 7305604282303086018568) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1684415537923154006) (lf 108856349081636) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3424633)) (node (node (lf 33538661834789) (lf 9298140883638609985564) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426780905495) (lf 115458116829196) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067245805) (lf 13153894450) (lf 139105067245805) (lf 139105067245805)) (lf 810737553593761820)))) (node (node (node (node (lf 1597579) (lf 92369915805726) (lf 1597579) (lf 1597579)) (node (lf 93696104730989123407757334) (lf 1116994970222805022) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 8781713105571002810380) (lf 5973401685) (lf 5973401685)) (node (lf 140204511707326) (lf 130855172161606) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 44533509398537) (lf 981880387217866798) (lf 44533509398537) (lf 44533509398537)) (node (lf 12684992669) (lf 9371927873127721943092) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 9076870019049658892302) (lf 6376087583) (lf 6376087583)) (lf 3211559)) (node (node (lf 85837127663781805736280076) (lf 981897979403911246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535120453701) (lf 16509747233) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503584176538449985582) (lf 84665751093274) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3277139)) (node (node (lf 26941055082509) (lf 837755296490438684) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465169) (lf 108860778528776) (lf 5436465169) (lf 5436465169)) (node (lf 136905775456473) (lf 137447141163044) (lf 136905775456473) (lf 136905775456473)) (lf 3441023))) (node (node (node (lf 9740205152083120300036) (lf 119857706909726) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8120639529) (lf 8043564134837543878696) (lf 8120639529) (lf 8120639529)) (node (lf 1117012018962530456) (lf 78067876003854) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3449251) (lf 134156257230956) (lf 3449251) (lf 3449251))) (node (node (lf 30238650343447) (lf 100066497462326) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325179) (lf 9127075848) (lf 17114325179) (lf 17114325179)) (node (lf 1777825) (lf 945838390623125526) (lf 1777825) (lf 1777825)) (lf 3227955)) (node (node (lf 52228882915343) (lf 1144031966183538774) (lf 52228882915343) (lf 52228882915343)) (node (lf 7181393999) (lf 7231754255613330292744) (lf 7181393999) (lf 7181393999)) (node (lf 15906709713) (lf 945840589646479386) (lf 15906709713) (lf 15906709713)) (lf 3514795)) (node (node (lf 131403519221903) (lf 8043555121041219354652) (lf 131403519221903) (lf 131403519221903)) (node (lf 119861130453186) (lf 9003056017858387312648) (lf 119861130453186) (lf 119861130453186)) (node (lf 67627146502203) (lf 13153894438) (lf 67627146502203) (lf 67627146502203)) (lf 112161125400592))) (node (node (node (lf 10403045515) (lf 927833893154439208) (lf 10403045515) (lf 10403045515)) (node (lf 67624059232283) (lf 7527082324569524437036) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003542139035) (lf 129751902421006) (lf 138003542139035) (lf 138003542139035)) (node (lf 3211543) (lf 1071965570347876402) (lf 3211543) (lf 3211543))) (node (node (lf 10330573028833030774806) (lf 927843788759089210) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564849) (lf 891790800202547214) (lf 1564849) (lf 1564849)) (node (lf 8255283307) (lf 1071939182068645910) (lf 8255283307) (lf 8255283307)) (lf 3440961)) (node (node (lf 29140078370853) (lf 92361661333520) (lf 29140078370853) (lf 29140078370853)) (node (lf 100344827939109294114897932) (lf 675614713446580232) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104933028021) (lf 8707809043382299934746) (lf 139104933028021) (lf 139104933028021)) (lf 3285391)) (node (node (lf 11879702697) (lf 9297996768450533867548) (lf 11879702697) (lf 11879702697)) (node (lf 16443449557) (lf 7748326142271943819276) (lf 16443449557) (lf 16443449557)) (node (lf 1144052309766652090) (lf 1044942872669356070) (lf 1144052309766652090) (lf 1144052309766652090)) (lf 918823944382414872))) (node (node (node (lf 918828892453707914) (lf 963864889196724268) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4094124077) (lf 9371927868729675431980) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 9224254820455253835790) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 9076843027138708570180) (lf 3473693) (lf 3473693))) (node (node (lf 50031738740763) (lf 136350381572168) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412128261) (lf 1318950) (lf 46734412128261) (lf 46734412128261)) (node (lf 16980484331) (lf 9076743922658138800150) (lf 16980484331) (lf 16980484331)) (lf 3342663)) (node (node (lf 57727649128487) (lf 702645106767003672) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302181903) (lf 74770146426888) (lf 5302181903) (lf 5302181903)) (node (lf 140204444672183) (lf 135247849373732) (lf 140204444672183) (lf 140204444672183)) (lf 3539321)) (node (node (lf 11363716799950966136882) (lf 837764092583575582) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 119311441748167) (lf 134149814779916) (lf 119311441748167) (lf 119311441748167)) (node (lf 1139548161054703804) (lf 15838576690) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 89620667236380)))) (node (node (node (node (lf 4630585349) (lf 100066497314846) (lf 4630585349) (lf 4630585349)) (node (lf 1107989974287310998) (lf 119852807815198) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973385289) (lf 82472901722126) (lf 5973385289) (lf 5973385289)) (node (lf 1056889) (lf 127557442535506) (lf 1056889) (lf 1056889))) (node (node (lf 82209907429036952849072136) (lf 819754099167117364) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228341815) (lf 7600977394952135344186) (lf 4228341815) (lf 4228341815)) (node (lf 8523604047) (lf 693636809342795798) (lf 8523604047) (lf 8523604047)) (lf 3326247)) (node (node (lf 14832345243) (lf 963886879429279828) (lf 14832345243) (lf 14832345243)) (node (lf 57730333745223) (lf 108860308766770) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114718415) (lf 10335174682) (lf 17114718415) (lf 17114718415)) (lf 3424597)) (node (node (lf 130304007577741) (lf 981870486713778204) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448525) (lf 130851011411976) (lf 14027448525) (lf 14027448525)) (node (lf 136905641238713) (lf 1098986069003108388) (lf 136905641238713) (lf 136905641238713)) (lf 89620398407696))) (node (node (node (lf 1376393) (lf 138551552344094) (lf 1376393) (lf 1376393)) (node (lf 12416639129) (lf 1116985074618269736) (lf 12416639129) (lf 12416639129)) (node (lf 6376087635) (lf 1098956382188896270) (lf 6376087635) (lf 6376087635)) (node (lf 3178761) (lf 135255903092846) (lf 3178761) (lf 3178761))) (node (node (lf 1252030385236410391) (lf 927841589735833654) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 516157) (lf 1107974028146950152) (lf 516157) (lf 516157)) (node (lf 1925315) (lf 107762206408726) (lf 1925315) (lf 1925315)) (lf 3391797)) (node (node (lf 86441664369572614550765582) (lf 1135043456478969976) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1486237360290627594) (lf 639585916293333000) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 130857723101360) (lf 7305793443383040573466) (lf 130857723101360) (lf 130857723101360)) (lf 3228003)) (node (node (lf 130853696299150) (lf 8043564128240474112028) (lf 130853696299150) (lf 130853696299150)) (node (lf 51132995625029) (lf 639588115450806284) (lf 51132995625029) (lf 51132995625029)) (node (lf 13946306040904549089338) (lf 15838576678) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 119857706909712))) (node (node (node (lf 24740957921293) (lf 1116985077504344104) (lf 24740957921293) (lf 24740957921293)) (node (lf 11585104751533025091634) (lf 7600878308063751618604) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1126020867820241050) (lf 137448483930126) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3375385) (lf 1099009158747635762) (lf 3375385) (lf 3375385))) (node (node (lf 12416393367) (lf 981891933633462330) (lf 12416393367) (lf 12416393367)) (node (lf 1548449) (lf 10066599958) (lf 1548449) (lf 1548449)) (node (lf 1007723) (lf 7305793441184017317910) (lf 1007723) (lf 1007723)) (lf 3547567)) (node (node (lf 10773132748219717271556) (lf 837764092583575568) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 130306960629957) (lf 7305586267904576503816) (lf 130306960629957) (lf 130306960629957)) (node (lf 138555110105268) (lf 9003056027753991962650) (lf 138555110105268) (lf 138555110105268)) (lf 3277173)) (node (node (lf 1450153) (lf 7822338307344378200092) (lf 1450153) (lf 1450153)) (node (lf 9003002018649834406084) (lf 882782497342259212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727732019261) (lf 1098987168514752550) (lf 68727732019261) (lf 68727732019261)) (lf 981874339165716504))) (node (node (node (lf 25840603766799) (lf 1144008874291871788) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094074909) (lf 9297996778346138517550) (lf 4094074909) (lf 4094074909)) (node (lf 16980353243) (lf 8781541969884674048014) (lf 16980353243) (lf 16980353243)) (node (lf 3408159) (lf 9076870048736472842308) (lf 3408159) (lf 3408159))) (node (node (lf 10404369013426366930954) (lf 139651063988296) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 13691822274) (lf 1056818) (lf 13691822274) (lf 13691822274)) (node (lf 139104127639725) (lf 8781713111068560949270) (lf 139104127639725) (lf 139104127639725)) (lf 3162443)) (node (node (lf 57727649128485) (lf 837753097467183128) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967751) (lf 1071931485487136776) (lf 131405666967751) (lf 131405666967751)) (node (lf 139654621749430) (lf 13288128548) (lf 139654621749430) (lf 139654621749430)) (lf 3277179)) (node (node (lf 134153036562613) (lf 981880382318559262) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311441649815) (lf 891789696731332620) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 16778215474) (lf 2089087) (lf 2089087)) (lf 927831143905607708)))) (node (node (node (node (lf 1122313) (lf 13086818334) (lf 1122313) (lf 1122313)) (node (lf 3825655861) (lf 1117012562409111582) (lf 3825655861) (lf 3825655861)) (node (lf 5973286937) (lf 8559964868217642598414) (lf 5973286937) (lf 5973286937)) (node (lf 3219847) (lf 135254024044626) (lf 3219847) (lf 3219847))) (node (node (lf 14295670937) (lf 927840490224205876) (lf 14295670937) (lf 14295670937)) (node (lf 4228309039) (lf 9150566947541339553850) (lf 4228309039) (lf 4228309039)) (node (lf 778329) (lf 82465922514966) (lf 778329) (lf 778329)) (lf 3375405)) (node (node (lf 12684861581) (lf 1135023665269669972) (lf 12684861581) (lf 12684861581)) (node (lf 99135754527527676485877768) (lf 1062958372368515142) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 140203773255855) (lf 127553684439066) (lf 140203773255855) (lf 140203773255855)) (lf 3359067)) (node (node (lf 129754184654988) (lf 6346436651858344083484) (lf 129754184654988) (lf 129754184654988)) (node (lf 50033618231379) (lf 1044909887320375304) (lf 50033618231379) (lf 50033618231379)) (node (lf 1121531562716496056) (lf 1126008766681628708) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 10938990608))) (node (node (node (lf 1006739467) (lf 878297596123529256) (lf 1006739467) (lf 1006739467)) (node (lf 16711622837) (lf 8043708250025619996712) (lf 16711622837) (lf 16711622837)) (node (lf 67626341195803) (lf 891790796242862094) (lf 67626341195803) (lf 67626341195803)) (node (lf 3244301) (lf 137455463252086) (lf 3244301) (lf 3244301))) (node (node (lf 1252047979033116695) (lf 963877534855512118) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 499761) (lf 10805673996) (lf 499761) (lf 499761)) (node (lf 66527500509225) (lf 129752439291926) (lf 66527500509225) (lf 66527500509225)) (lf 3506487)) (node (node (lf 270361) (lf 83564897173520) (lf 270361) (lf 270361)) (node (lf 1679437) (lf 7231763262812585050120) (lf 1679437) (lf 1679437)) (node (lf 68727597867093) (lf 9002893898167406329882) (lf 68727597867093) (lf 68727597867093)) (lf 3178857)) (node (node (lf 1450033) (lf 6863008536317934354460) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 8707502790911056789516) (lf 119311307530437) (lf 119311307530437)) (node (lf 139105067163867) (lf 16778215462) (lf 139105067163867) (lf 139105067163867)) (lf 756694357796782104))) (node (node (node (lf 42334217805837) (lf 810742501865848876) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001528610971) (lf 8043618180232095678508) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241869909) (lf 1071934784022134798) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 8781541999571487998020) (lf 3490073) (lf 3490073))) (node (node (lf 14563877001) (lf 1144016570873266234) (lf 14563877001) (lf 14563877001)) (node (lf 855787295642878112) (lf 10335035418) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1941613) (lf 8781532967083465801750) (lf 1941613) (lf 1941613)) (lf 3260741)) (node (node (lf 1324087979945549858) (lf 918836583665713168) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1062970472298815684) (lf 9002686722688942260232) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 69827109511255) (lf 9224470999834437779482) (lf 69827109511255) (lf 69827109511255)) (lf 3252619)) (node (node (lf 1378133375436873762) (lf 9371873816738053865500) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 52232641470487) (lf 1062926485121449996) (lf 52232641470487) (lf 52232641470487)) (node (lf 114852675792889672658419772) (lf 1126015363751493670) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 89620666892316))) (node (node (node (lf 9961593097067841052682) (lf 95668450951214) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8389107741) (lf 7527109350565335220276) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 8707908115977032499214) (lf 14832803997) (lf 14832803997)) (node (lf 3522847) (lf 9224317901636362715206) (lf 3522847) (lf 3522847))) (node (node (lf 120409073885339) (lf 963882483530252364) (lf 120409073885339) (lf 120409073885339)) (node (lf 47834058006599) (lf 13288128545) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906480301) (lf 10335059994) (lf 15906480301) (lf 15906480301)) (lf 3293515)) (node (node (lf 89464347826477860678582280) (lf 6715425574329711493144) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130855844044998) (lf 882780298319020040) (lf 130855844044998) (lf 130855844044998)) (node (lf 2039929) (lf 15972810788) (lf 2039929) (lf 2039929)) (lf 3416479)) (node (node (lf 34638307680295) (lf 837769590141796382) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804116164759) (lf 9076680866765797359628) (lf 135804116164759) (lf 135804116164759)) (node (lf 115457138711704186097745982) (lf 129755526299716) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 963859940924637212))))) (node (node (node (node (node (lf 286725) (lf 1134996726765027356) (lf 286725) (lf 286725)) (node (lf 65424633159703) (lf 927843783054671902) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108004270018969750) (lf 8707809035685718540300) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 140204310388927) (lf 115462009143366) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 13825851535) (lf 927848737299611694) (lf 13825851535) (lf 13825851535)) (node (lf 12685058221) (lf 9371864822732938641460) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 9003074035555431710734) (lf 6376087639) (lf 6376087639)) (node (lf 3309861) (lf 9224480031222948347974) (lf 3309861) (lf 3309861))) (node (node (lf 119859250946186) (lf 1144026466477916236) (lf 119859250946186) (lf 119859250946186)) (node (lf 117661570228418) (lf 15570108449) (lf 117661570228418) (lf 117661570228418)) (node (lf 61030076637231) (lf 1098962979258662938) (lf 61030076637231) (lf 61030076637231)) (lf 3162451)) (node (node (lf 127555161366664) (lf 774704900767727644) (lf 127555161366664) (lf 127555161366664)) (node (lf 1712209) (lf 1107960283042988040) (lf 1712209) (lf 1712209)) (node (lf 136905775554793) (lf 108856349179940) (lf 136905775554793) (lf 136905775554793)) (lf 3359103))) (node (node (node (lf 40134926082057) (lf 116561319460894) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825639449) (lf 7600833269868454576168) (lf 3825639449) (lf 3825639449)) (node (lf 16711885013) (lf 7305604285601620901902) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 135255500439656) (lf 3318163) (lf 3318163))) (node (node (lf 14228553880) (lf 1135006073083625524) (lf 14228553880) (lf 14228553880)) (node (lf 8523341855) (lf 88520216551438) (lf 8523341855) (lf 8523341855)) (node (lf 1810641) (lf 1107967979624366102) (lf 1810641) (lf 1810641)) (lf 3522863)) (node (node (lf 17044242358287) (lf 1135024764781297750) (lf 17044242358287) (lf 17044242358287)) (node (lf 7181393997) (lf 630578717038575624) (lf 7181393997) (lf 7181393997)) (node (lf 16040927441) (lf 137449289236506) (lf 16040927441) (lf 16040927441)) (lf 3440993)) (node (node (lf 61026049777679) (lf 6641602571436743295004) (lf 61026049777679) (lf 61026049777679)) (node (lf 120410953392339) (lf 8560181037701221892104) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727731871803) (lf 1108015258624950308) (lf 68727731871803) (lf 68727731871803)) (lf 100066497314832))) (node (node (node (lf 221195) (lf 107213658587176) (lf 221195) (lf 221195)) (node (lf 1531963) (lf 7527055302971760164908) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 108861181181966) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440913) (lf 1126007667169984562) (lf 3440913) (lf 3440913))) (node (node (lf 117659959230615) (lf 1144014371850010678) (lf 117659959230615) (lf 117659959230615)) (node (lf 96718788214909369626001440) (lf 10805690382) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16644907176) (lf 882787994900512790) (lf 16644907176) (lf 16644907176)) (lf 3350935)) (node (node (lf 303139) (lf 837755296490422288) (lf 303139) (lf 303139)) (node (lf 7315496973) (lf 9002650693891923230728) (lf 7315496973) (lf 7315496973)) (node (lf 1675405039931916340) (lf 9002902905366661087258) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3342701)) (node (node (lf 3288702993) (lf 7896044218846057807900) (lf 3288702993) (lf 3288702993)) (node (lf 14295916741) (lf 693631310845132812) (lf 14295916741) (lf 14295916741)) (node (lf 1144052860663447738) (lf 134148203626534) (lf 1144052860663447738) (lf 1144052860663447738)) (lf 837759151089598488))) (node (node (node (lf 94568470126730) (lf 918841537910636588) (lf 94568470126730) (lf 94568470126730)) (node (lf 137451705688218) (lf 8043708252224643252268) (lf 137451705688218) (lf 137451705688218)) (node (lf 8389369941) (lf 8707745986390446866446) (lf 8389369941) (lf 8389369941)) (node (lf 3375389) (lf 8707908145663846449220) (lf 3375389) (lf 3375389))) (node (node (lf 50031738724379) (lf 117658683621448) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 1056804) (lf 46734412161093) (lf 46734412161093)) (node (lf 1639378441399517260) (lf 9002902903167637831702) (lf 1639378441399517260) (lf 1639378441399517260)) (lf 3227975)) (node (node (lf 22542605918217) (lf 981896874993221648) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 7748326140072920563720) (lf 1695823) (lf 1695823)) (node (lf 1684412239320891446) (lf 115454224154660) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3449251)) (node (node (lf 64325524299827) (lf 9371927859933582409756) (lf 64325524299827) (lf 64325524299827)) (node (lf 103366625961301253300994070) (lf 127552744914956) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139105067245789) (lf 13288128562) (lf 139105067245789) (lf 139105067245789)) (lf 819744752848519196)))) (node (node (node (node (lf 13020446858) (lf 94568939094046) (lf 13020446858) (lf 13020446858)) (node (lf 135802505322647) (lf 1135009369000722462) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401673) (lf 9003074034455920082956) (lf 5973401673) (lf 5973401673)) (node (lf 140204243271870) (lf 134153707094086) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 82208726765350394861289480) (lf 1116988376039227438) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16980091053) (lf 8043618185729653817398) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 9224443971639603740686) (lf 6376054863) (lf 6376054863)) (lf 3227943)) (node (node (lf 10478164998020239958028) (lf 1117005968225271886) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 48933166964805) (lf 16778215457) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718443) (lf 945840589646381082) (lf 17114718443) (lf 17114718443)) (lf 3293523)) (node (node (lf 33538124849165) (lf 85766739050524) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436448841) (lf 115457848393736) (lf 5436448841) (lf 5436448841)) (node (lf 136905775456441) (lf 891820483057057828) (lf 136905775456441) (lf 136905775456441)) (lf 3473791))) (node (node (node (lf 9740205152083657170948) (lf 119859854393374) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8120639513) (lf 7527109343968265453608) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 9529753614) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 135255768875116) (lf 3482023) (lf 3482023))) (node (node (lf 47830836387863) (lf 107214598111286) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292335) (lf 9127862280) (lf 12819292335) (lf 12819292335)) (node (lf 1712289) (lf 1044917583901671446) (lf 1712289) (lf 1712289)) (lf 3277107)) (node (node (lf 86440483642843358226989070) (lf 1117012565295038554) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 6107553803) (lf 8559919828922833928200) (lf 6107553803) (lf 6107553803)) (node (lf 15906513073) (lf 1098962979258777626) (lf 15906513073) (lf 15906513073)) (lf 3539297)) (node (node (lf 131404458745999) (lf 9371720694350722990108) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 9076842994153359736840) (lf 1744981) (lf 1744981)) (node (lf 13946306041455445885018) (lf 13288128550) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 113260637044752))) (node (node (node (lf 84671925944459) (lf 954855490918711336) (lf 84671925944459) (lf 84671925944459)) (node (lf 34638576115739) (lf 7600869300864496861228) (lf 34638576115739) (lf 34638576115739)) (node (lf 138003407855771) (lf 130851414065166) (lf 138003407855771) (lf 138003407855771)) (node (lf 3277079) (lf 1107994367903711282) (lf 3277079) (lf 3277079))) (node (node (lf 84628054252200188107210760) (lf 954865386523361338) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564833) (lf 1098956383061966862) (lf 1564833) (lf 1564833)) (node (lf 893035) (lf 1098960780235522070) (lf 893035) (lf 893035)) (lf 3473729)) (node (node (lf 24741763391493) (lf 102258473943056) (lf 24741763391493) (lf 24741763391493)) (node (lf 130306155323589) (lf 82472499068936) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905641074869) (lf 8781596019677272358938) (lf 136905641074869) (lf 136905641074869)) (lf 3342703)) (node (node (lf 1450159) (lf 9371783744745506291740) (lf 1450159) (lf 1450159)) (node (lf 14832804037) (lf 8559982881516640485388) (lf 14832804037) (lf 14832804037)) (node (lf 2072701) (lf 1107993268392067110) (lf 2072701) (lf 2072701)) (lf 927831143637172248))) (node (node (node (lf 112161730035853) (lf 981879287706239020) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094124061) (lf 8043591159733843034158) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 7748524301755060109326) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 8781713136357328388164) (lf 3490077) (lf 3490077))) (node (node (lf 50031738707979) (lf 138549404860488) (lf 50031738707979) (lf 50031738707979)) (node (lf 1459208065542299652) (lf 1056806) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 15906726093) (lf 8781695096670051434518) (lf 15906726093) (lf 15906726093)) (lf 3457353)) (node (node (lf 31338833174537) (lf 6862891440528599253016) (lf 31338833174537) (lf 31338833174537)) (node (lf 7449731087) (lf 882780298319003656) (lf 7449731087) (lf 7449731087)) (node (lf 136905775308983) (lf 137447141064740) (lf 136905775308983) (lf 136905775308983)) (lf 3187075)) (node (node (lf 11363716799950966136868) (lf 981879282806915102) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804250415315) (lf 135249326424076) (lf 135804250415315) (lf 135804250415315)) (node (lf 1139548161054572732) (lf 15972810802) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 107212853280796)))) (node (node (node (node (lf 2483134469) (lf 102265520603166) (lf 2483134469) (lf 2483134469)) (node (lf 135252279746710) (lf 981896874993221662) (lf 135252279746710) (lf 135252279746710)) (node (lf 8120901717) (lf 675618012786769934) (lf 8120901717) (lf 8120901717)) (node (lf 3162371) (lf 129756465823826) (lf 3162371) (lf 3162371))) (node (node (lf 82209907429036952849055752) (lf 837768497676632116) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228341807) (lf 8043699252721969889338) (lf 4228341807) (lf 4228341807)) (node (lf 6375989279) (lf 7231817313704694988822) (lf 6375989279) (lf 6375989279)) (lf 3408169)) (node (node (lf 103914386186381) (lf 963886881576763476) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259986953) (lf 1062957271447273505) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718383) (lf 107762474844186) (lf 17114718383) (lf 17114718383)) (lf 3359063)) (node (node (lf 130304812884109) (lf 1116978477548159004) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712335) (lf 134149546344456) (lf 1712335) (lf 1712335)) (node (lf 136905641107641) (lf 1107993268392067108) (lf 136905641107641) (lf 136905641107641)) (lf 107212584452112))) (node (node (node (lf 11275534473) (lf 139648916504606) (lf 11275534473) (lf 11275534473)) (node (lf 16711622839) (lf 7600977385056530694184) (lf 16711622839) (lf 16711622839)) (node (lf 67626341195859) (lf 9529769998) (lf 67626341195859) (lf 67626341195859)) (node (lf 3211529) (lf 137454926381166) (lf 3211529) (lf 3211529))) (node (node (lf 1252047977422454807) (lf 927848737836482614) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 516153) (lf 1125988426656464904) (lf 516153) (lf 516153)) (node (lf 1925283) (lf 108861718052886) (lf 1925283) (lf 1925283)) (lf 3424565)) (node (node (lf 1318945) (lf 1144050655733727352) (lf 1318945) (lf 1318945)) (node (lf 1486246156383649802) (lf 639585916427550728) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 130857454665904) (lf 7748515301152875118618) (lf 130857454665904) (lf 130857454665904)) (lf 3260771)) (node (node (lf 1071961176731410574) (lf 7527082315773431414812) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 64327135158341) (lf 78074720927756) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204713140459) (lf 15972810790) (lf 140204713140459) (lf 140204713140459)) (lf 138549404860432))) (node (node (node (lf 42333143965709) (lf 1134999476013858856) (lf 42333143965709) (lf 42333143965709)) (node (lf 94905178124558541550665754) (lf 7600896322462261133356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 137453719216282) (lf 882783596854001678) (lf 137453719216282) (lf 137453719216282)) (node (lf 3408153) (lf 1108019656671526962) (lf 3408153) (lf 3408153))) (node (node (lf 14563877015) (lf 1116994973108994106) (lf 14563877015) (lf 14563877015)) (node (lf 1515697) (lf 10805755926) (lf 1515697) (lf 1515697)) (node (lf 16040960235) (lf 7748515298953851863062) (lf 16040960235) (lf 16040960235)) (lf 3178821)) (node (node (lf 10773132750418740527108) (lf 1144008871808172048) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 121509793800333) (lf 7748308125674411048968) (lf 121509793800333) (lf 121509793800333)) (node (lf 136355885252788) (lf 9224434971037418749978) (lf 136355885252788) (lf 136355885252788)) (lf 3309941)) (node (node (lf 32439284441139) (lf 8043699236229295472668) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 1062926485121433612) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 1107994367903711270) (lf 68727329366109) (lf 68727329366109)) (lf 1116982327987077144))) (node (node (node (lf 43432789811215) (lf 810743601377476654) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107765) (lf 9371783754641110941742) (lf 8389107765) (lf 8389107765)) (node (lf 14832853149) (lf 9002902898769591320590) (lf 14832853149) (lf 14832853149)) (node (lf 3440927) (lf 9076897070334237114436) (lf 3440927) (lf 3440927))) (node (node (lf 10404369013426501148682) (lf 927853684363739212) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 14228693186) (lf 13153894433) (lf 14228693186) (lf 14228693186)) (node (lf 130307900154029) (lf 9003083047152732979222) (lf 130307900154029) (lf 130307900154029)) (lf 3195211)) (node (node (lf 57728185999397) (lf 981868287690522648) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912858267791) (lf 1107960283042971656) (lf 114912858267791) (lf 114912858267791)) (node (lf 136356019486902) (lf 14093533220) (lf 136356019486902) (lf 136356019486902)) (lf 3342715)) (node (node (lf 1499191) (lf 819754091852234782) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 1062926485121548300) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827243729007) (lf 108864805060676) (lf 69827243729007) (lf 69827243729007)) (lf 927848736091652124)))) (node (node (node (node (lf 13745036271621) (lf 112161125400606) (lf 13745036271621) (lf 13745036271621)) (node (lf 3825655849) (lf 1135026961187029022) (lf 3825655849) (lf 3825655849)) (node (lf 8120901657) (lf 8707538820807587446798) (lf 8120901657) (lf 8120901657)) (node (lf 3227907) (lf 137453047332946) (lf 3227907) (lf 3227907))) (node (node (lf 14295670941) (lf 954862087988478004) (lf 14295670941) (lf 14295670941)) (node (lf 4228309023) (lf 9298140900131284402234) (lf 4228309023) (lf 4228309023)) (node (lf 778321) (lf 10066624534) (lf 778321) (lf 778321)) (lf 3440941)) (node (node (lf 14832345229) (lf 1135023667417153620) (lf 14832345229) (lf 14832345229)) (node (lf 99135754527527676485861384) (lf 1071965570347876385) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1144045712696787118) (lf 129752707727386) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3391835)) (node (node (lf 129754989961356) (lf 6862945485923151052828) (lf 129754989961356) (lf 129754989961356)) (node (lf 1522266157846528083) (lf 1071931485487251464) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1121530463204868280) (lf 1062964968028782628) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 92369915805712))) (node (node (node (lf 1812045835) (lf 810740302842593320) (lf 1812045835) (lf 1812045835)) (node (lf 12416524441) (lf 9371873823335123632168) (lf 12416524441) (lf 12416524441)) (node (lf 8255135827) (lf 1044913185855160334) (lf 8255135827) (lf 8255135827)) (node (lf 3211535) (lf 891820483057057842) (lf 3211535) (lf 3211535))) (node (node (lf 118209782161559) (lf 981884785264377910) (lf 118209782161559) (lf 118209782161559)) (node (lf 499745) (lf 9396297740) (lf 499745) (lf 499745)) (node (lf 197920146923560) (lf 130851950936086) (lf 197920146923560) (lf 197920146923560)) (lf 3359035)) (node (node (lf 270353) (lf 810731499300257808) (lf 270353) (lf 270353)) (node (lf 5436448837) (lf 7305550239107557474312) (lf 5436448837) (lf 5436448837)) (node (lf 68727597867061) (lf 9076680874462378754074) (lf 68727597867061) (lf 68727597867061)) (lf 3211625)) (node (node (lf 3288719405) (lf 8043600157037493141532) (lf 3288719405) (lf 3288719405)) (node (lf 14564368595) (lf 8781289767206029213708) (lf 14564368595) (lf 14564368595)) (node (lf 139105067032763) (lf 107756703334438) (lf 139105067032763) (lf 139105067032763)) (lf 774708756306296856))) (node (node (node (lf 81000833945388945089052676) (lf 819749701120606252) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 104466222637210) (lf 7600977387255553949740) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241869901) (lf 1107963581577969678) (lf 6241869901) (lf 6241869901)) (node (lf 3522841) (lf 9002902928456405270596) (lf 3522841) (lf 3522841))) (node (node (lf 7969822190145161576584) (lf 112161125400648) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1614019) (lf 10805788698) (lf 1614019) (lf 1614019)) (node (lf 68726792478797) (lf 9002893895968383074326) (lf 68726792478797) (lf 68726792478797)) (lf 3293509)) (node (node (lf 1324087980348203042) (lf 927843783054671888) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 990906280989720716) (lf 9076473698983914684424) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69827109511223) (lf 311332) (lf 69827109511223) (lf 69827109511223)) (lf 3277175)) (node (node (lf 1482805) (lf 8043735265026314502172) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 9395650572) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658288700) (lf 1071984262045827110) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 107212852936732))) (node (node (node (lf 9961593105864873598986) (lf 107214061240366) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12685107381) (lf 7600896326860307644468) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 8781695092272004923406) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 8781695123058330501190) (lf 3178789) (lf 3178789))) (node (node (lf 102265051635850) (lf 981896879892283468) (lf 102265051635850) (lf 102265051635850)) (node (lf 1468220762757857351) (lf 13288611910) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 139104127393965) (lf 882790193923653658) (lf 139104127393965) (lf 139104127393965)) (lf 3342667)) (node (node (lf 89464347826477860678565896) (lf 7896017195049270280216) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114363102445710) (lf 891787497707978760) (lf 114363102445710) (lf 114363102445710)) (node (lf 66528440393833) (lf 16375513124) (lf 66528440393833) (lf 66528440393833)) (lf 3441021)) (node (node (lf 34638307680279) (lf 100060390408222) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804116066455) (lf 9224254819355742208012) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457138711701987074490430) (lf 130855037943876) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 963877533110681628))))) (node (node (node (node (node (lf 141839281766404) (lf 1135014318951071772) (lf 141839281766404) (lf 141839281766404)) (node (lf 93696104730989123407855654) (lf 963872580610506782) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 8707908114877520871436) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204511772910) (lf 127556637229126) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 113261375774858) (lf 954858789453594670) (lf 113261375774858) (lf 113261375774858)) (node (lf 12685058205) (lf 8043708256622689763380) (lf 12685058205) (lf 12685058205)) (node (lf 6376087631) (lf 9076861011850404134926) (lf 6376087631) (lf 6376087631)) (node (lf 3326245) (lf 9003083080138081812562) (lf 3326245) (lf 3326245))) (node (node (lf 1286173) (lf 963883580894396494) (lf 1286173) (lf 1286173)) (node (lf 13826056386) (lf 15839010924) (lf 13826056386) (lf 13826056386)) (node (lf 69826438094895) (lf 1125984577425539098) (lf 69826438094895) (lf 69826438094895)) (lf 3195219)) (node (node (lf 127555698237576) (lf 783712100156686364) (lf 127555698237576) (lf 127555698237576)) (node (lf 5436465229) (lf 9127215112) (lf 5436465229) (lf 5436465229)) (node (lf 136905775554777) (lf 127550328553508) (lf 136905775554777) (lf 136905775554777)) (lf 3383707))) (node (node (node (lf 9740061028098951421956) (lf 117658683621406) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 8120639541) (lf 8043555127638289121320) (lf 8120639541) (lf 8120639541)) (node (lf 14564368537) (lf 8559982882616152113166) (lf 14564368537) (lf 14564368537)) (node (lf 3326211) (lf 137454523727976) (lf 3326211) (lf 3326211))) (node (node (lf 14228553884) (lf 1144013272338382900) (lf 14228553884) (lf 14228553884)) (node (lf 12819325111) (lf 137449759055994) (lf 12819325111) (lf 12819325111)) (node (lf 1810593) (lf 10066640918) (lf 1810593) (lf 1810593)) (lf 3162419)) (node (node (lf 34636696870935) (lf 1135024766928781398) (lf 34636696870935) (lf 34636696870935)) (node (lf 6107537419) (lf 630578717172793352) (lf 6107537419) (lf 6107537419)) (node (lf 16040927409) (lf 882790193923768346) (lf 16040927409) (lf 16040927409)) (lf 3473761)) (node (node (lf 11142328850567662002190) (lf 6862963500321660567580) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 117661972979906) (lf 8707908112678497615880) (lf 117661972979906) (lf 117661972979906)) (node (lf 69827243630651) (lf 1126030756914511908) (lf 69827243630651) (lf 69827243630651)) (lf 102265520603152))) (node (node (node (lf 9597722763) (lf 918826693899681832) (lf 9597722763) (lf 9597722763)) (node (lf 33539064487963) (lf 7600842279266732589100) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003542139091) (lf 115458251046926) (lf 138003542139091) (lf 138003542139091)) (node (lf 3457297) (lf 945864778902454322) (lf 3457297) (lf 3457297))) (node (node (lf 14362787991) (lf 102265520717882) (lf 14362787991) (lf 14362787991)) (node (lf 1564861) (lf 9530515470) (lf 1564861) (lf 1564861)) (node (lf 1925227) (lf 891795194289471510) (lf 1925227) (lf 1925227)) (lf 3375425)) (node (node (lf 319523) (lf 981870486713761808) (lf 319523) (lf 319523)) (node (lf 44535388872717) (lf 9076437670186895654920) (lf 44535388872717) (lf 44535388872717)) (node (lf 1675407238955171892) (lf 9076689881661633511450) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3211631)) (node (node (lf 3288670225) (lf 8043618171436002656284) (lf 3288670225) (lf 3288670225)) (node (lf 16443416787) (lf 84671790792716) (lf 16443416787) (lf 16443416787)) (node (lf 1144052860663316666) (lf 891820483057057830) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 878304192119652376))) (node (node (node (lf 112160656171146) (lf 927836092177694764) (lf 112160656171146) (lf 112160656171146)) (node (lf 1548349) (lf 9371873825534146887724) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 8781532962685419290638) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 8781695121958818873412) (lf 3391773) (lf 3391773))) (node (node (lf 32437673615371) (lf 117660831105096) (lf 32437673615371) (lf 32437673615371)) (node (lf 42336097181701) (lf 137447611514916) (lf 42336097181701) (lf 42336097181701)) (node (lf 1639370194860736556) (lf 9076689879462610255894) (lf 1639370194860736556) (lf 1639370194860736556)) (lf 3260743)) (node (node (lf 57727112241189) (lf 1144026463994478608) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989319) (lf 74769341120520) (lf 6375989319) (lf 6375989319)) (node (lf 1684415537855774774) (lf 130849265991716) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3473785)) (node (node (lf 64324987412517) (lf 837761893560287262) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151126) (lf 129751768203276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664527069) (lf 14093533234) (lf 139104664527069) (lf 139104664527069)) (lf 837759151358033948)))) (node (node (node (node (lf 872488965) (lf 95668450738206) (lf 872488965) (lf 872488965)) (node (lf 104465954168982) (lf 1144016568389681182) (lf 104465954168982) (lf 104465954168982)) (node (lf 8120901719) (lf 9224434963340837355532) (lf 8120901719) (lf 8120901719)) (node (lf 1056895) (lf 135253218738246) (lf 1056895) (lf 1056895))) (node (node (lf 82209907356971112272592904) (lf 1135002774548742190) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16980091037) (lf 963870381587365942) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 693636808537489430) (lf 8523604055) (lf 8523604055)) (lf 3260711)) (node (node (lf 10537361549) (lf 1135020366734786638) (lf 10537361549) (lf 10537361549)) (node (lf 57729259987013) (lf 16778535034) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943823) (lf 1107970178647638042) (lf 16040943823) (lf 16040943823)) (lf 3342675)) (node (node (lf 59926403915789) (lf 918820090991067164) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448785) (lf 127552476479496) (lf 5436448785) (lf 5436448785)) (node (lf 136905775325369) (lf 1044942872669356068) (lf 136905775325369) (lf 136905775325369)) (lf 3506559))) (node (node (node (lf 11275534473) (lf 136350381572126) (lf 11275534473) (lf 11275534473)) (node (lf 12416639157) (lf 7600896320263237877800) (lf 12416639157) (lf 12416639157)) (node (lf 6241869851) (lf 1044913185855143950) (lf 6241869851) (lf 6241869851)) (node (lf 3514795) (lf 137454792163436) (lf 3514795) (lf 3514795))) (node (node (lf 47832447000599) (lf 918834390481076278) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325175) (lf 1071945231127920648) (lf 17114325175) (lf 17114325175)) (node (lf 120960776274080) (lf 1107967979624382486) (lf 120960776274080) (lf 120960776274080)) (lf 3309875)) (node (node (lf 86441664369572614550798358) (lf 1135026963804553306) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 7181295627) (lf 8707493781512778776584) (lf 7181295627) (lf 7181295627)) (node (lf 15638077617) (lf 1107970178647736346) (lf 15638077617) (lf 15638077617)) (lf 3162467)) (node (node (lf 104465417232526) (lf 6715398554930970476572) (lf 104465417232526) (lf 104465417232526)) (node (lf 48933972369477) (lf 8781713103371979554824) (lf 48933972369477) (lf 48933972369477)) (node (lf 13946306041455445753914) (lf 14093533222) (lf 13946306041455445753914) (lf 13946306041455445753914)) (lf 117658683621392))) (node (node (node (lf 1155085) (lf 963862690173468712) (lf 1155085) (lf 1155085)) (node (lf 67624193450011) (lf 8043591158634331406380) (lf 67624193450011) (lf 67624193450011)) (node (lf 137453719216338) (lf 134149948997646) (lf 137453719216338) (lf 137453719216338)) (node (lf 3293463) (lf 1108000964973576242) (lf 3293463) (lf 3293463))) (node (node (lf 10330573028833030774792) (lf 963872585778118714) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548473) (lf 1107963582316724238) (lf 1548473) (lf 1548473)) (node (lf 8255299691) (lf 1107967979624480790) (lf 8255299691) (lf 8255299691)) (lf 3506497)) (node (node (lf 29139809902597) (lf 119852807471120) (lf 29139809902597) (lf 29139809902597)) (node (lf 114912724033677) (lf 675614714251886600) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104664330421) (lf 9002956948562189631514) (lf 139104664330421) (lf 139104664330421)) (lf 3482023)) (node (node (lf 11879686313) (lf 981870486714122268) (lf 11879686313) (lf 11879686313)) (node (lf 16443482325) (lf 76968364376076) (lf 16443482325) (lf 16443482325)) (node (lf 68727732084845) (lf 945864778902454310) (lf 68727732084845) (lf 68727732084845)) (lf 954852741401444376))) (node (node (node (lf 1171471) (lf 1116987276527599660) (lf 1171471) (lf 1171471)) (node (lf 8389107771) (lf 7822239238048180518958) (lf 8389107771) (lf 8389107771)) (node (lf 14832853205) (lf 8560181040999756775438) (lf 14832853205) (lf 14832853205)) (node (lf 3522845) (lf 9076861041537218084932) (lf 3522845) (lf 3522845))) (node (node (lf 10404368998033204142090) (lf 138551552344136) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1459212463588810756) (lf 409633) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 15906726061) (lf 9003056025554968707094) (lf 15906726061) (lf 15906726061)) (lf 3490121)) (node (node (lf 57728185999399) (lf 8043483061248158040088) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028197523471) (lf 891787497707962376) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204310192311) (lf 409636) (lf 140204310192311) (lf 140204310192311)) (lf 3219847)) (node (node (lf 16443187381) (lf 837765192095219742) (lf 16443187381) (lf 16443187381)) (node (lf 119311441748119) (lf 137448349712396) (lf 119311441748119) (lf 119311441748119)) (node (lf 1139548160517701820) (lf 16375513138) (lf 1139548160517701820) (lf 1139548160517701820)) (lf 918823944650850332)))) (node (node (node (node (lf 4630618117) (lf 107214866432030) (lf 4630618117) (lf 4630618117)) (node (lf 135252682399894) (lf 981897974504865822) (lf 135252682399894) (lf 135252682399894)) (node (lf 5973385241) (lf 7231799294908138962958) (lf 5973385241) (lf 5973385241)) (node (lf 3187075) (lf 130855977467986) (lf 3187075) (lf 3187075))) (node (node (lf 12147990681) (lf 98966985834548) (lf 12147990681) (lf 12147990681)) (node (lf 4228341791) (lf 8043708259921224646714) (lf 4228341791) (lf 4228341791)) (node (lf 8523603999) (lf 7305604289999667413014) (lf 8523603999) (lf 8523603999)) (lf 3424553)) (node (node (lf 121506572230797) (lf 981901277938794580) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729796874309) (lf 945864784204152902) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040714415) (lf 108861986488346) (lf 16040714415) (lf 16040714415)) (lf 3424599)) (node (node (lf 103365905588364) (lf 1134992876326076444) (lf 103365905588364) (lf 103365905588364)) (node (lf 1712333) (lf 135249057988616) (lf 1712333) (lf 1712333)) (node (lf 1121531563521933528) (lf 1044943972181000228) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 89620666875920))) (node (node (node (lf 11275534473) (lf 774711505823563816) (lf 11275534473) (lf 11275534473)) (node (lf 12416622761) (lf 8043699242826365239336) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905947) (lf 78068681326606) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293449) (lf 135256305746036) (lf 3293449) (lf 3293449))) (node (node (lf 10256777044239291973655) (lf 954863187500105782) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 516145) (lf 88520081571852) (lf 516145) (lf 516145)) (node (lf 15705063586) (lf 115458787917846) (lf 15705063586) (lf 15705063586)) (lf 3359031)) (node (node (lf 270367) (lf 1144052854756982908) (lf 270367) (lf 270367)) (node (lf 1486246157188956170) (lf 78074452492296) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 129757943038128) (lf 8560172040397571784730) (lf 129757943038128) (lf 129757943038128)) (lf 3309923)) (node (node (lf 1071961176731410574) (lf 7600869292068403839004) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12544308438262711230546) (lf 639588116256112652) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204713140443) (lf 16375513126) (lf 140204713140443) (lf 140204713140443)) (lf 139648916504592))) (node (node (node (lf 42334217707533) (lf 1144006675268616232) (lf 42334217707533) (lf 42334217707533)) (node (lf 11585104751533025091610) (lf 7822257251347178405932) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 137453652033690) (lf 891790796242960398) (lf 137453652033690) (lf 137453652033690)) (node (lf 3424537) (lf 1126035154961088562) (lf 3424537) (lf 3424537))) (node (node (lf 119307280507017) (lf 1135009371618508858) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515681) (lf 1062938032812687382) (lf 1515681) (lf 1515681)) (node (lf 16846266603) (lf 8560172038198548529174) (lf 16846266603) (lf 16846266603)) (lf 3195205)) (node (node (lf 30239724216359) (lf 954858784151683088) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886822541) (lf 8559964864919107715080) (lf 130305886822541) (lf 130305886822541)) (node (lf 138554908508340) (lf 9003083049351756234778) (lf 138554908508340) (lf 138554908508340)) (lf 3342709)) (node (node (lf 1378131176279400482) (lf 9371864809538799108124) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 48934106587159) (lf 9395552268) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329366077) (lf 1126008766681628710) (lf 68727329366077) (lf 68727329366077)) (lf 1134996726496591896))) (node (node (node (lf 43433863553039) (lf 819750800632234030) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094009373) (lf 954858784151896110) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 9076689875064563744782) (lf 14832804045) (lf 14832804045)) (node (lf 3473695) (lf 9224480030123436720196) (lf 3473695) (lf 3473695))) (node (node (lf 102814874558603) (lf 954875282128011340) (lf 102814874558603) (lf 102814874558603)) (node (lf 116561924366530) (lf 13154656324) (lf 116561924366530) (lf 116561924366530)) (node (lf 16980484301) (lf 9076897045045469675542) (lf 16980484301) (lf 16980484301)) (lf 3244363)) (node (node (lf 57727112224777) (lf 1134990677302820888) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967695) (lf 9127116808) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144050661371592886) (lf 15570108452) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 3375485)) (node (node (lf 31339772796967) (lf 963869282075574302) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 8707745985290935238668) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138711704186634747966) (lf 115461874925636) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 954852741669879836)))) (node (node (node (node (lf 22541666230281) (lf 112163272884254) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825655833) (lf 1144034160575987742) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 9002686725987477143566) (lf 14564384981) (lf 14564384981)) (node (lf 3252619) (lf 129757942218856) (lf 3252619) (lf 3252619))) (node (node (lf 12080873624) (lf 963869287243235380) (lf 12080873624) (lf 12080873624)) (node (lf 8523341879) (lf 9371927876426256826426) (lf 8523341879) (lf 8523341879)) (node (lf 761945) (lf 82466727821334) (lf 761945) (lf 761945)) (lf 3457325)) (node (node (lf 14832607389) (lf 1144030864524427348) (lf 14832607389) (lf 14832607389)) (node (lf 6107553869) (lf 1071965571623272518) (lf 6107553869) (lf 6107553869)) (node (lf 16040960233) (lf 130852219371546) (lf 16040960233) (lf 16040960233)) (lf 3318163)) (node (node (lf 1433647) (lf 7527028272577902870556) (lf 1433647) (lf 1433647)) (node (lf 185823237144659) (lf 1107960283043086344) (lf 185823237144659) (lf 185823237144659)) (node (lf 2056315) (lf 1126015363751493668) (lf 2056315) (lf 2056315)) (lf 94568939094032))) (node (node (node (lf 106507) (lf 819747502097350696) (lf 106507) (lf 106507)) (node (lf 16711622825) (lf 9371927866530652176424) (lf 16711622825) (lf 16711622825)) (node (lf 6107586587) (lf 1071934784022036494) (lf 6107586587) (lf 6107586587)) (node (lf 3244303) (lf 1044942872669356082) (lf 3244303) (lf 3244303))) (node (node (lf 12215058583) (lf 1116992774085738550) (lf 12215058583) (lf 12215058583)) (node (lf 466993) (lf 1098966829160628236) (lf 466993) (lf 466993)) (node (lf 197919140020264) (lf 134150485868566) (lf 197919140020264) (lf 197919140020264)) (lf 3391803)) (node (node (lf 1319069) (lf 954846689523597328) (lf 1319069) (lf 1319069)) (node (lf 7315529805) (lf 8559928836122088685576) (lf 7315529805) (lf 7315529805)) (node (lf 66528305913909) (lf 9224254827052323602458) (lf 66528305913909) (lf 66528305913909)) (lf 3309929)) (node (node (lf 3288719401) (lf 837755297430192156) (lf 3288719401) (lf 3288719401)) (node (lf 121510330785989) (lf 9076437672385918910476) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204578660539) (lf 108856349179942) (lf 140204578660539) (lf 140204578660539)) (lf 783715955561054232))) (node (node (node (lf 81000834017453136196747268) (lf 837764099630121004) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 137451705696443) (lf 9371864818334892130348) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369947) (lf 1125977980355887118) (lf 8389369947) (lf 8389369947)) (node (lf 3244315) (lf 9076689904751377694788) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 112163272884296) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 891797397272313882) (lf 1630403) (lf 1630403)) (node (lf 68726792478765) (lf 9076680872263355498518) (lf 68726792478765) (lf 68726792478765)) (lf 3342661)) (node (node (lf 1384489) (lf 981886979388424208) (lf 1384489) (lf 1384489)) (node (lf 1062963875027648652) (lf 84671522357256) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 66528440148023) (lf 3355754532) (lf 66528440148023) (lf 66528440148023)) (lf 3375481)) (node (node (lf 31339638579237) (lf 8043744272225569259548) (lf 31339638579237) (lf 31339638579237)) (node (lf 47834326425623) (lf 107761535320076) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672121417788) (lf 1108013059601661990) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 774708756574732316))) (node (node (node (lf 11678113930) (lf 918829992434565166) (lf 11678113930) (lf 11678113930)) (node (lf 12685107373) (lf 8043618184630142189620) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 9003056021156922195982) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 9076843028238220197958) (lf 3195173) (lf 3195173))) (node (node (lf 119857237680266) (lf 1117004868713644108) (lf 119857237680266) (lf 119857237680266)) (node (lf 179225630408775) (lf 14093533217) (lf 179225630408775) (lf 179225630408775)) (node (lf 1135037413930401964) (lf 891797393312612378) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3391821)) (node (node (lf 128105521160329) (lf 8043618169236979400728) (lf 128105521160329) (lf 128105521160329)) (node (lf 130855844044942) (lf 1044909887320277000) (lf 130855844044942) (lf 130855844044942)) (node (lf 113643749955258445950812216) (lf 16509747236) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3473789)) (node (node (lf 30239992635415) (lf 981884780365135902) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108004270019068102) (lf 8560181039900245147660) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140204578889967) (lf 134153572876356) (lf 140204578889967) (lf 140204578889967)) (lf 981874339434151964))))) (node (node (node (node (node (lf 1335435) (lf 1144003926019784732) (lf 1335435) (lf 1335435)) (node (lf 93696104730989123407855638) (lf 981886979388424222) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 8781695091172493295628) (lf 1777753) (lf 1777753)) (node (lf 140204511772862) (lf 129755660517446) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 9346855575561) (lf 963865988708352046) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091061) (lf 9371873829932193398836) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 9003083042754686468110) (lf 8523604059) (lf 8523604059)) (lf 3162407)) (node (node (lf 10478164998020239958042) (lf 963883583041880142) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14362927298) (lf 16375513121) (lf 14362927298) (lf 14362927298)) (node (lf 1648378493627121710) (lf 10335076378) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 3227987)) (node (node (lf 1417261) (lf 819740897712521244) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 107761266884616) (lf 5436465225) (lf 5436465225)) (node (lf 136905775554745) (lf 135247849472036) (lf 136905775554745) (lf 136905775554745)) (lf 3408255))) (node (node (node (lf 9740205143287027277828) (lf 117660831105054) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3825541145) (lf 7822203205952626606120) (lf 3825541145) (lf 3825541145)) (node (lf 16711884953) (lf 8781343811501069385742) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 130857722298476) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 837769597188259894) (lf 1237015) (lf 1237015)) (node (lf 12819325103) (lf 725162012505718792) (lf 12819325103) (lf 12819325103)) (node (lf 1777873) (lf 891795194289373206) (lf 1777873) (lf 1777873)) (lf 3195187)) (node (node (lf 52228882915351) (lf 1144031964036055126) (lf 52228882915351) (lf 52228882915351)) (node (lf 7181279243) (lf 76974940848136) (lf 7181279243) (lf 7181279243)) (node (lf 16040730801) (lf 891797393312727066) (lf 16040730801) (lf 16040730801)) (lf 3490145)) (node (node (lf 91277957943850287122137102) (lf 7527046286976412385308) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119860996235458) (lf 8781695088973470040072) (lf 119860996235458) (lf 119860996235458)) (node (lf 69827243499579) (lf 409638) (lf 69827243499579) (lf 69827243499579)) (lf 10939334672))) (node (node (node (lf 10403029131) (lf 918841537642201128) (lf 10403029131) (lf 10403029131)) (node (lf 67624059232307) (lf 6862999537914772619308) (lf 67624059232307) (lf 67624059232307)) (node (lf 121510733439131) (lf 127552879132686) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490065) (lf 1044943972181000242) (lf 3490065) (lf 3490065))) (node (node (lf 1253401) (lf 918836589504331834) (lf 1253401) (lf 1253401)) (node (lf 1564857) (lf 78073983025166) (lf 1564857) (lf 1564857)) (node (lf 7449976939) (lf 945838390623223830) (lf 7449976939) (lf 7449976939)) (lf 3408193)) (node (node (lf 417827) (lf 1144000075715018768) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 675614713312362504) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028053) (lf 9224263834251578359834) (lf 139104933028053) (lf 139104933028053)) (lf 3244399)) (node (node (lf 11879702701) (lf 9150422815860589019164) (lf 11879702701) (lf 11879702701)) (node (lf 14564368581) (lf 7231817308207136849932) (lf 14564368581) (lf 14564368581)) (node (lf 1135045110511911098) (lf 945863679390810150) (lf 1135045110511911098) (lf 1135045110511911098)) (lf 89620398800920))) (node (node (node (lf 112161729912970) (lf 954857689941966892) (lf 112161729912970) (lf 112161729912970)) (node (lf 4094124085) (lf 9298140892434703007788) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 9076680867865308987406) (lf 8389369933) (lf 8389369933)) (node (lf 3440925) (lf 9003056050843736145988) (lf 3440925) (lf 3440925))) (node (node (lf 50029859659787) (lf 119857706909768) (lf 50029859659787) (lf 50029859659787)) (node (lf 46734143692805) (lf 311329) (lf 46734143692805) (lf 46734143692805)) (node (lf 13429788191944845393964) (lf 9224263832052555104278) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3293511)) (node (node (lf 26940786663433) (lf 981897974504865808) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 9127100424) (lf 7449731143) (lf 7449731143)) (node (lf 140204444672215) (lf 134148203528228) (lf 140204444672215) (lf 140204444672215)) (lf 3506553)) (node (node (lf 64325255864357) (lf 981877083783626782) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215052822) (lf 130851279847436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1139548161054703836) (lf 15570108466) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 878304192388087836)))) (node (node (node (node (lf 2483101701) (lf 98966985670686) (lf 2483101701) (lf 2483101701)) (node (lf 135252682408119) (lf 117653516124190) (lf 135252682408119) (lf 135252682408119)) (node (lf 5973401625) (lf 5682272792713718054926) (lf 5973401625) (lf 5973401625)) (node (lf 1056893) (lf 137452242026566) (lf 1056893) (lf 1056893))) (node (node (lf 82209907429036952849072140) (lf 1144009973803499566) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564735) (lf 981886979388538938) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 84672461881366) (lf 6376054815) (lf 6376054815)) (lf 3309863)) (node (node (lf 12684861595) (lf 1144027565989544014) (lf 12684861595) (lf 12684861595)) (node (lf 40136939708425) (lf 108862456250418) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943791) (lf 1125984577425555482) (lf 16040943791) (lf 16040943791)) (lf 3391829)) (node (node (lf 11068532865974057410572) (lf 927827290380025884) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436416017) (lf 129751499767816) (lf 5436416017) (lf 5436416017)) (node (lf 136905641238745) (lf 1062957271447273508) (lf 136905641238745) (lf 136905641238745)) (lf 3539327))) (node (node (node (lf 1245321) (lf 138549404860446) (lf 1245321) (lf 1245321)) (node (lf 12416639145) (lf 8043618178033072422952) (lf 12416639145) (lf 12416639145)) (node (lf 67626206978075) (lf 1071934784022020110) (lf 67626206978075) (lf 67626206978075)) (node (lf 3547567) (lf 134156391448686) (lf 3547567) (lf 3547567))) (node (node (lf 47832447049751) (lf 918841538581725238) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325167) (lf 1098966828892192776) (lf 17114325167) (lf 17114325167)) (node (lf 23757406242) (lf 10066739222) (lf 23757406242) (lf 23757406242)) (lf 3326259)) (node (node (lf 86441664369572614550798350) (lf 1144034163059310682) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 7181393931) (lf 5534662808028219293704) (lf 7181393931) (lf 7181393931)) (node (lf 130857723298000) (lf 1125984577425653786) (lf 130857723298000) (lf 130857723298000)) (lf 3195235)) (node (node (lf 130854635831471) (lf 6862972507520915324956) (lf 130854635831471) (lf 130854635831471)) (node (lf 64327403610195) (lf 9003083039456151584776) (lf 64327403610195) (lf 64327403610195)) (node (lf 13946297033705294348346) (lf 15570108454) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 117660831105040))) (node (node (node (lf 24740957888523) (lf 981877088682983464) (lf 24740957888523) (lf 24740957888523)) (node (lf 67623924949019) (lf 6863008545114027376684) (lf 67623924949019) (lf 67623924949019)) (node (lf 120960977617050) (lf 135249460641806) (lf 120960977617050) (lf 120960977617050)) (node (lf 3326231) (lf 1108013059601662002) (lf 3326231) (lf 3326231))) (node (node (lf 10268893321) (lf 981886984287633466) (lf 10268893321) (lf 10268893321)) (node (lf 1548465) (lf 1125988427059118094) (lf 1548465) (lf 1548465)) (node (lf 909419) (lf 1125982378402398230) (lf 909419) (lf 909419)) (lf 3522881)) (node (node (lf 10773096719422698307588) (lf 981877083783626768) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 130306155323533) (lf 7231799291609604079624) (lf 130306155323533) (lf 130306155323533)) (node (lf 138555110105300) (lf 9224317877447106904090) (lf 138555110105300) (lf 138555110105300)) (lf 3178869)) (node (node (lf 1450157) (lf 7600977378459460927516) (lf 1450157) (lf 1450157)) (node (lf 16443416773) (lf 9395535884) (lf 16443416773) (lf 16443416773)) (node (lf 68727732019293) (lf 1071965570347876390) (lf 68727732019293) (lf 68727732019293)) (lf 963859940656201752))) (node (node (node (lf 17043571204107) (lf 1135001675037114412) (lf 17043571204107) (lf 17043571204107)) (node (lf 4094074925) (lf 8043618181331607306286) (lf 4094074925) (lf 4094074925)) (node (lf 14832853197) (lf 8707754993589701623822) (lf 14832853197) (lf 14832853197)) (node (lf 3359007) (lf 9003083072441500418116) (lf 3359007) (lf 3359007))) (node (node (lf 10404369013426501156891) (lf 139648916504648) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1459212463857246212) (lf 1318962) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 139104127639757) (lf 9076843001849941131286) (lf 139104127639757) (lf 139104127639757)) (lf 3539273)) (node (node (lf 57727112241161) (lf 810731499300306968) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 1044909887320260616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139654621749462) (lf 13153894436) (lf 139654621749462) (lf 139654621749462)) (lf 3244411)) (node (node (lf 16443220149) (lf 954858784151683102) (lf 16443220149) (lf 16443220149)) (node (lf 135804250415303) (lf 882782497342373900) (lf 135804250415303) (lf 135804250415303)) (node (lf 1139544861982818492) (lf 16509747250) (lf 1139544861982818492) (lf 1139544861982818492)) (lf 918841536836894748)))) (node (node (node (node (lf 4630814725) (lf 10939334686) (lf 4630814725) (lf 4630814725)) (node (lf 1515577) (lf 981902372551442462) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 7305586271203111387150) (lf 8120901705) (lf 8120901705)) (node (lf 3195139) (lf 134154512400466) (lf 3195139) (lf 3195139))) (node (node (lf 14295474329) (lf 918833290969448500) (lf 14295474329) (lf 14295474329)) (node (lf 8523341883) (lf 8043744288718243676218) (lf 8523341883) (lf 8523341883)) (node (lf 778333) (lf 9076491721079005593622) (lf 778333) (lf 778333)) (lf 3506473)) (node (node (lf 121508719730843) (lf 1117009266760155220) (lf 121508719730843) (lf 121508719730843)) (node (lf 57729259970569) (lf 1044943973859000390) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773485263) (lf 115459056353306) (lf 140203773485263) (lf 140203773485263)) (lf 3539287)) (node (node (lf 129754989985965) (lf 1144000075715035164) (lf 129754989985965) (lf 129754989985965)) (node (lf 1728595) (lf 137448081276936) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 1107994367903711268) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 107212852920336))) (node (node (node (lf 1138699) (lf 783718705078321192) (lf 1138699) (lf 1138699)) (node (lf 12416622745) (lf 9371864816135868874792) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 882783596853903374) (lf 6376087579) (lf 6376087579)) (node (lf 3178765) (lf 137455329034356) (lf 3178765) (lf 3178765))) (node (node (lf 1252047979033067543) (lf 963870386754863158) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 499769) (lf 9395511308) (lf 499769) (lf 499769)) (node (lf 1908841) (lf 127553416003606) (lf 1908841) (lf 1908841)) (lf 3424567)) (node (node (lf 270365) (lf 1144052856904466556) (lf 270365) (lf 270365)) (node (lf 1486246157188972554) (lf 639585917232857096) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 2007157) (lf 8707745992987516633114) (lf 2007157) (lf 2007157)) (lf 3342691)) (node (node (lf 130854635823246) (lf 8043591149838238384156) (lf 130854635823246) (lf 130854635823246)) (node (lf 12544308438262711230532) (lf 7305550241306580729868) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204713140411) (lf 16509747238) (lf 140204713140411) (lf 140204713140411)) (lf 89620398456856))) (node (node (node (lf 24740957888517) (lf 783720904101576748) (lf 24740957888517) (lf 24740957888517)) (node (lf 138001394393243) (lf 7896044227642150830124) (lf 138001394393243) (lf 138001394393243)) (node (lf 1810525) (lf 1044913185855258638) (lf 1810525) (lf 1810525)) (node (lf 3473689) (lf 8707755023276515573828) (lf 3473689) (lf 3473689))) (node (node (lf 12416393353) (lf 1135014320964337722) (lf 12416393353) (lf 12416393353)) (node (lf 1450145) (lf 1098966829831716886) (lf 1450145) (lf 1450145)) (node (lf 16846282987) (lf 8707745990788493377558) (lf 16846282987) (lf 16846282987)) (lf 3227973)) (node (node (lf 1324083581899038754) (lf 981883680853491728) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 130306960629901) (lf 8781325793804024987656) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023543) (lf 9224443978236673507354) (lf 2023543) (lf 2023543)) (lf 3211639)) (node (node (lf 1378133375302656034) (lf 8043708243428550230044) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 52232641470535) (lf 882782497342275596) (lf 52232641470535) (lf 52232641470535)) (node (lf 114852675792889672658419804) (lf 1108000964973576230) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 1144003925751349272))) (node (node (node (lf 43433863667727) (lf 837765199141748782) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107757) (lf 7896026217641687826484) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 9076743918260092289038) (lf 16980353237) (lf 16980353237)) (node (lf 3490079) (lf 9076743949046417866822) (lf 3490079) (lf 3490079))) (node (node (lf 120407060603019) (lf 963882481382768716) (lf 120407060603019) (lf 120407060603019)) (node (lf 1630279) (lf 13154394180) (lf 1630279) (lf 1630279)) (node (lf 16980484269) (lf 9224480004834669281302) (lf 16980484269) (lf 16980484269)) (lf 3260747)) (node (node (lf 57727649128457) (lf 7822203197156533583896) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405532684431) (lf 74770146443272) (lf 131405532684431) (lf 131405532684431)) (node (lf 139654554370230) (lf 15838576676) (lf 139654554370230) (lf 139654554370230)) (lf 3391869)) (node (node (lf 31339772698647) (lf 981883680853491742) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 9002893890470824935436) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138711704186634616894) (lf 127556503011396) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 954870333855924252)))) (node (node (node (node (lf 40133852274697) (lf 113260637044766) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639543) (lf 6862963506918730334248) (lf 8120639543) (lf 8120639543)) (node (lf 16711885015) (lf 9076473702282449567758) (lf 16711885015) (lf 16711885015)) (node (lf 3260675) (lf 130857453863016) (lf 3260675) (lf 3260675))) (node (node (lf 14228357272) (lf 981883685752750132) (lf 14228357272) (lf 14228357272)) (node (lf 4228243487) (lf 8043735291414593568844) (lf 4228243487) (lf 4228243487)) (node (lf 106390194915959185433296928) (lf 891795194289356822) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359023)) (node (node (lf 121508719730829) (lf 981902377450422358) (lf 121508719730829) (lf 121508719730829)) (node (lf 7181295693) (lf 1071986462344200300) (lf 7181295693) (lf 7181295693)) (node (lf 16040960209) (lf 134150754304026) (lf 16040960209) (lf 16040960209)) (lf 3375457)) (node (node (lf 26941189316623) (lf 7600815248872875294748) (lf 26941189316623) (lf 26941189316623)) (node (lf 185823505580115) (lf 8560172030501967134728) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827377979483) (lf 1071984262045827108) (lf 69827377979483) (lf 69827377979483)) (lf 95668450738192))) (node (node (node (lf 1812062219) (lf 837761900606865448) (lf 1812062219) (lf 1812062219)) (node (lf 16711622809) (lf 9372062974519473537064) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694811) (lf 9529868302) (lf 67626072694811) (lf 67626072694811)) (node (lf 3375377) (lf 1071964470836232242) (lf 3375377) (lf 3375377))) (node (node (lf 14362542231) (lf 1135007172595253302) (lf 14362542231) (lf 14362542231)) (node (lf 1056825) (lf 78073982910478) (lf 1056825) (lf 1056825)) (node (lf 1621361843598065704) (lf 135249997512726) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3473723)) (node (node (lf 1319065) (lf 85763920461840) (lf 1319065) (lf 1319065)) (node (lf 7315497029) (lf 8707502788712033533960) (lf 7315497029) (lf 7315497029)) (node (lf 68727329169461) (lf 7748524308352129875994) (lf 68727329169461) (lf 68727329169461)) (lf 3178861)) (node (node (lf 3288719377) (lf 7527109337371195686940) (lf 3288719377) (lf 3288719377)) (node (lf 134705007206611) (lf 5682272791614206427148) (lf 134705007206611) (lf 134705007206611)) (node (lf 138004481663163) (lf 115454224252966) (lf 138004481663163) (lf 138004481663163)) (lf 810737553325326360))) (node (node (node (lf 112711552835723) (lf 94568939323436) (lf 112711552835723) (lf 112711552835723)) (node (lf 1126004373065261210) (lf 7822347323339725979692) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869853) (lf 7305793436785970806798) (lf 6241869853) (lf 6241869853)) (node (lf 3277083) (lf 9076743947946906239044) (lf 3277083) (lf 3277083))) (node (node (lf 32437673631771) (lf 113260637044808) (lf 32437673631771) (lf 32437673631771)) (node (lf 1728707) (lf 294945) (lf 1728707) (lf 1728707)) (node (lf 59930564993069) (lf 7748524306153106620438) (lf 59930564993069) (lf 59930564993069)) (lf 3162439)) (node (node (lf 26940786663461) (lf 116553870278672) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970472097415308) (lf 7231817306008113594376) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826975031351) (lf 107756703236132) (lf 69826975031351) (lf 69826975031351)) (lf 3408249)) (node (node (lf 64325255864371) (lf 9150566931048665137180) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003799) (lf 108861046964236) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792886373586534460) (lf 1108019656671526950) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 783715955829489692))) (node (node (node (lf 13825597578) (lf 918841538044854318) (lf 13825597578) (lf 13825597578)) (node (lf 12685107357) (lf 7600977391653600460852) (lf 12685107357) (lf 12685107357)) (node (lf 16980353181) (lf 9076842997451894620174) (lf 16980353181) (lf 16980353181)) (node (lf 3227941) (lf 8781713137456840015942) (lf 3227941) (lf 3227941))) (node (node (lf 119859250954395) (lf 1135019267223158860) (lf 119859250954395) (lf 119859250954395)) (node (lf 179226167279687) (lf 14094180434) (lf 179226167279687) (lf 179226167279687)) (node (lf 1957999) (lf 945840589646364698) (lf 1957999) (lf 1957999)) (lf 3457357)) (node (node (lf 101166882300040) (lf 954846689523990552) (lf 101166882300040) (lf 101166882300040)) (node (lf 1071971074416623758) (lf 1071931485487153160) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 113643749955258445145505848) (lf 16778215460) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 3506557)) (node (node (lf 65424633258023) (lf 102259413696542) (lf 65424633258023) (lf 65424633258023)) (node (lf 972895731106496662) (lf 8707754992490189996044) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140204578889919) (lf 135253084520516) (lf 140204578889919) (lf 140204578889919)) (lf 981891931620196380))))))
set_option maxRecDepth 524288 in
private def p31819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c8a364c1790d2b0b0c36487630d291b3e161849f1e4e1b3a7dfc10d02011b1636282c29f7b0b0c36886ce9f770ddc1814fb9808a019a75fc1451d7d3ede02480849f670f6c7d941b7834636aa0d8c1b1059206da31ec03f0c793ed60218ed3867e3aaa3c2c0411da51a7e3c2869e8d2305143484ec7828e3b1a7d9c43b1db13ec674686a69eb7050c00b8f5a9f5f0c042b186e50eb71d243ad4ecf82863b3a3b8c7490ee107660a381d89eb7054c33dc4af1eb619ea7b6c1431ed93eb62638eb49f573b7c74347478eb21d1a754c1471d51056e0ad8621800a18843474f75828e3dd2773c4af000a188439a46e186020014370876d0c2d1a2634481588e8b1db43a247378e6e12ba533ca590b42299a752c1451dcd2a76039807513e118f6091807b000a3a9431e465b819a0c6454e865a9f530a342f64fa78a9a11dc2f54fa5847215242cb4fa384f217727d0c66f0ca13e7e269851a9f3b0b8c1c583489eff127c7bf81309f3704dc13580e3020d3e6620780ab0191042e09d805308d2042a7cbc13704ea01440854f958c1e118c29f85de9f270b7c1e283a69efb08ac20d849f1efa0322348c69102b13e06114817a953b1b4437746478e52191a4e5c46b1f02254c2ef49ab827208ac20d80c91f0a16024cbc46b04f2177c08389538efe19ae394866a8cf319e44f189cb01d2265a33cc953141a038454e462f8c5e19e24a9c0e301be28724a3c9ab128e01644a949ab80a601544d54629826e3e4a1dac77b0c520ed27c9c0cd0cca041a1dac71107693e4613c846b0bb63d8c2be4f8f84f211ac7c6c13702153de609c8f789f170b0c06586c90cab1d8c32a4f898d920b0a7a4cf4905853dae09c8f6a9f0f19543b186428d6b1e1435a4f858ece196639486589f0702ec06d4f8184f2042a7b3c53b1ecd18b631681390cb203327bfc66f0e3d3df632a87630e4519161d5809e8c5718ac3224f7b87560bca337c7850cdd3d7e7af87109ef30334332810a9eef1a9c3abc76d0ead3dd61278ea88c3f187c00246b38d6607a27b9c0cf01810bd616d82f49ee315447b7c09b0a9d0bd61e782f49edb0bbc7b081509d1f3a3c2574f13826e3c4a396c72d095d3a2e2578e8b0665199633287790ca51d963b286eb8e9a1baa7b5c0930c8618a432a80cc80bf017c0054f699d321b7a7b3c2730bbd3d9613c846b0b02177c7b1c75f0eef1de43bb4f618d061b6e38e86da8d671acc7afc7630ef53d76317865a8da712bc3698f5b8ed61cb27acc04106653d5e02481029dbb0e84384c0050e121d2430f46318ed618c2348c6911dba0bfa7aac04900153d4e23980f702413d46260859a9e9f07340bf4f4d881a184410f82990aba3d2e161857f1e931d843644f259e4a042a07ac0f500153d1e02380669e43127c79083b69e8b127c2fb87830e3d3d0609e8f409e870b7c1ff4f4188e612b279fc2ab1e5d3cf678f85fa9e7704f413f8f39854a0b6279bc2d31e6b0b1c0d64f33808e002a798c46d08de0bd2363c6c705853cbe0e481ac9e5b0024183837a85e70b6c1794f1f9e3e0b0a795c2db05e93ca602380629e4f18bc3954a3f8c1a184451f4ec189fe06ca324cec10c911d8631487609e4b127c33287790e413c8e09e847d00c20482790c7210e1f1de438747278c5a1c9c24f4f1f8d8a1e0e3c287829e3b1db43244d9d887a3672358c7790d613c6e0f582c30d621de43634f1981e61c1c32ec7590cb93c5e1278de09e2b135427e4f13821607ac3338f118ec61aca787c28303e13c3627884b49e170a0c0e682d89e13135425a4f0795de0b62782c2a504b53c0e16e800a9e03027478080a49dd30b6c7744f01884a036e09f80da9dff0b6c0054efd85b612d277dc6f50e0d3bde77b86e29ddb09e47764ef98d163bde3ac863c9deb0b741fa83a88d771e1435d4ef389ae12d2778c5fd0aed0c0e16e83028bf7183424885fa9ddf18342fd4eed8c1e11ac161810b0d8e3bae3bc86649dd30f0c1d3476f8e0e1c663ac876e8e27127c38c87850e3d1c2e3c287128e031e1438046238e16151431187528e7f1dac39f4ee78d12055a397c72f095d192e3a4864a8dcf1c74373461b8c360012772ceb10d0d3b8e06784029dc30014310c6230c41189e31386909dbf1a441808edd8c4e1ba230cc6190dc20c0231dc76d0c753b4e1b48ed29d7705140ff8ebb1d6d3b6e1ed8ed986023b5e1d08ed58dc21db43824ed38996187237ac7590de93b4617786158da61854309c61300093b3e00b81529d6f051475b46858c4e1a12766ce990e053a560028e9502a53b0e0a28ec29d971c743854733895e0e7c3998ec98e921c22344c4af0d121db43974ec787420764762c70b0e3a1ab2761c1a302b53b063b686a69d7f05940ac4ebd828a07fc754c4af1d52076275dc15b1d733a243534eb783fe076275ac733095d3ace3528eb18ed619ea757cead1d5212ba756c1e503ad18de3b586369d57132c74e4e8b9d161bd2754c7330d571d243554ea7866a001437a8ea58eb2186a750c2df1d413a8e02280809d430f0c17a461d8c3a0cda37cc71d0df13a7e19f83349d3b0cd430ec61d0de93a6e74686f29d331dac3694e97800a3a5633d876b0c253a4e25984b11d2301140054e8f8e5e3a363b686e08c3b1874398c731095d3a2e3ac87309d131db43444e87828a056a0eac14703a9) (ReplayFast.packedGroup 6 0x98a06ac0d5005d444e87e8a1a939303844e44a7380723b82538ca7114e6167c53751118db61d4a7b0cf6102a13d1624a82a31e89443e15185f8a207440c177510d8f0617e24f5c9d31426037c54949e9889603f24c1c98313d6038c4f4510b8746113a884c5db220f1dfc882c66b020d440e0a186d28d130514344510183fa075287fc04900fd43f654d80df13c1431e01f90c6a1f70fdc1d450f99d62054233dc143002e19ec0a850f7887a0e7a87ac043066d43ce00b82eaa1e31d8438f50ef9d6a43b635581d4a1d73ac40a950e983b6439e08680a4a1cb28144fc80ad12e1438e2cf8a0ca1c30f141d24f6b803e3daa86fc4cb1d1543761e782f2a1b7010c2658fd4a1b3155c2fb50d7825a18bc24f502ba056139a86ac2dd0969434e00b82eea1a305940ab50cf9d9a0e72866c3a30899429e85381d6a1973b940ab44d389a612d2864cfed0601431e091807aa18b3d840a950c382ba061c85650c18ee216c285fc1a302ad42f601f8ee0a1771b4c17650b98eee1b3285bc147095d42d621d83a0a167051439850b187a6158a857c1fd1d5142b600b814ea1571e0c77750a983aa429e762839ea14b19f47448158a14718840ac50a18c86427e32a80cc8c5b18b4161509d85b63c2284dc30d05d642667b482fca12f1464305509584661662849c13b0e421c7c315865501220af4066509182420a14051508f88da114a846c44b074d422e15590898462083a843cecb07410cce1b383329f633ec40ea508584da176c3bb86c6a10707cc80f5081867e0bbc19a907f875610ac1d3507d83fe056283dc20302b141e61e983ab074941de22583a8a0eb080c609507384020762838c2df1e6541be16f8f54a0db187c32f80eca0d70a0c0e382d8a0d317242e184712079419e18984bea0cb07fc0ea506386860cfc5f75061839e14c282fc0cf014541760ae81f302b1416e067802ea0270f7c809505987b60bfa82bc39306093c7e78f85f8a0ab0c5c7ed50538dea0cd2828cfd71dd9413e1d5842b073d41361ce904b87a60c1a824c3d30601411e1fb8306a08b0cfc1775023a046186a821c6ab0c3d41061d383a507d240b274bce97029d40fe2e182ad0c1540f614385eea07708cc2cb5039a07201927c8c371060908561b48f90842708541638212a0730a240cb503787820e9a81ac20303fe304a819c1ff169940c621583d3075140be1e182f2a05b1114256502b8e7e1cb2814c1ed0aa5409e0239025821a03f2811c6f51f39185630a82eaa0430da43738300a03f076c0ea501d872a14c280dc3930a61406677d839ea02f135c77e501581fa04f408a84ac9fa710f47e95013840602e2808c22b0d9d3f660b18fd89d1f3a3c807c367060140361018e86a0173c7405c50098cee0b0a74dce9b066d1b0633b86c0a00f3a3c17f5005867e3a2a801c2f305e2107423a84aca003107c2cb4fff8d7a1b1a7fec1e503a93fee1078ff9846202fa7fbc563097205627fac30d05fd3fce06780329f333e642574ff186d20ccc7f7ce9b06013fb676a839c9fd702dc7f4c64b0c3d3f9e0088ee09fcb3b847f1c6ad03a93f8612b825905b13f7e21380a28ebf1d7c3bb85da9fbb07542a187250d490d4e1a98f2a9fb70cfc00882ea9f3b3e741824fd9801e053a7ebc3d306c60c0a7eac43d060a0c1c1b183d31fa70cdc77d8eec9fa30e7476281d49f9f178c2e34fcd83ca0754759ceb302a53f2e36b873509cd3f260238efe9f8f1d5c2b14fc5819e027a7dfc7270f19138e2e584e29f471a843124f9d86c60cca7cccecb07393e46199833905e13df677d83349ecf0e7476682ee9ecb14fc0eb4f2d808e3efa792c2dd1e653c4e1a183329e171abc37d4eed887a0e824e5c369060126ae2b283a10be210ac2e4465b8832196a4cbc1371e491de63078f908edb04e47be476b826e272a3b1c2711e251d663078f648ea304dc4cb474f80923cb23a6c1371dd91d2630889aa8e8304e47cc473b88c23e72394c60f1f451c763088f668ddb08d478546d1845e08322c0c6110b0115fe308857e821304dc0844107826e041a2fbc60d0bed17e630685f88beb18342fa408b8276022a046c13b011915f6308857c8bb3183c2ec414f8286053a0a9c14302a505460a18150812704ec049408f8276023a066c1390199032609c80c8819704e406545db8c1e176a2efc60f0bbd175e30785d68bbb183c2ee46a38da21a8a336c6d10cd91b0e39486ec8cef1ca433b40058d860012357c6c30d5d193e361864e8cc31c74330464d8e3a193231ac71d0c691bfe3a686fe8d431d34350469d8e9a1a7238ac7630e291c463b187108d6f1d8c35b471b8ef21c6a37ec7790df91af63bc86bc8e731d243a8465f8e92197a39ac7590e8118e63ac86388e571db439d46338eda18ca392c76b0e9d1c8e3b58738895f1cd4257449f8e56127a390c725093d1c7e391849e8d9b1c8424f46cb8e3e127a161c6cd0585189636582c2800b189400246178c2e00127e1c2db1d2104b609a812c825f04d4097412b826a04aa048c13b01213ab60a38eac83af051c0eb4159828a05620abc14502ad04c609a81309f2b09cc7ca4f9b88be3e6a798c2db1e613d4e09e8f529f8308d47a74f27846a3c3a090c13d02410e9616f83a4860f0b74183430585ba0c121d3c2df074d0ea616f83a885e30b6c1784f238512)) (q (ReplayFast.packedGroup 6 0x7c50845d38a92151c05045cf803a071431640c3827a030c4f0813d094a0b442f687ff0ffa12ac16b8ef30a6116ce2d984b4818704f44c88295128a43c425585cb04da030c4ef822b0836174c2e285cf096e26e40e181bf135226c428990609373172c2e2841b0456183c09e8945132204cc1658fbd0d8a1da434f857f0aae182c27f85110a26275c4d880730349174e09e808909560b5c1658b211372181c33c89ad027a264424a860f128a04cc25582d70a6213fc2fc87890f1a1e3c3b08fbd0b0206fc2e989b10e4e14541c489d69373183c09e8945011204cc25585570b9e12dc2bf875d0ed21e0c7de81c3037e26a44d890610a2613fc2fa86788b9f12ac16b85348187172c87880c30b8a173a38bc54b13b5173e044813d128a464c5598439803e2732217c035003a2aca061c5cb0596030c305860709ae171a061c13d132243c409f85690ace26ec06180a915a5022609e82cb027e167453386070b9e15a42b380c3011210bc878843901be27744dd80af15a510e609f80c313fa285c0568ad2885f04fc06184a505a216742f684ab05ae281c54d8a97151602bc56a85cd15ae160c29a40898b3a0b2c30385570c12129416885ed026604fc217843f087229c44b589c90c1e0224070909321ca281420785d18e3e1c541f240898c1e04fc0618133027a26244a189b9138602a410e829b081e0f9456a87170e1617447ae86c50d9602240654a71827a47322e7ca67094a0b442ce85ed027a173c53891cd81d2038c2d1899494e3167416586070aae182409e91cb14e2424c0708943071214444e04a7194e225aa8e5c13d141203844e349c9827a2722849c94b07121444501496b827a04fc4b580e112e129c621c842f026612ac16b9093135b12dc29a45cf89560b5c29a859d0596299c30385570c12129416885ed027a12dc538824f049209342e789ad160b277c06f8a18935b43c42ab8133027a1844115841b0afe1d743b486b51f7a2c1484991cb01be124c2478127128a275c4ee8207037e14642b689aca39725340df851313e12c1658280df129a0e242888a14960b04f44a283890a22275a2e7c4a505a216742f6813d239227842e78b04a393037c2358a1aa1e304f409f897301be25b2849c6110456106c878857e94e304cc09e813f140e257454d89c512fa2a64307846b0456106c2bf87670a222a5424983890e4d299e25282d10b3a17b409e84ab05ae04fc33c860d237e46f4503895d153627144be849508d647240e181c5037e299c5178a7120c214d4260851515322a3c54a841b003e0e3c0399092a39304f44e284a505a216742f68a9b08d609e45038495054604fc4be895d0c1a04cc8e48a8f071e106436751c9827e25f4113822b145e2a648e3c4ab05ae130429a51c589fe14c28e1c2d7059606ba8e0c0910c561892804c0a9043a402409851bf827a169c2d09112a37b04f42cf89c99392282a8ddd1a90dd20bf28dcc47522e212b28dbc46f1f9d46d609c813507ba02ca836c137026a41b28d9c65d01d9401e18690068693004c00b8348a36311cc09051af8c0e3bcc30551ad8816122c24f51ab807e00128d4c14500093f4e0218fd289bb13742a251a7824602c28d2c4d50b91468e32e80f2a34313542f085c6a29f00448a7519f8df60cda8cec6a90e0e075c1cf81db23370eac0525199833221828cbc2eb063e0bf28cac3b905e54636263872c8edf0e7c3b785aea27f0a5412a86c1025d44f6252913d072e113c8c4813d006e018c01b813d01f6061c121913f027a04fc8c68ae08c3318643825193827e00ba8c8c15d09853b96772814e95870104561518da31a463e0ed809ca31b0004759ceb303ad44f609e82d1059600dc8c68aff13d244f28c6c04315b5462e2c18550a31300f455c518786aa2bd28c2c107025a19bc3315183819219547c4466585620acc3328f8ca3031254151812ea2ff09e42ed517d8b06130a821d04303b1442e236910a833710fc1d0419983320b3c0cd517b86d21b82199c4cf066545e616e851107260de27c3c22b0836032c7c38090a2ef01c414f8130a2eb08ac2be5173887e0e7a8b8c41d060d45be156856d0c153e9e1438fa6a2db415c299516b8bc2170a8b4c3dd0739458608680fa9c9345841b583691c91459e1d580a2a2cb11c42f651638a76332a8b0cc5906ce31528afc147028a369a8aec30d05d5456e1d99142a12f0abc84b5159855a181a8abc1cb0a694556118820ca2a7021c0144e479c8e0c3c71e469d8d3a1afa1afc39106f90d761af84a306b945462b88577083e166a8a7c30f05d544de89b84bea29b10ec8a3514b861a0bb28a4c41d0145451e19b8efb074145160a38aeea2870bbc766cecd073d45061ee8ed8a27f0b5416882d705963c1a89ec25d01f544ee09e813f013d44e61c98515039614ca89bc6e70e79193e05c83010c9e1ba289ac41d095944ce2fe856ea26307cc060512f89a2110419b50a3828a07f4851503b8ad640ea896c41f0b3144ae20e83a3080144a61fc83a4a24f11ac02c84e10212254c2ee5125844a14ec2be5123855a15b430344fb851613ec2f6450f89da143c2985121a23614c208cc1190139447e1fd83028ccb1994064511d884e166a88dc4b509ae17b288cc35505e1445e2378475074d4456250811b0782098e052809f046e036a130c261058a) (ReplayFast.packedGroup 6 0x14cc50c8fbd0cd21e0452c8051157a01ac27a8a0b08d6177a50cc13f12fa1994501841b0c220494278895d140e27b404484d9026604f40e181bf14b229bc55184f90a26282c549867908d6177c1c6849521711d6630884d90eb2160454d876909ee3ef40e18a588ccb04944ae813f12fa12a416a86651ea228bc01a801d155d199609e89ed0112233c46891a115162ac433c42bf824a13c44ae813f12fa27b404484d9027a0afc1158223140629f4332854914161dac028805314b213e44f54665827e25f41158a03044e28bc25482d51ea1049646788d101120b442528537024a2a6c78485ea824b257454a8a5900a2070c09f897d140e27b42358a191406106c115874d024a199250cc53712ba2a5452c81c30c1e13c409f897d13da12a416a813314323d445178a8f044e28541614a958a6e13c44ae813f12fa281c4f6808909520b545518a0b0c1e11ac33482bd038a28bc7a884f914062a4c20d838d00a63e344cb8667024e1954064466992ba281c04484ab09f22a4c1c680530cd218ac047806d00e201cc5378a950a2a0df2334c95d011213e454984f10cd2042a551c4f7011113c613a82791536296404484f1119e234425a47e7827a251404481c309ee26a22e9c9ed156602248d0853709b204f409f87e50fce2a2c33c85d3027a26241518489128625ac25482d5027e27248de845d0bae1dd43c185f70bf2155c27f859909822a8c4cd4ab38112468429b89ed09b212a416a813d027e038c074893f0fb21f6c4b48a8b0cf2169c2438297153a265413685d90eea1e0c2fb85f90aae13fc2cc84c11546260254ec13f027a174a4f3c13d13da02248d087ff0ffa2a2c33c8991052a43c429b8133049246fc1278549136e088c36386b103d1258609e89ed0596181c33c84a905aa16648788089027e1474260803513ce2a7400e802312c1279e09e89a101be279a558ca9909520b542cc895d027e25f4044851d098228bc551c035003a2a765598ab10be62ab254cc4ab05ae160c54bc4d30a652a2e1658a1d89a61822501c9ed14062a62505c9ed027a444a502ceb902b1280e09e8b048c470794311839c93db04f407f8ada93c30d8c30e49df88364042044c13d01fe022456d45d58456106c7a545b38cd63e6a242c4850b46168450e4485a1c6281a217d1050585030e84f871e8113030c21780e301d204f425582d70a62022424384850cf214444c74089818610bc07480e30baa16cc09e87db0fb212ac16b853113be2654136845d0c1e24fc09f8969011212a416a81330e4e127c3bf8f5d0bb614dc4c5801f13c2264c8e38597006a2acc2fe85c493c304fc09e8969045603324d7c01d0199175609f813d12d210644c545b3885e030c07480e3027a24fc1c7898a885f030c0448133027a0b4425584a505ae25ac21788151312252c40985b30baa472c11589e109360e245018531135e145489084ff0cf227b44e482a1037e09e478f49cd893e3d744e649e1885e16cc061896b0baa472c20d813d1312117c09989e1093e3d74115894b139b27344ff49e1886e030a4dcca1513fd26be25582d70a2214c22eac5b3085e204c40a80c3027a26bc4f085d50906121c50289b90cf116ce2178813102a022409e860d0c1e2a9433c85b31415278621780c312d610644ff49af929618b61c789fe8bab030c09e842f1312117c4a5896b0266127c7ae91c713ca27fc11389cc8a1f007c4de442f827a18b433c860d0a1e030c07089430fce1f94244896b011212ac16b813f0a6214d427f84b713be17e44e485c50f121e343c7845d16421d842ea91cb238e10bc4cd45d5827a250c099822b0836160439385d507123ef44e081bf0a2a26ba316c13d018603844a187e70fca022425582d70a6218b428889af010601c47798ace8a1f04f406180e105460a7c33c862d135d030e09e80c3140e143c151829f0cf218b4537450f827a030c4e28a0711a2233c25582d70a62277c87e827908d613fc09f897d0a1e2a6420d822b13c225740448133151619e424a85f90f1a1e3c3938fbd071206fc54a851514dd2a2e25582d70a62257450381330c5a14445378a95037e124c1c486ce94e312548874a678ebe16024efc2d1094a446a287c9e1018604fc4be89df044e143a4f0c0c3119e23445038089027a18343078aa50cf216cc87e49df818628644ef89e1027e25f44ae8133058628545474a19919e2344503813d05460a6c33c89c31515277e09e80c3138a281c16884a504e209e453e89df21f9285632c8419139927864ae81c50a1f471c51740c3a1e2030c06f850f083228424dcc2cb0ace46ba287c0c301be253413590f1027a143c4f3801d038a089c4dc89e10cf1173e11385ce93c3253409984ab05ae14c4288862d142a020c4f88389153a0a4c55191c0937343c411380df129a09ac099860d052e173a287c0c301be43c4287822b1371277e2a485ee93870b2c2b491ae8a1f030c06f8089027a143c1498291052e27c44fe86792386270c16a82cb041d270e2fe8b0c8c5b12ac16b85130a61143e06180df138625340448133027a0b4425584a505ae18b40e181bf130627c4287853109fe14542898a11142a19e42e4838f092217b42fc91c91f7d18b609980c301be270c1358f890caa43c431680cc939b007c06649c38c2226e68e38a188c5b030c06f90f1129a))) (q (q (ReplayFast.packedGroup 6 0x20545458679237a121c09284a905aa049c15985f70aae13042cc41278a6e042c4f6801b01c603845048a9d139209e422f808909b2177c3bf813f12e226e44a54125803627b408580e101c627944f6801b0216038c09f80e112e2252c00e81c5102a204c044813d0c5a0494049805100a6260c50084f3096904964a5813f12e2007411386430caa05e44ff410b803627b4044813d024e174c092810b025225ac4a18249036609361c789bc836704f44a1899b003a07140d98090849304f44a1899b003a262416a84a90b3601b40918073138212ac09f851d006a0dfc55381b587f60c1a0d9c13d1286266c00e82270c8619544de817988320332094c2d50952006c2e9859b096e27b4044813d027e03a449f89691302089c0e2801d0a3a00d44c58aad08320e3c094869702f206cc8508090836704f416b82cb00da068c0da8984825304f449f838f027e25a420c84ab0c8e1b0c048831900da0bdc1b6837f131d049e09e91cb01d2264a092c01b09520b542e985968217006c25482d5027a042c4e385d31ea1042e00d89ed09520b5409e80e913262acc7a8401b811212a416a813d02161ffc3fe8945003607144d0812514063d442608a990b310496085801b027a25142e281c513420af44c8813f12da0b2c20d81250196029c05486d113750496085801b0fce282c09e8945038626a404484f913a6119c1c682b90582264426c81330ca619543bb871f0bba124c15f89d6803704f40858991027e25b44a289c513da0934092806d024601c403989b113ae06cc12482b704ce26dc3328a030836032409e810b024a01b44c8894500e226c403989d7036627144f68679003604a414a86510f06049a124c13d13da042c126812500da26444a28071136201cc4eb81b30cf2183400d81290246271414a813f12da12a416a8133049210e450184850d8a3e243c186550bee032c2ab84150b2e151c4ed4439883608ac7c541b385ae0b2c28c81b2849304f40858945027e10e44b6412785ae0b2c76085f8803704f40858945132204944f68123049a27140728295027e25b43fe87ff0112451409982d1094a167412485eb151619e430685a513ce280c20d822b1f12195400d80ca824b0934092813d021627144f6899101ca0a5409f896d128a1ff43ff8089228a04cc16884a5024e167412485eb151619e430685a513ce280c11586250c56024400dc01b1dcd049e09f813d021625b44a28439049a049409e810b138a264414a8945011212a416a81330122191c09384eb1406165c2428fa5234226dc5528267058513ae09e810b128a04944c8813f12da0b541658f87014e02a410889ba824f04f40858945024a024431f87830c8e27144c88295027e25b44f6855709d6280c7c380a90156049c4dd89dd0bee15b433c44eb849a04f408589c513220a543fe87ff011204cc24284eb058609a478689a889d704f408587fd0ffe02247848aa4890b04fc09e810b12da1ff43ff821d044626ec4db89c30cc90936092813d021627144f68991052a25141268497090a13ac33c84ed0b8a024431f84f10f0643622e2c13f027a25b421c894489e3121409e810b138a282c136860f13220a5409f896d0112136425482d50266190432387770586176411585370b2e280a276c13d021626444a282d7059601b403889b10366042c09e8991128a01cc4eb80710a2a26c2275c13d021626444a284ed13ae13ac03889b10a32470a275c10b027a282c1268497138a09b4307812513220a5409f896d128a1ff43ff813309d513b609e810b1416093424b89c504da183c0928991052a04fc4b689450ffa1ffc099807309d740244dd89c3140608ac312862b08720242242ca0b027a042c4e287fd0ffe27b404482cb0b3a168450e8678849b04f408589c5141609b4307812513220a5409f896d128a1ff43ff89ed026609342d08679057e275c03984932012277c4dd89c314050afe2ce82cb027a27b4505810b138a168433c86090ffa1ffc28b84b4849b04f408589c504da183c0928991052a04fc4b687fd0ffe27b404484d909520b5409985dd0eea1dfc3c087831f7a087411582231376280c4db89c30cf212542fb87270aae105438b8596824b04f408589450ffa1ffc4f68089071a27ac27584b4821727b409280df129a43c4085848509e20acc04484d9049a13b48e48a0b0e520afc3bf44ed93da049406f8089129a04f427a84f7142601ac0298ab8890b27b409280df129a022409e860f143613d427b8a1300d6014c550410b93da049406f894d011204f416581c3037e260c4f884ed09ee042c28985c70c11042e4f6812501be2534044813d0386260c27c8a1309ee4724505826b09b21214394877f0cd6042a278c9ed024a037c414882b21e2022426c813d09e20874115822313fa280c4fb89c30cf2199450591c90b8a46fc39487750f0619a42468a170ad62582334c1250bee155c4b0466581120b442528549234a17aa278c9ed024a037c4a6826b21e204cc16182bf942a2842092c9ed011204cc09e84ab05ae04fc46888cf140e25f44ae84f1024a0afc3328a03083619a48d08a8b0cf20a8c3ac84b7152d19a650388cf11a227b4044813d059619a4151829f0cf229bc2898a199e121822334c13f12fa1994501841b0c220afc09284f112ba022426c8133027a12ac16b8759096e) (ReplayFast.packedGroup 6 0x443e07980af03b1440e15581ac9e333c641cf504d8e1a4132880cecb209943f60fe8ec2a1e3093c70750ef81ce0e82876c57321cb0ab43044f7d89963df274fc043087a132c74f49f1808627c2871c1d100613df619f8f7ca1b3010c1b491ab233d433e119859a9d2f059474b50c586d23a6c4e550bb87ba3b9c25786e71d962c14195c32b0741429e6608cbb1de232fa850c6110975427e19483a09e8b3d140ec509986d218f27e9c3691fa53e160448f8501953df6021843d1efa424e1d990f6a0a717641b486fb1eb10cce37d8332a0930d8c824503b8bfa172280ac18d09c93b960b28ee521a140461d99168a01700ec0024709828e1c2276acadb1daa45a2804cbcf002a35ba7f6c3dd07663fb456d50059eba1e027f8c3b322953f5601d8ee09f7f36c40c68bd49d73262c75c8f0c9f5b18ec03c466181e619843564fa987c208043274fa586da068c31e4f8b84863aa2369c6d322b93b1e1878ec69f0f03640174f51807e3b9a7a5c5cb0cfd13262648f749e1b05947864f45a0161a9a786c1fd02b13b7686790d29daf0f7476b8ada9d8f42648a74ec580222d9a760c30d16dd35766c2816f1ab926160ba898493db0ecc4f64eaf8e621cd42724ea78e0a3b1c78e80e501713a3e1d98d6e98db093c26486648ee71abc3b949dd87ba2772613c30f05f9308e1d98717887a010c38b4b2189460de2586c30d21320922582c3dd060118661ee861922d11c2638491688daf414c36b4adb87ba0bfa1abc35709592b5e0218c2095ab27f43814acf82ca058c59e4abd821a027a559c4cb0da52ac619f8b3e955f44442a14aad839e019a553c283032d2a960f88aa3850a027a550c4cf1d1d2a7611b842101b52a6e09e8062953304140784a9784f607c24fec01713f92a5611b809e9527132c6244a8f8236027a33fc15309ce1cd433f44db802e136a545d06514fb3b141ce4a77a18a434a517c34f00cd287637482fe94370abc2b84a198fce30fa4b6c14312d9285e156851a93e717f42e0497994ee27cc055897893eb309c1b38c2292f7310c1b38c4a92df25bc4fa80a912f525be05780ad12dd2856032828900cd284e08d80a4942304fc09e809c94170e441824a0782a243b43404a03855e18223b4c62f0ed1280623885e68323064c0c882d893ff17c42b849bb883a26ea4feceb11d321c940a882ed0972150a4fbc5fd0ae127c621e833493db079400b839d0c461c0c7588e9902a6138486949eb9f0a03324f3c1430e6e005c4e649e5899e312a4efc3d1084a02724eec9cd0e1a3bb24e6c043000927260f29064938f0eec1d249c3819e2cd24dec0c7014526ee21080a293731b7c17f49b1818e00aa4cdd09905d926561768f6905fd264e2bc913293233c7405b498f887a010c753498d864a0e7a4c5c1e5220126261fa83a4930f1b9c36d9196930b054429e84be930705944c0c1e502a1258626584dd867e174a26dc98109b60bbc36e86d90d0a1ce426e815289b7137c26d815312c215124c0c01702863ad439b85d30e721a142a284e102a525f68d4873692db005c773496b86460c9c38b49618e721a024a6c1f307a63bc24a5c30d2175251621d84d10e65250e0f98572927f0f4c0f985790ae51f9e0f28c4c8edb0d8c0ce851a8ed7093c21f8ec68eb3093c21f90a68ea310841814729839606b238bc709073d085602082148da3051c87746c380863f5221cc1390871175609c85d48b9f04ec2e74679828e3b72334c04122f519960a18eae8cb704d47a2465389964012328c047202918b609c865a8217086c0854625870e46b22ecc1472355174e00b91028b8b050c7d645a580823fc2287c6110ed913ee13c876a89e709dc89344f18c1e1d420bcc54902f104a611e81288113106c044418588d645fa0c1c18505a6060a276c41b22e913ae021912e890b11ac3944437847a3d42160c2ab0da10afe11f911c8573107c81d42b788f613ea159c47f1f51093682c83db1fd9092618690f284230b24169820c83670f8417f4179850e08e42f584a10b3504ce0e381ac8253108c7a8412598da0d9c63d410b8542103c056855f02aa030e06582090d6a1942044c22b0afd006e09e89ed021619e400d80c301d2038c04487d90fb63c24545410b821627b400d80c301c604fc09e80e912d208ac20d893f0c22022426c81330b4e121c14b8125132a117413685dd0efe1e043938fbd071a070c4c684f913050496061801b13da038c09e80e90112049422d84f5131904964f6801b0186038c074813d1316030c14b801b090e169c08589ed01c604fc09e80e912d208ac20d893f0c220b5409982cb003e0e3c365849f0f063d742fb80cb0aae156c0538211130d030e00d89ed01860384244810b12d6106c308808902660494094849f1eba04f44a1896b0456106c28780cc8253006c4f680c301c204f41268942824f19540654125827a117422d89c909ea26fa061c01b027a262422f894b021627b44b5822b0836184409981250cf2121c4ff801f071e030a092c01b027a262422f88151026042c4f6896b0456106c3088089024e04a416581248253252c09984ab05ae14cc84989cc824f27b421b801a824b147450c410b803627b425482d5021603840718a09024a3d4429b810b13da006c07180e114122a744e4827908be022426c85df0eea1e0c09e91a11026)) (q (ReplayFast.packedGroup 6 0x1a5618b817522a51a4e02a80288ac748246db417b82ca4292077c17b01cd03ae07780eb096e05ec173c0171ab505ee008801707ba07f4173868f0d5a3a1c0ac81d903aa06f4122822102f61a5c34986590d6207ac8088fed0e0a0c2c4c840eb81de051c4ee40e787ba07f42b18ea701d6039c7a2456383fa0f740a3861f0cf248ac82142e983b626f2077c0ef05d2158c34a820107be004400b8c231dd91a5600b8d7c8ac7029c1098397080a38341ef8201117222dc6d591df098a12d2174c56301de0ba434a494387be051c87792090d5a41cc57280eb1e3a1c141d046959b6e051c8f98043139a0eac4ff90430df6076c1278e9f1c72480c715456381de12dc4a183b31ace005c0088d7d07be08048ec839d04960914382870d1e3a3a243ab86af016e3b340ea82231ab615942b1900d02b218340de86951f01359e8fa894295cb404c0729208928703bc6bd80171c6a0ba6021920881df03bc17480171286356c0fe8d67087a07f457285e11aed359e19f84cb239a406437b83ab0d56407c8e84ae5a35a462c1d581db2151250e174801712862b946ad4d619efa35da572c1fd0022005c572909318471c1478e8b67060e0f4c05b80c7005d2b9600b8d7a92870ba42d6c0171ae10ba607780a705d2160c0a392210e2e0f4c1d5856f0ae647442ff83d9845a0832174cd61028e308c70541df86764772077c5ad1b3237440ef80ef07b21dac1748d6a8ed7412c77642e983fa1c143868f1d1d121abc76681d903aa092c122815904420ba21ecc43d07b1077e2d68dd11b32424c382870d1e3a3a2435789431ad607f476681d903aa092c12281df05d3004425b81591d0e06f40bd8ae50d2903be71b843d0086093c26880ef05d227c437b865f0d563b24079921d03b103be26880ef0ed607f46b34dd19b3210f402191f51baa47cc1d591d11ba2076c4ff8d6a9bab24fc71b4d99802e35868259220927f134436145ad927e16b24a1c43d09a2000a2d6c43d128636641ecc4d10b5a0eac1ec49439c16424c38686af12860764127923a928707f46b043d9849e0f6249fc0170086250c49f843d008647cc1d591d103b627fc6ea8dd1849e13441ec49ff828e3f924a1c01723e924fe740920b1ba11dce1d981e50a860e7449f81d48edf0f4c4a147598b0644ca2d6c583049e10fc8b987590e0e1c340ed87190d5e462c0ec85cb03e627fc2d643d9a3a246b40ed85cb03ae1dcc2d743d58b0647442b9856f045a470a077c3d907aa051c21f824f22e61d643b787070e061c3430782730cba3a6435781d9015e402c78c80ef000211ac17782ed0716265a91dcdd51b32262c740523986723d9a78ac5e11e2948de7ea86ac849b0c34126523382a6172c91952358592096a875c18721d548ce0c384fc932303344c8523187ba48c4196832f228148c60a386e1065219e2917c4af131a3b9a001c00300021ccc1748e9c93d727ac2c0522d861a388a915c64b01d202e2753c3dd1d4e0e82914c0d909591aee35d825494fb0f6c53e8eb6a44f10742b95225807a2f7a766c135027202c256dc43b1d9a4112173c6e71d962b6c1739168a4470b8c17c8330a443010c21e8678a43f19bc098500b802a402a8d6c5830a9d1dc63558771235a075a90ec0af033546b68d685aea4370d0474e51ff887a010c39991ff1d3943be8778ee09aaf133c2688d56a43310f487a4ec39d863082828c43d0e1a1bec82890f4a42f0b243055215899e32ea909c4cf1bd548463b985b0a41f133c70a50ef87be43ba906c22f041d43be3268ecb21dd482e1279042a4130f7c10081470c3e19e432586ab017203a483949e1899e2782903c1472146410c76886150cf205a40b6824b048a0c54902c3d923b947062f091c12341480e2f08554a40307fc76151e9a3d245ea4f0c4af1d9627828ffc2e91dcd47f6227801a93c33bb421e804313c147ee6dc84cd1b6547e62688e1aa3ef093c70d51f5876647ce0a38716a3e313447165019887a40644f85043828e410a8f7c24f1c59443e32e86ab221d2b5e0208ad6a3db1c2c1f349e187a6278418151eb87661cca8f4c04100094296852814e9e933d242be51e7994a08046db51e583ae07541278cc103fa36e2686c2011a19478e0fe82011bad43be8779012a3b700fc09191db0c3d3d2e0ed8f4aa3c3160c26181d12035477e1ef8201028e3ad4754864b1d92404c07483a09fab00547ea51dd87620eb436751db8c9602e28ecc3df14fa41ca8ebc04118654756777813123a718bc3c751d18b06154a8e7c5830add473619f89f0a397110419a51c987a63eea8e3c3770609470e156820ca1cb15cc872856ea38317048dfc2a90c1546f62aa854f047244b27a8c1451ea1343664b81fd1a1946b62e591aca35f093c6bf51ad83b615520adc1fd02b51b5e21e804309960cfc36b51a587f63eea310c14302ca1882757c347031a3aba8cfc1451da13f960fe8fe4a08707f482147658afe1d9418c4357869e0d5a8c9c4cf0e6d188631090bea2ff0dcc256511b89960cfc0a1911a9f3b1be47ce517b98660ddc6d946618cc207624c6c0010db63b2c4c682eea2eb0b240cb514f8086346a36bc6d705dd452e267836b0c3945162678e26a25f133c257495392a61212050c0c70141449e3478158a243176c4a98f8ea23b005c6b6511b802e408a889c43d1f69) (ReplayFast.packedGroup 6 0x1f1c12a8003019127f67c9834c93733bb477d89f09323001c81246a58b921a5e21d8db88c47341c26fc24f1b71136e1d28dad1e56356c798835306a22f540cc8db1031a21ac433839910d10d361a68d5b1b6a369c0f28ae909be36bc26d88950c462dd434b8307113a36ac1878da905e60bc423a86a51b5a0f7465284ad05e6109421184c3018223860e8822f02fd1a5e26d834d1b4e356c6da81e515d223846d590031b52264444d83b31b5a0e9c1f486969323369c6ad8db503ca136c574834d200636a4003841d095a11e423a8897068201945ea48e19ab6188c5ba8da71b6a079426d8895069a2ba41878f448c47188c6d4875385e60bc423a834d15d22b52352d1950959188e26d834d1ab636d46d381e515d2005c311889b0d4a22743a98dad075211b425684250f7e00cc0ae8a0703e602b44fe8ca48ea71a941838dab09b6369c6ad8db503ca227400b83dd194a3dcc06781f30066057450346a59b4e356c6da81e509b6188c44d801705c212cc1e9841d0d4a36b41e889ed073a11dc23a8db10e0643ac27e46a589b6188c6d38d5b1b6a079444d841d069a2ba41e084ac8c47369c6ad8db503ca136c44a834d15d20eac1d982e31b5a225c05191172451136e26f8daf069a356c6da8da703ca2ba44c281f1058a0a0c14386a51b560c1c8018da90c4626e406780d90132083426d83b31b5a0fd41d3904123ce28048fd86d089b7369c6ad801707a6079425988b509b6479c6d883f509fa48e46d6462395d20d343528dab060e400c6d483d309be36bc4c281f1059e36d40bf84c3083e165c1fa86231b591a9626f8daf130a07c41678d5b1b6a369c0f286a502fe130c2bc88e11b520bcc1d580990786150c6d687530eaa3b2c3579169073a075465283d32261238626f8daf130a1a940f882cf02fe130c2bc8d5b16ea003c1428db51b4e079418788e1013e0eac55782ec930b08d411c84c291c3137c6d78db5046e02640f888e1059e0ecc0bf8dad09860e9420f859722522a72352c9850d4a36a24c2c98505e51a9626f8daf069a356c6da8da703ca2ba42598017137208dc06780d9013207c41678283050e1a94758872502a2057426185790a860ecc6d683a7140212b44c885308d4b369c652834d1ab636d40f28ae90d4a1c0c8088dad074e40b425691e5088e341a4dccd5b002e137c6d78db51b4e0794259803302ba3c9c0be815103e21a0c14282870db6027c1d582ef06723a9c27e8db089bf36d426f83051b563d841798da9061a23841d98dad074a0f4c4dc8da71ab636d40f284df060a36ac7b082f31b520c3444a80171e8212cc7588e9902a2054c124815d030e0ce47538dd09ec3137c1828dab1e820d346d38d5b1b6a07945748985112a3c6c1868f45a00636a27a0c4b71ab6060c5ba831302ea210278dc89511320be444e44df869a2ba426f8da905e63c66178847515ab0f1c25649fd818210942564985813200ba26fc4df15aa36ac1b18db5061a261436f82fc930b356c00b8da703ca3a644fe8ff107560e946d644df95aa36ac1b1834d1ab636d46d381e515d2050425983d3200636a400b830d112a0bec36f8e8d1d623a6439189fd0e5e05440a98249130a05740c384df06722dd46e8c0331b6208dc27e828703e12b561a68db515d2369c6ad830707a637446d68ad51b520bcc8dc82f09ba312dc6da8da707ee0fd410991e71b6e15ec1f4859511792b560f283b315aa0e721a6cdd11b5e0e541c983051b560d341788da9061a237c1b3851f1b650d366d88141099612bc39886db0e6a0e4c6d88d5b060a3a9c6d582491b520bc41a6901517a92ace5598fda9d4f0ce4178833f1b513a0619f8db09ba3374419c82f11b520cfc2948db09ba3415c6e88daa9bab3d841754dd18a460e4c1ca8db306ce23ca311cda71ab6079400b84b3076627b48268f670c4636c43428339246528066da8ae90a3a148c6d8902d095a36e450091170b9a0cfc47f4d999bf6068c6d44d6b834637aa6b3c30f02c61a42611c04122952bee02090c493c305147d2465b8c1a196a27dc60f09f5250e00b8f6c8d63132c8a2416b899642020b3c16b02ce3c6a34bcf41014916b61e484ac867708dc0f842e9816e0ba40ea414783fa051c4ff82e91fd507ae086809c81df430c7dc40eb818e459a001c00301d60c3421e8ed681d7000c07580ef1b5d05a616e8e90800705a400b8d5b02d2005c0f58015179e10f416e8001014e051c0fe91130006131426784d11aee35e46bf85ad1856048c19d86610766090c6bd85e10b8612d440885fd042516b6022856386ee01fa19dc12300020e7c38287070e1a3c7432e86af234e03b40ea80c7020a463a0f5c5ad02d305a419d416d88da02920b4c04302d2158c0b4804301d6051c4a186171c463a247868d7c82d31a5c1278243087a010c0a381691b7247cc1d98db502da17648a586fb1b663a7c26b85fd22d636c20b6c14713c245ec18241698d2e0914125824f087a010c075814713fe273438b861720da076c37d83ab07663a2474f8afb1e1a428c0b6816903d61ac457186c695f7389471092031c39028608280a095cb09f412d49bd8bc217024c8c46f09f90cee0758147008610f434b824b048a36ac7028afb15f227fc85192070e2e48841108169067648120adc14702b51a5e21e8043028e488430d910f0c3d)))) (q (q (q (ReplayFast.packedGroup 6 0x22f46d4822b061a0c3c4f547538d4a136c104842b069a356c6d6875307a610841d090dd0e0636a4758801702a2057426180331b5e05d45ba47539b5a0d3436c81ed0d4a1d4c2b78573055a16ac10647538b5616a2352c34d083e16141ec83a50d491b667ef855289b7136c104834d0db211b41e2844c8db3136c6dc84d10ea636a40ed820908560d340a0855508e2114c8738bd5007a486a35ac03d06820cd2352c5a91b59136e19284db0cff0bcc6d444db89b6341c1a681db064a15542f08db1041210ac0a08fb489b70b841a681db064a15542f08db10aa6439c1ae833f0d690c96104842b069a356c00383ab08da0f3c1e28da91b5a005c8a1833906822f5422782b7821a0192104c34d1ab60adc19283ab09b60f3c1e28da91b5a10ec6dc820903b615442f089611b610826259820909b60d3419283c51b5a10ec6dc8da71ab60f3c6d48017056e19fc2a885c70136090c2b08eb28cff082426d834d064a0f146d6843b1b720f3c6d4854d0bc23a0444b45619ab6001c259818700d213f47df44db856e082447d832509660d3457483cf1b520d0419f8bd51b62136c6dc85e12342154427e85c103da0aa40c844db869a0c941e28dad075605044a2432584123cac6d484db06822f544c88209074e36b41a682b70a9e3cac6d484db067e36c42f08db908760c946d344db9ab608247958da9002e0adc1a6855303b6153c2e583a71b5a23ec21d843d1b72341c2f08db1099619fc0c3818d1e8e2f5221ac11b09010c9668382610d490ade1a682b71f2636b215bc2b707a608241788da90af212cc1a68da7064a36dc21a843b087a36e468384db073a0eac2b085e11d021ad22b0c5550b82171c0ed85f1048615847bb81d68d6b0d346ad85490bc2439c6d88bd5031a466226dc4b3086a10ec6dc83251b6e0adc1e98579069a05043828ec90eae3ad42b084cb0be226f46d84435856e0f4c6ad820905e236a400b84b3069a0e8447d88e70e060b8c19f8eb1122a36c42a384fd030e053c0ae80310f6200845ba4325856e0f4c6ad820905e236a400b834d0282160c6d783250742239c3868ecb061a44bc6d591e906090c961a682b70ace356c10482f11b5212cc0a0843b087a36e468385c10bc2151c2a48db109963abc8738bd4856f356c10482f11b52005c1a6814107520c1c6d68dab056e36dc2c18daf061a239c46d832506463b9a15bc14107b6247c47188f705c60c8c7cc420995d208241d48dad056e16a42d584db08691a9612788ce8d2f130c311c1d102fd16ae06980be87b3109c05f42b7869a08242d5857703e6369c25982b70b9217042f082431b62132c75442b7869a08242d5856f0b0e160c2bb83d9075236b46ad8db9087624b42a38549056e227c4358149109e028c0c18181019e08422d5c4db0b561ad22d6c2f911cd16ae104834d0b0a15cc6d385ad03e61a5c0ea86ab0c4636e42f885aa8d2f0d340ed83c90aa516ae1ec86a90e321a5c26885aa8d2f08241d4843b1b59188e1a68d5b0bc217f46d885c51b6516b61ec84db04120ea46d6834d15d2248c4968399123216b44918391060e23ac311890c87b3369c00384b30b960f6412185c71b72093c36c462385f236aa1ecc5cb04120ea46d684b307b2171c34b88ce87b3172c3118db9096617041548209069a0f6405f80c50462083c2b485510132153a1ecc4b30b8208241d48dad069a32942d485fd0d4a15441ec85728d4b36cc26d8209075236b41a68ae90282001c2c284ad07220c1c03f8dab225e30cc1ee90208b5332946d38db70426479c2d4462384120ea46d68da7000e167413080fd04fe097415482a50aee03146db91e7194a16a61ef88b689b708241a68537000e115c23e847508f6136c2d487fd125a09e431184d906ba01347c6866b0efe176c2ce86a5119e27f607e82608d4b369c0038243049e0404683462388ea11f410484db1b5216a423d892d0ffa0d342aa81db1b4e14dc0a084b309e213ec91b81d70486093c7e78db88b53356c104847509b636a400b834d08f615540ed847d1b4e0ea46d683390a6e0504259843b087a36e47e7824303ae1ab435586db05de0e6475a87f91246132c27842098672082423e8475222e11ec1a6855503b6369c6d683d3000e16a412181d70d5a3b2c77680fd1a0d16a61a6800709663f3c0808db91a0e13444dc420987a60ce41a68ae91b4e356c4fe8dad0412076c86e8da91dba0eac2a980a50aaa16a41ca835906b628048d08f2d0c461a92500c35906b6178408682608d4b12cc35288ce8b53107c2b384ad14160ff2104c34d04120c5686e8da88413369c4fe8dad07a60d346ad8141002e0824386873707420c540a886810d56075c12185a91b7246842658db0862b057418a86c780622dd218ac15d069a2ba46ad81751b5e130c2c7843484130ce44fe8dad1b4e0f4c6ad8edd075a005c5738aeb000e1a14357815302a2075c0ea81c1048609a4148821b05861b1c32c866b0d7a28041048315194a000c36cc1031a0d0c560ae8339062a1ad65748435872a12b218acd5b07e2107c6d584c3049236ba104caeb15ce0a447c487610d8a1ad436386bd04860eb46d3834d0a6e050425986d50db21b6c3ab8ec9095e0e842d48db904aa172400184350be208248ee8561062a1602500c141112a239c1758f9b0db61fa425780950b52) (ReplayFast.packedGroup 6 0x457c8974ed1a2be436274bd15f1d2d3abe8af8eae9d9f457c85d46d3a2be1b4a74ad15f1d293b368af90989d6b457c85e4eb3a2be46aa4c7d15f131d1c5e8af8716939b457c4e649dda2be2772755d15f200d25ae8af896a9d4f457c8154e9da2be3b9a334d15f0cd11cce8af87329d17457c8c6461da2be1872740d15f21bd39e68af8f989cc3457c74e4dd9a2be408a6e8d15f1d15194e8af86528c2f457c30b4613a2be184a30dd15f0c35187e8af861e8e6f457c39b4d9da2be3ad2396d15f0e591cc68af8730895f457c257472fa2be1cba69fd15f1dc100168af80048c7b457c31e46e1a2be1b823c2d15f0f0934ce8af8eaa9a1f457c7f34d0b861e097a49ec0231279185607e825a84bf457c30a401b803612a416884ab0596097a67fd15f1da1097e328825e9873129425582e109f20d62586c4231fbd2656186899495ab10ac7c94aaf8b3244b421183a4953b01443b14a01884210941d249f3987a0d9c61c49eb8a66134c29a4991883a11dc256497989aa135c80d4975850e17aa4b9c5730c0d07a610c81d303d125c64b88e79088234fa4b8c43d0876351a18cc2f9063125be25882db09fa11f41ca835a8f8b1f0c3e2800a92d30a240ca494b902e2064005481590262054005493b9ec6160249cc43d01d91c1e53991268d8f08bc01940b5816a1aa656880cf127105168d9870681eb033c56840b581ea2bf40f986a9006e051405a8fe91d9902d605a8af3002a2adc0238ad900062bb20a2c14515cd050e0a180170c2d02d605a8af9236a3c743828f7b22d102d609c8135209602d478e87051ef60e72354c1f315ce1aa45838aed1d9a3c74353898b15bd1aa657681f301ea2bf47668f1d0e0a1aa407a8afd03e63b3478e86a703b2090c0818ad90006437457946a988560e841e983dd0c930c1c57c40f5827204d40f98aed01ea19243548ad115be079458383c5074a0f4c05a864b0d1a2b9c1098f0d07ea1b1c58146a98c9203d457680cf01460f1458381e515bd19260f98aed01ea04e409d864915a2033c49d40f595da04e409b813503e6252c07a809b12d103d60f98aed0d52252c846809f16160a1404f908d027204d43db810d02220b7c09c8135001603d47a9897112e63e4c2d185eb12e9192609c81350c91252e0ed8139026a033c3248ad08d53076c57682df026e04ec09a81f315b224e404c8095074e10ac35480ed0f2a252a354c65d0d52075249cc139027604d449c494b807600fc55b8e9115810efe1df83a68d4b08c4352478f84623e0a3b8c143002e0c3458682fd1d1a46ec193872e8ea708b479c46d9a34211b422740eb8eae3a2474683db03fe3fdc82c402b8c6a1b6c01580eb05d91b1e1e283a523a21b64201464983aa192405846a588423e0a351c96f12f11a0600781632196054233fc1fd1fb915862b085a9887a110473045619a7a10ec69944db89b6341421d8cfe89b711046ce43d587aa37642208d0a87ab10ec21e8d0e869b13e48304325846e02f218ac30508090bee13382210d89091e351878e8437033c05f41b383aa1a9c74681b284130aac0e582d882e7005c0a1894a82e3135c4f94141864a05020a9c46d22690506104842b15d21a9418a83d3028236b41d087031d62054c256847107a9054e104842b062a0f4c0a08dad07421c0c75881710d4a136c1a68d5b0ac205440ae84c30b060e4c18283fc8283356c18a82f31b52005c0b884b704120f4c26d842b069a2b9c5758da7028205cc683844b1b72134417d8dab0e5e3ad439b86d11d1a1dc4342829105fe091c0a98151061e070410d86c885f708240b98d0715d21a942239057095905ce104842b069a369c06e804302e636e422984d1049e11c43b8868107a905ce57482f31b5205c435282090856050481685291da636c20b8c31502e236b41798da91b5e0f4c2b081730cfa1a0c3408eb11d1a1b6c35582fb1b560fdc2d442fb82820c348ae872d063e0bea2d4c31505e636a41e984db1b4e07548f383f51fea36aa0b9c5611ab636bc26d815102ba05d436341719ab636bc104831507a61a9426d842b069a369c1cb83a10e061c3475886af03aa07cc0b8854f08e215840a8815d02ea2dd401980cf080216a42b8417189b6369c104842b062a0f4c1d0870d0d5e07540eb82910e063ac476583971ab636bc352834d15ce2bac0a0867f08e21524051823f0b32155c2b388a50ac2054c0a8826902e205cc362844d0f0644bc2ce85f48ac315846ad467f8486082418a86a5069a12cc2aa82390b32159c2e183d50899158600b867e87ab136c1048d5b1e6211cc2378da90ac23b3a18ac315060e36aa18ac31506c60e946d6820908560d341ea87531db636da3a9c583235a15bc23885a98b6a11321eac9eb062a0d8c1d28dad041210ac8a08ca4862b0e946d6820908560d341818dab0ea632942d483d51b5e3b5c18683148ea70e946d683031b5608242158a0107420f6c6db875309b60d3478d8991046e36bc2c184c303a2033c0bf4a0189b6369c38686af03aa07cc06249eb9b5e26463a980cf1e811d4e04f83a501460d343a98549041211cc6d6844d0b6a15bc05f85a88ea70d342a783071b560e946d690dd1b5200bc1a68b751e820c3c6d788e30b060f6c6db46a58d4a101c1a685371b4e1d4c1d283e907d60fb42108dab0426479c86e87c11152)) (q (ReplayFast.packedGroup 6 0x167c48c867b1195167e25082370b2e12cc0f8827b08e210ac2e3804f074e167c46a80e31a2e348c1cc85a71246159c49a459f894208dc2cb84b303e209ec238842b0b8e013c1d380070cf6167c4d6c0e11029167e691859f11b2347c2b385cd119a0e646a4467b81c62a3a333c0070856040425985c710061f942d18aa71a4515fe003804f013e08dc0f8827b08560404238867b0afe200440185390fe915fe027847104f61c44259842b0b8e0e9c16782c50946038c7cd86670ec22a3c49889190826348c2d389350c0e155c68b83991246448c45f821f135a15fa547c5a31a451c4646a88d30a72232a33dc04f013e08dc0f8827b08e2001c21581010966171c1d385e30bca200c3f285a31c6d179600380e101c620522f1cd4d08763562238c04f050e11fc2388a9503e111c6238800708f6013c1d3847f086a076c22b85370a9217942f1871101fa2a3400380691e56098426d83d50ac22a3c4f6867b1f061fa233dc27501c6231c46988cb00b2104c33d8f8c951f2a3c3ee4f838fea0b8c3f64aa781d21f62547c86710da21742098f9b0cf719ec33349ed978a063468d467b8ec219ec11481650b011c46435892b122a23ec3fe8275082601647c686670e220edc17188e68c5301440298860886b18a421a847b08fe17947bc46298506013c78782d3046e2a3c0ca44358506013c314842b13da10d478c49ed839e13e455346298c5227b423e846f0ff927b61418f1902363b72314c2830a6e0414314892d08de3b7478c46298c5213ec26c81cf154d18a6141804d1e31013e4f68629009a013c1418f19839e0652314cf1908f211d426c86291ef33b740cc4f1988f211dc23a84b3000e3c6427e82831eef073c03281949e3311e423a8be51dbb001c03249ed8946006a027c04f08ea218431484b308ee13f46cd462988f2013c23a8861000e01a4251801b0686015e19f8bdc809f001c23c847500d211b423b83ab03b6128c22b83cd00360f0404c8629162a27b402780570282132c4be49ed979e09d40a08be117ba2f6c5f4833f128627b43e4816102c6103c7bc4629896613f400380690c521fb4716cbe51b370d046fc4d8f8682363a314c4b309fa001c03481db04ea38b45f2805911f61f243148d9b087a10ec4a981068c53016413a81411bf2384c4a1843d02c2058c76e840f0c5138b647f8c3980b22f925d4c5a31c592c5640184e10fd92c3e5be8bab03fe2e6257fc009000e3bca57ac0fd04fe0972577cba916de07945cc4ae989ae40ea570c2f1072212aa561c3a5211e0ea255cc2df1e112a6e21d861c951b132c8f848b3916222cc005499186d2432246ec04106d23f923a9cedf02ad1d3e46d88dd0969006e00d8f188ddb006c4c84209803608220a9c01b02a5191600d875286af006c1ab4563803645fa0c8c01b032112b600d906a8957006c80144a58036410216cc01b20590b5e00d8fe085ab006c37642d1803612b2165c01b05b104fe177813d9d321cb207fc4cf087a3982035c4cf0c39006e16a82d1059604f409f809f07560014386801b22d2129200dc06b060a0b5c16a82d11a7e1ab409f813d013a076c00d842b01fe090c0eb8b0e80d70b4416b856305aa01ac7c180050e1a04fc09e809f075612ac3a783d31571158e2b1824305aa0b441658aef20862ba22b1c2d7027a03ea254c3691eb112960358f8315fd006e00d82d5a27a0b5c09e864480370b44002801b20961c34035813d027e3e0c7bb8b148037129416b82d1027a0b5400d8049231227a400286fb0952158c03f8363151a19e49078336951b484c19b44a985a22c5433c8b0e85ab0b545618a8c894b0b5425484a5089a0b5c255865123122a3689d83ab15fe0b44546401b808a006c54d4ab9873a2bfa55acfa5160928461b384ea85af0b5c16acf8300d50b460358f83027a0b4400d8f2905ad0b465708013157101ae0358af5094a12ac1ad82d5027a0b4409f8c39008e0b5c508809f078a07c2322c03701f901ae57a8645002e005455a813d00d53fb61ee86e08c8b3fb41a0803d027a04fc3228cfe9fdb04f40358ab89fd70eac67f4fe987ba3e227f3c3630dc13f96268914c9fc705740ce8fda9f430eac8644ad38d0a1cda31cc05b0c72186a095cfa102550b2e1658ad29e2700f42658f129fbf18c43094fdd87a63e227edcfcf02ad3f561b58fd1899e48627e7ce890c2d3efe7648d9c9f6b0eac8694fa59d1a1cba7ccc01702a10b2e1658aee951b2a341cd4c39827a2a6c61c80649f132a341d04f679a7e3f8a035c01b00d50b2e7b3813f05aa02f416580bf07f2083a7c1c13d027e0f0c04f4f81801e058c7becf4502a13dde322839e9edb14540d74f6795fe04f409f809f14220eac0ed813f017a02fc0f983d31fa12a36002870c8b7f16fc25a4a1d800a2872507c3431a6527ee5078a8d015627ea507c0ad0152283a7b0c6f50c353d4e17e80050dd10b5e16884a505963d4a00dcf6105ae0b440ca8197027a01940038009008e3c2400d4f6386d20bf200dc4a508a6006a7b0cc3905a20b5c0cb918703293d4e12d91fc9e8b34fc3414707a2be1c1a539d15f14e53b4e8af8ed29567457c5594aa1a2be2a827a0d15f245d3ce68af8fd492fb457c4be4945a2be2512793d15f23fd3c6e8af91129df7457c8c94ee7a2be47aa770d15f23b5308e8af8c229daf) (ReplayFast.packedGroup 6 0x11bc2e082a904b6001c07e404f8b3e077c23783d5009e10040b084810b4610ca240c3d503be11bc2cf85e3009e1f9402887a4886b27b467c416187aa077c23785e3000e040488b8d23086a115c2cf840104ee0d4c29b85db0f02001c1ea81df08de178c080804f1a46183c0ed8141161637c46bf824b002606240b044358b66233a219c7fd00a21ec2200c47107aa200c2cf804f00a21eca027c00707aa077c23785e30202167c88b8471009e0d4c2a784a108ae10d4401891911aa24b413a80e30212345c240866308660e642d3866f124624d42b384010c0e029c147812d105d10d621a83d503be11bc2f191170fca1ff42d184810b6710f470d4481800e0f540ef846f0bc6040469144358b66001c1ea81df08de178c080859f222e0d4c29b843509f6136424088cf10260384333c43b1a2d120600385a31052037c03184808b67167c13b83530a6e115c890459f83be11bc1ea83530a6e11c421a886f0b66167a2f1c00713f916ce23883d503be11bc1a98007096646dc2e0827b055218522cfc0070b3e27f442e459f90d61f742d181850b661dfa0efc471086a013c2598f2b09fa077c430859f1196366a2cfc43508e2077c1ea804f10c212cc27e800700d23cac2bf41df896610d423884fd000e0f54034804f1e56077c40188ff00b215fe02b8be4890327b45e141619f7a05840fa8a0683bf12040ef857f07aa1fb42388007086a01a425984fd0bc6231c5f68007179e2f6c12780fb13d912062bf83d50fda115c027847106a614dc003843500d212cc27e848104ee3cac2ce8445089206143bf866b0cce167c7c646678bc62f922bfc4e1009e11c41ea8007086a01a4259844789fa3cac71641df896610d423884fd000e0f54034804f09023cac13d857f04c20974223828f05520a94153866710ce200c3fa87ed100e1f8c3ec87df162a183c13b8495026a06ec6cd8bf517e62f6460181f503bd219e333827b0afe097415382a908e2098406e83530a6e115c13a81070cc619bc3ba84f1126a20bc446918100e21eca278c4e109e11dd6481881b10fa460403887a88ccf09ec2bf825d054a0aa4164828f08e2013c1ea848104c2111c06e83530a9e12cc21a84fd0946128422b886f0fba216c438880b04f212548c280a7015e14d44348583080115fe13d84b3086a11c427e804f07aa12041a98537094616742de844904b60b242bf886f0fba21c440581850eea1e0c8e28a708aff11c402783d50902112422284b3086a13f4795857f0b3e366c3f685e38c521ea22cfc18d1ae635bc78d8cf88aff09ec238804f07aa1204224825b05920a3c2de859d06a612cc21a84fd000e01a429b84a308ae2f9458a82751f1a198c33587830efe15fc0c288fe8aff138449a882f0a62125427f85f887ab11c4027843503b612cc142847d08e6044408d83d504b6098415485c087ab12cc27e8f2b0b8e0f54467885d118e2a9c2f18d9b088230321eac3a7096613f479583d510de254c2cf43d5896613f454683a71e560f542cf857f1b362ea447d43d5874e3cac43584db1eb615821a9c471086a013c22b84b306a60a1423e84730222046c04a81f109fa0e9c1638217047208d412d85c70cce21bc43587bb10ce2174436883507aa136c2d1841504da14e43bdc16514cd199e25985c7074e3cac47e859f12a6199c2bf877b1b36195447a88fb0f9221141ea84db082a058c066495391fe24b46cd818d09b5167e5f28bed0b3e23fc496833f0ac1167e270859e91fb3cac4638aa70e2222fe6cd8c0a8ccf09a44a9857f1b3617742cfc5a311f515fe0c684e109b623ea1a9c471086a013c2518457000e12cc04f823703e20b14167826504f6167c09b83530b8e170c237806909fa15fc43788ff11aa01647c6866b0a62144c2fe888d041e06ec14988bf02822aec5ed81f5058515fe21a84b3009e027c11b81f104f611c41a985c708de167c2bf877f0cd63e3c31485e58bca1e722bfc4b3086a11c4027809f046e07c413d83530b8e11bc27e85c30b3a167c16784a3094212140c2866710ce14e4436857f0a61199e25184a109c223d429c853111fa15fe2fe859686a7167c2bf804f08e210d43338f3106a63cac1a8892d10d61ec4028895397ca2a3c5f646678b3e15fc027809f046e07c413d8435000e199c88b846f020221ac48a88cf00c61ec40288be912a62a5606f882892a72f1c1d98bc8885f037c21746678b3e11c421a800700d2199c4a98a9500b2063447f8d7b0b9a35fa54aca9517d92a9e46a84e1118d2a56547805711fd2a3e2e68be892a7199c21a8471000e01a4027886110de219c465895305c6217a4a9cbf70b9a2fea465c34310c1199e259843508e213f4027866710c2219c42f82e31bf1199e259843508e213f400380690b3e2f9402885e580b21ea22cfc57f009e027c11b81f104f611c421a800709661f743fe87f50fca11bc798806909fa1fb458a86670b3e178c22385e48ccf3cc422285e59b36302c5fa83b31805178e4f68d008b3f1fb46cd8c0d049e2fca2bfc04f013e08dc0f8827b08e2001c259842b074e12042e381010afe0d442b0859f0fea1f9455385e28b3f013c21583a7096608dc0f8827b08e2171c26c859f0bca178e2f183b31a2d167e48c88cb1f36168c4a9457f800e013c04f823703e209ec2158101096611c42e3857f0cce))) (q (q (ReplayFast.packedGroup 6 0x16ac65f41438b3e37bc0a0832311961b5c7068143189e190465f81fd0d11050e36b8e0d07a637bc6be81410082050c253917107e212ac65f8dff002e051a0a1c14100821b5c706859f119635f4027874d05a238c41c890bf05e23a240a18dfe8daf167c46583d306c637bc6be832305ee0c0436f8eb10dae313c1bd8afb094e0e4421583fd05e23e4c6ff8e3503ca3e62465cd7d0282013c0ae81651c46130c437c41f0f670e4c16846d78b3e0d8c0a083d30ea6067433dc00700f919e606982d08c83013c18383f10ac5167e1828e0d0c820d9c2cf88df0cf2416c5ca4679861e37fc179801b072a0bc2320c3051c1a35f4191864106d2010433c83d30b4a0ce41788dff002e1b8233cc3051c1a19041b4859f1c6219ae25980bf08f2031428d866384620ab4107459f9bde167c0a04641800e01fc627459f842632fc0fe88b0890b001c040447d916e0be44544323899e38c423e84cb1c560c8c0278641060a38342cf88de88fb0c8c2658e2b099e38c423e84850cc6167e253866b09bb167c6ff447d9afa132c71584dd099e38c46f781411c1a0c1c3a6837707a610741f88c4f197e01040a3432386c60c8c1828e0c86470cb418f8363064610ac2658e2b099e38c42688e391bde35f41b484dd0cf638649188679197e0f4c23e467b8cf6147c16c467b9afa137433d83ab077233fc6ff467b9afa13741d282f307a637fc50e866b8a3a48b2191c4cb1c5619ac70c867b0dae3834191832d0f65219e10787f5845a028a3d9cdef1afa239c26e82f90cf11b5e33d866b1c32132c71584cf1c62134471c86d70e9b013c38ec30506e30dc416846d7a2e224541798dff076638d42f0854f083e0c1a33dc66b1c32132c71584cf1c62013c194832f064638347c882d1060e37bc6be814107a610741f884dd028e32fa335c3a9074e10742658e2b099e38c4331c04f0c83147c16843239afa132c71584dd1bde001c9188cbf064601041978c4f1db20f4c23c807c864735f42658e2b090a137400286e10e1a1bec36e8323073e0cc41d582e305e637fa191cd7d099638ac191839921a637fc2f1c2f10696167e00d82f289bb004c00b8beb223237fa242c141099638ac6be82fd0dbe3a642428e190bc60c8c19790f3237637fc009911917d512162cf82fd0dd2132c7158d7d074e13741d58485064e00f4197899b17d623ec1aa8dfe8b3f050417e86e30dea134471c8d7d0856178c70c844b1a42010c8dd84850b3d178e17e86e51d921b8c37a86df1d32132c7158d7d073e0eac2cf8327007a43cc5f58dff06aa3caa2cfcd7d02820cc48dd8339002e13de7958dfe89bb35f41d38005090b005c1e18dfe88fb001c25980bf018a11e41188085041e285c6444479817e422c0624447871a119c04785dd0eee19021e0c931123214f445141e7800e26b4467416d8476188a0b0c02f0fa61f1c3dc84b916de047601087908237242c17c88e882130a0412e404f82c212cc027847708ea046c08e84fd000e11e403481090fda1f7458a8bd30796363a0b0c4b3009e11dc23a811b023a13f408481610c5235dc1a187a882c30424003804f08ea11e408d811d00d22f3a094c8d90a0a21da08dc04f0782046a08ec007009e11e423a827d1eed046e2598007009e11e423b846d021204042e3811b119e05846b6824f19f1013e0278129009e155408484b31af613740528111023a11f42398cf91e323cac1d384fd1ade35846b941619b1246bc682411b800e12cc08085c709b504260b0811b02121364027847b08ee079c44b8f2b033221640c6805682c3046c027816d02c2225a0b6c04f0236228c08484d909c221640e78199032e0a2413e848508da137208dc11b0212013c0f2844702da13dc2aa84dd07aa2fa227bc44702da046c0f081e50212128c22b83ab08f2006c1e683c11bfa385c00b833f15b61b5c47f91090fd913760278a12888f013c23b812988fe029208dc109009e046c0b6889702520d0c42c8bdb09c2079c451416d809e058623e8160825313640cc804f03ce073c0cb828904fa05b444987e11146001c259889f0202171c07185a31a5d046e084812902362f6c1eac4d9031a0d0c8cc411b8252046c0f3c00708fe0192094c47b0237042402781290aaa029408d847d1e56418c47f88f50a7e37b20c9c017208904a61d581090946006c26584dd1bc1042602784a3000e12cc084844708ea11dc23c846d079a006c1e0809d09ee07946f48de11bca13f40e78129087a34440808065090104a625984fd039e079c0f281410ffa24b447d853b068224ac5ed8129047e064c4278f0702be0f5227bcdfd1c2e167c71b843b11f60d0427b459f896638a427e81cf0b8e3b7424044f78ffa13ec49644478212013c25980a50236047423e847f1e32155427e8de903ca38a2084c04f09660424052811b023a11f423f8f19088e225a084c04f000e12cc23a847708f211b444b87e1090a042442c84fd00d230e2242c89f0fc2228c00384b31126171c080867a821312cc13e85e30b820aa4084448184fa0652238c223019910ce112871d0a7624ea145c28b09ee10060e781968213096c06e810887ab0a3c3a6435384fa0402084c04f112e228c13c84570b3a095c279848510b21dfc78c866b009a04220efd1031111058623a80a4809f0f54238835303be12cc02791b704f6) (ReplayFast.packedGroup 6 0x17e09b813b006e010c01e8ad9156e043403187970f2a017c0324639868218e27d7c0b103fa2bb229ec3db1f5e0c04864853d1f613f9626b851b0396440a7f0c011002e2d9a7dcc2a501f50bf618682fc836708040d94fad808a018a7cdcfb7209203127c1c2df1de516961a185a49eef129c1bd4f6b8df208527adcfad0c2d3d661e980c49e6b070413782c29e63087405680c8820f0384083464584f61912790c39105a13b761fa830685d3192c35582e89d83108c91345938b260f248144e47860e2b841824e2da2e20bca714c1c91e6a05fa711c36b099e0d047ac4ddb845a083c16281f09bab13442208e60805300a40ab4dc18d063e626b3c1ff1acd2a9655280a29b430b3c16981f09b1f0c3c0b18dd48da7132c19f86d29b130d9c3294d8582ca3e624c4c3c31311360e1e2908c9ac3108404f402980ea00a24edc48d13b52d6e2468b5a9abb074411782ca9957121c306813704d632aa680c1d1098227aa670c60f052a4212655c5a71e3d091e24a80770a0a47520d3ceef048e069a653c23b02fd3276157860698730a0416549df85be0b6c4ef80a484470e3c1114c0d801201fa601c015007a33fa4cbc41105c63c82029c053132d16262c482d09787163c1684a9f852a04ba4edc5590bed27462a3859688bf117c4ed89d108b2274a4edc45b08c2276a22fc46508d2117c54f46d781520874065441388261b5a5c1c135071201cc5c14b9d8732120c2e84b8389263dfa5c0c23f084e036a5b7c0451f720a240324b65884e08fc2cb4b5b8abe17da5a3c56720012c5624780af23092bbe6b88e07031a2f7a20cc42105a1088e20c82231ed50ed61da85da948f068c62849ed84f60a9c165484f8876398205bc20307c202da364d0c11b391a8e427858d0d921a8c5a4484f8f8222445338b4680c301840278b6f0f651f263c08b148b1b16348198b5a8c8739240e981288b1b1e041018b9c8b1722c40aa8880847b27b43e0406180c22e0a0fdc513035d07160ff8c9c80c31f2411f8239047a00cc2c587bf112a106444c82331122129c1c1858d00c2085c16982c70f42213c0e28f37035e01b427f85230122165458a863f0c86155c3c18655019607ec2fd85131149213e3d08899000e21cc040815500ea2cca3e4c23f0b1a04765e1811d0f8d173e6ed81751ac9162e2c68061058e1b243e48a470b16182c5b281550b9d1f2603086c90b1a148c4278aee8b9f16340308233047e0b4c16385cf0f92223c29181ae96cb08cc2e788c28d931b245bb47c991862c5436481fd0f91173e030858d0b9e291e5778b150d92213e0b28b668d932e040f28b648b9f1834030858d046608fc10b82d3058e12dc29181af1736173c44088b10f960a640de815502722ddc5c081e30d91173e306858d00c2013c119823f059a14143de8875053a14a43cf88790bde106444682730b9d1636030823d047208fc16982c71076300c2c6884f0b2a291c4248c390a4600cc0d7860b106e21542828b9b96e230345cd4c39909e2fda523c7d5109f300c11c823d10760184119823f083e00cc523458d8b1a1f544274c0d83ca2eba427c23d109216346018239107601840278233047e00b40518a4705a20e5442282f107a20e8c4274b598f3600b442487b9107a001c05e880900fe02a40398b2e948f1ee40608a47168f2d1c5a681e516b1302e12e85bd109f0c744274c03847a08fc5d5cb0f0f712e0e5b78bf696e733141ed8cc696df08e45864b0f8f36007c420406180c2164c3eac39317ed1f2605e877c8f0308040fe8b828efb1df45aa45918b222c3c3becb4702ca2d222c8c5870b2232642efc175195516460b1816f03fe36822c3cd5d02c605d46e04061847208fc16682d317561e443e583890bbe1f242c387bb032a018404e4587847e2eac3c8823d0f7208e43df82330f82284c2c3859102920c143e3802116de2dca2efc23f047a1ee411c87bf04661f0429b85df0a8e028a2efc791038a04ec10b82cd05a61f54307827308ce2f243dd8197032a136402685df0efa1e043158fbd011e0a640368f370f792f2619c80070966061c0a4805509c2019c27e8bd2975743745e44ba997562da45fd8ba916f92fee0b28b79061a2dea5b4cb6d1d822daa58acb1516d12f2650985870b22164c11e8239046608fc5e44bf7809e0b425f9c24f172d2f2605183c5060a0ff40608a6713f62d2c5e18bc79092210417c884c9787007401187a697572dcc5cc8b1483d3099c0f44ba983fe2eaa5ccce4706260c5c71d4b7396d2360c1898d8496df2dcc0ff8b64962b2ddc0b28b989617037c6484adb906e052442b4aa7907a008c4544a47907a02b442649fb880a299c52389fa94cf299c45b80a910492a3e05e830505e21f043e387c90f9a1f3c3e587b705c60be40578cd094cf02ac0568810948f3344670831716a127ee20289fb1082238c4fe8c9f02c62d4250ec7e90ff20be43f84a1784d6037c8c24a13847a08fc01949fd994e32b41ed8ca893db1ee40aa87bc935b09ac13a8271148d1d8e0a4876292a70744027842104760b4449dc523030123f609691d30bed232e2478495124d1b5e29e82250af9167e152908889bb001c13082a715e90bf67d282fc86471cbc746897d06420bf20a3c3391ba1050e2cf804f0f66050c25389c71c3213746be801702860c1c70683231d9e)) (q (ReplayFast.packedGroup 6 0x267678a85e1072a153c901823903df0b442c78585133a180429081ef0595267690b8532933311bc22743b59e2a13541ca83b5080e265e168804f096925de23782d0876b3c5426a85e1072a153c29b859d12ee11bc168841f076925fe91a853292ef480c0f784d50bc2153c11c85370b3a18e48d082a9059614843058567076b12d4488892310d209dc23183b492cf008c4b2c5cf173e05945bc44cd86da13344b1cfa50601138e27191ac92bf0d9c74d900e92bb4844839434d872a0d324adc04500f9256601e8957868237424aac583239e15cc2ff820c8e8f0434794468b86da42fc0d1868b0e8e141a177c6371d3201741778105233525463c4871507cd253e17c807318e9105620a90051f2923b63f584fb11d9014e2a48b0d00a51e4e01080230f2511fe09d872680a7014c16d82d108fe0b7c4a785490149253e2a3847707a1251e102847080a7014c2a4c2870a91014e0298941809e2c34168493d8c1a13ba3b1c8a51132203c12388728e372b6c0a4880b10e22194123c29f048d1bfe0638b0f16b11ade0e881808bd30e1c306849109d111c62e78b69062e0c3c6ca4415882a11c22e7cb6b1b1a05bc6af452f96462cac0b28b248a1b183478f450b884e08fc2cc44ef871611844cb44e988c2104439086ff0e7511ee23d893d12bd11ee010801d12fd117e01a8a75144e25dc53689ef12aa00840548b5116aa0c345a7438d82c605945c6427183463042102c1a70b9e2dfa0d3c16302ca2e9a0bccd731d1e35ea029c179059e0b4c029859b09422c0c2f7405380a61784779852e82f3014c779853280a7014c5818535059e17a2029c17909de155c29b854713d6340425a82c903720b3c0e781cb09d211ec29782b322ca13fc285850d128e183402981a7148629244d38a2114b60a8409b827104423cf20d3c45f0aae081412e81a70719081622f89d3150228d45328962834f069c102438d94f228ac4df8a6512b1069e30682970b4e17ec3c387830d7a1adc4ce81a71365081651989cf14fe2a4411082971955014e22f855704ba014c102831d0e36256c53d89c1071a28b238dc31d090e183414b85a71dde1e1c3c186bd0d6e25940d389b48d6f09a40718254840b1adc1028297054229ba102c60d0bf61e1c1028eeb138a3e5c4ae46b792ce275c5428a39071b01543b142058f1618ac3c18385071a069c4d0894f040a28a21c6c385136e255c535820580b201d404741a782922b7c17d40538c1a155c02989a914b229345128a63026e0a5c24890ab05f5014e2ab848700a615ac102895114a6293c50f8a4100ea0a740aa81a6840b121c14b8eef0f121adc18e8a4b14462914528822102aa074c1024053890e183402982970b4e250477787870e36110c18e8a610732297a029ca5712a2269452a8409071a26b40294941890e169c07189a31332250409d8af292cb268418e899e928f117c4a38a3713aa25945414947928e28ec54389d9063a278c3b18a3c92cb259452e8a658442052454e4a3b94d20c7453249d993b228ec3b1c2210ec52a1e544831d150d13be5828599094212d427485350a5e0b3c26b84ee960b0b4c29a8b0389d212d2579c60d052e443417d4aed80460332277c4d30bd911ee23d84ef0bd9152611c854903e12b9e15185f695a3129c1ff4ac1a2ba3da47fa4aa9807a3982518ce8d201d26f61ca82d08b2b3fbc198457b896e15ec0b28595030628c2381cb8916ce05045c6818302ca0c34420464985be134a31cc4d51379150e3738ed6877b0b4c80081d1098503d61de82d0816b172c76486ab09ae17f40b885c30856090c7b2839e816702cc0138648816702cc2a18af2816702d40138af9028a2bf41fb8ad107ea2c241e98139026a03d455480b30c961a34573820302b218d60ae803081eb009c57c814515fa0fdc56883d30e06009c57c814515fa0fdc00c83e900be01045608563007a445455b405f804e0c1457c402780be150c5798027016b005c56f40279606009c31a8ac0804f009c5548ae70c722adc01780b5028a2bf416f813b1d221e8c57681fd01e92c0e0138aa915ce18e455b836306d22b047518fe30061009e2a18af3027204ec008830f004d1c0e09c81351f5d1b7e06780bc8c73150c5798015026e04ec31c4635827604d47ad40279fbe009a2a1c145205e2bf20a2c139028a2b447d881350dbe2be40598f1d0e0a192c3728b0507420ca46ce4145827204ec0a28adf0a86003c55480cf0f21150e31a8af31f622b9c5768adf21ba0bcc58383ab03ca0e743818eb10e4a05442a1815d02ca15e42618b02828b18d457982db00163ec40a280371f621b7c57c863515e60b6c7aa8ff1158124e609b813512713fc61b48ef7827604d403c8ef706012a6e2688a9a9f6318d4579813902762b9c56f8fb11552003c0b180250c6619f486e8b0702a207945764fb18dbe2be41ee8ad107a63ec256cc42505a1051656c804302891e5e23a82d08dbf18d47238af2828b04dc09a843d028a3bb2354c4d106d22a6a31acae70d522aa4008813902762b7c0b180250c6618c436a86170dbe18d457c830f184e0c8487946358f2e2b4431a81b5161118d63548aa9002204e409d8adf02c6009431a868f02b207fc57646a98f2e1aa27d8c0b51ee51e5e3cb8ade9f5f185c78e80b28f2f005c09c813515ce017c30b8f1d1f5d) (q (ReplayFast.packedGroup 6 0x37407c8069069e0c2c1ec8639901620bc27987d88b7f14dc18382f1096613f400382cf04fe0604034834f06160f6410d8947101107be0f3830705e212cc2b780610b8617042bb82a508be13f410680bf084e029c2ab804f000e16742df83d108960b6410d80970132096c03482cf04ca06bc0bf81ef07261d8c5cd8dfb061e39fc1a38bde8b7f15bc2bb80610966170c152820d017e109c2cd85c1074a16fa2f4c25b01f202922dfc04f086e149629682d0886f013c16b844e83cf0bc4259856f00c2170c2e08577054a117c27e820d017e109c2ab804f000e16742df81e70b0614941658f3b0c8a099403484370a460c2c0f782d907160b8c1a783d11042196c48e45bf85e215bc03084b30b8617042bb82a5041a02fc21383110b361494322852305b23cec213804f07a20292234c37505a10c462b780610966170c2e08577054a117c10680bf014e155c8e7831088bf2b9413e80f91e3206447bc43118a6e0c1c17884b30b86167478a845f119611ec234840b124621a42708e570622398a23dc90311fe0a8c53887870f1a1ddc33b8185025a1fb406e847184fe096a234c3d908c2119c1a780971231117e178880b105e2094419881b09c2102c2468b130fd5079e2b7857700c212cc2e182a5041a02fc213859b0a6e0c1c2ab80070b3a079c16581811e761914132827d1e2a01a40f7834f06160f6440587d9105e2bbc02c84e1061a30121ecc38b026a232c32d8871126a13843f5430b860e0c2c2058aef10d10d3e2338469100507be40d8903108a225c430813511960a8c11081c10a19079e2b7857700c212cc2e182a5041a02fc213804f0a4e0b42071c1e701c62a52085c471021605d40b18dc8821720145cf40358a6e167426c85e1240613542a7823903de0a0c01a84f9039e0b2c14787f7103a0aa432285bf072612d40ca8f2b009e01343f982d109fe1474213841f0b0a0f640c08033060e042c454884111c61f1c0568590821718e42f48787069e212c22f8911116a1f3423d810a8c732154461811d175117a62fc8a71091a20921a7c7770dfa0d3c39d88fe8b7f480c0f781cf0bc2153c11c803505060b2c40e86450bc2135490181ef0506153c11c81cf05961fc42df8035103a0aa427c84d903021f6c25a85e9032916fe90181ef050617842a78239039e0b2c01a881d055218e427c84d9098216fc0ca87db0bd32114424884b1082215402685e8903b13542f085c30bfe180440c858f0a52265a40cc533094e16623fbc2af054e170a3f8c15d0bc2153c90181ef050613e43f880071e320c140188065012a047405e87f7083e100c05e800703de13e479585e1235a1df45c68805129622a405487c6900b2fec5b447f7817a05740188999151d1fc601a8f088fdf30f40b18c2e8fb704d409d89488f270a9410744fb96662cf40b28b3089df2ccc5bf836d16f5128e1e98a67015e1f0222bc8070fbe091c3f8434f88c6175a01ad20303de0a0c2f0854f04720b7c402803508ae0d3c1e984a305922b92251c2390596191415486390aee1664250844e88af13542e385c3089e128425185990bfa0ed60e78532869f00d42f092030a9e07bc40282df05ba0a0c26c85370b3a096c78282c90552065402683b51e460d3c04f899f0aee142a1dac2df05ba1e4c3ed8135083e0ffc05e809511da0ed448d89371202183424a84ee876b13ec3fb83b50fdd00d62f092030a9e08e40f782df05ba0a0c26c85370b3a46b42c784f9039e1304165819508ae0aa432282a7006a0ff43ed40358f260f4c06280348f27208c418881d10320ed620882e3076900d601a887b108623c4455855f02aa02bc6564035891e04d401a891b126e24f448040358816123c09a804d09f61fac43f87ef108e22bc04a879302aa02bc01a8b488fd7183c1c584670d9a1ddc2eb47db904e23e4492891311ca24a409a84950fd5115e90181ef0506073c2f0854f0472065402682cb051e14a428e84f90b1e46b416f82dd09aa136429b859d0b8e170c81f917907fa1fcc22b847311da1f6c41388f9124a244c483813509261fae30784ee8fb723b420588c10fb604d43f548c189f6235c460883104d6037c58a48058bc2153c901823903de0a0c3fd46259f7a18923fdc4d50bc2073c16b82cb0b8e170c30085ff08921fcc25385290b311fce5e185328fd71fdc40287fb0fd61fcc30784630bae122c1c390b883df17842a78f15072a07bc16e82df133e25dc4b749a3854a08324bbc395018a02fc21389a312ee18e24d1c2ad0ad2425428e860a933f107c4bb86390ace0ff24bfc41f07fd25be78a84d50bc20e542a7896f235a14742c78977238125be2f0854f240608e435b803103de0b7c16d8f150bc20e542a78b8112de11bc1ad8747089d25be0f78f150bc20e542a79203047218e48d0827b05520b2c04f852112de04344bf499d87be080c45b499994ce1bfc08e8b4a876b118c1db8f5f0bad07be78a81ef0c7211bc2f084d50b860ed41cb83951332153a0f7cf150bc20e542a792030472267423781ee933b3c5426a83950472468413d82a9059614848e08585132d0ed678a84d50bc20e542a79203047212d402783b50c724684154827b05961484168858523810ed626a84b5009e0ed41e983a51e2a17841ca854f133a170c4ccc99f133126861f08e02933f03e41688427013d) (ReplayFast.packedGroup 6 0x33d2048c825081220cc306848d00a6001c2ce85bb102a0a5c048882d0ab2276c3c387890f1a3bac38787610caa104c40781e7017e1edc1098a67045603220f3c287009e08dc04a81f10fb214dc2f0813704d611943938f8d076e0e0c026834505c20d8440d40919066001c2dd8815052e1834412805300c2152440782670122157c4088213041e02fc16282c916ca14dc2f08197101602cc067814100c205fc404814902cf059c5b340918a92203c00385bb102a0eac1d2882500a60244062881103a6333472683dd060e392a048c59d1066209424680070b76205414b85f70f1a15244078061081218340298213041e029c23c80bf058a0b244068b65084e178404881970cd6207c185850506222022048c04f1e420b4440d838308c211fc3cc408b812e02fa029c56f0aee018402982ab041a02fc21387d50115014e045856f00c215dc0278053058a083405f84270f65014e0458007060e15bc0f3805300fa0242104c5491281014e027839300a6160c28e85ee81230e04045c56f03ce152403085770aae013c00384b30b3a022c2e48281054a096c10680dd014e02fc21382d1041202140488763026a232c1a7890f111e0a7c03b812d0cee115c42a8221051621c438d8abf1e69115e1528d5c81230a941658829104a120c22f881f10660e0c0dc80070966146c042880d054214142fb878b0c561e6403a87ef0121091e0b18c3c81170c0c2b781e70a9215dc2ab8007096616742dd8247051e0b14164820b0556146c042808b102a2094419881f101e20342468505061620240de8af3004e2c6a185c0610615022e030808b061713040c0408b919604d4259851b0a920c2c49388d9121e229442a888f04ce08840de8077158a0bec161866f0c8e2a7c09880dd01be02ac40387d723622e04026801901161ed2185c1350c1a2b9c3c1830b086e21cc41b849d03820a2c42b443780ee1414625430b919222644248881037a0bea123c1e70b7615bc2a480610aee155c2ce820d014e0c2c21b81351196125c24d860d05462b9c3c687830cee04c40368fe50362115c3b1828d059606e424e824711920bec424449d90ee0bec41b449b8aae001c48788a5100e2154146828b0412223c042871b00ee30aa24bc43703ce15bc2bb859d0936125c403449b919615dc030820d014e155c1518ae70f1a19dc098806d1e7e115c24bc28d1ab910de2b781e70a9201842bb8557000e167440a882510661f644078297091a0a342fb82cb0f0610dc22fcd5d101110de0dc860d052e0bec09d8798861715dc2b78061041a029c0f385bb0aae167418543e7893a4612185c30b124e20cc46c890f11de123c14a80df05f2102c09683e70e2a19ca185c30b092e10dc462845f102d125e41288cd08bf037c1a74437800e102c21b8815103e0a5c17c89510bed10de205834f15ce037c3c488c90e2a0be41f341e78ade01842bb8557009e12cc2ce85c30b820a9410680a7017e109c0f38f21086e11c4185849708be23ac491882f121a102c17c895115cd125e3ec87f9061628743f48ae708162542238c0f908e10c2e24b830a88bf10dc02784b30ade15dc03085c3054a083405f842703ce3c842ab859d08d6117c185c49b091a124418588e288bf15bc25985c30aee0a94030820d017e109c0f3804f1e4211ac13c8137086e183405385570b3a117c1a782a315ce1e1c3c687770cee1774098806d1fca037412d82cf09b2407222fc825103e0f6440b4437809e12cc2e0856f0aee01842e182a5041a02fc21381e71e42029c2ab8927106624d4487848f026a183c21b825b04fe201c23588ef07b3102c17c838707b110de307804f1e42243c07c82d1100e23bc1c1846b08160be41ecd1ed0d95079e2bb856f00c212cc2e182a5041a029c2e085570b3a117c0f382cf04b6037407c83d90c720d3c438880709e624d21ecc81b12060d3e46582a311f9079e259856f00c2170c2e081e7086d07be278887c83cf15dc25985c3054a079c27f81af0c8a15bc0308f3b0b82117c10680bf084e167416c81ef21c2166a185c905103e16fc48741ef814e01842ab8583043605fc1838383000e13fc03e83810ec60c2c1a784f103de0f642828905103e16fe205865a87b32154438893517921ed2185c81b120621f412388f283df13fc003807d07021d8c27883d9143230aa0f3c4b30ade01842e185c10aee0a9422f84fd041a02fc21380a70aae001c0f381ef0616112c16c825b060e0b3c13d827f00d243842cd902f043605fc29181af000e01f4278838107b21382278c83710e6215c3cf8bc911190f661ec807100ea207a270cc8117760d1c63243d98f321ed412388de861715bc25985c30aee0a94030820d0b82117c0f381ef09fa02fc003830b09c214dc8e783d904b60b3c29a839300fe3f92270c061084e013c2cd852305a111ee17883d086170bc418543118e3635e2185c56f0966170c2bb82a500c2170422f81e703de0c2c29b831104b60f6606e80f910be23ac27887e8862312cc27e800704fe01a442f88eb0fd201642708c08861715bc25985c30aee0a94030820d0b8202fc213804f07a20c2c13d827f01490c2e03081f10bd107be259874e83cf15bc2bb80610966170c152820d014e17042ab859d03ce07bc29b91cf06220c2c40d88cb08f50c2e29b84b308be13f400385bf04b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d40f381d504a603ec58587f883ab248c2bc81d51139079e10988b7119a209400381d3113a094c07d87f901be079a129c2851ede07c20fdc213116e23344128007123e040c07280e903cf32340ff8c9682cf209404888cd052a04d402982c705a6085c030892102ce1f3c0f3889d045a08d4533884d03f6094c134826d10d20a2c49141fb837a07ec4434253883618448c141e782ce1f3c03089210c220b4c16388250122233414a805304ce079c109822f0aae17f442681af110e06f42ea84b911c5079e0ed81670f9e01844908091119a014c45b8a670ae6074c07285b5124607562a8916282cf01844908091119a014c1188237116e15cc44e81d301ca16d449185510a76332c0a5cdc30406394a072c8cd104a001c48f810301d234b464882031a110386003827b012a1852048c091104a014c15485bd123e03842db892308ba16740a080e5029624840b388b7042208341178645042e08c4426889d0aa21f3c1398d7b08361dea0b3c14103e607f410185731bdd052e0a0800700c2083445b8a6703fa1f3c6888ded01fa025404b855481cb0504048882500a60aa42de891f01c216dc491804f0a6e039445b8a6703fa080c3e78d111bde095c2b98061084e0afc29282ca81cb084c10885690c8a248429d889c8123209402982a90b7a247c07084890b6e248c22e83a90486001c2ce8cb5195e326c64780fd01ca14dc04840e5924632f407288b7042615a47b840e5997a326c657814103e60a6c0ff812d197e429c33885730b061ddc2bc8cb70bae059474587230975038606e80e104b609fc3fc409183ca3ab444e86ad152e3b2c030839d0a722482029c09101ca249c151830b04a6232c09a8053096616740a081ff116e084c0538479017e221c1188793041e170c2e488cd059210ac1838167113a099c0a585971ae2037c3fc821b012e05fc1d2884d1ae606f457985051db5059e1188793119a084c0538ddb012a15343fc891108ca285a0a5c05301ca094c185814103fe22dc10980bf0462083c16484b30f26170c23c88870122249c15188cb0b3a0a2c0f340e58616094c04888cb00a612cc2ce814103fe126c1098479017e08c43c9820f0b86172414782c505920c1c17d845f16ca152429b85e1032e059c24e80e510e6151c56d40e5814e079c449885904d2165c07281d50d56086c0bf883b0296187a0f3c0a7028204d40f381e110ba165c0728501106a151e10d817e8a0306f4579814d0a023a720f3c1dd0c1a04d413781bb03ce1b140d1921e893b35c41ed8d7282cf050409a8871114a09bc10d817f10aa0524571816688bf02fc18380a70282232c02785470afa025422f82670b2e03748d88097009a154c2f784d90b3e0a2c24e81bb031e1a643c1866f026245dc0d18a710f69167e44785591115165e09686c104a915f62a3800701f613c406f88070ab220022a3c8d90ab2234a278cd1507b6345a17dd0e100a6126c1098479061613c42ac888f017e08c43c988d90c220e9425985c31402274410782c9051e024409a859d1bb6086c22f817f012e099c42a82fb100d13c602983a50936084c05f823109661e4c2e18a0113a2083c164828f08f20c2c04881350b3a234c499888b0c1a43846ed821b08be05fc04b826710a2200417dc1bd05f6037c35d449b8616014c062848d08fe018427884230b2e0c1c27990e1093513ce1ed83df196513c61d2849b07b60f7c1838cb2893732d41f083071c05125e1ef89a088bf22942ac88a084a7014c185825308be125c06280bf0462083c3c982c9093605046b6821b02fe2e140b188550ab2214224ec8710ab221b224dc4b30b860f6c21389d1074a379224bc3db07c2084c663848d074a11fc211806121c2165a246c5590aba230a23fc9330abe22f2129c25308bf0c1c6f14457998a080c6de43b78a6e151c2a58097124622743fc821904e61acc0c24253924e0c2c048805304a616ac10988b70ab6248421387cf015232ba1a2d0751869094e129805308f232bc029825308f2084c45b830b04060502129c253187e024444380710f59094e1a2806d0122249c151830b1196014c259859d0086460433886770d7a1e342fc84ff0cf611e410988b70ab624840e581af054e1fdc466854904a6099c44e4345868a001c1db8fe701090ede185805308f2084c45b8141040632ba1a2c30b00a6013c1a282d086c308d454b4345800e0d141a7c36300fd0d1600388e3120a0c041c886e905e223dc03e862705ca067423c8cc3201a36ea188cd3f216d0c2e0298142852f0b641d441e783ba0784286409180a620cc04881e7104a084c408855f197e0a060fe814083cf209410988110abe37ba048c091104220cc412848d00a612cc2ce80a708f2031405f880d03e608c421282a10f26170c2e489d1085620b42ac840d13b61e243b0871507ca37bc1cf870d0d5e0754112857d03ca35f2048c833104a014c25983ab074a079c04885c910520e6414082131ff21e4a140c825018a20442af8e4d1bae07f467441e79066209402984b30b3a170c41781e700c21e4c0628811053a157c5ad87870f121ddc32a82810a6e14fc54b880e85031e4c408882f08120eac1408555030a1f6404a8f310f6d079e41783ab104a153c41685390ab2079c140859f01890a067298ddf042633d40fe881083cf02fc3db821314ce) (ReplayFast.packedGroup 6 0x41c33d82af01c20dd403f41078116049c0298107055e06c40d691330a3207246518cad183e130c677816510122124039879a820f022c0938cbf0116014c2ff85fd0ae608341178231098600cc0d08837028209c465d40e18c1606bc10885728117049c07283070706024402984b30b3a029c06280bf055a08c410785fd0ad2022c1d4811b0b8e04b4070860f020e20a4495889f026a123c2069125044a14ec3b387790e4e1ff423180971229041e1c1845d05620aec09a845d0906183c24f871f173a19b43b0839d224a226c04b87e104f2041a1cec45d122e22841398097020e2002158c82d101e103413991250a761d7a08dc5b70726046a135c0210a5d046e1ca800702060e0c1db80850516019c08d88291212239c3d888fb10d60be40398055176d046e00380850562046c416881b102e207c3cc861108b604ec1ec411b857609ac30888d3023603a456e426b826a09ac46488f301d20a5422d90d684d709ac18e887c8577103420588e884d704d414f80771efe10b44fa412d894e0e0c25985c7125a24c40708611081a15441ca882f026a013c47f845b173a11ec48c408b80a6031415680bf0462083c2b4812701ca024402780070b3a16d42de808b04d60e54096810501f6113a096c39d018a02fc1188383025a20bc48c8803126223fc09a848f08c2094c308871f11461d84209412d873a04b41c982b0825b031405f8231014e0e0c027812d01ba113a096c54f000e12cc09682531e1e03ec27e8069086a1f72096c379025a04d415d882d1042203c89285390ebd0e762068409122d0ac6247848b103d04b63078379093e1c7c393862f0ec21dfc096882d224a203a096c12d05620a5438885da86f3118c23388f484d7013c003844f012e03ea045c0530b7a16d406282ad017e08c41078569014e049c0728091072e44a4135837901161f64401848f10020f94385875d224a02643f04379881a025c400426b814e0e0c1bc826b073a123c06f8295025a19cc38a83e707c90e7609b8383105a20bc308840d08d617442458393103d0de609b881311a623542478611081a11ac2e8412780a6155c09380c50cc602fa093c557060e02440298213024e0e5c83b83a9074a16f41bc825707c2025c1ce84571a4e204445380df0fc50e761008811114e1f8c06f8d1486f3155c1bc814103fe32ba1bcc213000e204445383791162425c43a87a300fa01c4608437990220a541bc82fb18210de6408848f00da04c4454867308160be438a83e2824f155c10983070122094409384f319690bee03987a2824f0c1c1bc809081cb024402980e5018a049c1838bf7084e28042b98251051e0bec1bcc99d13410bee500825103f622a421282f3084e0bec66f8cd3061e03645a942fb916a0f6c1cc8cd111760ecc2da854f19c50a3e2138573060e32fc7068a0107ba3862128c9fd04a2374c1ee8dd684a30f7c1f08dcc83f707fc1018b72824f0c1c072825105f6024412b80c5024e0a3c093825101ca0bec0488257018a07ec1ce805301ca024412b80c5198a046c2888378824f03943e0839d117a08ac048840f1022123c4548251098607440ae805305f612dc12b80c5091222c484b851110ea182c1bf829f058e01b40bf81310032049c339448984560be41c38cc5193e1d240f28a07001e18b222fcce903fe331a1dbc007076d0e76128804f073a0b421dbc07f03610e76030830b8846163c55242fb809e16242b9425181220394027825100c20bec16885851d822a9217dc06104ae03145578599060e108c4fe82f3005e060c0d082fb10822e645a642fb8306068441e87b9108216340ff89fb061e3372128c09101ca095c062857304a200bc0c1883d10a20a3e2ae8cbe84a303940488257018a057401981a18efa09440d042578946299c3db40e580a603941698061045e08c405f82130bfa130c299425182c6177a0fbc80d01561ef20d0c77d193205bc65040e580a60ab4027820d0b560b42048c0530122031415680bf0462083c2b480e503ee130c0d0817e83ef05040c1884d03cf0e345b3816f1ae907560ea816f02ea30a20eacc2d02c630ea0d0c2cf1ab9059e0e581ae829707540a040e58436024641280530b3a0244466816701ca17fc2fe820d116e15cc0a580a90f9e2e041408141104a0a5409a800703ee06840dc807d110e07566b58c3e834337ac5788f07035e0994443825103423ffa0dcc1c90061052e65780e502ce014c2ff820d0ae622dc04888cd104a16740e9889d0a92248c0dc80df02821fe40fa814a837303940b380530bfe08342b98091119a22dc0e9889d0a92248c41280070b3a050464781f501f6052e09a828503e20b2c04d8537037224442318ce081cb0244029859d042622dc0a5892101ca16d40ea81e703f705040ff8cbe83cf1674048814b1242014c07285b5195e0756466892304da084c45b882501521f3c5b2853703aa0edc488855508c602542ed87f90efe037c88241d584260a0445b40e5842622dc4668825000e247c08180e503ce07ea0a5c213116e059c04888cd104a014c00381d5029616d448f810301ca079e0748d0c829715e410988b7119a248c0f3889d0aa2074c29d814a83cf248c4128213116e02a43e78579119a001c04c82531222153c07d87f90a72037c6868d2a83ab15e40b38091119a2094029800703f6)) (q (ReplayFast.packedGroup 6 0x11a6210802e8233014c028804f10de014426191390231106616881c3883a13ca08cc007011f01f41c9837c80a30edc0b38007010a046406e80e108d2215c406888110ea1e7c09a829b09260e240e1812f0cea19bc315808f00a21f7c20c84a310e609bc10c86c515962b1c0f28abe88d3038408c81670b3a11c41218007010a30ac2348c4c88e3001c0428c2b06b6052c06e80fb091211c425180bd05023042238c8931132203c238885889470a1419d44899022216c45888a708e3124c134913e88d3001c042814b13ca199220cc0bd101a21d43de80a918210d6e3f3814a823303840038085187e0464003808518960d6c20c880d10ea074c4398141184207f406f8c110fbe025405e4419989a30ac0f289e5028230ac368872d02aa07f47588c1102a202f400789c286b721dc4648503189a1994615411982ce04641ad4059800e01a4042805886b7001c042835b00d20166070805917650d6e027800704fe10621a6c007010a01a4070805909110466029804f072a0b4420e842106b604641a6825a823309ec08c4467883e10842b880bd0629111e0708c4a886733cc6aa8e6f00063a1220cc0670241105640888b100ee21d2200c04f08310ed620f82d0871b39240a5888084db0b440e7c41d1ac1059e029826d094e107420f8421005e059c24e83b482cf001c0b3819d00fa014c1368421005e100408e81cf0517038459a41cf80a609b420f8421005e1004261841d094e128c00384b30516073c29a85110a9e13e42e085c300ca11c41a6c2c71549059e029826d084200bc20f841d094e001c1a681670802130c08e843316f9059e0178167098604741c68b7c82cf00bc0b3434d80a60d341364167839a3d3c7e082c7051614c40b3888d09b21e7c43c88850f7a21cc00f8414871b130c1c681c70a6510ce1c6851500fe12cc099828b0fed0e3643c888b097220da1a6c421005e129c255841f080e0d34200838d098604741b18b87060a1c0a1a6c02f088e07340c18f4f1f8212dc163828b069a14c40b3888d09b221f4439888b08ce10ca223c02f098604745c38703039e45b21c6c421005e107c20084c3023a111c1c68b66888f212428a88368803060c7a7851d059a1002136c28b04d90a2608e8b8c84e711a403f426d8946013402780070b3a0b441ca8aad0726019403f8289032e136428f8529036209cc16381270a5e00c40b788451092302c404879b106e214c422883f037e01c4136844684e7128c003804f05a20e5403282890a8e0e4c03f8aad032e147c0d8852909b201342ce8253030200c40b788090f3620dc4298845107606fc0388273088d05be003807f036205bc25d854983aa2cd22a3c04f05a2128c0038395155a065c294851f0966014c03088190b36159c01a87fb22161702297c4b30b8211c42e145259376014a280c3ef05a10d6e255835a89470a2c0e78f19090225a414184b30b8e001c07d84a300a50386070881f0f5601c444044fd85a21bb4279c4211549130640987a500e221da25dc0e1040a2202251d10b0149091e1238b40893f075459e449d891a028a24dc03101b512364c2869689132ec45da81ff17791216003828b09ea019a23fc053009e00d478a841d137911ee0fe81ff1f09118e45e84b91151117602a805704e1116e1b9830488af271c1684435805e188a209c423081d0a3e45888750a0a230a057c42702da130c1478921116e238c4268591097202bc6ee413b827604e43c8440f8b0a2a92206c3c9006908160d18140823b04745d541a7913a22440fd8250830b072c0c2416f840a069c6b2816f1b3d0f9e16781ae85770b148ba40598576016443043e5851a02721f1c3e308fe24821f1c48d124e156c45b43d9823a069c1b38b7b174605945b641a796e2069c5bf439d86960bc202cc2bb00b21f7218ccc6306822ee215dc2bb00a2179215dc79500aa1fb2158c7a303a61e92138cbd917a6058c59640598c5201643ce41f788160c620c2c007072602041ca82f109660c1c55681cf0a56074429681f700620614158885f0e9e237c138887885630084381810a830b213441a8849030a2102138c05500ea015c5dc41f78f5a1e743d587a7030b0be457741278476046e0178182820f12e46ee40e586ea1212057c1fd1b0e059472740919c960f74726408b830a11ac88340538122049c04580af00a6084c65f8257020e2e02070c1f7101a01d43cc405381ca0c1c04580af00a617f42b4811b01c107de03b80730f3d03861c983b7020e2e040708161023a2d245a88b5706ce162a0b0c6ff0f71038603080e0820f0184083411b80a602bc2b480610116024412b8b81020f00c4070c4c10d6d02be04580e5060e0244029810701c202bc2ff85fd0ae606c4106822f046207dc019811b015620241c9881f023a1e6440b82f900ea2cea08dc03309861ee41c983950f960bc408e81610f8e0be45fd8ba2815f0384083808b024e039418384a70122014c1098257023608ec06d801904e202bc45487a30726253c4584271857620444168817043e0e0c1c986b7103e12dc17c8764823700c4109811b0986129c06d82c705a60b3411b8f370c1604b4057889104e2216c0a48d7c84e3147c0cb412d902220343e481551ad205d46ee40e18116049c029867b055e03848998142823720f40578808820f022c0728053000e) (ReplayFast.packedGroup 6 0x2bbc09681c31b3609c41b48848838723cc40d80730f5104b6577812d03850726405886500e61e720e1caef00ae0da447941c1809e26f2096c4cb0b49046e02787b3025a046c02a805102ce013c00382d108fe00c41ca807f05e206c409c412d809e26f4003812d009e09ca0d7c2a70e5104b602881671e2a04b20d0c83510be127c0ea88048273001c033883710ae21f422e879e8237013c1688007033a04e4042811b00a2059c23f8395025b001c033812c8273046c0ce804f05a20e440b3800700ce19ec028847f025b30ac62483d51765046e0ce804f05a20e4c07041078e062e1a064cfbf0741023e02c84a3040a12e45f3405998560164047806f10c20d0c18c406f831a312202ccc8107aa2f9a02ac055033a013c168867b00a2059c23f805902ba001c1ca839305e20c140708067185601bc430831909c20f54047406f92f6207c47987ab00de138202ac16701920164028847f0cf6203402a835f11020384182897a80ab1e7c42b815d000e019c43e805517ce0bc4037c05500ae2ee45e98bd917ea01bc85f80171f9d032602c805100a6013c00384b30362072427981af058e1fdc0c085e105a2116c017807f23c23b8a02cc04f05a2148c09386b680a3041c06481a100b2014408d813902590686162844a8237014c210805900a2013c0d085ef0a3a046a0d0c0530842107406480590966170c1b080a2819301640288053009e18042fe81a105a608ec11a80c88343014c028805903860682068c0d1078214e445041a1809e0b44293893a819303248a482d08273013c00384b305a209cc27e82a71e5d041e02c810706c2027402c805112a6014a083c053020e073c096c05900a2013c168835b059e0b3449d410780b20144029804f0c0217f413685270193129c906893b047602f43a6840280b301440b38053009e12cc02c8471019207c454b8265050a0a1c2e385c30bfa2d1c083842101320b440968139102104b609681398a22144c1ca834c825b04d442d88bd107a229c3f188b503821844114829508ca10ba083c0bd22562a92064c05908e2014410b8061046e27dc05e8033025a261409c80c9107a118c3e08aa71719032609a81670536041c420883510a21ee420b86110152032432c81a1058609dc13488530b6e20fa0d0c1bb0a2620da083c1a10f9202a42c387d30f8e08040fe8106827308dc05e8809102208dc3db8985102e068401187c8825b016411b803308e202f4028806113ee085c27f859d025a126409c8809105a20cc40887b70ab60a742fa87890caa2bb440b4139846e125442a88c30fae02a44c28590825b01640278053046e00cc23880bd00a201844fb8217058e368427f84b30b3a04b40f7813900da06b428d8393095604744c282d10a6a10740e7852f090a13d484880dd0eea050411e858d107a22a445a82e312cd04e62ce805109fe0164238821700c208dc09681ef009e00cc05e82cd058e059c259824101ba096c1ad906905a21474203813910aa230c3eb80a9034104e609a82a314e204c43c48655027202a455380cc82731ee43dd87c3038209a4286412d80b2013c0298237006611c405e805100c227dc10b84ff02ce16744058809105a20cc40887b70382156c14e813908361434777827704d209d43c4882f10261f6432a903d0b76026c064851d074e0f94096424183de04bc8c0829b118507be33986770caa1e34538893311861f5c054841b0191034629f83c080b3034402c82d300a6013c20c40d180b2149c028405984820344166805308420144162804f05a200c43a6834b0a460afc4fb83fd09f2029c0b3800709660e541c98273035a146c0708059074616d40f78549107a210440488511092214c3cd8299082e18441bc8b8280b30e9c04b805881a3014c1208421009e034416582d100a21804259835b054e13f61c9851a81a30d2c12080d109f90d6e028804f09660d6c2e144fd80a2014c210874d09f201844fb840284830d2c02980bd04822a9420e84f980a2014c027874d05a2100c29185fd22a1112e146852e8483018412043e58a2a0c521a5c05100a6013c259834b058e180415582a50b86146c1c984fc8697014c1f286a50696028a1f2c0331fe645521a5c053083a013c3c7809d06960f441d183e5041e0b4402982b90f1e0e4c028820b0986013c003811d04e62e1c79b80e1167a2cc45998b4316762d14186857a87cb0144027817105a20a341adc51f0bdd0d2e02980510416013c81782f106b615b4297828d0bde0d2c255435b87fa014a105c74d07de0fc41094121913214144394051809e048402884710a4a0b42090c12105a60b1c0d78051046208bc2388053057200cc261867b07260474070816f166220ec1ad88368243014c028916f08e2013c09082c9059e084410780bb07e60b4429585ef09f104860288053009e12cc1f282cb054a170c2e485ef09fa048482b820a824311c40b38053009e001c1d1844b014a28bc090420b894e2b4410583fc8a07125409843e580a211c402982c5041a02ec1f28051058a014c10680bb08e213e6297809c88e3014c2598da1045a376c32281f10ada0a1c2e1411988421eca047c205176501460288007023211c404784f3839205fc16381ae88e30144029804f072611c225ccd79031a389a251c80b00e21e72244c8570f3e015443e447185a2))) (q (q (ReplayFast.packedGroup 6 0x3a444f44158036014413091af1afe1104467431d874e006c028826103ca0c7412780970fc90c7602883c51c6d077e0f283c51a3d04a60ef801b00a20c74094824f18a20da418290f082530c740ef812900a2013c610836906d615ec21b87510e390c76027805108a62424235804f00a2114c18e890903be006c1d383a91a46014400385a70b46243c48691231f4e22cc0e98898863b24240ef80e9103d077e028804f08a6014413088c90252013c46781df08420b4418e8395118d077e0288261075211f2094c05104c212cc0ef84bb00a6146c20a88c90252026c4678e3308823472029c0530e5110560ef84bb0966105428d84368977014405f91230179105600d8051028212ec1278c51148e105225dc4bb184110561b5888083bf0144130804f000e077c3e2841508a6233a20ac00700a2098440a88c9082a21dc03b8c510882308220ac00700a2098440a8417114e02a4108c051191e110466041df83be006c0288211085613cc20a8417028207f4458881101d2308469183690b4e15ec4618ef519391056279842b0752006c02884b3028207f4287824f0b4e308420a91230a36223c1028d1c8a1f13cc00d814103fa10ac0288c511a4610540748213103e3bd41b4857a89e7006c0288c8f049e3302108c2111822026c484882900e61ec2275c45307510846028804f08a6084221bc01b00a234741278e328423077c02884b3075224243e88829015222ec1089123220624bc28d84371111077e028845504c2077c23ec8cf08d701441fe86671a450ff622080510b65077e02884550036077c1278e1b1982314421e81231051077e0a0805108aa006c68b8d23191e308421d81fd121220a445d80770422077a1e3c47d11610e7e2618515005e13ca1cec87d110a0b8c43c42079102221c17c88788297108c2c284271549006e2cc805104c2006c1ce809b040e2b0c6f183a7083a01440278ef50ac60dc4302814b0362223c44485a710ed0e7600d8051040e2b0c1e983630b320c0437186f509d63442103c01b06c61664268805104c211546b6859b119e344402190f51bca1bdc764839f12da0eac179852480371664268801b040e34447938de4840f166402882610136081c1ce88cf08820c14693439d80a20c142bd420781360e9c1d583a907a6006c6b68017040e26546f342078136006c6b683a907a60e9c1d58207073a24241b380511bd6258428e8590873b166426884af0ba61b9c18e8300840f026c1d383ab1ada006c2cc84d100a2098446488cf063a174a04dc051009e114a00dcde10b320144130902f08aa166c46789090036247c18185ad0af5006e2cc859b21ba026c44f82f3078e16642cd890900a20984467804f00360c14568857b07fa0d941b48207125e1684496839d0bcd081e2ab80a700a2448c45d82190522081c35c8677026220a204dc90900a20984467804f12ea24b42d0892f05e60f1c00d809901360e0c1828ad10fa21ff42bd83fd014e11ac1b285670a1e24aa2cdc43b088234a22ccc0511be1165e1d5871685df076c17745919bd247bc68d458f8ade433c2bb458b849e075a2c4c0511f05161e0cb8a15033115f62f9895c8af7378c8788d148adb406c182456994163caa2aeca990149155602884b48a9b014455c4549888a40da2a3c3f105a114fe2658e9c88cb1bec2324471801e11c2283c9650b9e141c0ba8dc88a730eac1744535988a3acc68b4531831a2f82297ce1b0b9a385a295c607035a146a292ce010a1b3c5c68942eb827a0baa006c50d002600345b5450d97a2003c594450782c6173a15cc1631f3101be5d9806f185508ae15c830682ef47447a591ac819708ac06540cd88361d8432a808902ee0332282c3db139510ce2198e508a07138434744f9808613444b644e1808234fa25cc04106d23d4a251c0371e05127e2658193067e3f2a24cc3691f65124e0d190fd1df2431a09bc0511de503b609a813701d9121600b897c88ff0e6419844719e8a3f62232c6dd02d5118e1538c3888bb20e441b800a88b70b747a1412f892604ba225c04722c110be07d810308e6113220cd1af19f1105e108910287ab07fc1ea4403899648621f2c3e51bf50fbe3a2850687cb133c36143d5940a3ff21d1c4cb0e6d046e0fe811a871b003c5c34379867240621b0c43b01910d7e6cc8c4086b70cfc82283ab09c50d362c190ed239d0b4e0f282d28697014416e84d286332f145ed824f17d90b4e0ba800f02a10b0e1d9899081ff010c07f42bf8db200d2061c21d01850a2e1c0838c850f133c4af42858086375213cc0111a1509de268884e81a30eac068408b84f2022a13ac043127109c602191ca84db0a8c281426583963db212dc01705d909062378f20847b051457e4027804e2be2114c01714ed059e0cc81cd2071046e1008dca80ab15dc4bf857080a70aac05e4051823601440298055083e10742a9816708fe129c210802f091a455a08dc05100a6015420f841d0842154c08d81ef846a10d208dc11b00aa014c1f783f10426107c2618421006604740eac141171a1634231883c8237015408d800700fa3dda08dc05100a6015420f841d0aa6059c23f811a8383005c766411b8842107c003807f005e12340c1811d0516107c24684a722ad0156028816700a60f4c003805502361f540e08f150062019c18282f10392) (ReplayFast.packedGroup 6 0x3ea085cd6718c903461b38958819700741828121078e2d4200ec01d009e21bc0f340a7965a0d045d0409385e6001c43c845d073a042a00fc0d10296226a00ec7d503ce108420e802f003a007c3ea81e707e601440958421005e0fc420e8ae1080e029c261913901462a8c08c811d098600bc42088510f721e6c41b8855147e2da4065838f037e0a8432b84390c56024c026818b1e3220d20f3c01f017e1f54069801e83c72bd408141df85920b3c12e414b81a20f0429d89168233079c0a040ad83fa32fa00fc0ad0232007c3ea8127884e15bc10983e301cb036405740ad803e046407280e9055a049c21380510159049e08c801f01ca03a4163849a81d30144074915512e503a60188b8081cb007c08c8051009e08ec1c982d1084e0394106897281cb014415680ad8ae604aa00fc0e901ca046402882c700c208bc03882350ae6181c1f18265005e049c25b814b172a022405688a90f82007c3d140ad827602b43e787910fa61f0c0df81de815b15cc056801f037e238c47488c503bf099c7a640ad8f5a0ac40568ccc829700bc44888950f7e1e8400f81208253038c65f40e9886a039608c80e5009e0e4c22b40e582960394074801b02523d5a0eac30b05a103a6074814b8232038c08e8033169503a61c98119060e013c10982d106fe1444074856e82330464027839305a21084019841f098610741e9811d171a2e140a08b67169607f478682e90d1904d619f8ba48233013c08c8134812f013c00d8051000e025c86680fc826b013c3d9841d03de028a044c87901121ef2098c4c303a904862c6812116ed04ae288860482530144027844c824316343c08b4881cb01c44d140cd853602a409586d681770fa42b1407180a201c2044c01f0f3d01c616382cd04b9007624e818280370144027801b00e200740a081df033a08441b180bb09e607f406683d31f5615ec2b183730a021084109802f0f4622a43e0801f011103360a0801b003a02ec27981fd03be08441b1819d00a20c1c2bd8fab07ba2b0c09440bb80e2077c1088363017606740a0801d00a219042bd80e507a61d4c0ae8163019903960ef8211018a0aac13240cd80620222061d0830145022600e801b00a2022205dc01d0036014420c40ab8242229204dc1fd013102265f98b5c803b01c433d80c30a26022400e85710aee107c0618071009e001c1394089803a155c06184ff00e201b40288261000e02ac15a82bd0136234c05d912311b22054044849510ee3bbc0d587890f1a19dc13680a7041a0b04118883f019a1f1205dc01d018615e42b78511003a030c2bc856f00e2001c289808481570144130801d0176236489180710186180c02780ab041a02fc09880e50cf104c60618071000e146403f40ab800e014413088150176236489188cd018601c4036821704621f140558131053e144c43b4131891e04c433986550e8102ee00e8557018613fc038806d0036014413080070c1a022443b81ab0136234c40a8135092a0a8c77787890f1a1e0c3b0867704da029c1068217046208b436287c51126078c276409b803a15ac028804f09d601c40618fbb00a20984466804f08a2233c4b8809b05a20dd446482f91189026e030814b003902262f8801d0aae030c27f807100a2098402784b3033a0a84072851b01360b4446784871dde1e243b0821d00a2098406180710136233c02782d106ee00742ab800711a615bc21084ab07d623143e2856112e20c34044401d80a2098400e88d9193a077a00ec0710cf6001c0288261102a01c40368281063a229c10980a704da19cc32a82ab08f2083c90680bb00c220fc3e288d30836032c00e87a4863b001c0288261018601c4027855f0ab62334469841f04e50a06003805104c220541518495018613fc038806d00363bbc3c6867704da029c1098281114d0c5630881e503c23d2212bcffb0425030e02882610186026c561847c843b01840a540c381860846038820b800e01fa061c04f0f660144130820b10ee108420f80c3073e44e2061c05104c2001c21087c5041621dc50188d90422229c14e80c3083e15c420e804f062a114c1d3421180a2098410588770556107421082110fea0832108c41d08420fcc433420b833a077e33d80708187029c00d805104c2013c20383f107e60fb420e841f08a20bcc46988c5119e156c061820b03be34ec73a843f1cbd082e6a28e83087e39da0efc21d061e0c3423d40c38186372c1878dd28253006c02891f71a2d02ae00380ab0f8903a6030841281c7299c12b87ce81333b7c0ac407180e204a402780990282038c05f854706f5038e04c81290136006c02780e903fa077c1bd82d106fa0fa410580e283bf0144094809901d2006c0fe809b158611ac45d81df042502ae46680ab1029077e027837b0a020c1a074c09b00a209842798211119d038e23588ba81330e4c094407180a2098403880e901321304610407181d204a404d809906c6006c028814101c60e44178852500e22b0c1d383d319f2348c0ef84d115ae005c4ff84f321f6258c2bd4071813630842358829111201c43d840e9836214540944099803604a402882610132026c1fe88cf049e386c071805104c2233c1c888e705e223ec29282e505c61c5a071c04f05a20dec210830681330144027845300a209841d380e3082a0c7404c8893101e)) (q (ReplayFast.packedGroup 6 0xe5400d85270a3e013c03382f100ad00760118007072a006c293851f009e019c00e852303060bc418281191082211441a80a71b362bbc1878bf48037008400f807500a6008c00e801b00a2001c1ca85290a5a02141788a8d110202040448b9109de013c09c8f4710ae0574019806e809f001c2c3402180a6008c00e800703060e5418282f1010a22043cf883710f202040108805009d014e00e8007033a02040ce806100a601c203ac01d0609014e10280750046014c291839505e2033200fc01f0046129c06d8b810476130a03ac02300a6148c00d8007072a00c429482f102ce3d1c04740718046014c2918c4a80a7014c02cc031005e08ec35b4053833a014c02c8183003e008c253801b00a2001c1ca811d01b62e041638071046218240818571019644ac04940598306007c01184a7003a147c2938395023a0bc407080db01820274166819480a7008c1ca801d060a0bc4083401f8046007400d801f072a0c14178802f21fe01642918183023a014c04a8097015221043cd884900ea2cec1868b388153025c011801f005e007400d90ff072a01642918183023a014c04a851f05e20c14283880511be1e9c46d80751561025e011801f005e016429181830511014e00e801b21fe007c02940958046007c01780590a46060c08e851f003a0e5417883050f7a20dc43e887912ce201409a4059800e00740118395003643fc00f802f05e20c140d8809500b2047404b8881106e0f64294852d0b0e04e204bc2051669016604a801d003643fc18281b10516016400f802f03a205fc117823500e20a3c05581d30c86232204ac01b003a43fc0d8844680b312ec00fc0cf003d013e092836b06d239ea00fc023003a006c028804f000e12cc057839505e201fc04b801f07f2113408180fd015a06bc13f8095194e038412e90e70552120428d80930a520162049c01d000e01fc178830502de024c054835e803f001c00e84b300460e5404b807f05e20c14253878f07a6006c028804f018a147c291852712a614ac28582c5057617b47a391bd0676007c04e81c9038604b445f409d803a0c1404e40c5800e007403f82f1060a0f4c02881b1051618140708c2b018a007418281b105160bc414780cd11020e744f981ff18cd033600e830518862cd4066835e80b3016409c40c5987a2d04638810b191102be0628231003a0c0c0118007030a0e54653807f05e2440c07080af1856038c41b879f040e21e40108b3a81c70074181835f18862f1c1238b35019b0d9c18788de81970074070800700fe0c0c0b78bc7188502be8818023072a0bc400e80070966148c28f851b055a0b2c50a8199013b01bc0d04061803a0382019c199040a1a2c57788568047008c019804f024d008e0658033004601845c0856f0ae60ab48aa40238066013c56c801d01960c0c0a58033004601441d2806104262e042a7809d01b602bc0b683e301d2327416281f1003e069c0708a1918610276011803300c22e042a7821301960b1c11b809d003e0f8c71a40cb880200ca060c01b01b601c4225409d80a2181a042c01d076d0186019804f0cf100ce027808500c2027401980ad03aa0602056c05103bd00ce0428061009e0b44211840f010a013c168841f013a01843c980c10066038c08e80ca813b006c0038103009e021402882d108460274226409f89a210ec554409d809e0ed41d24085813a0214011801d000e027c019807f023a2cd40708f3704a6028c2a88153017e105c2b986a2813f021400e800700fe00bc4708e290c4602f407082350146054c0954085810a006c0038102810b006c04e810f003a014400384b301f2097426e82a9054a021428d8571017a050a04ec04f05a2027c00d809d00a2013c00383c90776033403880ac819b006c028804f000e2a5c056c44d0201008e00d80070242042407d804f02420b44028828d0bd60acc0118593059502a6425884105c62112011c0510242008c290860880470484084820900360144027800701f60a342f582d101ca1bb42a98023045a083c1f9820c8047013c02880070036042407d828d0bd6154c0728421080e14dc159801d017a02b409480cd0152008c485855b121d008e011806d00ee04c40d68521036102a6416855b1065008e14880a900360374097876900450336469855b11b102a6474855b11dd008e00e83050036037405487d3019a0064011848d03062142054c01b01ba156c10f85810fae02a40668313196504a609d8051000e006c08480fb0566007406e88b1117a229c4618811116a22a42488611070e050454f866f02521b2a0a0c811003a0bec45840ad817a15c40278051000e006c08480fb051a17ac09d801d0a6e0acc0a080ad11621f0445e88c3116a22a4248861109da0e1c3b387270253118427a88ac815b02b46f740e58ade095c06283e301ca04a2084c05102110486027812105a1050e070816102860d141008c1082c300741478c4a8263223c445855b10e904860278051058a17ac1e48121009e014416285eb0bda0b241638209003a154c214814b005e05fc246811d02620abc89180e109f60582098c2c7059200bc0bf811d003a04c41558f9f0a6504c605e85710261052e00e820a8257038c6084121809e014416285eb04120482093c0d905a1048600d804f000e0b4421084250aa6034c04a81270552) (q (ReplayFast.packedGroup 6 0x30841b3813f1e262f1204bc10b1a45022608e80578112025c0558057021202bc67d8d3d1a6a349469c84d11d7207943968d9d19261b447588ec903e60b4c85a80a916bd02be07c8017018a065408384d10e5a1cdc0578e9923520bf4190915c820f05946978d591a8e0ecc0f281a11285031600b810701890426055809700ae02240848cfb1a7a34d469284d102ca1cb43978d9d0e463a247648f0d216a324c1e981b51a623afc0f985731ee615e48338b5e82130224055809700ae33e469184d10876041c3968d9d1d623b2468c81651b0a04d485690b507a609bc0b284d1095e1be435a872f1d1214dc8688689037607cc0c785770d3617c478881e90d91041e21d84d1002e1cbc2578e890df21ad4083810909c204e47868d1082732efc0b48c0e82132f2c27081691849041e88f8363012a2a6a07cc3971a0a136c07c8d0280af015c68940e98b0604e40aa40578156025c044805701d2348c21d810680af33e400b8057021104e6028911f07f6145c8e7410981d204e202bc1091a4610ec28e858301d2344468e8d150e66015c0c5415587f64392062c0c51ab102b602086a88157344c68b80ad012e02aa05dd1a9066502ae67c80ab1a361cc437a872d1d32005c16f80e1017504be0028464817705ac5e2817715ad02b60448cf9015a02ec68b81851a32345468e80c186ce1dc2056c089012e33e405d80ad030a345a056cd1701d21cb4758872f05be0384056813b002e344468f80c1130102b62c182df027603a4070872f1d1a3a2468a8d1d015a1dbc80740c19d12345468e80ad06ce05541f740bb9dba345a04bcd1319f204bc0608097017504d626580170da62584397872d1a4e0eac7448eb11d323c346c29055192a076c82f8b608177005c68c8135002e02ea09ac0cd229e25f204bc0970183030409a8cf883430c3400b81a1063e266a0d0c173015d06560628d50825f0224060812f19f1062e2678aa10ede1b42003c0071dfd0616003864882ff001c80b4169800e05a20bbc0071d2105be00384d282db001c8384167800e41ba0b0c0071f91054e0038f548297001c77e4143800e3c920a0c0071e6504fe0038fc28277001c25a412f826a005c09780cd002e04e639884af0e6a1b6c1ad8d1a825f346c0978d1e81df03bc018413581b60eac1d980351a3d04c62bc8540825f132c1d9813d208904b618682490daa1cac25e40af95a602ba060cd17025e001c55c82df1de604b468980cd05be0cfc68a8d1d06ce0302097cedd011104b60038ab91a3504ae19f84cb002e05dc1d5849f0452172c0ed918a82531cd436d835a824f001c16f84b5078a3e4c2dc91ac8113341c0448d2082430eac39940a78c6626c2044c121011233e405390dd024e1cdc357810b1a5e27246ac410b82160bca093cd57024a02aa053c089024233e486e902f1a9e353469484d1014d049600382db09a504866908089023a001c7238efd202e13141cb872f09e234545188d1c823b40bc68b41198ad21292087c0072139042e1d589448207134408141099a4613446ce8ec9060e0f4c85a41079dce347a081c3db06c103e62688ee68113022469040e5861a261a055c4d10996354a005c007001502260448d0701d233e4072872f1d1205640ae8163015502b60568e93178903a62688d2281cb07fc68840e3862e097a070c341155241fc2e940db802e023a062c3b3011d03060038dd112b22b5c7488bc4815b3b0c68e403380660c1a044c0891a41023e7a0896b19fe0cbc8a140898112341c0478cf9018202b46988d371a4a0f6c26581ff0da21cbc6ce8689029a3a34764897d06560c02056c0ad096234541ed80cd0e5e36743ab8ec9018a3442066c4cb1a3503060608d1281970ca484340c1818234541ed8d1f1a220ecc0f28a8a818334540608d10818b07fc7c589aa81830e5c01a82bf0756090c53e40bb8da63452057cd411a86349c0f28d84811f344c67c808f015a0b7c6a48d29099607fc344815d02c600c45b140ad800e12d477984c51a2a344468d8d1d03fe0cfc1b386891d8e0574055c03116b9029e0f281ff0da102260448d211a0e33e416e8d111a3207fc0b28081014e346a054c3d31ee5029e2658688813b0594344409383fe07940b28a06811334846898089012633e46838d1f0766005c04e86ad131a34fa04ecd1f13923442049c0931a26027404bcd1b0996025c257409d8a9a14746a540939a26023c0494097867e3e7404ac0370045024e00384cf1a2e33e468d80171d1612bc74c86f9094605aa047c54d1a2d022600382dd01023bcc6908d131a3a33e468d8d0712c217141d586ab0eb634440ff906503b6154c1838579216102160b186888103001c7844075876607948808dc080e30eac2bc867e80cf0db40d18752809f013c38240618af2013a02cc2cd1e01015e0ed83ab23a1014e1a3813e80a3001c86a404f9d1246440ac403381760c12011c0071e0500862fe91330846163a00fd09f095d00761c887968037089c4d7400780460e54003801d0036014c011803100b2148c294808505e2059c43e80670afd00760298023009a007400f85230a5202140cc8488803f0e54011401d80b2006e00e801f0686008c1ca801b0a46060c08c8844803f008c00383950036149c28f804f00ce148c0c184b3003e1ea4422826b0e9d007e00e8023000e) (ReplayFast.packedGroup 6 0x18ec30f864b024607f476680b113fe01e40cf822284f3416c13c42bda05e334472e898b024e396a140c36b092509e601f86171d120b7c15e827921fa0f4c1838280857b0b7c01f82b11d390aee19c859483d30d042ca833107a61bc41d28e991f69012e00f804b002e0ad2025c01f009607a215ad02f1bc10ace1b48770809700fc16f902f20b632bc02589e102de37aa158c4cb242a05bc65c42af87a6086a0f4c1e9002e007c6f18de1055b0f0c08c429987ee086a0f4c01f1bc6411c182830706c60fa42a48371006205746b5863d03d23322025cde1025e37a200fc04b003e311213ac3db04ea3bb200fc04b003e0a940098bb305e20bcc88c833907560a62152c01718810a7e17882f306720eac0a584c5203103160628e6085332a4c80c407b82463ea2025c04b003e003c5c5801f009601ec00b8df505320da414f82a382fe385214fc49320b632d214cc01f0096005c6fa8e471c0501ee6f2804b803e01ec025829f001e05fc5c8843d05320a8682d8cba853f003c00b8369087a450476c83d3170e086c658429986d24502148c0010c3a1db475242758e1a1abc3828e8920fa053483240f385ba04da03dc07b003e09d472382dd002e02040794287802e378213ac4d7002e052c6f9407b80f6007a10cc0171be501ee00b804b00f503ce86d8df880f738247238dfa80973f540d1836b099e0fbc379401f80963114079801f0096010c10c807a84df07cc743821d833a146c10bc39306f501ee30b85570b3a3794708821700f50866021866907a6187c35585570b3a379403d85fd1de2473c0f98ffd1c2d01ee25c86690816185c31d91a90e960da49078e151da2414c0d1807a842b3dac25740f3803e012c02186171d1203cc0e9ce111bca086470c40f3808603ca03dc07b0a120e2c216865a81e70da407984d7029637d428e86531c2503ce30b8e890439012e00f804b0086185c10a80f303a625f426784cb1902085c63c41d3808646a438686170e2e25f41d584cf006a05ac054810f02ca0a1c630416b98f631640b58c8681e7010c30f865f04ea34fc347868323521c3421e81a118fe2b340b28ebf21a23df40a78c5b03ea07e40dd81e103a6277477686c501e60f5c90f4215808646a4386826f042a0a4426284cf09963bb40a58c8107a6318c2fe9093239e320a148c04312f9085608780431a7e1ab48d487550e1a1c5c1d58035042a3102137c043087a0684627404b803e00fc75a8eb30c3e185c34186ad0dd21bec32f82910cd20da428284b9087a3f5413a804b07a60f5c2018331067225ac1d582e309ee0a6413780a902ca3cac731426f871600fc1378b1f09d10a6601a8f2b05320a6c0548ef102ca07cc7fe8e66853739944c18e6e853338fc10b8e3c8523007c01f8eb30df60da425c843d1faa012c2018331098a25ac171814b051f37ec28e8df8826304c4899428d83e63d62025c43d1da1007e00f804300960a2e29f8e128097007c025428985ba05ba025c4d500a2380a00fc01f00962a4c0218e9c8097007c0254287a12631f2025c0771885007e00f803f0c3e3b243b5803f000a1bec0258fd505b60a0609b8e08809700fc00286fb1c0e3a7c6f9401f803e01dc140835500950a0601f861f1d921c5c1d580351c16424c6f9427f9bda424c6f0404b8b2e3caa00fc01f05b60374025800a84df081c00286fb1faa389a12fc3ab06f108660b2907c840f0d0c10340ed899e3a7200fc01f01da37ca107ce671c823c3466d416b82ca05aa04bc4cf012d081e265898e83ef083c309418983fe480483e8eb720ca15940af8af2803f007c076c0dd0096008a03bc2dd0101007e13f8e03040e187c00286fb1d92007c8498e9f18022ffc2cb8034803f081c30f865f01da001437d8ec91a7e1a3c34183411d3e1ad4601825f0662133c1d683b1070e007c24581f71efa42b40ab826f031201dc0ac8ac905320864312407781da1c1c14c821900ee1b3c07981d3162107de245838702ca058c0fb86eb0e422c5c58e851d163109fe21e8e0284f307f477040d3802a3a7205fc6d1029a1a2204cc0d3017e02f41e981f3013109b60ff853c84d707f41ee8faa84cb0eac01a817884af04fc6fa4253932612fa124c3ab07321572123c017071908ee0ff8f66841308245f4422f8026185c3198163061e11c43498278845302a46ff422780262eca014c01702c6309c187802883bf0f840ef421f87a60eac4ca421d9bca38649008e14842f05940544215987e1dcc6264211806a3882107c2ef1d2907a601f81e884172e1c6fd81ef1881082601a8be4840f00ec01f8bb2840b131c75741f1802e37d20f7c00f02c607a67e790be83cf005c0098bdc83bf080c77041d587b63e8401a41d1865a0c9c84d41af9f2606bc87041c9878a00d20e1cfa5184d06fe01e8bc4835f0f4c2158286834f080475441a187b63e220cad021095d064e0f286d083170ef44bc416b83ca3df20aac3411bb104e601b800a826b0da42668121a062187208ec6e120620222084c30d002e25b47a9831f04bd041e0208e9c81f301044b640cd9f8e1cba062c33902423caa057c19322221512055c1f30da1015e02b8d0681533a2474685fd09ae05640ab81f3033a3bc4824851a812f068c75240899ec20cda02bc08900ae025c16d8137021e391c68a80cd095e1be410a8d1b1a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x6c02b808f07560ecc03490e703b6313401a8a93189212bc39686d10db61cfc0ff835b189d01a6058801b011e0ecc1d5859d1766313401e805b005300d462440258036015c012802900d2021e0b68df480d3010427080050c2e1a3c37481431be60da433485051fda0f4c04340298036015c01280b100521384341818f0082011c0b581db03ca043487383ab19fe0ce40348187215a05947088d831c4100a601280b10036015c02086171e3a184c31880050dd21384347818f02d6076c0f281c9139600a41e990771716385c0f580cf01ae031c65a8955016e38620e4c1e50286380c6c18e0a82d7010400286e90b3a3a540c381c91ec6272c1e990771e8e0ce40b58cfe8393011c7a3833919fe0eac84680231c05063e02084e10d5a01342ce818f03b6067e87383ab011d063e0028e951efa3d9c0eb83a302be07e4134818f0d3a0952050d0e7209e3cb2012c01b004a02820a4c3690082023c00284b90cd21bec171847e81432f7402080a117c204bc2a68be48143010455b8abb0b3a0e5c0508bdf0cd212e429f808f07ae0c24274816a81430b742aa84c512d9009601c80b10036167402d801b016229cc34780390c2e00940508df71bf20594310907d1bfe37ec054834b1be50286539868f0072001436e80570b3a0d048798cff075642340b580a11c22074c7018f0d036a32d2050c039068233fc1d586130c6229cc34183b301160284093869504223872093cb8f006a2e4a050c34119fe0eac0fb905b01423e640ed80a50146376408880d90e3a428c90a40a182ca05244ff8cb68117382c01a8e06804b006c02b8a730d1e00e430b80251bf201dc6f983690cd20f4c83b8df51fda0f6c043ccb11bfe01745c3820b02c602a202ecff320ba3dca02dc6130c6e00143a184cb068606342738e9500ba079404540258036015c01c86130c6e18c400286dd0df616741a08e2321e633fc1d5908d02d6049c0b180871f02009402d81db014105ae11e8411000a1bec1b4866906120cc4241839908b2110c5808712824f049c5c880f31711049e00d8057068233fc1d5908d016207dc0c681271c0601dc709412799fe0eac1d9812713fe0524851412782323df40ed80a50146044406780d919661c7465d411982ba05247f9823b197e45f465e40b18036015c058828705b605040098bda816330fc08c8c3f0162049c092834b1bc20acc6f140b18162379a093cd6b0a06434208ec14b1bc102c661f80b10233010429f8de88163147461f804124263a72049cfa50a0901ae1b3806a80f742843624071808603b2025c3671fa1007e0d78c648037012c00b801b003e40bc620404b803e006c0258043205e0b7c03d80671a7e31940b7807080f7010c16f80671a7e04bc03d816f152612ba03dc54d190101c663184cb095d019e1b384cf0239012e00d801f00e2058c0078c430096411c0218d3f00ce1a3c03d902f18a63c34630407b9826305483e80b080cf0b84021800f02c634fc7c0812f0d1e01ec83d811900ce0fd41d28021012504660e490e107ea321203dcc1300f607940e48c1c8163262460f4093801e03b40b5404b803e006c038804b188501ee0218c15025e306a025c54d0096003c0218c41025e3122038c071002e006c00f82df012601ec0058aff055a31841af816513ca3a9203dc01700f5024e00b807b0096310203dd02f18bd01c600d801f00e22cec021807b159e411c59790a3166d01ee021804b0a9a2ce40978b3e80cf01ec0338d3f21461ab40b2898b18f901ee6098c19183e024c60e4071803e152400d807100f30c1418383e90f6501c68178c5518be010c82d8c171a7e04bc3568c6f13160724639406798b6315c60981651f9e41ea00dc01f205e006c123801f003640bc033854d007e07bc2c4820b025e389a033d02f007e15345c3812f171d012e2a6814b09ae04641dc80f50a5a15b200dc03f003e012c00d801700e201e41b4905b00f602c41b48067024607f4140864f07a60e9487081270042399475c8e6e824f39a475c8e7280cf0da42a48cd519ba059409383d307d6019c3a982d119b2067426b85fd09f9049e1d283a921c200842158c2319b101ee1b4803f00f632c4058c3c31dd20e94795842b07a60aea03cc01f0096006c82d902f002e08640118aff19620a046fd4071802e40bc038836920b601e409181fd0502193c1e983a507520eec2158297002e153429187851cd501e68178cb080e340bc00b807920b601c40118305060e2bfc1b183f51ce2124c66e4071a05e0af46688e5d0d4e048c0fe8281024e3c7472c8e5b017217f40f283d30ade01c41d24079a05e005c0ff905b0a9a00c4017815d018e41f434786270c9a0e8c8d38cd68037012c01f801f0c3e185c69f86ab1d121a0c00d807906d219a408e83d3099e0e94870902f0162416c0cf829b041e00844c58cdc833f19a41e983a908560e9401f8369023a133c15981e9033e33bc0108cea816300fc30b8e890c3e1aac0ff907d03be3ff475f815d1fe633b203cc01f04f2012a00dc03f0c2e18ec30f864b0bb21bec00c82df096e40bc13c83690cd212e408e83d30816133c26583a507520eec215905b05b20cc41c1822306820c6c3778f5d057e048c0fe80b12146006c03c42bf99b205bc66b42b1810237e2111c03f06d2047416f82b1033f12e41b4803f0c2e) (ReplayFast.packedGroup 6 0xeac0ff84e317d5055e16e803d068201a46ec412981ba04a45ef808f0756022c87383a303b61a1415c41298b3a00f41a0805b011633fa093cb8702ae2e2c04783ab07662e4c09384cb00c212bc39881291729055e5c48169164e00f416e911b01022e3a08ccde1003a00cc5c2811902ae006a0c5c03d045d055e0ab819d0257012403e41198066006c06acde301870b740a940299bde02a46f5401d803600cc01480490016008c6fa8df31bc2046401e8bdd1f0e028c06a83571bf20e8c76786af1962030c00e8c0c823301240118df3009e187c65883dd03fa14e438440a380920ada027cd3f0d1e3fcc82e86de8053006c01981e9005201240118e030016013c5f0810d1f0e1d1c032818706ae00bc70980cf196a0ffc0fe8fcd1c2e04ac70c821307c222e2027c04d009d00a60f48033003616740c5808f07560ecc01480a3006a04640308ecf095e1cdc39686db0d5e1cfc0618cb906b632fa061c0cf01861b7a08cd231099632e45f280bb821a3f12051cbe921ce2af43a380d71e1d00a604783b30756012400580dd00da00f41a08311235202ec0148d3f03ee48c437486830d1e04647cc8fdb02b2076c0ce81f301463e6c85380d908b5062e0f4801b00660124005802303162f7c0868f870e8e01940c38357005e381c0678cb307fe07f47e68e0b0256383410983df1171062e026803d0682467c04584d90315022e1d583b3011507a600d80330092008c6f28de303d22f6c0868f8700ca0d5c0178de9019e132c7678cae83d337940efc341007a33fc29f83ab076637a401a8dec83af0eac874418b831a062a06ac141009248c42678cb11bf60354606827306ea112432841999bc603460b48bda8157133c068404f868200f40fb80bb0a62385428e8e12806700cc027801b015640bc00d8033009e02ac16f817703cd02ae00981f105b605dc5f04033806640bc019804f00ae010c07682a2806700cc05580570086001416f83a3056104be0b78dfa806702ac01980570086019c097854d0b12389a0abc30f02c61a040ab81db00561a3a055c04f1bea015c02780aa83170d740cc88628157010c14580430a3a483c4b64033809e006c05581d7238e0c141838df506e600cc1fa84a5088a0efc23b818b0b8246fc2e341d79be602ae00d80570086013c05591c7060a05a41b181d70a9a1ac40af812f17c902ae027801b1c060b7c0bb85890155075e907804312ae2f820afc0050df60d0435a907f19fd02ae7048bdf099e038202ec2df0015013e02b829f00ae017405581d7003609d421e8017000237fc57b81e7028a3a4c0278dfd03ca01ac6fd85fd0a3a37e42658d330cca187439986d10522118419e824b048a0d941d781f502be1b3a027c43d0b0601ac6fd85fd226615c41e981f3009e3bb20ebc05d036b006c073c0171be605a40f3405d80ae01747bd871680bb02ac02b8043087a06d407391a90e2e488469f81a107460f4c356805d03920eac0eb8dfd03ca3ff47c081f3170e3dcc65841d7806a1d6473641c9808646a436e86fb0dd210f44be9223232d017602191a90df6012c38b83ab039200d46fd804323521bec0258d3f0d1e48841e986dd0dd21c5c1cb897d0766465c219830f00ba2eba0e4c04323521bec0258d3f0d1e48841e983a30dba1ba40738e6b19e225f48cb830f00ba2eb20dac057003606d426b80510a3a37cc21e80431da6381a0dac1b503920f946f941c9887a07242678ee70d86382a0e4ce091c5e05a48ad834117cd06d629b8043036a0144262800520a106d66f9843d1c12133c78d87330756022a0c7c16917dd0626179825f05e102ae00d80ab002e05ae0098de1027e2f6a0a3c177178102ae02b801b087a010c05582e1028e378c8d480970e1a14fc1d5827f006a37a20a3c0ab05ba10f4021808102773b4c6f4411d87a60172055cde1027e2f6c103811d09aa37a204bd143235225ac044870d0dba0e6c17c825a804b0f74334401b8036015c0128087012e05841524097810e089c0124087804a006c02b80ab010e058416d801317c6059404b8139826e2f9a063cbdf17c62fac86e81b517d23ae45e040b197c643740b283d517d1021e05880250026005c00d808700ad02c605880c70156009400780170002006c02b859d027204ec1b482f71bee2e1c6ff8165012e37ec26b85fd043a0434135875319620f4c0678fc5226607ac2a5802082770da41ed85051db63bdc37286e908621aac3ad8627031104e60f380248157009409c80ab06d20b6c000813b05e213140a340ab804a006c02b80ab0026005c043c08717b902ae012800f002e2e1c00d8057004a005c09c80b100262f741b4814301562ad465840ab821a033c7e281eb0756076c86483d301563dca0a1c4cf09960a3a09cc0c7004a004c00d805705b6391c0a08bde818f009400b801b00ae37cc05bc14303cd009601280b105b604e416d831100d3131409d406187b607fc3978061019900a60ff8d3f04761a3c35681e120fa3a1c75b815f1d3a0a4c12a84cf034a1a8435f4025804a01a4620801b00ae02dc0148c45188e41dc10f908c8053023c1d583b3188e31343698028816f006c02b80b7008e008c62140b781622ecc623803d0682059407190a3166a416c6084069804a310400d805700d202dc0b68c44816f2ecc622803d06823fac84640698162)) (q (ReplayFast.packedGroup 6 0x48c56a8660823337fc034811902da026208cc20100ae0984292812320e627e4353915904563c745068a090ab202e2087c01317f103fe173806881eb110433040eb827a0bb2073c16f1bd103961408d7881c7006c61540d5837a0a4c019c267044200ca068c4d11c01032e19f8284818f133c2688e3280d30b7403480951d39030e26784d11b4903062688d7e816300f40208bb2815f13446dc409b9a1e12ba029c01500a502660f3900881170ee407a407b808606fa03bc4d104e100ae008802a80e31734057406789a211042be405b84021322014c01b1add00766b9801b8052007400d82df0026005c81780968053007400980170052026c00d401d803600740b3805a809f035c017401d80e2013c00e80570086016c03385891c3d01c6027801d0036016c16f80711c0a05a402180051d3a0e8c26780d5205e02646fb405b80f6013e027801b00da016c16f80b30115016e00d805b02ca013c014801d00da08f4058807700ae01240038df5018238640e981ff0d1e039434440c1818238541868165015204b433e86d50682054417681d717c101de02180768163059470180b102d207fc0bd86890a62483c1a58e128163380c70c8169234a2f84907803d1d39016e02d80291969029e16f817680b7013c0fe817b030e059485180371d7200a4021803d00ae016c4f4810d1b062fa202dc74717c1013e053804f05be016c00e8de7018204dc6f540a7856a013a04dc25717c1016e02782df0036026c00b801302320ab402d409b8036378c068804f028e006c0878de1007a057c0938aff242502660af84cf02d5025e0bb8bdc80f700a400e8e1080b705dc5f8404f9bca00a600d80290026013c02d800105b605dc0a98057087a01ac09c4029805201ec02782db003601b40a2808b80ee010c038407b809e001c02d804f05b6007400d8037009246a402b86fb009604dc70f405b809e0b6c014801d0036016c00981770162031a02dc14500b6013c014801b00da050c03bc1651efa34fc0ee81e10d061a3c39e8ed7029e43440ac81bb03f2069434f807a80b7013c16d801d0036016c009818a80b7006c00e8029009e001c01b804900ae48841e98311099e38147dd8e1e809f013c00780170052007400d80e7025205945c3905b196207f41ee8f0d017e026c065868e809f022c02d8165009e00a400d8bdd012e37cc03b8cb1014e010c02b812b033a3b94752818709960cb47a38df901320d5a053c1651a7e185c76b80a6812f05a400d408b80b60594027808b0da6025c186808f00ae0eac1d9820921ce076c7cc867d0d063ac474686db232e1cb2045c05b02ca013c014808b03fa000c0478eb9140e1a2402b83ab03b6132c0cf82088117016c027801b011605a45e0905b164e0c5c559808f07560ecc104408b80b60594027801d003632cc5ef804520b6060c5c4800b062e210a02dc01d1bee013c014801d00b6025c03b808f00ae32dc1d583b317c6388408690e7006a3f140ed8e1d171a0cfc6c7405b803600740278be302d23812027c029003a013c01e86171d123c344ff81e50b3a37dc71083410006467c02d818e809f00f4014808b2352185c027816502123bec053c0eb045237ea027c08b007a007465b8df7045e013c5c6408b807a055c04580a7170e37cc2388e9d05ba0634267812f1bf1029e01e8341014e038c5c78b8912da133c1a58b908117006c0458df30186471c6fd40c3807a03b2045c01b007a0d0406180a7238e022c8cf40c383420a841a0801b01fe030c02b41a18682382426782050116174a0c7c3ab006a38720abc01b003a38146fb82dd0682055c0b5d1c71c3d055e00d80ff00e100a600d802905c205ac0ab418b82ee2f8a0abc029003a006c6f3810f827e2f6c01e8e97031a043c6f44143806e001a014c287028e00a400d8de102860f740ab809715822f6c02b83390145050e6f180d105ba00f474b818d010237a206acbfd180a0a246034029828e03540a182db003604fc5ed8013007a00a4038c15300ad00a60b2843d00e20684014861681930f6c06441439bc203540a381570036050c5ed4097802e10f404b41579bc2004c0ef4147803a379a0a1c177181a0d8c3b8413b802e32c2094c0171bed025e021809703923e2206ac01b01aa004c0078129027605a416d814720b62c9a09dc12905b60354009801b02ee2f7a094c1b501a904660c78e3a81ab03546f1801b027e2f6c01e82db02a6015c69f843d1dae3e248e48dea81ab378400d81990036046406a8056824f008c6f14119868200f421e915b22860eac6f680350275029e2658eae80673e8c0d2401d803600740b3803280ef48c47674075807a2f0200ec01d003600cc030c049000d007600e824700ea007400d8033002e000407381e71bea04347c380a31e520ce41ab81871bf2132c7538e8100c239842e583671bfe10ac0b88dfa80eb0a1c00ec01b0066007408c812700ea37d406e80771be6050c0b184af010a3a9476786e703e606747cd8cb080ef16740b48bdd007a016c03b8df880eb00cc00d807502c601240948e03061e062c5f082b70672363c87981db0daa029c0f5412982d2055c5f040758066006c024807502520c3c0478ab307560ecc0c58209056e439c19c81db1b1d01d60b182dd02d201d40ab8be900a202042628be521660cfc4b080850e6a) (ReplayFast.packedGroup 6 0x25c620405b807a016a09bc06118810476267815481270da474e8dd105ca024a01ccbdd00723102079c72f1d1204740ca40b7861a17f405b81f31de215c41e98579226e3fd205bc1590d221a1c1e9872304a502d66f9806180c204dc00d802105b6054c67c80b7029602d40a480f30311052e09b8061003602dc01082db02a633e40b58188826f04dc030801b1ae104de030801b026d042e00d802080ef01dc785858a80c340bc03040c5802600ec4be40618bc6031486e82f307562a34723872d0e4a01847098de50a5e385c0f2854480c3367476482f3075643dc02b8061095e052c37c816f05e20ce408584a918a105be0858e0e8297380c10a8c44829338b438e40c58182008416d815309b635cc16d800b006e0312098c03d141d017e166805e81ff129c07f4127808a0192045c08b024d0406237844c81cf089418a4021985600840118d70816b0d441e58f2a804304040108d7281273e947b140219ab600840ba80b506d2052486e813100820da404980e6829305ac098c1d51af9039e6c986531b4502d66b68005004205d426b814b06d202d40b58d6f006a052400883ab16ce432430c83d30436326a05ac005016a10ac5748243032a253475440b58bfa135c020836905ee0cdc57d86f307a63a241378ef0804304040b7801d1ab635b41b4817b02de060c0028101016a147400283691ade05240088d7b02f22d9c161861907a6008464d40b580820da4002816b0c3a12bc74e81951ba20e6437380b51ec60b946c84021a2663bc4010823301cd02d66ce8e790e7202d41e98130830704dc0b7417b9af609b46be413785b604dc002416f820205ba0bac36900822a6c6bf4101a05e00046b88d6f05be00141b480410ca6040201fc03f1a2505be0208d7f0d5235ca0b5c4cb1aed057e19c8ea082430da402081210329055e020836908761344044415586ce37420a8cabd0676439a0a2c6ab0289051e3c385af1dd63e3a015c1db005505167648143849e066c14681d8827b05d418b872d0e4612f209dd0e7084a07aa087c017021d017e22482d700bd04e62b287570e5d04d61b38f12825f0d5417a412d8dee197c1244129807a2f6a091c0a508da277a08bcb2108990376237806480b3097413d805881030fbc397406b80861104035401d803a358a002cd790246001406e8d6f05be020461580411b12045a040c3671ade0b7c0408d770ca600f4061c177179d001606e80c3024635fc0028129185504ae008812a800b35bc16f8177179e026401e8341000a0cca095c30f0e5e3a3417f907901d504a60208134824735e46b9812319360f74550412382460abc55041239af203746b78b6706ce150c61340ff848243fa06ec0dd1af103961ee8fd281bb40bc6b984cf01ba085461540dd899e0d9c16d815300ae010c21e861c81a700f40694095808634fa028c03d12d900a605f8e9c8047391c06e802900a2025416e8023018e05bc546402385ba050404c82dd028212bc2708023006e012462880e51765037616e8001005201440a08095001600dc5f091f901b901460288056812b03fc00d805119f2025426584cf003635e41a58d76812b0b740a0801b095e0b740a98c2b01321382014c12300520b740a0809501a2026474e4029805203fa091c0511a2503fe07f8da881cb0d0413b40519c8e014205cc04508de11cc032405180a202e4072893f017201446bf80e5002e10f40218fdd060d04668f1845f1951039605b84f90002386a05cc05101720344361405181ca1b0c2628050822f02046bb410182de35da07ac16f1b6103ce2678d7881cf033c55240e5800235cc00d80011b5903360de8af2817300046fa40b7800235ca045c017002a2f32000d0471dba000203cc03d17a9019e01e8bdc80bf045c0804033831a356a000c00102ce00cc03382dd1a22010c0798df100be11046f08ed301cd017e7c8808b05e5016e00a815e80670394033858900020ddc02f8fbb07a613fc03682dd02de2a3402d8033191e32fc08c8cc0806707f40198d211c721324715403383fa3af40668689095e1b4439786110c9a3a2405c8e87052a06f4019405b9b7232946838db700b636c2033d02f00ce37ac072806700020bdc6f08d111dae3ce40cc406780ce32ec0728067197e32940ff8c8f099e3aa41278cc10036326a033c0671b6600040b380b7003635e2033c0e5099e01e40338db71a4238e40fe8f7480cf01e4000816900ce015a03cc54900f102de68e8e331c62031c05b40e582ce000206ec01502a9019e03380dd034e46bc070831880cf03742928e0100ce3782071cebb1bfd02de12781a6810f3b1408d406999ba005c651400180020ab403480b70246000407980690532021c07180f4810f01a4094816d00ae039400b80871b51039664d80e51ab504a604c8068824f357c0098bd680033b748238000824701a47f0811b970e003c6b740019c8e00046158001054a01a207acc29002e30da000c069000203d208cc24f1d7902fe0ff80be81eb326c723813a816f0a1c6b64001a05e01a408c811b1bc235bc0fe80011c0202dc07a411b823201a400b8d6d002e03046be809905ba050402b91af1d7903d602b8123049e03d208cc0690002046488e8e431b0213440098bef02da015c29281230882468c398411980d203fc08c811b000202640b680570a4a))) (q (q (ReplayFast.packedGroup 6 0xbc1ac81010192090420689de812300b402b82df1b5a023c02182db087a369c0c482af228d017e1b1805f011e00b416f8c330042067416d82dd05560a9c36f844b194a015c31e80cd002e03946e2402f894202e2012c02d001200bc0678ca5004a0d3c048802d005e033c6528c0d0049024616f802d005e033c652802501b20b7459080910482028c2274091811e0b74590802f019e00b416f8ca5004a024406b84b1017e015c02180a121ea20ac37b865f018a04140788243019645e42e440cb89be369a062c2db024e3eb43ff839106b2037c0c882a711a102fe0049024814310f46d64091801201f2012c2dd004230cc1c081b10122005c05080c5110600940db8dce81430da41b58dce812306c416e838118660b6c1af8149110500a60478028805b416c0164069811e1a2202fc1b9035901560478ea4805b015401682df05ba284c065857308d20ffa016c2df05ba1014109802d012200b416f8213196a023c16f82dd080a017c6628c9f03fe006c75486d119ce3674121824f03b63b24050805680bf0f6c06d88b900360712016ccbf011e0b7c10982dd080a015402f80691c96365c0fe809d1cfa05f406b802c80bf023c16f80d480ab023c16f82dd00aa1014109805f197e02fc06ace4d03fa05ea05fc2dd1c1a01a61ee88b903fa37ba02fc08f00d2035416f805500be084c16e840505b6024405f80db198a327c66881ff01de075c36840db87b622e40ff8103199d02fe04782df00aa117c0bd409185be0b741018497117101a616f805500be084c16e8405004201a445c80bf0122036c1f083df1c89036e16f82dd1826037466340bf811e0b7406d80bf01ea03e41ed8e9d0082305a07cc2df196903d604780bf05be0b741f083df020e31aa06dc08f05be0b6c06d80f518ee03e472f40f5811e0b6c16e83dd1cba03e463a40db85be0b746728c1f19ee02b4674406985be0b7403480db03fe07f408c8ce5183e237467b40db85be0b7406d8203206a117c06eccc50932333a06dc2df05ba39347258e55015a316a034c2df05b60b740fd809103fa04646728c1f19ee01a40ab409185be0b740488ccc81ab023c16f805700be0b6c02180db1ae612146fa405f8216017c4ad819d01e9017e02f807f84b2112a02fc10b0e8e064403f8fb7038e065c5b7839500bd01fe085807f0722028a03fc10b0e8e064403f805f85b600241678b6f00be0d6203fc747059607340184055801201fc02a807d0041015606a800900aa08340868fb880ab006c06a800900aa078c0048109022a0372084c2df0899015616f82dd00360354004842f0552015206ac07f12b6008408580d505be115402b804304c2044c08488d08227023c16d8525002e0c4206ac0d500ad042604782df05b625b42d4407f833a01fc07a81b1021204cc3a3410985be0b74155860302f225fc2bb407f833a0b7c16e800901ea0424089812500fe045c7ab4125854e0f9c12e411385be00240d481ab03060b2c08983531f59042616f82dd0036042400285fd0356083402a410985ba35c207ac05701aa0b7c16d80270086036c6fa8cb502b6005c6b940db84c20b7c22a82db087a2344063852481ab0b7c16d82dd008637946f08caf1ada378c21e80171fd10346047896c819b371c0e08dcc819708c436340c9801203244f6807c819308dc11a802c818f023c79340c585be36b2049c08f0082024a04dc08f01350306047872c8177023c257401f987e023c060824f0882010c00f84ff004230cc0618ebd0e62132430e86c90cba1c640fc83651dde051c078401f808602ec06281af003e032c64540c5811e30cc01080430176313439886f5018a31b44b6818e818b02ec62e8a1118b1030e04780c4818302ec628401fa05e007a05ec08f1d5502ee0858c32816f023c74e40af831a36aa054c22d0649023e04780a9017636b405784cb1b6202dc6d4803501b6356a05cc0b90ca102ee05482df099603d205bc4cb024a36c2054c4cf1b6500d61d583b3006a36d2043c027011e35fc6ce8ec9015235cc4a290b507560f7464d80611ade021c79380d319f202ec5e740a98042023c16f80c0810f35bc5b38087061e0c8c1754027811e02dc00d80c31ae6001457182f7004e135c27f802100da16743978d9d1d1a3b240648d7d0bfa02a406381f303fa3bc42b88c9b07a60c041d083630856146c05e8ae902e206a411f8462818f1cbc7448ea9018e1b42064cd9d0d561cbc74481ff01920f6c75e907d20ca3a1c21880cd0271031e06a8e8681870b7c047801b004203060308d6f00b6030a05bc59d00460632047c4d1099e030400d808f031a35e41a5816a811f030400d816b011e030400d8005030a35ca047c08f0182006c0c3408f8182031c1cb801b000a0b84132808f010e03446be851d1aea0c3405b8ed502ba3fcc64d40d1800a14741268d74818f006c0b540c1951a13440608e250a3a031a060c0d10182005c01184d11c1e0744084418f80c231a2068c06101a106366b8801b1c1d062e2688f268313341c65280031b51061e0308d6e81df1cdc34285d3067203ba015c163061e00ac15c4183817211320bdc6350d1105e61558a1a82eb01ec0b380b082df0fe41a64159861e06ca0aac0011bc5052e1fc821a82930da41b58e588223005469f409f8682027a024cf57009203ec088844c812f) (ReplayFast.packedGroup 6 0x2ec010801916da004400e809519f9009e0288be0803f018404c4007800201846d6400581be37ca000c00501de0002002c001007200bc002801f1842001c00e806e800f03f401c8037000200bc0128685187e009c00f8c211fb22cd40168bb3000e03ca000c155000200dc05a8027005244a41d583f9000202bc01c80fd21c2382c0f28070805300bc01b810b005100e600280011c0e00bc00280ef189100de0008dab005e03bc619402f814e00bc01b8039179e001c0c34039814e00bc01e8039019d00f603081e68073029c0b3807a806f00146bb80a7000a2f94009803d01f100be053902f005d00c600c8b96805f00146d88da9000e2f52014c0011c1a00a46b84007800e0eac029400781761be41d3842b01b500160028007000235c46f98017017603742708bdf014e310a014c0910d56009c00081ff1d6e00bc042857b1c1603dc5c4400581fa00142a681851bd6001c6f08df100d602ac1b38d1117b6013c0168b84800b06140148007006200140598165013a015401280c103f20d7c3428723002e0c3406c80bd1b0a053c25f8409037602fa018c039000a387c02e8c468053001c6d4802901ca2dd2014c0930061001e000800700c236aa003c06101a6153400380371b72059c683844102be028200ac0431a21002e09f8bd4800b005400282df001600dc022902f0052043c05b4015807200540028167004e44a41d583f900c2016c16f817721c2030c01f405b9a320364689403f80360c6405c8be8802b009c8948015078636a200ac039004e44a41d582df1b5e00fc00a817717a900fe18680e0807300fc0028039002e016c067405d83460db4040403f807236cc0028017010e00c41b38019009e2dd201cc00500ba00e401f8da916ea04fc007807c807f0174002808900c22e1c0b1803f1bfa0794041403f8036058c013816f01ce37fa01cc06d026e0174036808900c2033c01f801d00710226030811a80db022c619405da05e36a402e8027000a006c030835f00da14940a580e280db01740308005005a00e40148027029637fa02ec05d0032001403081e7011101766d48db3000e0bc401b83390239016e01b805c804f01b40008dab004e016c05a40278002009c07d80d5003a15ea036c0fd00da03c403c80a317a903c603680ff16ea00646198087002e022e0788da8810f475c05b406d81f601b40fe807f005e009c71b808700c2017c05d80571bfa090c045844b17d103fe07d80fd01fe003c05b80790086040600e8d0681ff07f4042807e81f7329407d8061196103ee07e80d100ea010c07a40f385be01845c3815301e6310207bc2df00160f147c980f71f89016e000805b17bd022603380ce80db03ec8178f93003a10ac04c801d00020b7c0a981750c36022437a806d01fe0d0462083691be503fe0008bdf06d22eca07dc0fb00ae037c07ec0011ab601fc6b840fba05e35bc81780571b523784658801b010e380207cc0cf1b610316121805e80d307f4062814d00d103d600e805681cf07fc03440bf83fe039a049c019012630ca054c01d1649028e00980b6811700f40884087849e0352041d0f9018101fe0438d6c80b3016400d80271ad9003600680b680b3007402c808b00fb01e405b4065a44a02da02cc05900c2008c6d5405980c203e2023c3dd014500763a39027003a11bc080401d803a01fc02c401d803a05b4086804701f609f412e810b048603f421591d700fa0ce4032407d80da1bd46d3919d1b5901660b680fe803b011c05f801d015212b403e401d82c2011c08680fd0032112c02c84490b7a05b407a80bf03b605a404182d1020600740e78191003608e42ba810481070064253826300ca0f441c881ed095a020a00ec047021a03f400c844b00b21124215816d017e0a0c1688103081a05441d580a50039040e0b0810281ff113481340bfa1ce02fc1e6813b021a011c07e810101fe0b42082cdab1b4e32946db8b7502b236a2081c35902030434023806481f30b6c0a980d281eb04340238fb9041a08c411681ea81a703c461940bf82ee043409180be811f023c0694051811e014202dc08f00b503ce04780f281e3023c10a40ef811e0482075c08f02790206047808081cb023c095409d811e0272070c08f01d5037e04789e68113023c0444053811e014a06ec08f01c10216047808481b7023c35a40d9811e05ca06bc08f1371035604790ae819f023c4be40cd811e4062065c08f1ea1032604789f0818b023c36840b9811e1992052c08f0e65028e0478e788143023c7304091811e3672046c08f0e6101ce04784e480db023c19a4063811e16c202fc08f1d51013e04781c2806301e4068402f811e064a016c009028100960478736803305dc004c4b1004a00bc016806d0012146c0e591030dbe00bc004801905be00b403684b1004a146c0e591030aee119c16e83fe8013009400c860305b60024871804f00620b2c0c08a150a4614741ac811f08ea018c16a80a4805b00b4619802f18190066017802509fe00b416f82dd009a006402f806d1d46416c65284050426094448388b90f5e0e24046863f0f061c040398513125101ce248829d0bf617e41b78201020636fa02fd05b005a0b7c619802f05ba10141288907104e01cc3d7402f805e256c16e8216805f0d8c01282df05b6017c1ba81a901220434051844b017e)) (q (ReplayFast.packedGroup 4 0x8400980d1003a015c00180148043002c00e802500ae27340348de0802700046fa80090002005c01280131716006400e85348027000401286850176002c00d8085057237940fe81e501d632d470b8e11005603a400240098002002470c80bb1bea005c0098b8b0032138462240138002002c012862702c641f46f240098016006c0048e011c72005c05d8df109c207fc628808500610026004818b01e900260268dff01223b240098009012e010405690b515363f5c0024013801600943138b8702c641f46f0400f80c2002e0058021001e2bac05980591b72004c014c0911d92251413b8a9b216a1184245838508121b3437e8349016d004e0098021800236b401080291b4e341c12780b91b6a00b45ea803b079e3cac19c80770192033406b81db025900b6005812f1b6100a66d38d07004206240a28090804336e402b829f087a002c6d88da9006a0292009c01d00f1003e0008dac801700040058db3004600140098da91b5a02ec37c813500962f54683813f005a475c00780ec8017004c6d480210002008c0028dad002636a421d80ad0262002c619402182fe36e2009c00100262f546d680c70201004e0198347011a1cd4039400f801e02a2008c1f3018900166b8800517be004c03240059b56018400280111b15001600280f48023) (q (ReplayFast.packedGroup 3 0x2fb40688091010a3b240f981fd216a3d6403a4009800e0004001800b00362c9c04f8b968003002c00180090002000c0944001800e002c001801b00260244011800500f602c4000807507ba011c0fe85388003000402480110dbd004e00580030011001e00380011bea000c0134009803e02da001c00b00c2004c004800b0036000c7008091003a3b24689843f03360f4c005801b011a1c647008de10a1a017c03181f30be215da001c00b0036004c0488ec9004a1abc00b8003003a015c06580150032314461f814318210056005801b002a00845cb4015802a0086021809a802b023437a80b31556010c74f80288007) (ReplayFast.packedGroup 1 0x8c002800100fe356a000c00f000e000c03380010019001e00380030016006c004808f17b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31819 : (runProg 6 (evenMask 217) (s31819,get4 s31819 0) p31819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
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
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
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
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h72 h73 h74 h79 h82 h83 h85 h89 h100 h101 h111 h114 h115 h120 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u120 (R u112 (R u96 Z3310 96) 112) 120)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s31819 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4178,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1376,(R Z5259 u79 79),Z1376,Z1376⟩,⟨(R Z2238 u111 111),Z7006,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3252,(R (R Z7651 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨(R (R Z349 u67 67) u72 72),Z4390,(R (R Z349 u67 67) u72 72),(R (R Z349 u67 67) u72 72)⟩,⟨(R u96 Z1549 96),Z5620,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2399,Z7163,Z2399,Z2399⟩,⟨Z3493,Z7795,Z3493,Z3493⟩⟩,⟨⟨(R Z669 u73 73),Z4616,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6467 u21 21) u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2802,(R Z7406 u82 82),Z2802,Z2802⟩,Z3680⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z5057 u79 79),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R (R Z2029 u101 101) u111 111),(R Z6815 u83 83),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨Z3078,(R (R Z7512 u82 82) u89 89),Z3078,Z3078⟩,Z3879⟩⟩,⟨⟨⟨Z160,(R Z4226 u79 79),Z160,Z160⟩,⟨(R u32 Z1424 32),Z5318,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2275 112),(R (R Z7070 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3325,(R (R Z7675 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4458,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1581 32),Z5879,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2477 112),(R Z7314 u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3540⟩,⟨⟨Z721,Z4682,Z721,Z721⟩,⟨(R u37 Z1875 37),Z6686,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u120 Z2870 120),(R (R Z7432 u21 21) u85 85),(R u120 Z2870 120),(R u120 Z2870 120)⟩,Z3759⟩,⟨⟨Z1155,Z5083,Z1155,Z1155⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6843,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3109,(R Z7555 u82 82),Z3109,Z3109⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4274 u100 100),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1463,Z5420,Z1463,Z1463⟩,⟨(R u37 Z2315 37),(R (R Z7108 u21 21) u85 85),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3393,(R Z7694 u89 89),Z3393,Z3393⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4508,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1640 32),(R (R Z6121 u21 21) u85 85),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u120 Z2672 120),(R (R Z7342 u21 21) u85 85),(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3595⟩,⟨⟨Z830,(R Z4753 u72 72),Z830,Z830⟩,⟨(R u37 Z1931 37),Z6744,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7455,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3813⟩,⟨⟨(R u32 Z1212 32),Z5140,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u74 Z2169 74),(R (R Z6920 u21 21) u85 85),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3152 u121 121),(R (R Z7582 u83 83) u89 89),(R Z3152 u121 121),(R Z3152 u121 121)⟩,Z4074⟩⟩,⟨⟨⟨Z293,Z4334,Z293,Z293⟩,⟨(R (R Z1517 u85 85) u89 89),Z5482,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2359 48),Z7131,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3447,Z7753,Z3447,Z3447⟩⟩,⟨⟨Z622,(R Z4562 u100 100),Z622,Z622⟩,⟨Z1712,(R (R (R Z6354 u21 21) u82 82) u85 85),Z1712,Z1712⟩,⟨Z2754,Z7364,Z2754,Z2754⟩,Z3644⟩,⟨⟨Z991,(R (R Z4863 u72 72) u100 100),Z991,Z991⟩,⟨Z1976,Z6784,Z1976,Z1976⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7492 u82 82) u83 83),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3860⟩,⟨⟨Z1312,Z5185,Z1312,Z1312⟩,⟨Z2209,(R (R Z6975 u21 21) u85 85),Z2209,Z2209⟩,⟨Z3189,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3189,Z3189⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4190 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1385,(R Z5265 u79 79),Z1385,Z1385⟩,⟨(R u48 Z2243 48),Z7027,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7656 u21 21) u85 85),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z372,Z4402,Z372,Z372⟩,⟨(R u96 Z1559 96),Z5646,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),Z7168,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3500⟩,⟨⟨Z695,Z4630,Z695,Z695⟩,⟨Z1819,(R (R Z6485 u21 21) u85 85),Z1819,Z1819⟩,⟨(R Z2813 u51 51),(R (R Z7412 u83 83) u89 89),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3703⟩,⟨⟨Z1107,(R Z5062 u79 79),Z1107,Z1107⟩,⟨(R u48 Z2039 48),(R (R Z6820 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3086,(R (R Z7521 u82 82) u89 89),Z3086,Z3086⟩,Z3883⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4234 u79 79),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1431 32),Z5335,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2292 u100 100),(R (R Z7082 u82 82) u83 83),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3333,(R (R Z7679 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z518,(R Z4474 u100 100),Z518,Z518⟩,⟨(R u96 Z1602 96),(R (R Z5981 u21 21) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2483 112),(R Z7325 u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3557⟩,⟨⟨Z739,Z4692,Z739,Z739⟩,⟨(R u37 Z1885 37),Z6721,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2878 120),(R Z7437 u89 89),(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z3763⟩,⟨⟨Z1184,Z5097,Z1184,Z1184⟩,⟨(R (R Z2135 u73 73) u121 121),Z6871,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3125,(R (R (R Z7568 u21 21) u83 83) u85 85),Z3125,Z3125⟩,(R Z4014 u72 72)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4282,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1476,Z5434,Z1476,Z1476⟩,⟨Z2331,(R (R Z7113 u21 21) u85 85),Z2331,Z2331⟩,⟨Z3424,(R Z7701 u89 89),Z3424,Z3424⟩⟩,⟨⟨(R Z588 u10 10),Z4522,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1645 96),Z6135,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2686 49),(R Z7349 u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3616⟩,⟨⟨Z894,(R (R Z4768 u72 72) u79 79),Z894,Z894⟩,⟨Z1950,(R Z6766 u83 83),Z1950,Z1950⟩,⟨Z2985,Z7469,Z2985,Z2985⟩,Z3823⟩,⟨⟨(R u96 Z1232 96),Z5146,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u74 Z2178 74),Z6939,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3157 u121 121),(R Z7591 u83 83),(R Z3157 u121 121),(R Z3157 u121 121)⟩,Z4086⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4346,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1521 32),Z5502,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2363 48),Z7136,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3455,Z7757,Z3455,Z3455⟩⟩,⟨⟨Z634,(R Z4578 u100 100),Z634,Z634⟩,⟨Z1730,(R (R (R Z6402 u21 21) u83 83) u85 85),Z1730,Z1730⟩,⟨(R u120 Z2762 120),Z7381,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3651⟩,⟨⟨Z996,(R Z4904 u79 79),Z996,Z996⟩,⟨(R u37 Z1990 37),(R (R Z6795 u82 82) u89 89),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z3032,(R (R Z7499 u82 82) u83 83),Z3032,Z3032⟩,Z3864⟩,⟨⟨(R Z1330 u10 10),(R Z5211 u79 79),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2217,(R (R Z6979 u21 21) u85 85),Z2217,Z2217⟩,⟨(R Z3206 u128 128),(R (R (R Z7638 u21 21) u85 85) u89 89),(R Z3206 u128 128),(R Z3206 u128 128)⟩,(R Z4150 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4206 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1409 u89 89),(R (R Z5272 u79 79) u100 100),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2253 48),(R (R Z7056 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7667 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z378,Z4422,Z378,Z378⟩,⟨(R u32 Z1573 32),Z5717,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2409 48),(R Z7296 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3506⟩,⟨⟨(R u74 Z704 74),Z4650,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1826,(R Z6499 u89 89),Z1826,Z1826⟩,⟨(R u120 Z2821 120),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u120 Z2821 120),(R u120 Z2821 120)⟩,Z3710⟩,⟨⟨Z1137,(R Z5068 u79 79),Z1137,Z1137⟩,⟨(R u112 Z2058 112),(R (R Z6825 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3093,(R Z7528 u82 82),Z3093,Z3093⟩,(R Z3974 u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R Z4248 u79 79),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u96 Z1445 96),(R Z5379 u100 100),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u37 Z2306 37),(R Z7092 u82 82),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3351,(R (R Z7683 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4482,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1627 32),Z6022,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2516 113),(R (R Z7333 u21 21) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3564⟩,⟨⟨Z749,Z4722,Z749,Z749⟩,⟨(R u37 (R Z1893 u33 33) 37),(R Z6734 u82 82),(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R (R u120 Z2890 120) u128 128),Z7444,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩,Z3769⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5110,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2141,(R Z6888 u83 83),Z2141,Z2141⟩,⟨(R Z3131 u57 57),(R (R (R Z7573 u21 21) u83 83) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨Z261,Z4302,Z261,Z261⟩,⟨(R Z1488 u21 21),Z5446,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R Z2344 u111 111),(R (R Z7117 u21 21) u85 85),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3432,(R Z7727 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R u74 Z594 74),Z4536,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1650 96),(R (R Z6245 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u49 (R u37 Z2698 37) 49),Z7353,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,Z3620⟩,⟨⟨(R Z907 u50 50),(R Z4802 u72 72),(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1967,Z6770,Z1967,Z1967⟩,⟨(R (R Z2994 u114 114) u121 121),Z7476,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z3847⟩,⟨⟨(R u120 (R u96 Z1245 96) 120),Z5158,(R u120 (R u96 Z1245 96) 120),(R u120 (R u96 Z1245 96) 120)⟩,⟨Z2183,(R Z6949 u82 82),Z2183,Z2183⟩,⟨Z3167,(R Z7602 u83 83),Z3167,Z3167⟩,Z4102⟩⟩,⟨⟨⟨Z308,Z4366,Z308,Z308⟩,⟨(R u32 Z1531 32),Z5540,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2377 112),Z7141,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3462,Z7764,Z3462,Z3462⟩⟩,⟨⟨(R Z643 u9 9),(R Z4588 u100 100),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z6451 u21 21) u85 85) u89 89),(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨Z2769,Z7388,Z2769,Z2769⟩,Z3661⟩,⟨⟨Z1002,(R Z4926 u79 79),Z1002,Z1002⟩,⟨Z2009,(R Z6802 u82 82),Z2009,Z2009⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R (R Z7503 u21 21) u82 82) u85 85),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z3870⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z5230 u79 79),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2224,(R Z6983 u89 89),Z2224,Z2224⟩,⟨Z3211,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3211,Z3211⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z4216 u79 79) u100 100),Z141,Z141⟩,⟨(R u32 Z1414 32),(R Z5304 u79 79),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2260 48),Z7062,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3320,(R (R Z7671 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨(R u74 Z501 74),Z4438,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1577 32),Z5744,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2457 48),(R (R Z7307 u82 82) u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3527⟩,⟨⟨(R u74 Z714 74),Z4666,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1843,Z6583,Z1843,Z1843⟩,⟨Z2833,(R (R Z7428 u21 21) u85 85),Z2833,Z2833⟩,Z3733⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5073,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2084,(R Z6833 u89 89),Z2084,Z2084⟩,⟨(R Z3103 u128 128),(R Z7538 u82 82),(R Z3103 u128 128),(R Z3103 u128 128)⟩,(R (R Z3982 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4260,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1452 96),Z5392,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2311,(R Z7098 u83 83),Z2311,Z2311⟩,⟨Z3375,(R (R Z7687 u21 21) u85 85),Z3375,Z3375⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4492,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1633 32),(R (R Z6054 u21 21) u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2648,(R (R Z7338 u21 21) u85 85),Z2648,Z2648⟩,Z3578⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z4734 u72 72) u79 79),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1924,Z6738,Z1924,Z1924⟩,⟨Z2958,Z7450,Z2958,Z2958⟩,Z3793⟩,⟨⟨Z1201,Z5127,Z1201,Z1201⟩,⟨Z2164,Z6896,Z2164,Z2164⟩,⟨Z3139,(R (R (R Z7577 u21 21) u83 83) u85 85),Z3139,Z3139⟩,Z4058⟩⟩,⟨⟨⟨Z267,Z4318,Z267,Z267⟩,⟨Z1508,Z5459,Z1508,Z1508⟩,⟨(R u48 Z2349 48),(R Z7124 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3437,Z7737,Z3437,Z3437⟩⟩,⟨⟨(R u74 Z606 74),Z4550,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z6301 u21 21) u85 85),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2734,Z7358,Z2734,Z2734⟩,Z3637⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R Z4850 u72 72),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1971 u101 101),Z6776,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z3005,Z7487,Z3005,Z3005⟩,Z3854⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5171,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2202,(R Z6966 u83 83),Z2202,Z2202⟩,⟨Z3180,(R Z7617 u83 83),Z3180,Z3180⟩,(R Z4122 u79 79)⟩⟩,⟨⟨⟨(R Z322 u3 3),(R Z4382 u100 100),(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1535 32),Z5599,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2387 112),Z7158,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3467,Z7781,Z3467,Z3467⟩⟩,⟨⟨Z654,Z4600,Z654,Z654⟩,⟨Z1770,(R (R Z6457 u21 21) u85 85),Z1770,Z1770⟩,⟨(R u120 Z2776 120),(R (R (R Z7399 u21 21) u82 82) u85 85),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3668⟩,⟨⟨Z1014,Z4979,Z1014,Z1014⟩,⟨(R (R Z2024 u101 101) u111 111),(R Z6808 u83 83),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨Z3052,(R (R (R Z7508 u21 21) u82 82) u85 85),Z3052,Z3052⟩,Z3875⟩,⟨⟨Z1371,(R Z5247 u79 79),Z1371,Z1371⟩,⟨Z2231,Z6999,Z2231,Z2231⟩,⟨Z3235,(R (R Z7647 u21 21) u85 85),Z3235,Z3235⟩,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4182,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1380,(R Z5260 u79 79),Z1380,Z1380⟩,⟨(R Z2240 u111 111),Z7017,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3255,(R (R Z7653 u21 21) u85 85),Z3255,Z3255⟩⟩,⟨⟨(R (R (R Z351 u67 67) u72 72) u79 79),Z4392,(R (R (R Z351 u67 67) u72 72) u79 79),(R (R (R Z351 u67 67) u72 72) u79 79)⟩,⟨(R u96 Z1556 96),Z5624,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),Z7164,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3495,Z7796,Z3495,Z3495⟩⟩,⟨⟨(R (R Z670 u73 73) u79 79),Z4618,(R (R Z670 u73 73) u79 79),(R (R Z670 u73 73) u79 79)⟩,⟨(R (R Z1812 u100 100) u115 115),(R (R Z6469 u21 21) u85 85),(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨Z2803,(R Z7408 u82 82),Z2803,Z2803⟩,Z3697⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R Z5058 u79 79),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z2030,(R Z6816 u83 83),Z2030,Z2030⟩,⟨Z3080,(R (R Z7513 u82 82) u89 89),Z3080,Z3080⟩,Z3880⟩⟩,⟨⟨⟨Z161,(R Z4228 u79 79),Z161,Z161⟩,⟨(R u32 Z1425 32),Z5319,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2280 112),Z7073,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3326,(R (R Z7676 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4462,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1582 32),Z5883,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2478 112),(R Z7318 u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3543⟩,⟨⟨Z735,Z4686,Z735,Z735⟩,⟨(R u37 Z1879 37),(R Z6717 u82 82),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2872 120),(R (R Z7433 u21 21) u85 85),(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z3760⟩,⟨⟨Z1167,Z5089,Z1167,Z1167⟩,⟨Z2110,Z6850,Z2110,Z2110⟩,⟨Z3115,(R Z7559 u82 82),Z3115,Z3115⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4276 u100 100),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1466,Z5422,Z1466,Z1466⟩,⟨Z2318,(R (R Z7109 u21 21) u85 85),Z2318,Z2318⟩,⟨Z3394,(R Z7696 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R (R Z563 u67 67) u79 79),Z4510,(R (R Z563 u67 67) u79 79),(R (R Z563 u67 67) u79 79)⟩,⟨(R u32 Z1642 32),(R (R Z6122 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),(R Z7343 u89 89),(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4757 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u37 Z1934 37),Z6745,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7458,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3817⟩,⟨⟨(R u32 Z1215 32),Z5142,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u74 Z2171 74),(R Z6932 u82 82),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z3153 u121 121),(R (R Z7585 u83 83) u89 89),(R Z3153 u121 121),(R Z3153 u121 121)⟩,Z4078⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4336,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5483,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2360 48),Z7132,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3451,Z7754,Z3451,Z3451⟩⟩,⟨⟨Z628,(R Z4566 u100 100),Z628,Z628⟩,⟨Z1723,(R (R (R Z6355 u21 21) u82 82) u85 85),Z1723,Z1723⟩,⟨(R (R Z2755 u50 50) u56 56),Z7367,(R (R Z2755 u50 50) u56 56),(R (R Z2755 u50 50) u56 56)⟩,Z3645⟩,⟨⟨Z992,(R Z4871 u72 72),Z992,Z992⟩,⟨Z1977,Z6786,Z1977,Z1977⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7494 u82 82) u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3861⟩,⟨⟨Z1314,Z5186,Z1314,Z1314⟩,⟨Z2211,(R (R Z6976 u21 21) u85 85),Z2211,Z2211⟩,⟨Z3190,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3190,Z3190⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R Z4194 u79 79),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1405,(R Z5266 u79 79),Z1405,Z1405⟩,⟨(R u48 Z2247 48),Z7028,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3262 u111 111) u128 128),(R (R Z7657 u21 21) u85 85),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨Z374,Z4410,Z374,Z374⟩,⟨(R u96 Z1560 96),Z5658,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2406 48),Z7169,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3501⟩,⟨⟨(R Z697 u10 10),Z4638,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1820,(R (R Z6489 u21 21) u85 85),Z1820,Z1820⟩,⟨(R u120 Z2815 120),(R Z7416 u83 83),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3704⟩,⟨⟨Z1112,(R (R Z5063 u79 79) u100 100),Z1112,Z1112⟩,⟨(R u48 Z2041 48),(R (R Z6822 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3087,(R Z7522 u82 82),Z3087,Z3087⟩,Z3884⟩⟩,⟨⟨⟨(R Z165 u3 3),(R Z4236 u79 79),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1432 32),Z5364,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2295,(R (R (R Z7083 u21 21) u82 82) u85 85),Z2295,Z2295⟩,⟨Z3335,(R (R Z7680 u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z519,(R Z4476 u100 100),Z519,Z519⟩,⟨(R u96 Z1603 96),(R (R Z5983 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2485 112),(R Z7326 u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3559⟩,⟨⟨Z745,Z4698,Z745,Z745⟩,⟨(R u37 Z1886 37),Z6725,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u120 Z2882 120),(R Z7441 u89 89),(R u120 Z2882 120),(R u120 Z2882 120)⟩,Z3764⟩,⟨⟨Z1194,Z5101,Z1194,Z1194⟩,⟨Z2136,Z6872,Z2136,Z2136⟩,⟨(R Z3126 u57 57),(R (R (R Z7569 u21 21) u83 83) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4286,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨Z1478,Z5435,Z1478,Z1478⟩,⟨Z2340,(R (R Z7114 u21 21) u85 85),Z2340,Z2340⟩,⟨Z3427,(R Z7703 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z590,Z4526,Z590,Z590⟩,⟨(R u96 Z1646 96),Z6159,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u49 (R u37 Z2687 37) 49),(R Z7350 u89 89),(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩,Z3617⟩,⟨⟨Z895,(R (R Z4773 u72 72) u79 79),Z895,Z895⟩,⟨Z1962,(R (R Z6767 u21 21) u85 85),Z1962,Z1962⟩,⟨Z2988,Z7470,Z2988,Z2988⟩,Z3825⟩,⟨⟨(R u120 (R u96 Z1236 96) 120),Z5147,(R u120 (R u96 Z1236 96) 120),(R u120 (R u96 Z1236 96) 120)⟩,⟨(R u74 Z2180 74),Z6940,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3158,(R Z7595 u83 83),Z3158,Z3158⟩,Z4090⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),Z4350,(R (R Z299 u66 66) u72 72),(R (R Z299 u66 66) u72 72)⟩,⟨(R u32 Z1522 32),Z5516,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2364 48),Z7138,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3456,Z7759,Z3456,Z3456⟩⟩,⟨⟨Z638,(R Z4582 u100 100),Z638,Z638⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R (R Z6403 u21 21) u83 83) u85 85),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u120 Z2763 120),Z7384,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3656⟩,⟨⟨Z997,Z4910,Z997,Z997⟩,⟨(R u37 Z1993 37),(R Z6796 u82 82),(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z3035,(R (R Z7500 u82 82) u83 83),Z3035,Z3035⟩,Z3866⟩,⟨⟨(R Z1333 u10 10),(R Z5217 u79 79),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2218,(R (R Z6980 u21 21) u85 85),Z2218,Z2218⟩,⟨(R Z3207 u128 128),(R (R (R Z7639 u21 21) u85 85) u89 89),(R Z3207 u128 128),(R Z3207 u128 128)⟩,(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4210 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z5280 u79 79),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2254 48),(R Z7057 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3317,(R (R Z7668 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z379,Z4426,Z379,Z379⟩,⟨(R u32 Z1574 32),Z5720,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2410 48),Z7297,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3509⟩,⟨⟨Z705,Z4652,Z705,Z705⟩,⟨Z1828,Z6549,Z1828,Z1828⟩,⟨(R u120 Z2822 120),(R (R Z7424 u21 21) u85 85),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3716⟩,⟨⟨Z1141,(R Z5070 u79 79),Z1141,Z1141⟩,⟨(R u120 (R u112 Z2064 112) 120),(R (R Z6826 u21 21) u85 85),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨Z3094,(R Z7529 u82 82),Z3094,Z3094⟩,(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R Z4250 u79 79),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u96 Z1446 96),Z5382,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2307,(R (R (R Z7095 u21 21) u83 83) u85 85),Z2307,Z2307⟩,⟨Z3352,(R (R Z7684 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4484,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1628 32),Z6026,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2517 113),(R (R Z7334 u21 21) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3566⟩,⟨⟨Z777,Z4726,Z777,Z777⟩,⟨(R u37 (R Z1894 u33 33) 37),(R Z6735 u83 83),(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨(R (R u120 Z2891 120) u128 128),Z7446,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩,Z3771⟩,⟨⟨(R Z1198 u85 85),Z5118,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2144,(R (R Z6889 u21 21) u85 85),Z2144,Z2144⟩,⟨Z3133,(R (R (R Z7574 u21 21) u83 83) u85 85),Z3133,Z3133⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨Z262,Z4306,Z262,Z262⟩,⟨Z1489,Z5456,Z1489,Z1489⟩,⟨(R (R Z2345 u101 101) u111 111),(R Z7118 u89 89),(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,⟨Z3433,(R Z7730 u89 89),Z3433,Z3433⟩⟩,⟨⟨(R u74 Z595 74),Z4542,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1652 96),(R (R Z6246 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2708 113),Z7355,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3632⟩,⟨⟨(R Z908 u50 50),(R Z4812 u72 72),(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1968,Z6772,Z1968,Z1968⟩,⟨(R (R Z2996 u114 114) u121 121),Z7482,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z3848⟩,⟨⟨Z1255,Z5160,Z1255,Z1255⟩,⟨Z2189,(R Z6954 u82 82),Z2189,Z2189⟩,⟨Z3175,(R Z7603 u83 83),Z3175,Z3175⟩,Z4110⟩⟩,⟨⟨⟨Z309,Z4370,Z309,Z309⟩,⟨(R u32 Z1532 32),Z5541,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2378 112),Z7142,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3463,Z7766,Z3463,Z3463⟩⟩,⟨⟨(R Z644 u9 9),Z4590,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R Z6453 u21 21) u85 85),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨Z2770,Z7392,Z2770,Z2770⟩,Z3663⟩,⟨⟨Z1004,(R Z4932 u79 79),Z1004,Z1004⟩,⟨Z2010,(R Z6804 u82 82),Z2010,Z2010⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R (R Z7505 u21 21) u82 82) u85 85),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z3872⟩,⟨⟨Z1360,(R Z5235 u79 79),Z1360,Z1360⟩,⟨Z2225,(R Z6987 u89 89),Z2225,Z2225⟩,⟨Z3222,(R (R Z7643 u21 21) u85 85),Z3222,Z3222⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨Z152,(R Z4218 u79 79),Z152,Z152⟩,⟨(R u32 Z1418 32),(R Z5305 u79 79),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2261 48),Z7063,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3321,(R (R Z7672 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u74 Z504 74),Z4442,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1578 32),Z5745,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2458 48),(R (R (R Z7308 u21 21) u82 82) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3530⟩,⟨⟨(R u74 Z715 74),Z4668,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1844,Z6585,Z1844,Z1844⟩,⟨(R Z2839 u115 115),(R (R Z7429 u21 21) u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3735⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5077,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6835 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3104 u128 128),(R Z7547 u82 82),(R Z3104 u128 128),(R Z3104 u128 128)⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4262,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1456 96),Z5396,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u37 Z2312 37),(R Z7101 u83 83),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3384,(R Z7688 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z548,Z4494,Z548,Z548⟩,⟨(R u32 Z1634 32),(R (R Z6055 u21 21) u85 85),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u56 56),(R (R Z7339 u21 21) u85 85),(R (R (R Z2650 u50 50) u51 51) u56 56),(R (R (R Z2650 u50 50) u51 51) u56 56)⟩,Z3589⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4738 u72 72),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u37 Z1925 37),Z6739,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2959,Z7451,Z2959,Z2959⟩,Z3794⟩,⟨⟨(R u32 Z1203 32),Z5133,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u74 Z2166 74),Z6897,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3141,(R (R Z7578 u83 83) u89 89),Z3141,Z3141⟩,Z4062⟩⟩,⟨⟨⟨Z269,Z4322,Z269,Z269⟩,⟨(R (R Z1513 u85 85) u89 89),Z5473,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2350 48),(R Z7126 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3439,Z7738,Z3439,Z3439⟩⟩,⟨⟨Z616,(R Z4554 u100 100),Z616,Z616⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6302 u21 21) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2742,Z7359,Z2742,Z2742⟩,Z3639⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z4851 u72 72),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1972 u101 101),Z6777,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z3006,(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),Z3006,Z3006⟩,Z3855⟩,⟨⟨Z1307,Z5173,Z1307,Z1307⟩,⟨Z2203,(R (R (R Z6971 u21 21) u85 85) u89 89),Z2203,Z2203⟩,⟨Z3181,(R Z7619 u83 83),Z3181,Z3181⟩,(R Z4124 u79 79)⟩⟩,⟨⟨⟨(R Z326 u3 3),(R Z4384 u100 100),(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1546 96),Z5600,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2388 112),Z7159,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3488,Z7783,Z3488,Z3488⟩⟩,⟨⟨(R (R Z665 u73 73) u79 79),Z4602,(R (R Z665 u73 73) u79 79),(R (R Z665 u73 73) u79 79)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6459 u21 21) u85 85),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2780,(R Z7401 u82 82),Z2780,Z2780⟩,Z3670⟩,⟨⟨Z1015,Z4985,Z1015,Z1015⟩,⟨(R (R Z2025 u101 101) u111 111),(R Z6809 u83 83),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨Z3054,(R (R (R Z7509 u21 21) u82 82) u85 85),Z3054,Z3054⟩,Z3876⟩,⟨⟨Z1372,(R (R Z5248 u79 79) u100 100),Z1372,Z1372⟩,⟨Z2235,Z7000,Z2235,Z2235⟩,⟨Z3236,(R (R Z7648 u21 21) u85 85),Z3236,Z3236⟩,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z4184,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨Z1382,(R Z5262 u79 79),Z1382,Z1382⟩,⟨(R Z2241 u111 111),Z7022,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7654 u21 21) u85 85),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z352 u67 67) u79 79),Z4394,(R (R Z352 u67 67) u79 79),(R (R Z352 u67 67) u79 79)⟩,⟨(R u96 Z1557 96),Z5627,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2403 48),Z7165,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3496,Z7827,Z3496,Z3496⟩⟩,⟨⟨Z671,Z4626,Z671,Z671⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R Z6474 u21 21) u85 85),(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,⟨Z2807,(R Z7410 u82 82),Z2807,Z2807⟩,Z3699⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R Z5059 u79 79),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u48 Z2032 48),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3081,(R (R Z7516 u82 82) u89 89),Z3081,Z3081⟩,Z3881⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4230 u79 79),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u32 Z1426 32),Z5322,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2281 112),Z7076,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3327,(R (R Z7677 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4466,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1599 96),Z5951,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2480 112),(R (R (R Z7320 u21 21) u83 83) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3553⟩,⟨⟨Z736,Z4688,Z736,Z736⟩,⟨(R u37 Z1880 37),(R Z6718 u83 83),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2873 120),(R Z7434 u89 89),(R u120 Z2873 120),(R u120 Z2873 120)⟩,Z3761⟩,⟨⟨(R Z1172 u21 21),Z5091,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6869,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3120,(R Z7563 u82 82),Z3120,Z3120⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4278,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1472,Z5423,Z1472,Z1472⟩,⟨Z2327,(R (R Z7111 u21 21) u85 85),Z2327,Z2327⟩,⟨Z3395,(R Z7698 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R Z4514 u100 100),(R (R (R Z564 u67 67) u73 73) u79 79),(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨(R u96 Z1643 96),(R (R Z6123 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2681,(R Z7344 u89 89),Z2681,Z2681⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4763 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1937,Z6746,Z1937,Z1937⟩,⟨(R (R Z2971 u50 50) u57 57),Z7459,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3820⟩,⟨⟨(R u32 Z1218 32),Z5143,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u74 Z2172 74),(R (R Z6934 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3154 u121 121),(R Z7588 u83 83),(R Z3154 u121 121),(R Z3154 u121 121)⟩,Z4080⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4338,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨Z1519,Z5487,Z1519,Z1519⟩,⟨(R u48 Z2361 48),Z7133,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3452,Z7755,Z3452,Z3452⟩⟩,⟨⟨Z632,(R Z4568 u100 100),Z632,Z632⟩,⟨Z1725,(R Z6399 u82 82),Z1725,Z1725⟩,⟨(R (R Z2757 u50 50) u56 56),Z7368,(R (R Z2757 u50 50) u56 56),(R (R Z2757 u50 50) u56 56)⟩,Z3647⟩,⟨⟨Z993,(R Z4875 u72 72),Z993,Z993⟩,⟨(R u37 Z1988 37),(R (R Z6793 u82 82) u83 83),(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7497 u82 82) u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3862⟩,⟨⟨Z1316,(R Z5197 u79 79),Z1316,Z1316⟩,⟨Z2212,(R (R Z6977 u21 21) u85 85),Z2212,Z2212⟩,⟨Z3201,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3201,Z3201⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4198 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z5267 u79 79),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2248 48),Z7030,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7658 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z375,Z4414,Z375,Z375⟩,⟨(R u96 Z1561 96),(R Z5666 u100 100),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2407 48),(R Z7294 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3503⟩,⟨⟨(R u74 Z702 74),Z4642,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1821,(R (R Z6490 u21 21) u85 85),Z1821,Z1821⟩,⟨(R u120 Z2816 120),(R Z7421 u83 83),(R u120 Z2816 120),(R u120 Z2816 120)⟩,Z3706⟩,⟨⟨Z1114,(R Z5064 u79 79),Z1114,Z1114⟩,⟨(R u48 Z2045 48),(R (R Z6823 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3088,(R Z7525 u82 82),Z3088,Z3088⟩,Z3885⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z4242 u79 79),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u96 Z1440 96),Z5365,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u37 Z2304 37),(R Z7089 u82 82),(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨Z3337,(R (R Z7681 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z522,Z4478,Z522,Z522⟩,⟨(R u96 Z1605 96),Z6014,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R u112 (R Z2487 u111 111) 112) u128 128),(R Z7330 u83 83),(R (R u112 (R Z2487 u111 111) 112) u128 128),(R (R u112 (R Z2487 u111 111) 112) u128 128)⟩,Z3560⟩,⟨⟨Z747,Z4702,Z747,Z747⟩,⟨(R u37 Z1887 37),Z6726,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R u120 Z2885 120),(R Z7442 u89 89),(R u120 Z2885 120),(R u120 Z2885 120)⟩,Z3765⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5103,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2138,Z6874,Z2138,Z2138⟩,⟨(R Z3128 u57 57),(R (R (R Z7571 u21 21) u83 83) u85 85),(R Z3128 u57 57),(R Z3128 u57 57)⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨Z247,Z4290,Z247,Z247⟩,⟨Z1482,Z5438,Z1482,Z1482⟩,⟨(R (R Z2342 u101 101) u111 111),(R (R Z7115 u21 21) u85 85),(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,⟨Z3428,(R Z7716 u89 89),Z3428,Z3428⟩⟩,⟨⟨(R Z591 u10 10),Z4530,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1648 96),Z6163,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u49 Z2692 49),(R Z7351 u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3618⟩,⟨⟨Z897,(R (R Z4779 u72 72) u79 79),Z897,Z897⟩,⟨Z1963,(R Z6768 u89 89),Z1963,Z1963⟩,⟨Z2991,Z7471,Z2991,Z2991⟩,Z3830⟩,⟨⟨(R u96 Z1238 96),(R Z5152 u100 100),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u74 Z2181 74),(R (R Z6946 u82 82) u83 83),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3163,(R Z7598 u83 83),Z3163,Z3163⟩,Z4094⟩⟩,⟨⟨⟨Z300,Z4358,Z300,Z300⟩,⟨(R u32 Z1523 32),Z5525,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2375 112),Z7139,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3458,Z7761,Z3458,Z3458⟩⟩,⟨⟨(R Z640 u9 9),(R Z4584 u100 100),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R (R Z6449 u21 21) u85 85) u89 89),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u120 Z2764 120),Z7385,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3658⟩,⟨⟨Z998,Z4916,Z998,Z998⟩,⟨Z1996,(R Z6797 u82 82),Z1996,Z1996⟩,⟨Z3044,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z3044,Z3044⟩,Z3868⟩,⟨⟨(R u74 Z1349 74),(R Z5224 u79 79),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2219,(R (R Z6981 u21 21) u85 85),Z2219,Z2219⟩,⟨(R Z3208 u128 128),(R (R (R Z7640 u21 21) u85 85) u89 89),(R Z3208 u128 128),(R Z3208 u128 128)⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4212 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z5287 u79 79),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2255 48),Z7058,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3318,(R (R Z7669 u21 21) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u74 Z497 74),(R Z4430 u100 100),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1575 32),Z5727,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2411 48),Z7298,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3510⟩,⟨⟨Z706,Z4654,Z706,Z706⟩,⟨Z1830,Z6574,Z1830,Z1830⟩,⟨(R u120 Z2823 120),(R (R Z7425 u21 21) u85 85),(R u120 Z2823 120),(R u120 Z2823 120)⟩,Z3719⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z5071 u79 79),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u120 (R u112 Z2070 112) 120),(R (R Z6827 u21 21) u85 85),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R Z3099 u128 128),(R Z7533 u82 82),(R Z3099 u128 128),(R Z3099 u128 128)⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),Z4254,(R (R (R Z192 u67 67) u72 72) u100 100),(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨(R u96 Z1450 96),Z5385,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2308,(R (R Z7096 u83 83) u89 89),Z2308,Z2308⟩,⟨Z3357,(R (R Z7685 u21 21) u85 85),Z3357,Z3357⟩⟩,⟨⟨(R Z535 u9 9),Z4486,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1629 32),(R Z6046 u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R Z7336 u21 21) u85 85),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,Z3572⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4730,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u37 (R Z1896 u33 33) 37),(R (R Z6736 u21 21) u85 85),(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R (R u120 Z2892 120) u128 128),Z7447,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩,Z3773⟩,⟨⟨(R Z1199 u83 83),Z5119,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R Z2159 u10 10),(R Z6890 u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3134,(R (R (R Z7575 u21 21) u83 83) u85 85),Z3134,Z3134⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨Z263,Z4310,Z263,Z263⟩,⟨(R Z1490 u21 21),Z5457,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R (R Z2347 u101 101) u111 111),(R Z7119 u89 89),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨Z3434,(R Z7732 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z600,Z4546,Z600,Z600⟩,⟨(R u96 Z1653 96),Z6274,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2712 113),Z7356,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3633⟩,⟨⟨Z941,(R Z4819 u72 72),Z941,Z941⟩,⟨Z1969,Z6773,Z1969,Z1969⟩,⟨(R (R Z2997 u114 114) u121 121),Z7483,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z3849⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5164,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2193,(R (R (R Z6959 u21 21) u83 83) u85 85),Z2193,Z2193⟩,⟨Z3176,(R Z7604 u83 83),Z3176,Z3176⟩,Z4114⟩⟩,⟨⟨⟨Z310,Z4374,Z310,Z310⟩,⟨(R u32 Z1533 32),(R Z5544 u100 100),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2385 112),Z7143,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3464,Z7768,Z3464,Z3464⟩⟩,⟨⟨Z652,Z4594,Z652,Z652⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z6454 u21 21) u85 85),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u120 Z2774 120),Z7395,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3665⟩,⟨⟨Z1005,(R Z4935 u79 79),Z1005,Z1005⟩,⟨Z2013,(R (R (R Z6806 u21 21) u83 83) u85 85),Z2013,Z2013⟩,⟨(R Z3050 u115 115),(R (R (R Z7506 u21 21) u82 82) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z3873⟩,⟨⟨Z1362,(R Z5241 u79 79),Z1362,Z1362⟩,⟨Z2229,Z6996,Z2229,Z2229⟩,⟨Z3233,(R (R Z7645 u21 21) u85 85),Z3233,Z3233⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4220 u79 79),Z158,Z158⟩,⟨(R u32 Z1419 32),(R Z5306 u79 79),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),Z7065,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3322,(R (R Z7673 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4446,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1579 32),Z5746,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2461 48),(R (R Z7309 u82 82) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3531⟩,⟨⟨(R u74 Z716 74),Z4670,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u37 Z1873 37),Z6587,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u120 Z2867 120),(R (R Z7430 u21 21) u85 85),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3756⟩,⟨⟨Z1148,Z5079,Z1148,Z1148⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6837 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3105,(R Z7551 u82 82),Z3105,Z3105⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4266,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u96 Z1457 96),Z5411,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u37 Z2313 37),(R Z7103 u83 83),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3385,(R Z7691 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z4502,(R (R (R Z559 u67 67) u73 73) u79 79),(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R u32 Z1636 32),Z6090,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u56 56),(R (R Z7340 u21 21) u85 85),(R (R (R Z2651 u50 50) u51 51) u56 56),(R (R (R Z2651 u50 50) u51 51) u56 56)⟩,Z3591⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z4744 u72 72),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u37 Z1927 37),Z6742,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨Z2962,Z7452,Z2962,Z2962⟩,Z3799⟩,⟨⟨(R u32 Z1206 32),(R Z5138 u100 100),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2167,Z6899,Z2167,Z2167⟩,⟨Z3147,(R (R Z7579 u83 83) u89 89),Z3147,Z3147⟩,Z4066⟩⟩,⟨⟨⟨Z272,Z4326,Z272,Z272⟩,⟨(R (R Z1514 u85 85) u89 89),Z5480,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2351 48),(R Z7127 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3445,Z7739,Z3445,Z3445⟩⟩,⟨⟨Z618,(R Z4556 u100 100),Z618,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6315,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2743,Z7360,Z2743,Z2743⟩,Z3641⟩,⟨⟨Z989,(R Z4854 u72 72),Z989,Z989⟩,⟨(R Z1973 u101 101),(R (R Z6781 u21 21) u85 85),(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨Z3009,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3009,Z3009⟩,Z3858⟩,⟨⟨Z1309,Z5178,Z1309,Z1309⟩,⟨Z2204,(R (R Z6972 u21 21) u85 85),Z2204,Z2204⟩,⟨Z3182,(R Z7621 u83 83),Z3182,Z3182⟩,Z4130⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u72 72) u79 79),Z4386,(R (R (R Z347 u67 67) u72 72) u79 79),(R (R (R Z347 u67 67) u72 72) u79 79)⟩,⟨(R u96 Z1547 96),Z5603,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2389 112),Z7160,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3489,Z7785,Z3489,Z3489⟩⟩,⟨⟨(R (R Z666 u73 73) u79 79),Z4610,(R (R Z666 u73 73) u79 79),(R (R Z666 u73 73) u79 79)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6465 u21 21) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z2785 u114 114),(R Z7402 u82 82),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3672⟩,⟨⟨Z1035,Z5007,Z1035,Z1035⟩,⟨(R (R Z2027 u101 101) u111 111),(R Z6812 u83 83),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨Z3075,(R (R (R Z7510 u21 21) u82 82) u85 85),Z3075,Z3075⟩,Z3877⟩,⟨⟨Z1374,(R Z5253 u79 79),Z1374,Z1374⟩,⟨(R Z2236 u111 111),Z7003,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3248,(R (R Z7649 u21 21) u85 85),Z3248,Z3248⟩,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4186,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1383,(R Z5263 u79 79),Z1383,Z1383⟩,⟨Z2242,Z7023,Z2242,Z2242⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7655 u21 21) u85 85),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z354,Z4398,Z354,Z354⟩,⟨(R u96 Z1558 96),Z5631,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2404 48),Z7167,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3498⟩,⟨⟨(R Z694 u10 10),Z4628,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R Z6481 u21 21) u85 85),(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨(R (R Z2810 u51 51) u56 56),(R (R (R Z7411 u21 21) u83 83) u85 85),(R (R Z2810 u51 51) u56 56),(R (R Z2810 u51 51) u56 56)⟩,Z3701⟩,⟨⟨Z1095,(R Z5061 u79 79),Z1095,Z1095⟩,⟨(R u48 Z2035 48),(R (R Z6819 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3082,(R (R Z7520 u82 82) u89 89),Z3082,Z3082⟩,Z3882⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4232 u79 79),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u32 Z1430 32),Z5333,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2287 112),Z7078,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3328,(R (R Z7678 u21 21) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z512,Z4470,Z512,Z512⟩,⟨(R u96 Z1600 96),Z5966,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2481 112),(R Z7323 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3555⟩,⟨⟨Z737,Z4690,Z737,Z737⟩,⟨(R u37 Z1881 37),(R (R Z6719 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u120 Z2876 120),(R Z7435 u89 89),(R u120 Z2876 120),(R u120 Z2876 120)⟩,Z3762⟩,⟨⟨Z1173,Z5093,Z1173,Z1173⟩,⟨(R (R Z2134 u73 73) u121 121),Z6870,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3121,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z3121,Z3121⟩,(R (R Z4010 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4280,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1473,Z5432,Z1473,Z1473⟩,⟨Z2328,(R (R Z7112 u21 21) u85 85),Z2328,Z2328⟩,⟨Z3397,(R Z7699 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z565,Z4518,Z565,Z565⟩,⟨(R u96 Z1644 96),(R Z6127 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2682 49),(R Z7346 u89 89),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4767 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1943,(R Z6765 u82 82),Z1943,Z1943⟩,⟨Z2984,Z7460,Z2984,Z2984⟩,Z3821⟩,⟨⟨(R u96 Z1229 96),Z5145,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u74 Z2177 74),Z6936,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3156 u121 121),(R Z7590 u83 83),(R Z3156 u121 121),(R Z3156 u121 121)⟩,(R Z4082 u100 100)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4342,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R u32 Z1520 32),Z5501,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2362 48),Z7135,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3454,Z7756,Z3454,Z3454⟩⟩,⟨⟨Z633,(R Z4570 u100 100),Z633,Z633⟩,⟨Z1727,(R (R (R Z6401 u21 21) u83 83) u85 85),Z1727,Z1727⟩,⟨(R Z2759 u50 50),Z7369,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3649⟩,⟨⟨Z995,(R Z4878 u72 72),Z995,Z995⟩,⟨(R u37 Z1989 37),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z3031,(R (R Z7498 u82 82) u83 83),Z3031,Z3031⟩,Z3863⟩,⟨⟨Z1322,(R Z5203 u79 79),Z1322,Z1322⟩,⟨Z2214,(R (R Z6978 u21 21) u85 85),Z2214,Z2214⟩,⟨(R Z3205 u128 128),(R (R (R Z7637 u21 21) u85 85) u89 89),(R Z3205 u128 128),(R Z3205 u128 128)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4202 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z5271 u79 79) u100 100),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2249 48),Z7053,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7659 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z377,Z4418,Z377,Z377⟩,⟨Z1572,(R Z5712 u100 100),Z1572,Z1572⟩,⟨(R u48 Z2408 48),(R (R Z7295 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3505⟩,⟨⟨(R u74 Z703 74),Z4646,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1822,(R Z6498 u89 89),Z1822,Z1822⟩,⟨(R u120 Z2817 120),(R Z7422 u83 83),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3708⟩,⟨⟨(R Z1119 u21 21),(R Z5065 u79 79),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u48 Z2048 48),(R (R Z6824 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3092,(R Z7526 u82 82),Z3092,Z3092⟩,Z3886⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R Z4246 u79 79),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u96 Z1444 96),Z5368,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2305,(R Z7091 u82 82),Z2305,Z2305⟩,⟨Z3339,(R (R Z7682 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z531,Z4480,Z531,Z531⟩,⟨(R u96 Z1607 96),Z6018,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R Z7332 u21 21) u85 85) u89 89),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3561⟩,⟨⟨Z748,Z4706,Z748,Z748⟩,⟨(R u37 Z1891 37),Z6732,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z7443 u89 89),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,Z3767⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5104,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2139,Z6878,Z2139,Z2139⟩,⟨(R Z3130 u57 57),(R (R (R Z7572 u21 21) u83 83) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨Z255,Z4294,Z255,Z255⟩,⟨Z1485,Z5443,Z1485,Z1485⟩,⟨(R (R Z2343 u101 101) u111 111),(R (R Z7116 u21 21) u85 85),(R (R Z2343 u101 101) u111 111),(R (R Z2343 u101 101) u111 111)⟩,⟨Z3430,(R Z7721 u89 89),Z3430,Z3430⟩⟩,⟨⟨(R u74 Z593 74),Z4534,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1649 96),Z6166,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u49 (R u37 Z2693 37) 49),(R Z7352 u89 89),(R u49 (R u37 Z2693 37) 49),(R u49 (R u37 Z2693 37) 49)⟩,Z3619⟩,⟨⟨(R Z906 u50 50),(R Z4794 u72 72),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1966,Z6769,Z1966,Z1966⟩,⟨(R (R Z2993 u114 114) u121 121),Z7473,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3842⟩,⟨⟨(R u120 (R u96 Z1242 96) 120),Z5157,(R u120 (R u96 Z1242 96) 120),(R u120 (R u96 Z1242 96) 120)⟩,⟨(R u74 Z2182 74),(R (R (R Z6947 u21 21) u82 82) u85 85),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3166,(R Z7601 u83 83),Z3166,Z3166⟩,Z4098⟩⟩,⟨⟨⟨Z302,Z4362,Z302,Z302⟩,⟨(R u32 Z1530 32),Z5537,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2376 112),Z7140,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3460,Z7763,Z3460,Z3460⟩⟩,⟨⟨(R Z641 u9 9),(R Z4586 u100 100),(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R (R Z6450 u21 21) u85 85) u89 89),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2768,Z7386,Z2768,Z2768⟩,Z3660⟩,⟨⟨Z999,(R Z4924 u79 79),Z999,Z999⟩,⟨Z2002,(R Z6800 u82 82),Z2002,Z2002⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R (R Z7502 u21 21) u82 82) u85 85),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z3869⟩,⟨⟨(R u74 Z1352 74),(R Z5228 u79 79),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2223,(R Z6982 u89 89),Z2223,Z2223⟩,⟨(R Z3210 u128 128),(R (R (R Z7641 u21 21) u85 85) u89 89),(R Z3210 u128 128),(R Z3210 u128 128)⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4214 u79 79) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1413,(R Z5298 u79 79),Z1413,Z1413⟩,⟨(R u48 Z2259 48),Z7059,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3319,(R (R Z7670 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R u74 Z498 74),Z4434,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1576 32),Z5738,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2456 48),Z7305,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3514⟩,⟨⟨Z707,Z4662,Z707,Z707⟩,⟨Z1834,Z6579,Z1834,Z1834⟩,⟨Z2827,(R (R Z7427 u21 21) u85 85),Z2827,Z2827⟩,Z3724⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z5072 u79 79),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2083,(R (R Z6828 u21 21) u85 85),Z2083,Z2083⟩,⟨(R Z3101 u128 128),(R Z7537 u82 82),(R Z3101 u128 128),(R Z3101 u128 128)⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨Z194,Z4258,Z194,Z194⟩,⟨(R u96 Z1451 96),Z5389,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u37 Z2310 37),(R Z7097 u83 83),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3372,(R (R Z7686 u21 21) u85 85),Z3372,Z3372⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4490,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1632 32),(R (R Z6053 u21 21) u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2628,(R (R Z7337 u21 21) u85 85),Z2628,Z2628⟩,Z3575⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4732,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u37 (R Z1897 u33 33) 37),(R Z6737 u89 89),(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨Z2946,Z7448,Z2946,Z2946⟩,Z3774⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5122,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R Z2162 u10 10),Z6892,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3135,(R (R (R Z7576 u21 21) u83 83) u85 85),Z3135,Z3135⟩,(R Z4054 u79 79)⟩⟩,⟨⟨⟨Z264,Z4314,Z264,Z264⟩,⟨Z1502,Z5458,Z1502,Z1502⟩,⟨Z2348,(R Z7122 u89 89),Z2348,Z2348⟩,⟨Z3436,Z7736,Z3436,Z3436⟩⟩,⟨⟨(R u74 Z605 74),Z4548,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1655 96),Z6282,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2718 113),Z7357,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3635⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R Z4833 u72 72),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1970,Z6775,Z1970,Z1970⟩,⟨Z2999,Z7485,Z2999,Z2999⟩,Z3852⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5167,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2200,(R Z6961 u83 83),Z2200,Z2200⟩,⟨Z3179,(R Z7616 u83 83),Z3179,Z3179⟩,Z4118⟩⟩,⟨⟨⟨Z320,Z4378,Z320,Z320⟩,⟨(R u32 Z1534 32),Z5592,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2386 112),Z7156,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3465,Z7780,Z3465,Z3465⟩⟩,⟨⟨Z653,Z4598,Z653,Z653⟩,⟨Z1765,(R (R Z6455 u21 21) u85 85),Z1765,Z1765⟩,⟨(R u120 Z2775 120),Z7397,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3666⟩,⟨⟨Z1008,Z4972,Z1008,Z1008⟩,⟨Z2022,(R (R Z6807 u83 83) u89 89),Z2022,Z2022⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R (R Z7507 u21 21) u82 82) u85 85),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z3874⟩,⟨⟨Z1368,(R Z5242 u79 79),Z1368,Z1368⟩,⟨Z2230,Z6998,Z2230,Z2230⟩,⟨Z3234,(R (R Z7646 u21 21) u85 85),Z3234,Z3234⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4222 u79 79),Z159,Z159⟩,⟨(R u32 Z1420 32),Z5316,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2274 112),Z7066,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3323,(R (R Z7674 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4450,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1580 32),Z5797,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2471 48),(R Z7311 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3536⟩,⟨⟨Z717,Z4674,Z717,Z717⟩,⟨(R u37 Z1874 37),Z6675,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u120 Z2869 120),(R (R Z7431 u21 21) u85 85),(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z3758⟩,⟨⟨Z1154,Z5080,Z1154,Z1154⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6842,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3108,(R Z7553 u82 82),Z3108,Z3108⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4270,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1458 96),Z5416,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2314,(R (R (R Z7107 u21 21) u85 85) u89 89),Z2314,Z2314⟩,⟨Z3392,(R Z7693 u89 89),Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z4506,(R (R (R Z560 u67 67) u73 73) u79 79),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R u32 Z1638 32),(R Z6115 u82 82),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7341 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3594⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z4751 u72 72) u79 79),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u37 Z1930 37),Z6743,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2965,Z7454,Z2965,Z2965⟩,Z3810⟩,⟨⟨(R u32 Z1209 32),Z5139,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2168,Z6917,Z2168,Z2168⟩,⟨Z3151,(R (R Z7581 u83 83) u89 89),Z3151,Z3151⟩,Z4070⟩⟩,⟨⟨⟨Z283,(R Z4330 u100 100),Z283,Z283⟩,⟨(R Z1516 u85 85),Z5481,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2352 48),Z7128,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3446,Z7752,Z3446,Z3446⟩⟩,⟨⟨Z621,(R Z4558 u100 100),Z621,Z621⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6353 u21 21) u82 82) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2744,Z7363,Z2744,Z2744⟩,Z3642⟩,⟨⟨Z990,(R (R Z4861 u72 72) u100 100),Z990,Z990⟩,⟨(R Z1975 u101 101),Z6783,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z3018,(R (R Z7491 u82 82) u83 83),Z3018,Z3018⟩,Z3859⟩,⟨⟨Z1311,Z5184,Z1311,Z1311⟩,⟨Z2205,(R (R Z6973 u21 21) u85 85),Z2205,Z2205⟩,⟨Z3184,(R Z7630 u83 83),Z3184,Z3184⟩,Z4134⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u72 72) u79 79),Z4388,(R (R (R Z348 u67 67) u72 72) u79 79),(R (R (R Z348 u67 67) u72 72) u79 79)⟩,⟨(R u96 Z1548 96),Z5617,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2390 112),Z7161,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3491,Z7787,Z3491,Z3491⟩⟩,⟨⟨(R (R Z667 u73 73) u79 79),Z4614,(R (R Z667 u73 73) u79 79),(R (R Z667 u73 73) u79 79)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6466 u21 21) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2787,(R Z7404 u82 82),Z2787,Z2787⟩,Z3675⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z5014 u100 100),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R Z2028 u111 111),(R Z6814 u83 83),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3077,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3077,Z3077⟩,Z3878⟩,⟨⟨Z1375,(R (R Z5258 u79 79) u100 100),Z1375,Z1375⟩,⟨(R Z2237 u111 111),Z7004,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3250,(R (R Z7650 u21 21) u85 85),Z3250,Z3250⟩,Z4172⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31819 ok31819)
