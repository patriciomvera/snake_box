import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33437 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 756694357796782104) (lf 1098987168514752550) (lf 286731)) (node (lf 134153036562613) (lf 6715389547731715719196) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901719) (lf 141300800765988) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245757) (lf 1107963581578231822) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 9961593097067841052682) (lf 918826693899681832) (lf 111055641018418) (lf 9961593097067841052682)) (node (lf 12684992669) (lf 1144016568389681182) (lf 12684992669) (lf 12684992669)) (node (lf 778329) (lf 76974940848136) (lf 778329) (lf 778329)) (node (lf 3244303) (lf 5503336468) (lf 3244303) (lf 3244303))) (node (node (lf 50029725442059) (lf 1080963977066709046) (lf 50029725442059) (lf 50029725442059)) (node (lf 14362927298) (lf 8043618181331607306286) (lf 14362927298) (lf 14362927298)) (node (lf 1135037413527748780) (lf 1107960283043086344) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3375425) (lf 909809593067536406) (lf 3375425) (lf 3375425))) (node (node (lf 57727649128485) (lf 7379382255796850196496) (lf 57727649128485) (lf 57727649128485)) (node (lf 1712209) (lf 1135019264605536332) (lf 1712209) (lf 1712209)) (node (lf 136905775538391) (lf 1125977980355641358) (lf 136905775538391) (lf 136905775538391)) (node (lf 3211625) (lf 5503238180) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1188989886728962057) (lf 1144003925751349272) (lf 15838576690) (lf 1188989886728962057)) (node (lf 135252279746710) (lf 981883685282988060) (lf 135252279746710) (lf 135252279746710)) (node (lf 14564270233) (lf 13556596769) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186634616894) (lf 82470351585300) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 114908697059465) (lf 94568939372588) (lf 1071967769371164722) (lf 114908697059465)) (node (lf 17114325179) (lf 9150368779262130241576) (lf 17114325179) (lf 17114325179)) (node (lf 1712289) (lf 9126969352) (lf 1712289) (lf 1712289)) (node (lf 3408153) (lf 129749620506644) (lf 3408153) (lf 3408153))) (node (node (lf 33537051025429) (lf 918844288233209928) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663051) (lf 9150666020136072118318) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 78074720927756) (lf 1974385) (lf 1974385)) (node (lf 3293511) (lf 1107967979624923158) (lf 3293511) (lf 3293511))) (node (node (lf 90673421238059478307602444) (lf 8043618164838932889616) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1080978823225868432) (lf 141296371286024) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 66528306077753) (lf 9529753614) (lf 66528306077753) (lf 66528306077753)) (node (lf 3252619) (lf 111055640870948) (lf 3252619) (lf 3252619)))) (node (node (node (lf 5033287691) (lf 981891931620196380) (lf 13288407110) (lf 5033287691)) (node (lf 12416524441) (lf 981870486714171420) (lf 12416524441) (lf 12416524441)) (node (lf 138003407790235) (lf 16778535034) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105473) (lf 1125984577425457172) (lf 2105473) (lf 2105473))) (node (node (lf 151738242007061) (lf 963877534318641198) (lf 1126010965704917060) (lf 151738242007061)) (node (lf 1564849) (lf 9298239969427482083368) (lf 1564849) (lf 1564849)) (node (lf 66527500509225) (lf 9076473698983914684424) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490079) (lf 10066624534) (lf 3490079) (lf 3490079))) (node (node (lf 52228882915343) (lf 1144026466477916236) (lf 52228882915343) (lf 52228882915343)) (node (lf 13691871426) (lf 963880283500363848) (lf 13691871426) (lf 13691871426)) (node (lf 137455464251635) (lf 1062926485121433612) (lf 137455464251635) (lf 137455464251635)) (node (lf 3162451) (lf 1125984577425555482) (lf 3162451) (lf 3162451))) (node (node (lf 1071961176731410574) (lf 7527046284777389129752) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 102762974726248130400632852) (lf 141296774184974) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827377979451) (lf 9530015758) (lf 69827377979451) (lf 69827377979451)) (node (lf 3441021) (lf 1107996566926999588) (lf 3441021) (lf 3441021)))) (node (node (node (lf 112711552868493) (lf 119857706909726) (lf 16375513170) (lf 112711552868493)) (node (lf 137451571470490) (lf 100067638165534) (lf 137451571470490) (lf 137451571470490)) (node (lf 1826911) (lf 1157554860163170378) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 134148203528212) (lf 3285391) (lf 3285391))) (node (node (lf 31337759301653) (lf 117659825102934) (lf 8781713137456840015942) (lf 31337759301653)) (node (lf 680003) (lf 7896044227642150830124) (lf 680003) (lf 680003)) (node (lf 68726792233005) (lf 74773770321928) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506477) (lf 10066739222) (lf 3506477) (lf 3506477))) (node (node (lf 319523) (lf 1117010366271782998) (lf 319523) (lf 319523)) (node (lf 130305886871693) (lf 7896107283534492270646) (lf 130305886871693) (lf 130305886871693)) (node (lf 134705544077493) (lf 135249326424076) (lf 134705544077493) (lf 134705544077493)) (node (lf 3539291) (lf 909811792090791962) (lf 3539291) (lf 3539291))) (node (node (lf 16174686383) (lf 98966515728412) (lf 16174686383) (lf 16174686383)) (node (lf 135804250415303) (lf 10805755926) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663513306) (lf 1062927584633323534) (lf 1144052860663513306) (lf 1144052860663513306)) (node (lf 878285499884830736) (lf 15972810790) (lf 878285499884830736) (lf 878285499884830736))))) (node (node (node (node (lf 1335429) (lf 107214464548888) (lf 1126010965704917030) (lf 1335429)) (node (lf 34638307680295) (lf 7822194192156302082076) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385241) (lf 2105382) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345131196) (lf 1107963581578412046) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11678122127) (lf 981877088682983464) (lf 130849266237490) (lf 11678122127)) (node (lf 4228341815) (lf 119852807864350) (lf 4228341815) (lf 4228341815)) (node (lf 761889) (lf 5682236760618164142088) (lf 761889) (lf 761889)) (node (lf 3457297) (lf 135247849472020) (lf 3457297) (lf 3457297))) (node (node (lf 50031738740763) (lf 900822190994817082) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259986953) (lf 900815588220796974) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574799) (lf 1062924286098440200) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506497) (lf 1098960780235669526) (lf 3506497) (lf 3506497))) (node (node (lf 101166882300040) (lf 6862891436130552741904) (lf 101166882300040) (lf 101166882300040)) (node (lf 5436465169) (lf 1117024657037197390) (lf 5436465169) (lf 5436465169)) (node (lf 136905775308983) (lf 675618013994729486) (lf 136905775308983) (lf 136905775308983)) (node (lf 3342703) (lf 557092) (lf 3342703) (lf 3342703)))) (node (node (node (lf 110511187435657) (lf 756694358065217564) (lf 16778215474) (lf 110511187435657)) (node (lf 3825655833) (lf 7379535384781250838556) (lf 3825655833) (lf 3825655833)) (node (lf 51133398212635) (lf 671777) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204578889951) (lf 1107967979624251412) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 114910844559497) (lf 1080958479508570156) (lf 129749620506674) (lf 114910844559497)) (node (lf 516157) (lf 981883686088294440) (lf 516157) (lf 516157)) (node (lf 1990885) (lf 1107960283042840584) (lf 1990885) (lf 1990885)) (node (lf 3522841) (lf 130849266532372) (lf 3522841) (lf 3522841))) (node (node (lf 85835946946058649289785356) (lf 981894680869027912) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 58829979623499) (lf 837769598329110582) (lf 58829979623499) (lf 58829979623499)) (node (lf 111225898279995991730552880) (lf 8781289767206029213708) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3539273) (lf 84665751076890) (lf 3539273) (lf 3539273))) (node (node (lf 129754989985965) (lf 7526974227183351070744) (lf 129754989985965) (lf 129754989985965)) (node (lf 1522266157712302146) (lf 76968364351500) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 113643749955257345633878072) (lf 78072305188878) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3424633) (lf 134148203626532) (lf 3424633) (lf 3424633)))) (node (node (node (lf 24740957888523) (lf 95668450738206) (lf 135253218738246) (lf 24740957888523)) (node (lf 1531963) (lf 9150566931048665137180) (lf 1531963) (lf 1531963)) (node (lf 1126021967331803290) (lf 111061479538756) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1056881) (lf 111055640756244) (lf 1056881) (lf 1056881))) (node (node (lf 47832447000599) (lf 1135002774548742190) (lf 1126035154961088580) (lf 47832447000599)) (node (lf 1548465) (lf 900818893063913516) (lf 1548465) (lf 1548465)) (node (lf 7449976939) (lf 74770146426888) (lf 7449976939) (lf 7449976939)) (node (lf 3260709) (lf 82468875304982) (lf 3260709) (lf 3260709))) (node (node (lf 86441664369572614550798350) (lf 119857706909774) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 59928551710789) (lf 1144026467618766924) (lf 59928551710789) (lf 59928551710789)) (node (lf 204517485224020) (lf 909804095509151756) (lf 204517485224020) (lf 204517485224020)) (node (lf 3293523) (lf 111061009776666) (lf 3293523) (lf 3293523))) (node (node (lf 3288719401) (lf 819754098428919832) (lf 3288719401) (lf 3288719401)) (node (lf 16376332501) (lf 1318932) (lf 16376332501) (lf 16376332501)) (node (lf 69827243630683) (lf 9530310670) (lf 69827243630683) (lf 69827243630683)) (node (lf 3359103) (lf 135247849734180) (lf 3359103) (lf 3359103)))) (node (node (node (lf 918820095555379332) (lf 136350381572126) (lf 15972810856) (lf 918820095555379332)) (node (lf 4094124061) (lf 837769590141796382) (lf 4094124061) (lf 4094124061)) (node (lf 6376087583) (lf 134148203888673) (lf 6376087583) (lf 6376087583)) (node (lf 3350935) (lf 13288128532) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462601) (lf 131953476264048) (lf 8781713139655863271498) (lf 101715094462601)) (node (lf 11953868503918762827842) (lf 918828887218683948) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 132507057823949) (lf 9127362568) (lf 132507057823949) (lf 132507057823949)) (node (lf 3195187) (lf 10067001366) (lf 3195187) (lf 3195187))) (node (node (lf 160531650748450) (lf 1117012565295038554) (lf 160531650748450) (lf 160531650748450)) (node (lf 1062963875027697804) (lf 1144016568389845050) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9150688575524852891828) (lf 1125976880844259340) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3440993) (lf 1125984577425801242) (lf 3440993) (lf 3440993))) (node (node (lf 11879653521) (lf 85767141703708) (lf 11879653521) (lf 11879653521)) (node (lf 122609976533143) (lf 1062938032812687382) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144052310303523002) (lf 891790798524825614) (lf 1144052310303523002) (lf 1144052310303523002)) (node (lf 774708755769425936) (lf 111055640870950) (lf 774708755769425936) (lf 774708755769425936))))) (node (node (node (node (lf 106663500726404) (lf 900809545872900120) (lf 135247849914406) (lf 106663500726404)) (node (lf 65424633258007) (lf 9371720694350722990108) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384981) (lf 141304022384678) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 693636807732150292) (lf 2089087) (lf 2089087))) (node (node (lf 26939175854093) (lf 1144006675268616232) (lf 108857154650162) (lf 26939175854093)) (node (lf 4228309039) (lf 1117012562409111582) (lf 4228309039) (lf 4228309039)) (node (lf 1827033) (lf 639585918440816648) (lf 1827033) (lf 1827033)) (node (lf 3277077) (lf 130849266237460) (lf 3277077) (lf 3277077))) (node (node (lf 120409073868947) (lf 963872585778118714) (lf 120409073868947) (lf 120409073868947)) (node (lf 99135754527527676485861384) (lf 8855355985369596788782) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 61030076637231) (lf 909801898499457032) (lf 61030076637231) (lf 61030076637231)) (node (lf 3195205) (lf 891795196571336726) (lf 3195205) (lf 3195205))) (node (node (lf 101166882300040) (lf 756683904920043536) (lf 101166882300040) (lf 101166882300040)) (node (lf 5436416017) (lf 9298239993616737894484) (lf 5436416017) (lf 5436416017)) (node (lf 140204310192311) (lf 9076473702282449567758) (lf 140204310192311) (lf 140204310192311)) (node (lf 3482023) (lf 852004) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900803498022609028) (lf 837759151358033948) (lf 852036) (lf 900803498022609028)) (node (lf 8120639513) (lf 7896044218846057807900) (lf 8120639513) (lf 8120639513)) (node (lf 50033349713947) (lf 2105448) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578693311) (lf 84665750994964) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 7674638256168252850312) (lf 819750800632234030) (lf 130849266532402) (lf 7674638256168252850312)) (node (lf 499769) (lf 900812289685913640) (lf 499769) (lf 499769)) (node (lf 1990819) (lf 82472499068936) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 1099009158747635732) (lf 3440925) (lf 3440925))) (node (node (lf 103914386186381) (lf 1144024267454660680) (lf 103914386186381) (lf 103914386186381)) (node (lf 50033081278475) (lf 963870387895713846) (lf 50033081278475) (lf 50033081278475)) (node (lf 132507191877809) (lf 9395404812) (lf 132507191877809) (lf 132507191877809)) (node (lf 3293515) (lf 84669374955546) (lf 3293515) (lf 3293515))) (node (node (lf 61026049777679) (lf 837753097467183128) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132995625029) (lf 88520081833996) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641107641) (lf 891790796242862094) (lf 136905641107641) (lf 136905641107641)) (node (lf 3539321) (lf 6979878948) (lf 3539321) (lf 3539321)))) (node (node (node (lf 42334217707533) (lf 102259078152222) (lf 129755928952906) (lf 42334217707533)) (node (lf 67624193450011) (lf 981877083783626782) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369947) (lf 17247830084) (lf 8389369947) (lf 8389369947)) (node (lf 2105585) (lf 130849265975316) (lf 2105585) (lf 2105585))) (node (node (lf 118209782161559) (lf 102266662314042) (lf 9076707920249398837318) (lf 118209782161559)) (node (lf 1515681) (lf 963869287847215148) (lf 1515681) (lf 1515681)) (node (lf 7449960523) (lf 74773770305544) (lf 7449960523) (lf 7449960523)) (node (lf 3211559) (lf 10066640918) (lf 3211559) (lf 3211559))) (node (node (lf 270365) (lf 139648916504654) (lf 270365) (lf 270365)) (node (lf 44535388872717) (lf 1144030865665278036) (lf 44535388872717) (lf 44535388872717)) (node (lf 134706483601589) (lf 9395798028) (lf 134706483601589) (lf 134706483601589)) (node (lf 3539285) (lf 130852219371546) (lf 3539285) (lf 3539285))) (node (node (lf 3288702993) (lf 954862087250280472) (lf 3288702993) (lf 3288702993)) (node (lf 48934106587159) (lf 10805084180) (lf 48934106587159) (lf 48934106587159)) (node (lf 13946306041455445885018) (lf 135249460641806) (lf 13946306041455445885018) (lf 13946306041455445885018)) (node (lf 3473791) (lf 135247849914404) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1171471) (lf 783718705078321192) (lf 130857722298476) (lf 1171471)) (node (lf 8389107741) (lf 918836583665713182) (lf 8389107741) (lf 8389107741)) (node (lf 8523604047) (lf 137449758998632) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 15838576660) (lf 3547567) (lf 3547567))) (node (node (lf 972865490711134344) (lf 139651064430718) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1459212463857246274) (lf 1135001672419491884) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 132507057627309) (lf 9127657480) (lf 132507057627309) (lf 132507057627309)) (node (lf 3326259) (lf 134150485868566) (lf 3326259) (lf 3326259))) (node (node (lf 1324087979945549858) (lf 1135039055815114787) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 43435743043599) (lf 9150566947541339553850) (lf 43435743043599) (lf 43435743043599)) (node (lf 69827109511255) (lf 78067741655054) (lf 69827109511255) (lf 69827109511255)) (node (lf 3539297) (lf 9224263834251578359834) (lf 3539297) (lf 3539297))) (node (node (lf 168228903346210) (lf 1080949679992324124) (lf 168228903346210) (lf 168228903346210)) (node (lf 999917878962077846) (lf 17248239642) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 68727732019261) (lf 909805195557945358) (lf 68727732019261) (lf 68727732019261)) (node (lf 900809545336029200) (lf 5503483942) (lf 900809545336029200) (lf 900809545336029200))))) (node (node (node (node (lf 40133852274697) (lf 963859940656201752) (lf 13288128562) (lf 40133852274697)) (node (lf 135802505322647) (lf 900818891990171676) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564368585) (lf 1318980) (lf 14564368585) (lf 14564368585)) (node (lf 69827243663423) (lf 82467935666196) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 82209907429036952849072136) (lf 107214464712748) (lf 1107994367903711282) (lf 82209907429036952849072136)) (node (lf 8523341871) (lf 7822194198753371848744) (lf 8523341871) (lf 8523341871)) (node (lf 1777873) (lf 8707502788712033533960) (lf 1777873) (lf 1777873)) (node (lf 3277079) (lf 1107994367903711252) (lf 3277079) (lf 3277079))) (node (node (lf 981886983818403986) (lf 1116994973108994106) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 114362699792520) (lf 1144009971320078382) (lf 114362699792520) (lf 114362699792520)) (node (lf 17047617775) (lf 1062924286098735112) (lf 17047617775) (lf 17047617775)) (node (lf 3342661) (lf 9076707893861119770646) (lf 3342661) (lf 3342661))) (node (node (lf 59927477723173) (lf 981863889644011536) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027432081) (lf 141300800765985) (lf 14027432081) (lf 14027432081)) (node (lf 1144050661371592886) (lf 7453178238191565750286) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 3277173) (lf 16509747236) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1006739467) (lf 89620667285532) (lf 16509747268) (lf 1006739467)) (node (lf 16711622839) (lf 9297996768450533867548) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357895706) (lf 17248927854) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099734106334) (lf 1062934181702746132) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 46731190542357) (lf 95668451000366) (lf 909835981346619460) (lf 46731190542357)) (node (lf 1056817) (lf 1080956277062484008) (lf 1056817) (lf 1056817)) (node (lf 16376496357) (lf 7453160220494521352200) (lf 16376496357) (lf 16376496357)) (node (lf 3359007) (lf 693636809342795798) (lf 3359007) (lf 3359007))) (node (node (lf 17044242358287) (lf 1080976068271767587) (lf 17044242358287) (lf 17044242358287)) (node (lf 99739700883462732043010058) (lf 963872586918969402) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1153054011597390000) (lf 82472767504396) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3490125) (lf 909811792090546202) (lf 3490125) (lf 3490125))) (node (node (lf 131404458745999) (lf 7379454317788934766616) (lf 131404458745999) (lf 131404458745999)) (node (lf 48933972254741) (lf 10805690382) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315055288) (lf 1071934784022036494) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 3309947) (lf 108857154650148) (lf 3309947) (lf 3309947)))) (node (node (node (lf 95117487743109) (lf 10939383838) (lf 137452510462026) (lf 95117487743109)) (node (lf 138001528610971) (lf 94563234840606) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241820701) (lf 1157562556476244038) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 4563714068) (lf 3219847) (lf 3219847))) (node (node (lf 117659959230615) (lf 112163273736268) (lf 1126008766681727046) (lf 117659959230615)) (node (lf 9445588753034933305504) (lf 1144013272942362668) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 62129722712109) (lf 74770146443272) (lf 62129722712109) (lf 62129722712109)) (node (lf 3424553) (lf 82468875321366) (lf 3424553) (lf 3424553))) (node (node (lf 1319065) (lf 1117009266760155220) (lf 1319065) (lf 1319065)) (node (lf 100344827939109294114947084) (lf 1135039059573309552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905641074869) (lf 9396092940) (lf 136905641074869) (lf 136905641074869)) (node (lf 3539287) (lf 84669375070234) (lf 3539287) (lf 3539287))) (node (node (lf 7583703057) (lf 8043618169236979400728) (lf 7583703057) (lf 7583703057)) (node (lf 65427317907527) (lf 6979592212) (lf 65427317907527) (lf 65427317907527)) (node (lf 139105067229403) (lf 909805195020877838) (lf 139105067229403) (lf 139105067229403)) (node (lf 100066497421366) (lf 13556596774) (lf 100066497421366) (lf 100066497421366)))) (node (node (node (lf 43433863553039) (lf 819747502097350696) (lf 137454926381166) (lf 43433863553039)) (node (lf 16980091067) (lf 981886979388424222) (lf 16980091067) (lf 16980091067)) (node (lf 17114587355) (lf 1126030759531855982) (lf 17114587355) (lf 17114587355)) (node (lf 3457291) (lf 16778215444) (lf 3457291) (lf 3457291))) (node (node (lf 1269787) (lf 100066497511478) (lf 1269787) (lf 1269787)) (node (lf 1468220762355195970) (lf 8855419034664868462636) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1135039063399366860) (lf 135249057988616) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3473723) (lf 891795194289471510) (lf 3473723) (lf 3473723))) (node (node (lf 31338833174565) (lf 1135043456478969976) (lf 31338833174565) (lf 31338833174565)) (node (lf 61029271330831) (lf 1080973869248528456) (lf 61029271330831) (lf 61029271330831)) (node (lf 1684415537923154006) (lf 1062927584632930318) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3260771) (lf 311332) (lf 3260771) (lf 3260771))) (node (node (lf 134153036562613) (lf 6862945485923151052828) (lf 134153036562613) (lf 134153036562613)) (node (lf 1108007568553853078) (lf 1157562553523453978) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658288700) (lf 9076707889463073259534) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 981874338628845584) (lf 909835981346619430) (lf 981874338628845584) (lf 981874338628845584)))))) (node (node (node (node (node (lf 548875) (lf 774708756306296856) (lf 1107994367903711270) (lf 548875)) (node (lf 1499191) (lf 6862963500321660567580) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 311329) (lf 5973401625) (lf 5973401625)) (node (lf 139105067180221) (lf 1062927584633618446) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 9961593105864873598986) (lf 92369916117032) (lf 5503483954) (lf 9961593105864873598986)) (node (lf 16980091053) (lf 963880277192015902) (lf 16980091053) (lf 16980091053)) (node (lf 1056863) (lf 630578721601978376) (lf 1056863) (lf 1056863)) (node (lf 3375377) (lf 6979731476) (lf 3375377) (lf 3375377))) (node (node (lf 50031738724379) (lf 1116992774085738550) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646665) (lf 8855274920576303972398) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 891787497708224520) (lf 1957999) (lf 1957999)) (node (lf 3408193) (lf 82468875567126) (lf 3408193) (lf 3408193))) (node (node (lf 57728185999397) (lf 7526956208386795044880) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465229) (lf 8043735291414593568844) (lf 5436465229) (lf 5436465229)) (node (lf 136905775538359) (lf 675618011981463566) (lf 136905775538359) (lf 136905775538359)) (node (lf 3309929) (lf 130849265991716) (lf 3309929) (lf 3309929)))) (node (node (node (lf 84122371432581) (lf 89620666892316) (lf 15972810802) (lf 84122371432581)) (node (lf 135252682399894) (lf 1144013271868620828) (lf 135252682399894) (lf 135252682399894)) (node (lf 16711884953) (lf 13557309514) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186097745982) (lf 1062931982679457812) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 114910844559503) (lf 954857689941966892) (lf 1098989367538040882) (lf 114910844559503)) (node (lf 12819292335) (lf 900818892795478056) (lf 12819292335) (lf 12819292335)) (node (lf 1153043564894748832) (lf 74773770174472) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3424537) (lf 130849266352148) (lf 3424537) (lf 3424537))) (node (node (lf 51129237069845) (lf 109962102161480) (lf 51129237069845) (lf 51129237069845)) (node (lf 50033081294923) (lf 9298239972726016966702) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856946281) (lf 7305550241306580729868) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342663) (lf 9076870023447705403414) (lf 3342663) (lf 3342663))) (node (node (lf 130304007577741) (lf 7822320286348798918672) (lf 130304007577741) (lf 130304007577741)) (node (lf 50033618231379) (lf 10805641224) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950943320) (lf 78068681310222) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 3277175) (lf 5503336484) (lf 3277175) (lf 3277175)))) (node (node (node (lf 5033385995) (lf 1134996726765027356) (lf 129755660517446) (lf 5033385995)) (node (lf 16711622825) (lf 8043735265026314502172) (lf 16711622825) (lf 16711622825)) (node (lf 137453853434058) (lf 17249026170) (lf 137453853434058) (lf 137453853434058)) (node (lf 1056895) (lf 294932) (lf 1056895) (lf 1056895))) (node (node (lf 1237015) (lf 981880387217866798) (lf 135247849734212) (lf 1237015)) (node (lf 1564833) (lf 810743601981407276) (lf 1564833) (lf 1564833)) (node (lf 1621361844068098088) (lf 84671522357256) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3522847) (lf 82466727821334) (lf 3522847) (lf 3522847))) (node (node (lf 52231030431771) (lf 116559171977294) (lf 52231030431771) (lf 52231030431771)) (node (lf 119860459299010) (lf 1144024268595511368) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007157) (lf 9395552268) (lf 2007157) (lf 2007157)) (node (lf 3195219) (lf 10335174682) (lf 3195219) (lf 3195219))) (node (node (lf 130854635823246) (lf 7822194189957278826520) (lf 130854635823246) (lf 130854635823246)) (node (lf 102762974726248130400518164) (lf 88520216166414) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727732002907) (lf 108861181181966) (lf 68727732002907) (lf 68727732002907)) (node (lf 3473789) (lf 1126010965704917028) (lf 3473789) (lf 3473789)))) (node (node (node (lf 112711552835717) (lf 119852807774238) (lf 16509747282) (lf 112711552835717)) (node (lf 137451705688218) (lf 102266661453854) (lf 137451705688218) (lf 137451705688218)) (node (lf 6376087639) (lf 1071967769371164705) (lf 6376087639) (lf 6376087639)) (node (lf 3293443) (lf 135247849373716) (lf 3293443) (lf 3293443))) (node (node (lf 84628054252200188107210772) (lf 117660831875158) (lf 9224480031222948347974) (lf 84628054252200188107210772)) (node (lf 1630403) (lf 8043618180232095678508) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314408012) (lf 1071931485487153160) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3522861) (lf 10066886678) (lf 3522861) (lf 3522861))) (node (node (lf 417827) (lf 1135024764781297750) (lf 417827) (lf 417827)) (node (lf 130306155323533) (lf 8043699252721969889338) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298276040563618513108) (lf 137448349712396) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3318163) (lf 84667898822682) (lf 3318163) (lf 3318163))) (node (node (lf 11879686313) (lf 837755296490438684) (lf 11879686313) (lf 11879686313)) (node (lf 119311441649815) (lf 10067386390) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144052860663513274) (lf 1071934784022282254) (lf 1144052860663513274) (lf 1144052860663513274)) (node (lf 734172510832263184) (lf 16375513126) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 1597573) (lf 819744752580083736) (lf 135247849734182) (lf 1597573)) (node (lf 34638307680279) (lf 7895981168451274506268) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901705) (lf 10805084198) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609606975676) (lf 8781713106670514438158) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1425551) (lf 1080956280485314600) (lf 134148203774002) (lf 1425551)) (node (lf 4228341807) (lf 981901273039798302) (lf 4228341807) (lf 4228341807)) (node (lf 1056857) (lf 639585916427550728) (lf 1056857) (lf 1056857)) (node (lf 3490065) (lf 137447141163028) (lf 3490065) (lf 3490065))) (node (node (lf 50031738707979) (lf 918836589504331834) (lf 50031738707979) (lf 50031738707979)) (node (lf 57729796874309) (lf 8855337970971087274030) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826572574767) (lf 1107960283043233800) (lf 69826572574767) (lf 69826572574767)) (node (lf 3522881) (lf 1107967979624628246) (lf 3522881) (lf 3522881))) (node (node (lf 12349472937) (lf 7379400270195359711248) (lf 12349472937) (lf 12349472937)) (node (lf 5436448841) (lf 1135039055815114830) (lf 5436448841) (lf 5436448841)) (node (lf 140204310421719) (lf 7305586271203111387150) (lf 140204310421719) (lf 140204310421719)) (node (lf 3375473) (lf 13288128548) (lf 3375473) (lf 3375473)))) (node (node (node (lf 110512261177481) (lf 774708756574732316) (lf 13288128580) (lf 110512261177481)) (node (lf 8120639543) (lf 7527109337371195686940) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978075) (lf 1318994) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578889919) (lf 1125982378402168852) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 6493974569610265067656) (lf 1135001675037114412) (lf 134148203888690) (lf 6493974569610265067656)) (node (lf 516153) (lf 1144013272673927208) (lf 516153) (lf 516153)) (node (lf 1876163) (lf 1125974681820758024) (lf 1876163) (lf 1876163)) (node (lf 3244315) (lf 134148204068884) (lf 3244315) (lf 3244315))) (node (node (lf 85837127663781805736280084) (lf 1080973872671359048) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 50032947060747) (lf 900819993112412214) (lf 50032947060747) (lf 50032947060747)) (node (lf 111225898279994892218925104) (lf 9002650696090946486284) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3162443) (lf 84666959036442) (lf 3162443) (lf 3162443))) (node (node (lf 129754184654988) (lf 8043483061248158040088) (lf 129754184654988) (lf 129754184654988)) (node (lf 1522266157846519874) (lf 76974471299084) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905775554777) (lf 1071934784022020110) (lf 136905775554777) (lf 136905775554777)) (node (lf 3449251) (lf 108856349327396) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42333143932939) (lf 12080930846) (lf 137452242026566) (lf 42333143932939)) (node (lf 67624059232307) (lf 9298140883638609985564) (lf 67624059232307) (lf 67624059232307)) (node (lf 137453651968154) (lf 141300800766020) (lf 137453651968154) (lf 137453651968154)) (node (lf 2105599) (lf 5503221780) (lf 2105599) (lf 2105599))) (node (node (lf 47832447049751) (lf 1144009973803499566) (lf 909835981883523142) (lf 47832447049751)) (node (lf 1548449) (lf 918833291573428268) (lf 1548449) (lf 1548449)) (node (lf 8255283307) (lf 74771354386440) (lf 8255283307) (lf 8255283307)) (node (lf 3309861) (lf 82470351699990) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572614550765582) (lf 131952334995534) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 42336231399437) (lf 963886880570130516) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104933028083) (lf 76971317182476) (lf 139104933028083) (lf 139104933028083)) (node (lf 3342675) (lf 10335436826) (lf 3342675) (lf 3342675))) (node (node (lf 3288719377) (lf 837768496938434584) (lf 3288719377) (lf 3288719377)) (node (lf 1999061) (lf 1056788) (lf 1999061) (lf 1999061)) (node (lf 69827243630651) (lf 129751902421006) (lf 69827243630651) (lf 69827243630651)) (node (lf 3383707) (lf 137447141425188) (lf 3383707) (lf 3383707)))) (node (node (node (lf 918828891648401540) (lf 138549404860446) (lf 16375513192) (lf 918828891648401540)) (node (lf 8389107771) (lf 900819985864507422) (lf 8389107771) (lf 8389107771)) (node (lf 6376054863) (lf 137449758998610) (lf 6376054863) (lf 6376054863)) (node (lf 3449251) (lf 13556596756) (lf 3449251) (lf 3449251))) (node (node (lf 119307280507017) (lf 136351522775160) (lf 134148204068946) (lf 119307280507017)) (node (lf 11953868503918762827842) (lf 8855355984270085161004) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 132507057823917) (lf 108860778528776) (lf 132507057823917) (lf 132507057823917)) (node (lf 3227955) (lf 10067181590) (lf 3227955) (lf 3227955))) (node (node (lf 30239724216359) (lf 1135026963804553306) (lf 30239724216359) (lf 30239724216359)) (node (lf 129756131049612) (lf 8043735281518988918842) (lf 129756131049612) (lf 129756131049612)) (node (lf 9298262528114529304756) (lf 1062926485121695756) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3473761) (lf 7453376403172240179226) (lf 3473761) (lf 3473761))) (node (node (lf 16174686377) (lf 954848888546902044) (lf 16174686377) (lf 16174686377)) (node (lf 135804653068439) (lf 1071945232067444758) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072701) (lf 8781541969884674048014) (lf 2072701) (lf 2072701)) (node (lf 783715955024183312) (lf 5503336486) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 9463472261) (lf 918823944382414872) (lf 1126030756914511910) (lf 9463472261)) (node (lf 65424633159703) (lf 6862972507520915324956) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 1318962) (lf 14564384969) (lf 14564384969)) (node (lf 69827243729007) (lf 82465922400276) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 44533509398537) (lf 783720904101576748) (lf 108858631045170) (lf 44533509398537)) (node (lf 4228309023) (lf 1135026961187029022) (lf 4228309023) (lf 4228309023)) (node (lf 1827025) (lf 7305550239107557474312) (lf 1827025) (lf 1827025)) (node (lf 3293461) (lf 108857154650132) (lf 3293461) (lf 3293461))) (node (node (lf 102265051635858) (lf 981886984287633466) (lf 102265051635858) (lf 102265051635858)) (node (lf 114912455614601) (lf 954858784151945262) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438094895) (lf 8707773004689676255240) (lf 69826438094895) (lf 69826438094895)) (node (lf 3227973) (lf 9002902903167637831702) (lf 3227973) (lf 3227973))) (node (node (lf 101166882300040) (lf 774698303697960976) (lf 101166882300040) (lf 101166882300040)) (node (lf 7583965201) (lf 9298276037806919712880) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371822294) (lf 84671925010446) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 3506545) (lf 15838576676) (lf 3506545) (lf 3506545)))) (node (node (node (lf 900812294115631236) (lf 837755297094647836) (lf 15838576708) (lf 900812294115631236)) (node (lf 12416639157) (lf 8043618171436002656284) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694811) (lf 15839010924) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204310388959) (lf 891797393312530452) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7674638256168252833928) (lf 837765199141748782) (lf 134148204068914) (lf 7674638256168252833928)) (node (lf 499761) (lf 7822320299542938452008) (lf 499761) (lf 499761)) (node (lf 1597603) (lf 675614714251886600) (lf 1597603) (lf 1597603)) (node (lf 3473693) (lf 1126035154961088532) (lf 3473693) (lf 3473693))) (node (node (lf 103364831715482) (lf 112161125417036) (lf 103364831715482) (lf 103364831715482)) (node (lf 58829174300683) (lf 1144014372990861366) (lf 58829174300683) (lf 58829174300683)) (node (lf 1153054011731837136) (lf 76969169551372) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3342667) (lf 1125984577425539098) (lf 3342667) (lf 3342667))) (node (node (lf 61027123585039) (lf 83568118448152) (lf 61027123585039) (lf 61027123585039)) (node (lf 64327135158341) (lf 76974471544844) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315284696) (lf 909805195020779534) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 3187075) (lf 129749620391972) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42334217805837) (lf 107214866432030) (lf 130855440597066) (lf 42334217805837)) (node (lf 67623924949019) (lf 98967589584926) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869853) (lf 141303216980036) (lf 6241869853) (lf 6241869853)) (node (lf 3162371) (lf 134148203511828) (lf 3162371) (lf 3162371))) (node (node (lf 100065759912082) (lf 109963243708488) (lf 9224281872839343685702) (lf 100065759912082)) (node (lf 2105529) (lf 981883686356729900) (lf 2105529) (lf 2105529)) (node (lf 8255266891) (lf 1071931485487136776) (lf 8255266891) (lf 8255266891)) (node (lf 3260711) (lf 82467935797270) (lf 3260711) (lf 3260711))) (node (node (lf 270361) (lf 963886879429279828) (lf 270361) (lf 270361)) (node (lf 59929625468997) (lf 981902378591273046) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104933028069) (lf 108861046964236) (lf 139104933028069) (lf 139104933028069)) (node (lf 3359063) (lf 135250265948186) (lf 3359063) (lf 3359063))) (node (node (lf 7583703085) (lf 963869286505037848) (lf 7583703085) (lf 7583703085)) (node (lf 65426781003847) (lf 111061479538708) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204713140467) (lf 137448483930126) (lf 140204713140467) (lf 140204713140467)) (node (lf 3506559) (lf 409638) (lf 3506559) (lf 3506559)))) (node (node (node (lf 17043571204107) (lf 878297596123529256) (lf 135255768875116) (lf 17043571204107)) (node (lf 12685107381) (lf 102259816349726) (lf 12685107381) (lf 12685107381)) (node (lf 6375989279) (lf 1157555961956515948) (lf 6375989279) (lf 6375989279)) (node (lf 3178761) (lf 15972810772) (lf 3178761) (lf 3178761))) (node (node (lf 972878685320454294) (lf 837769597188259894) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1630279) (lf 8043735273822407524396) (lf 1630279) (lf 1630279)) (node (lf 139104127590605) (lf 129751499767816) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359031) (lf 135249997512726) (lf 3359031) (lf 3359031))) (node (node (lf 1324087980348203042) (lf 1135039058432458864) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 52232104534031) (lf 9298140900131284402234) (lf 52232104534031) (lf 52232104534031)) (node (lf 69827109511223) (lf 9529622542) (lf 69827109511223) (lf 69827109511223)) (node (lf 3162467) (lf 8781559990880253329434) (lf 3162467) (lf 3162467))) (node (node (lf 168229171781666) (lf 1116978477548159004) (lf 168229171781666) (lf 168229171781666)) (node (lf 1108007568621101206) (lf 84671052939290) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 68727329366109) (lf 909805197034340366) (lf 68727329366109) (lf 68727329366109)) (node (lf 918823943845543952) (lf 6979878950) (lf 918823943845543952) (lf 918823943845543952))))) (node (node (node (node (lf 40134926016521) (lf 981874339165716504) (lf 13556596786) (lf 40134926016521)) (node (lf 104465954168982) (lf 918833290499686428) (lf 104465954168982) (lf 104465954168982)) (node (lf 16711885013) (lf 2105412) (lf 16711885013) (lf 16711885013)) (node (lf 69826975227967) (lf 891795194289242132) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 82209907429036952849055752) (lf 819749701120606252) (lf 1126008766681628722) (lf 82209907429036952849055752)) (node (lf 8523341855) (lf 7895981175048344272936) (lf 8523341855) (lf 8523341855)) (node (lf 2105561) (lf 8781289765007005958152) (lf 2105561) (lf 2105561)) (node (lf 3293463) (lf 111057654333460) (lf 3293463) (lf 3293463))) (node (node (lf 119859250946194) (lf 1135009371618508858) (lf 119859250946194) (lf 119859250946194)) (node (lf 118760746303624) (lf 8855392014166615818286) (lf 118760746303624) (lf 118760746303624)) (node (lf 139654084812974) (lf 1071931485487693832) (lf 139654084812974) (lf 139654084812974)) (node (lf 3162439) (lf 82470352076822) (lf 3162439) (lf 3162439))) (node (node (lf 59926403915789) (lf 810742500590714896) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948553) (lf 111061479989322) (lf 16174948553) (lf 16174948553)) (node (lf 1144050111280234678) (lf 693632414920163342) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 3309941) (lf 16778215460) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1812045835) (lf 963859940924637212) (lf 16778215492) (lf 1812045835)) (node (lf 12416622761) (lf 9371783744745506291740) (lf 12416622761) (lf 12416622761)) (node (lf 138003676356811) (lf 16375881844) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881521099733975230) (lf 1071941381091704852) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 151734483877909) (lf 107214061289518) (lf 1071965570347876420) (lf 151734483877909)) (node (lf 96718788214909369626001440) (lf 1116985074618318888) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66528037642313) (lf 675614716399370248) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408159) (lf 693636810550755350) (lf 3408159) (lf 3408159))) (node (node (lf 34636696870935) (lf 1080976071694614604) (lf 34636696870935) (lf 34636696870935)) (node (lf 99740291179273090748661770) (lf 981886985428484154) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577896691) (lf 84671790792716) (lf 16577896691) (lf 16577896691)) (node (lf 3359055) (lf 84667898576922) (lf 3359055) (lf 3359055))) (node (node (lf 104465417232526) (lf 7895963151853741735960) (lf 104465417232526) (lf 104465417232526)) (node (lf 51132995510293) (lf 9530515470) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410180837560) (lf 1098956382188912654) (lf 1153058410180837560) (lf 1153058410180837560)) (node (lf 3375485) (lf 108858631045156) (lf 3375485) (lf 3375485)))) (node (node (node (lf 112709673787525) (lf 116559171977246) (lf 852050) (lf 112709673787525)) (node (lf 104466222637210) (lf 981879282806915102) (lf 104466222637210) (lf 104466222637210)) (node (lf 8389369933) (lf 111061479604298) (lf 8389369933) (lf 8389369933)) (node (lf 3227907) (lf 111055640772628) (lf 3227907) (lf 3227907))) (node (node (lf 117659959222418) (lf 12080930894) (lf 1071965570348154950) (lf 117659959222418)) (node (lf 565315) (lf 7822239236948668891180) (lf 565315) (lf 565315)) (node (lf 68727060930637) (lf 74771354402824) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522857) (lf 82470351716374) (lf 3522857) (lf 3522857))) (node (node (lf 1319057) (lf 1135023665269669972) (lf 1319057) (lf 1319057)) (node (lf 100344827939109294114897932) (lf 1144046258828066928) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104664461525) (lf 129751768203276) (lf 139104664461525) (lf 139104664461525)) (node (lf 3359067) (lf 1098962979258777626) (lf 3359067) (lf 3359067))) (node (node (lf 11879702701) (lf 756690501989810204) (lf 11879702701) (lf 11879702701)) (node (lf 65426780905495) (lf 134148203487252) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067229371) (lf 1071934784022134798) (lf 139105067229371) (lf 139105067229371)) (node (lf 102265520676922) (lf 671782) (lf 102265520676922) (lf 102265520676922)))) (node (node (node (lf 25840603750411) (lf 837761900606865448) (lf 135256305746036) (lf 25840603750411)) (node (lf 12685058221) (lf 1080966172666970142) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 1157562559697469558) (lf 17114587351) (lf 17114587351)) (node (lf 3178765) (lf 4563812372) (lf 3178765) (lf 3178765))) (node (node (lf 32437673631771) (lf 954863187500105782) (lf 32437673631771) (lf 32437673631771)) (node (lf 1468220762757849154) (lf 9150666019036560490540) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1135039063399366828) (lf 137448081276936) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3506491) (lf 82468875419670) (lf 3506491) (lf 3506491))) (node (node (lf 22542605918217) (lf 1144050655733727352) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465414) (lf 1117002666804363336) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1684412239320891446) (lf 1071934784021889038) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3309923) (lf 3355754532) (lf 3309923) (lf 3309923))) (node (node (lf 134153036562613) (lf 7379454319987958022172) (lf 134153036562613) (lf 134153036562613)) (node (lf 1777753) (lf 1318948) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672121417788) (lf 78072305565710) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (node (lf 1080953530431176720) (lf 108857154650150) (lf 1080953530431176720) (lf 1080953530431176720)))))) (node (node (node (node (node (lf 141841429446666) (lf 783715955561054232) (lf 111056177938470) (lf 141841429446666)) (node (lf 31339772796967) (lf 7379472334386467536924) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385289) (lf 1318950) (lf 5973385289) (lf 5973385289)) (node (lf 139104664527037) (lf 1071934784022577166) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11678122127) (lf 954855490918711336) (lf 6979878962) (lf 11678122127)) (node (lf 16980091037) (lf 981894675969933342) (lf 16980091037) (lf 16980091037)) (node (lf 761945) (lf 8707493781512778776584) (lf 761945) (lf 761945)) (node (lf 3408145) (lf 129749620244500) (lf 3408145) (lf 3408145))) (node (node (lf 32437673615371) (lf 1135007172595253302) (lf 32437673615371) (lf 32437673615371)) (node (lf 57729259987013) (lf 9297996778346138517550) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826572574827) (lf 74772294172680) (lf 69826572574827) (lf 69826572574827)) (node (lf 3440961) (lf 1062931982679834646) (lf 3440961) (lf 3440961))) (node (node (lf 57727112224777) (lf 684626313432203280) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465225) (lf 9150666036628746534988) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672215) (lf 82472901722126) (lf 140204444672215) (lf 140204444672215)) (node (lf 3244397) (lf 135247849373732) (lf 3244397) (lf 3244397)))) (node (node (node (lf 110510650499205) (lf 85766403506204) (lf 16375513138) (lf 110510650499205)) (node (lf 1515577) (lf 6863008536317934354460) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 13557047370) (lf 1794139) (lf 1794139)) (node (lf 115457138711701987074490430) (lf 1071939182068416532) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 97316510998665) (lf 963864889196724268) (lf 1126010965704917042) (lf 97316510998665)) (node (lf 17114325175) (lf 918833291304992808) (lf 17114325175) (lf 17114325175)) (node (lf 876579) (lf 1062924286098046984) (lf 876579) (lf 876579)) (node (lf 3473689) (lf 134148203888660) (lf 3473689) (lf 3473689))) (node (node (lf 33537051025421) (lf 954873083104755784) (lf 33537051025421) (lf 33537051025421)) (node (lf 58829174317131) (lf 9372062977818008420398) (lf 58829174317131) (lf 58829174317131)) (node (lf 111225898279995991999184976) (lf 639588119879991308) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3424585) (lf 9076897045045469675542) (lf 3424585) (lf 3424585))) (node (node (lf 130304812884109) (lf 702645106767003672) (lf 130304812884109) (lf 130304812884109)) (node (lf 12470404365078758056002) (lf 88519813398536) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 113643749955258445950812216) (lf 909805195020763150) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3375481) (lf 6979731492) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9814001127880497659915) (lf 92369915805726) (lf 130855172161606) (lf 9814001127880497659915)) (node (lf 16711622809) (lf 8043744272225569259548) (lf 16711622809) (lf 16711622809)) (node (lf 122060489179290) (lf 141303619682354) (lf 122060489179290) (lf 122060489179290)) (node (lf 1056893) (lf 3355738132) (lf 1056893) (lf 1056893))) (node (node (lf 30238650343447) (lf 1080959579020197934) (lf 137447141425220) (lf 30238650343447)) (node (lf 2105535) (lf 819754099771097132) (lf 2105535) (lf 2105535)) (node (lf 1621357445551554600) (lf 693629116385280008) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3178789) (lf 82467935780886) (lf 3178789) (lf 3178789))) (node (node (lf 86440483642843358226989070) (lf 117658683621454) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 14631395522) (lf 954875283268862028) (lf 14631395522) (lf 14631395522)) (node (lf 68727597867093) (lf 76970377658380) (lf 68727597867093) (lf 68727597867093)) (node (lf 3227987) (lf 10335322138) (lf 3227987) (lf 3227987))) (node (node (lf 1450033) (lf 7895981166252251250712) (lf 1450033) (lf 1450033)) (node (lf 16376332501) (lf 1098966829294845966) (lf 16376332501) (lf 16376332501)) (node (lf 68727732002875) (lf 111060204470286) (lf 68727732002875) (lf 68727732002875)) (node (lf 3506557) (lf 129749620506660) (lf 3506557) (lf 3506557)))) (node (node (node (lf 112711552966797) (lf 119859854393374) (lf 16778215506) (lf 112711552966797)) (node (lf 1548349) (lf 117659824472094) (lf 1548349) (lf 1548349)) (node (lf 6376087631) (lf 1098989370558283850) (lf 6376087631) (lf 6376087631)) (node (lf 3318163) (lf 409620) (lf 3318163) (lf 3318163))) (node (node (lf 84628054252200188107210760) (lf 119858848358490) (lf 1107996566927065162) (lf 84628054252200188107210760)) (node (lf 1663171) (lf 8855274919476792344620) (lf 1663171) (lf 1663171)) (node (lf 13429734148749316948012) (lf 1107960283042988040) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3457327) (lf 108861718052886) (lf 3457327) (lf 3457327))) (node (node (lf 1315075283132653602) (lf 1144031964036055126) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 129756332400842) (lf 981886979388588090) (lf 129756332400842) (lf 129756332400842)) (node (lf 9298276040563618513076) (lf 76970377756684) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3375457) (lf 1062934181703090202) (lf 3375457) (lf 3375457))) (node (node (lf 11879686289) (lf 900805692213149724) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415255) (lf 88520753217558) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144052860663316666) (lf 1125977980356034574) (lf 1144052860663316666) (lf 1144052860663316666)) (node (lf 89619861585936) (lf 16509747238) (lf 89619861585936) (lf 89619861585936))))) (node (node (node (node (lf 1335443) (lf 837759151089598488) (lf 137447141425190) (lf 1335443)) (node (lf 30239992635415) (lf 8043555121041219354652) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973286937) (lf 17247830054) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609606910140) (lf 9003083042754686468110) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1187857) (lf 1116985077504344104) (lf 137447141310514) (lf 1187857)) (node (lf 4228341791) (lf 981902372551442462) (lf 4228341791) (lf 4228341791)) (node (lf 663585) (lf 78074452492296) (lf 663585) (lf 663585)) (node (lf 3522833) (lf 108856349327380) (lf 3522833) (lf 3522833))) (node (node (lf 10404369013426501148682) (lf 102265520767034) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 57729259970569) (lf 9150485876150976970798) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856700463) (lf 891787499989942280) (lf 62129856700463) (lf 62129856700463)) (node (lf 3547567) (lf 1125982378402545686) (lf 3547567) (lf 3547567))) (node (node (lf 11812544648) (lf 7822122127965194256400) (lf 11812544648) (lf 11812544648)) (node (lf 5436448785) (lf 1144050653250650190) (lf 5436448785) (lf 5436448785)) (node (lf 140204310421687) (lf 7453160223793056235534) (lf 140204310421687) (lf 140204310421687)) (node (lf 3441009) (lf 13556596772) (lf 3441009) (lf 3441009)))) (node (node (node (lf 110512261243017) (lf 783715955829489692) (lf 13556596804) (lf 110512261243017)) (node (lf 3825541145) (lf 837755297832845340) (lf 3825541145) (lf 3825541145)) (node (lf 67626341195803) (lf 2105426) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578824415) (lf 84664945688596) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 7674566190327676371080) (lf 1144008874291871788) (lf 135247849734194) (lf 7674566190327676371080)) (node (lf 516145) (lf 7896026211044618059816) (lf 516145) (lf 516145)) (node (lf 1876131) (lf 675614713312362504) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 135247849914388) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736280076) (lf 1117002669690388552) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 58829040082955) (lf 918834391621926966) (lf 58829040082955) (lf 58829040082955)) (node (lf 132507192107217) (lf 76968230027276) (lf 132507192107217) (lf 132507192107217)) (node (lf 3195211) (lf 909811792090529818) (lf 3195211) (lf 3195211))) (node (node (lf 129754989961356) (lf 783709901133430808) (lf 129754989961356) (lf 129754989961356)) (node (lf 1744981) (lf 10805673996) (lf 1744981) (lf 1744981)) (node (lf 136905775554745) (lf 9529769998) (lf 136905775554745) (lf 136905775554745)) (node (lf 3473785) (lf 111055641018404) (lf 3473785) (lf 3473785)))) (node (node (node (lf 24740957921293) (lf 100066497314846) (lf 13556662346) (lf 24740957921293)) (node (lf 67624059232283) (lf 9371927859933582409756) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869909) (lf 5503483937) (lf 6241869909) (lf 6241869909)) (node (lf 2105597) (lf 6979616788) (lf 2105597) (lf 2105597))) (node (node (lf 1252047977422454807) (lf 100067639058486) (lf 909835983359918150) (lf 1252047977422454807)) (node (lf 2105533) (lf 98967589863468) (lf 2105533) (lf 2105533)) (node (lf 7315742795) (lf 891787497707962376) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 1071939182068531222) (lf 3326245) (lf 3326245))) (node (node (lf 1318945) (lf 136350381572174) (lf 1318945) (lf 1318945)) (node (lf 59928551710733) (lf 1080980470881976404) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104664576213) (lf 1062926485121449996) (lf 139104664576213) (lf 139104664576213)) (node (lf 3391829) (lf 10335617050) (lf 3391829) (lf 3391829))) (node (node (lf 7583703087) (lf 900818891721736216) (lf 7583703087) (lf 7583703087)) (node (lf 16376332501) (lf 2105364) (lf 16376332501) (lf 16376332501)) (node (lf 69827243499579) (lf 130851414065166) (lf 69827243499579) (lf 69827243499579)) (node (lf 3408255) (lf 129749620686884) (lf 3408255) (lf 3408255)))) (node (node (node (lf 918828892453732493) (lf 139648916504606) (lf 16509747304) (lf 918828892453732493)) (node (lf 4094009373) (lf 981884780365135902) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 141304022384722) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 671764) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007049) (lf 138550546030716) (lf 135247849914450) (lf 119309428007049)) (node (lf 1459208065542299714) (lf 981879282807193644) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 139104396091597) (lf 111059801817096) (lf 139104396091597) (lf 139104396091597)) (node (lf 3277107) (lf 129752439291926) (lf 3277107) (lf 3277107))) (node (node (lf 10846928735012546469922) (lf 1144034163059310682) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 129756332400780) (lf 8043744288718243676218) (lf 129756332400780) (lf 129756332400780)) (node (lf 9298276040562678857908) (lf 7453376395475658784780) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3490145) (lf 891797394118197274) (lf 3490145) (lf 3490145))) (node (node (lf 16174686353) (lf 963856087935860764) (lf 16174686353) (lf 16174686353)) (node (lf 135804116066455) (lf 1157562553255018518) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732084845) (lf 9002902898769591320590) (lf 68727732084845) (lf 68727732084845)) (node (lf 98966986424336) (lf 6979731494) (lf 98966986424336) (lf 98966986424336))))) (node (node (node (node (lf 1122313) (lf 89620398850072) (lf 1108019656671526950) (lf 1122313)) (node (lf 93696104730989123407757334) (lf 9371729701549977747484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885015) (lf 2105394) (lf 16711885015) (lf 16711885015)) (node (lf 69827243728991) (lf 10066509844) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 82208726765350394861289480) (lf 98967590559788) (lf 1071965570347876402) (lf 82208726765350394861289480)) (node (lf 8523341879) (lf 1144034160575987742) (lf 8523341879) (lf 8523341879)) (node (lf 2105567) (lf 639585919380340744) (lf 2105567) (lf 2105567)) (node (lf 3326229) (lf 1062958370958917652) (lf 3326229) (lf 3326229))) (node (node (lf 119857237680274) (lf 981891933633462330) (lf 119857237680274) (lf 119857237680274)) (node (lf 118761216090310) (lf 1116988373153202222) (lf 118761216090310) (lf 118761216090310)) (node (lf 13503584176538449985582) (lf 74773770682376) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3260741) (lf 9076689879462610255894) (lf 3260741) (lf 3260741))) (node (node (lf 1417261) (lf 837748699420672016) (lf 1417261) (lf 1417261)) (node (lf 14027432137) (lf 88520082333708) (lf 14027432137) (lf 14027432137)) (node (lf 1144050661371822262) (lf 693632412504244238) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 3539313) (lf 15972810788) (lf 3539313) (lf 3539313)))) (node (node (node (lf 900812294652502148) (lf 878304192388087836) (lf 15972810820) (lf 900812294652502148)) (node (lf 12416639145) (lf 8855274910680699322396) (lf 12416639145) (lf 12416639145)) (node (lf 67626072629275) (lf 17248911468) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204310388927) (lf 909811792090447892) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10403111059) (lf 900815593925050414) (lf 135247849914418) (lf 10403111059)) (node (lf 466993) (lf 7896125290236420390952) (lf 466993) (lf 466993)) (node (lf 133056209371298) (lf 675614715459846152) (lf 133056209371298) (lf 133056209371298)) (node (lf 3490077) (lf 693636808537489430) (lf 3490077) (lf 3490077))) (node (node (lf 846764701413228684) (lf 954875282128011340) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 58829979607051) (lf 900822192135667770) (lf 58829979607051) (lf 58829979607051)) (node (lf 9445818464107209818288) (lf 76970377510924) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3391821) (lf 10335076378) (lf 3391821) (lf 3391821))) (node (node (lf 11142328850567662002190) (lf 981868287690522648) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 46734814781461) (lf 141296639967244) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284664) (lf 78070828810254) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 3219847) (lf 134148203773988) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9887797112474236461066) (lf 109962102112286) (lf 134153975529546) (lf 9887797112474236461066)) (node (lf 11585104751533025091610) (lf 837764092583575582) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241820749) (lf 134148203773985) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 311316) (lf 3187075) (lf 3187075))) (node (node (lf 117657945956498) (lf 109964250480712) (lf 108858631143494) (lf 117657945956498)) (node (lf 1450145) (lf 1080962878159061036) (lf 1450145) (lf 1450145)) (node (lf 1941613) (lf 1107960283042971656) (lf 1941613) (lf 1941613)) (node (lf 3309863) (lf 891795194289373206) (lf 3309863) (lf 3309863))) (node (node (lf 270353) (lf 981901277938794580) (lf 270353) (lf 270353)) (node (lf 51132458639373) (lf 1144031965176905814) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104933028053) (lf 111060070252556) (lf 139104933028053) (lf 139104933028053)) (node (lf 3424599) (lf 137449289236506) (lf 3424599) (lf 3424599))) (node (node (lf 3288670225) (lf 1144013271600185368) (lf 3288670225) (lf 3288670225)) (node (lf 47834326425623) (lf 5503197204) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204713140443) (lf 78069889384462) (lf 140204713140443) (lf 140204713140443)) (node (lf 3539327) (lf 557094) (lf 3539327) (lf 3539327)))) (node (node (node (lf 25840603766799) (lf 98967322124328) (lf 137454792163436) (lf 25840603766799)) (node (lf 12685107373) (lf 954865381221548062) (lf 12685107373) (lf 12685107373)) (node (lf 8523603999) (lf 1108015261510713452) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 16375513108) (lf 3211529) (lf 3211529))) (node (node (lf 7969822190145161576584) (lf 900819991971561526) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 47834058006599) (lf 8855392013067104190508) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104127590573) (lf 130851011411976) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359035) (lf 137449020801046) (lf 3359035) (lf 3359035))) (node (node (lf 1384489) (lf 1135039055815114819) (lf 1384489) (lf 1384489)) (node (lf 61028197556239) (lf 9371927876426256826426) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528440148023) (lf 891790796242714638) (lf 66528440148023) (lf 66528440148023)) (node (lf 3195235) (lf 9076707896060143026202) (lf 3195235) (lf 3195235))) (node (node (lf 1378133375436873762) (lf 1134992876326076444) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1108004270018969750) (lf 891797397272313882) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 114852675792889672658419804) (lf 8707773007988211138574) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (node (lf 89619861979152) (lf 134148203773990) (lf 89619861979152) (lf 89619861979152))))) (node (node (node (node (lf 40134926082057) (lf 1080953530968047640) (lf 671794) (lf 40134926082057)) (node (lf 135252682408119) (lf 954862087518715932) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564368537) (lf 13288874054) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634747998) (lf 909809593067159572) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 79724190736521) (lf 900814494413422636) (lf 111057654333490) (lf 79724190736521)) (node (lf 12819325111) (lf 7379481348182792060968) (lf 12819325111) (lf 12819325111)) (node (lf 1777825) (lf 74769206771720) (lf 1777825) (lf 1777825)) (node (lf 3326231) (lf 1062960569982205972) (lf 3326231) (lf 3326231))) (node (node (lf 1286173) (lf 1144016570873266234) (lf 1286173) (lf 1286173)) (node (lf 972891882211819656) (lf 9371900848231422787630) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16108085422) (lf 1107960283043528712) (lf 16108085422) (lf 16108085422)) (node (lf 3211591) (lf 1098960780235784214) (lf 3211591) (lf 3211591))) (node (node (lf 59927477723149) (lf 6862963493724590800912) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027399313) (lf 137449759055994) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 8781343811501069385742) (lf 2039929) (lf 2039929)) (node (lf 3342709) (lf 4563812388) (lf 3342709) (lf 3342709)))) (node (node (node (lf 5033271307) (lf 981874339434151964) (lf 111063962566726) (lf 5033271307)) (node (lf 12416622745) (lf 7822338307344378200092) (lf 12416622745) (lf 12416622745)) (node (lf 122610245001371) (lf 17248977012) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099197104318) (lf 1098962979258581012) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1243039678521868309) (lf 954858789453594670) (lf 1107994367903711300) (lf 1243039678521868309)) (node (lf 1564861) (lf 7896161319033439420456) (lf 1564861) (lf 1564861)) (node (lf 66528037642281) (lf 675614717875765256) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440927) (lf 9076491721079005593622) (lf 3440927) (lf 3440927))) (node (node (lf 52228882915351) (lf 1117004868713644108) (lf 52228882915351) (lf 52228882915351)) (node (lf 99740291233316286277107722) (lf 1144016572014116922) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846332147) (lf 9395535884) (lf 16846332147) (lf 16846332147)) (node (lf 3408207) (lf 1071941381091803162) (lf 3408207) (lf 3408207))) (node (node (lf 130854635831471) (lf 810742501127585816) (lf 130854635831471) (lf 130854635831471)) (node (lf 64327135043605) (lf 17248141326) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 1107963581577871374) (lf 2056315) (lf 2056315)) (node (lf 3391869) (lf 1107994367903711268) (lf 3391869) (lf 3391869)))) (node (node (node (lf 95118293082253) (lf 117658683621406) (lf 15838576722) (lf 95118293082253)) (node (lf 137451705696443) (lf 837765192095219742) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241755165) (lf 141300801011786) (lf 6241755165) (lf 6241755165)) (node (lf 3252619) (lf 5503238164) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 116560313475156) (lf 1098987168515031110) (lf 1253401)) (node (lf 581699) (lf 8043600165833586163756) (lf 581699) (lf 581699)) (node (lf 68727060930605) (lf 891787497707978760) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391789) (lf 1071939182068547606) (lf 3391789) (lf 3391789))) (node (node (lf 1335331) (lf 981902377450422358) (lf 1335331) (lf 1335331)) (node (lf 130306155323595) (lf 1144052855897833596) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104664461493) (lf 130851279847436) (lf 139104664461493) (lf 139104664461493)) (node (lf 3391835) (lf 1107970178647736346) (lf 3391835) (lf 3391835))) (node (node (lf 11879702697) (lf 774704900767727644) (lf 11879702697) (lf 11879702697)) (node (lf 103367511432038939215151126) (lf 134151224066068) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067032763) (lf 78070829056014) (lf 139105067032763) (lf 139105067032763)) (node (lf 117658683621443) (lf 852006) (lf 117658683621443) (lf 117658683621443)))) (node (node (node (lf 43432789794827) (lf 900812295390167080) (lf 137455463252086) (lf 43432789794827)) (node (lf 12685058205) (lf 1116994970222805022) (lf 12685058205) (lf 12685058205)) (node (lf 139652943790294) (lf 630578717038575624) (lf 139652943790294) (lf 139652943790294)) (node (lf 3244301) (lf 108856349179924) (lf 3244301) (lf 3244301))) (node (node (lf 50029859676187) (lf 963870386754863158) (lf 50029859676187) (lf 50029859676187)) (node (lf 117661167575234) (lf 819750794927980590) (lf 117661167575234) (lf 117661167575234)) (node (lf 1080994217999302828) (lf 74772294025224) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3522875) (lf 82470351814678) (lf 3522875) (lf 3522875))) (node (node (lf 57727112241189) (lf 684626310210977808) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465358) (lf 1144024264971239496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1684415537855774774) (lf 1098956382188765198) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3342691) (lf 4563714084) (lf 3342691) (lf 3342691))) (node (node (lf 16376070325) (lf 8043537106642709839900) (lf 16376070325) (lf 16376070325)) (node (lf 5973401685) (lf 2105380) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792886373586534460) (lf 1071934784022396942) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (node (lf 1144003925214478352) (lf 108858631045158) (lf 1144003925214478352) (lf 1144003925214478352)))))) (node (node (node (node (node (lf 1204357) (lf 98966986489880) (lf 1071967769371164710) (lf 1204357)) (node (lf 31339772796951) (lf 7527046286976412385308) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901717) (lf 1056806) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606975724) (lf 1098956382189453326) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1179791) (lf 963862690173468712) (lf 129749620391986) (lf 1179791)) (node (lf 1564735) (lf 981896874993221662) (lf 1564735) (lf 1564735)) (node (lf 761937) (lf 5534662808028219293704) (lf 761937) (lf 761937)) (node (lf 3440913) (lf 134148203626516) (lf 3440913) (lf 3440913))) (node (node (lf 50029859659787) (lf 1144014371850010678) (lf 50029859659787) (lf 50029859659787)) (node (lf 40136939708425) (lf 9371783754641110941742) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929839) (lf 74773770567688) (lf 62129856929839) (lf 62129856929839)) (node (lf 3473729) (lf 1071939182068793366) (lf 3473729) (lf 3473729))) (node (node (lf 89464347826477860678582280) (lf 702640708720492560) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7583965263) (lf 9298239989218691383372) (lf 7583965263) (lf 7583965263)) (node (lf 140204444672183) (lf 675618012786769934) (lf 140204444672183) (lf 140204444672183)) (node (lf 3285391) (lf 409636) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92919001391241) (lf 107212852936732) (lf 16509747250) (lf 92919001391241)) (node (lf 3825655849) (lf 8043600157037493141532) (lf 3825655849) (lf 3825655849)) (node (lf 51133398278171) (lf 17248632906) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578889967) (lf 1098960780235292692) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 114908697043081) (lf 981879287706239020) (lf 6979993650) (lf 114908697043081)) (node (lf 17114325167) (lf 954862088324022312) (lf 17114325167) (lf 17114325167)) (node (lf 194620672196642) (lf 1098953083653881864) (lf 194620672196642) (lf 194620672196642)) (node (lf 3490073) (lf 129749620686868) (lf 3490073) (lf 3490073))) (node (node (lf 51129237069837) (lf 963880282359513160) (lf 51129237069837) (lf 51129237069837)) (node (lf 43435877294091) (lf 9372080992216517935150) (lf 43435877294091) (lf 43435877294091)) (node (lf 111225898279995991998988336) (lf 8707502790911056789516) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3457353) (lf 10335059994) (lf 3457353) (lf 3457353))) (node (node (lf 103365905588364) (lf 6862891440528599253016) (lf 103365905588364) (lf 103365905588364)) (node (lf 1522263958689046594) (lf 141296371826696) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 113643749955258445145505848) (lf 78070828793870) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3408249) (lf 129749620244516) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1155085) (lf 94568939094046) (lf 134153707094086) (lf 1155085)) (node (lf 9150418326558640242840) (lf 8855419025868775440412) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 137453853434010) (lf 141304022384690) (lf 137453853434010) (lf 137453853434010)) (node (lf 1056889) (lf 4563697684) (lf 1056889) (lf 1056889))) (node (node (lf 47830836387863) (lf 1116988376039227438) (lf 130849266532420) (lf 47830836387863)) (node (lf 1548473) (lf 837768498280611884) (lf 1548473) (lf 1548473)) (node (lf 1621361843598065704) (lf 9127100424) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195173) (lf 891795194289356822) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614550798358) (lf 117660831105102) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1679437) (lf 963882482523619404) (lf 1679437) (lf 1679437)) (node (lf 204517216788564) (lf 891789696731234316) (lf 204517216788564) (lf 204517216788564)) (node (lf 3277139) (lf 108861986488346) (lf 3277139) (lf 3277139))) (node (node (lf 3288719405) (lf 783709903281045528) (lf 3288719405) (lf 3288719405)) (node (lf 1769685) (lf 270356) (lf 1769685) (lf 1769685)) (node (lf 68727731871803) (lf 9530130446) (lf 68727731871803) (lf 68727731871803)) (node (lf 3539325) (lf 134148203888676) (lf 3539325) (lf 3539325)))) (node (node (node (lf 774704907479523460) (lf 131952334995486) (lf 15838576744) (lf 774704907479523460)) (node (lf 4094124077) (lf 119858847760414) (lf 4094124077) (lf 4094124077)) (node (lf 8523604059) (lf 17247830098) (lf 8523604059) (lf 8523604059)) (node (lf 3326211) (lf 557076) (lf 3326211) (lf 3326211))) (node (node (lf 84628054252200188107194376) (lf 119859855130714) (lf 1071967769371410506) (lf 84628054252200188107194376)) (node (lf 46734412161093) (lf 8043681230626878980140) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104396091621) (lf 9127215112) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162419) (lf 111060741341206) (lf 3162419) (lf 3162419))) (node (node (lf 160531382312994) (lf 1080983768276009050) (lf 160531382312994) (lf 160531382312994)) (node (lf 114362968260748) (lf 1080966172667134010) (lf 114362968260748) (lf 114362968260748)) (node (lf 9298276040563618382004) (lf 76971317280780) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3408225) (lf 1107970178647883802) (lf 3408225) (lf 3408225))) (node (node (lf 16174686381) (lf 918820090991067164) (lf 16174686381) (lf 16174686381)) (node (lf 135804653068487) (lf 141297311350806) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135045111048782010) (lf 891790797048430606) (lf 1135045111048782010) (lf 1135045111048782010)) (node (lf 756694357259911184) (lf 16778215462) (lf 756694357259911184) (lf 756694357259911184))))) (node (node (node (node (lf 1597587) (lf 878304192119652376) (lf 130849266532390) (lf 1597587)) (node (lf 65424633258023) (lf 9297933718055750565916) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901657) (lf 137449758998566) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609204256956) (lf 9076870019049658892302) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 9346855575561) (lf 1134999476013858856) (lf 909835981346619442) (lf 9346855575561)) (node (lf 8523341883) (lf 1080983764853276702) (lf 8523341883) (lf 8523341883)) (node (lf 106390194915959185433296928) (lf 639585917232857096) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178773) (lf 6979878932) (lf 3178773) (lf 3178773))) (node (node (lf 120409073885339) (lf 954865386523361338) (lf 120409073885339) (lf 120409073885339)) (node (lf 99135754527527676485877768) (lf 9371846805035894243374) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69826438324303) (lf 9076689871766028861448) (lf 69826438324303) (lf 69826438324303)) (node (lf 3178821) (lf 891795195094941718) (lf 3178821) (lf 3178821))) (node (node (lf 12349415560) (lf 8043483056850111528976) (lf 12349415560) (lf 12349415560)) (node (lf 7583965257) (lf 1144052852273938510) (lf 7583965257) (lf 7583965257)) (node (lf 135805995245751) (lf 8781325797102559870990) (lf 135805995245751) (lf 135805995245751)) (node (lf 3457393) (lf 671780) (lf 3457393) (lf 3457393)))) (node (node (node (lf 756688309946753156) (lf 98966986522652) (lf 671812) (lf 756688309946753156)) (node (lf 8120639529) (lf 7822257242551085383708) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694859) (lf 1319016) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578824383) (lf 10334978068) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 7674638256168252850316) (lf 98967724777518) (lf 129749620686898) (lf 7674638256168252850316)) (node (lf 1056831) (lf 8043618178033072422952) (lf 1056831) (lf 1056831)) (node (lf 1990851) (lf 675614713446580232) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 137447141605396) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736230924) (lf 1135017068199903304) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 58829979639883) (lf 954863188640956470) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192107185) (lf 76968364245004) (lf 132507192107185) (lf 132507192107185)) (node (lf 3244363) (lf 84667898560538) (lf 3244363) (lf 3244363))) (node (node (lf 1433647) (lf 98966247292952) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 17248124940) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775325369) (lf 78068681326606) (lf 136905775325369) (lf 136905775325369)) (node (lf 3506553) (lf 5503483940) (lf 3506553) (lf 3506553)))) (node (node (node (lf 42333143965709) (lf 102265520603166) (lf 13556842570) (lf 42333143965709)) (node (lf 34638576115739) (lf 837761893560287262) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869901) (lf 8657715268) (lf 6241869901) (lf 6241869901)) (node (lf 2105593) (lf 129749620129812) (lf 2105593) (lf 2105593))) (node (node (lf 1252047979033116695) (lf 107214598996022) (lf 8707773038774536716358) (lf 1252047979033116695)) (node (lf 1515697) (lf 954862088592457772) (lf 1515697) (lf 1515697)) (node (lf 8255299691) (lf 909801896485879816) (lf 8255299691) (lf 8255299691)) (node (lf 3162407) (lf 1107967979624366102) (lf 3162407) (lf 3162407))) (node (node (lf 270367) (lf 138549404860494) (lf 270367) (lf 270367)) (node (lf 59928820162629) (lf 1135023666410520660) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104664576181) (lf 9395650572) (lf 139104664576181) (lf 139104664576181)) (node (lf 3424597) (lf 129752707727386) (lf 3424597) (lf 3424597))) (node (node (lf 3288703017) (lf 918833290231250968) (lf 3288703017) (lf 3288703017)) (node (lf 1761367) (lf 4563673108) (lf 1761367) (lf 1761367)) (node (lf 67627146502203) (lf 134149948997646) (lf 67627146502203) (lf 67627146502203)) (node (lf 3441023) (lf 130849266532388) (lf 3441023) (lf 3441023)))) (node (node (node (lf 918828892453707908) (lf 774711505823563816) (lf 16778215528) (lf 918828892453707908)) (node (lf 8389107757) (lf 900822184887795742) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 141303619682408) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 851988) (lf 3514795) (lf 3514795))) (node (node (lf 828750302635278472) (lf 139650057658494) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1459212463588810818) (lf 1080958476085739564) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 139104396091565) (lf 9127477256) (lf 139104396091565) (lf 139104396091565)) (node (lf 3309875) (lf 130851950936086) (lf 3309875) (lf 3309875))) (node (node (lf 1324083581899038754) (lf 1117024659922944112) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 61028197556295) (lf 8855419042361449857082) (lf 61028197556295) (lf 61028197556295)) (node (lf 2023543) (lf 8781713105571002810380) (lf 2023543) (lf 2023543)) (node (lf 3514795) (lf 9076689881661633511450) (lf 3514795) (lf 3514795))) (node (node (lf 8855234388183685070992) (lf 981870486713778204) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1108007568621101254) (lf 10805788698) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727732084797) (lf 9076689875064563744782) (lf 68727732084797) (lf 68727732084797)) (node (lf 819744752043212816) (lf 111055641018406) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 22541666230281) (lf 954852741401444376) (lf 557106) (lf 22541666230281)) (node (lf 135802102669463) (lf 837768497206870044) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384921) (lf 557089) (lf 14564384921) (lf 14564384921)) (node (lf 69827243663455) (lf 82466727706644) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 82209907429036952849072140) (lf 98967589773356) (lf 1098987168514752562) (lf 82209907429036952849072140)) (node (lf 4228243487) (lf 810742502201327656) (lf 4228243487) (lf 4228243487)) (node (lf 1826977) (lf 639585920856735752) (lf 1826977) (lf 1826977)) (node (lf 3211543) (lf 1098987168514752532) (lf 3211543) (lf 3211543))) (node (node (lf 119859250954395) (lf 1080966176089964602) (lf 119859250954395) (lf 119859250954395)) (node (lf 972891882211819656) (lf 1135002771931119662) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140203907735727) (lf 1107960283043348488) (lf 140203907735727) (lf 140203907735727)) (node (lf 3293509) (lf 909809593604456470) (lf 3293509) (lf 3293509))) (node (node (lf 33538124849165) (lf 918813493921300496) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174948557) (lf 1319041) (lf 16174948557) (lf 16174948557)) (node (lf 1117028513516011702) (lf 7305604285601620901902) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 3178869) (lf 16375513124) (lf 3178869) (lf 3178869)))) (node (node (node (lf 900812294652559497) (lf 918823944650850332) (lf 16375513156) (lf 900812294652559497)) (node (lf 12416639129) (lf 9150422815860589019164) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608357357961242) (lf 15973228654) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204310257855) (lf 84669374873620) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10335994003) (lf 918829992434565166) (lf 1108019656671526962) (lf 10335994003)) (node (lf 1056825) (lf 8855355982071061905448) (lf 1056825) (lf 1056825)) (node (lf 16443613413) (lf 7305586267904576503816) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 84672461881366) (lf 3522845) (lf 3522845))) (node (node (lf 103364831715468) (lf 981896879892283468) (lf 103364831715468) (lf 103364831715468)) (node (lf 99740291233317385855918146) (lf 954865387664212026) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1153054011731607728) (lf 76971317035020) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3457357) (lf 84665751093274) (lf 3457357) (lf 3457357))) (node (node (lf 131403519221903) (lf 6346436649659320827928) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327135158293) (lf 88520215658510) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445854497302812229816) (lf 78072305205262) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 3244411) (lf 135247849619492) (lf 3244411) (lf 3244411)))) (node (node (node (lf 9887797121271134789642) (lf 112161125400606) (lf 135253487173706) (lf 9887797121271134789642)) (node (lf 138001394393243) (lf 918828887084204062) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369941) (lf 135247849619489) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 3355754516) (lf 3195139) (lf 3195139))) (node (node (lf 963870386017198226) (lf 112162266964044) (lf 1107994367903809606) (lf 963870386017198226)) (node (lf 2105521) (lf 1116991675178090540) (lf 2105521) (lf 2105521)) (node (lf 68727060930667) (lf 9127116808) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326247) (lf 909809593067290646) (lf 3326247) (lf 3326247))) (node (node (lf 1319069) (lf 1080980469741125716) (lf 1319069) (lf 1319069)) (node (lf 59928551661581) (lf 1144034164200161370) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028021) (lf 9395912716) (lf 139104933028021) (lf 139104933028021)) (node (lf 3473751) (lf 84666959151130) (lf 3473751) (lf 3473751))) (node (node (lf 7583703081) (lf 7896026202248525037592) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003799) (lf 8657715220) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204713140411) (lf 891790796242960398) (lf 140204713140411) (lf 140204713140411)) (node (lf 95668450910254) (lf 13288128550) (lf 95668450910254) (lf 95668450910254)))) (node (node (node (lf 43432789811215) (lf 107214464679976) (lf 135255903092846) (lf 43432789811215)) (node (lf 12685107357) (lf 963872580610506782) (lf 12685107357) (lf 12685107357)) (node (lf 14967070935) (lf 1126029660020228204) (lf 14967070935) (lf 14967070935)) (node (lf 3326217) (lf 16509747220) (lf 3326217) (lf 3326217))) (node (node (lf 972878685320454280) (lf 918834390481076278) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1468216364308684866) (lf 8043744281021662281772) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 139104127393965) (lf 134149546344456) (lf 139104127393965) (lf 139104127393965)) (node (lf 3391803) (lf 82467935895574) (lf 3391803) (lf 3391803))) (node (node (lf 26940786663461) (lf 1144046257687216240) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028197523471) (lf 9298239979323086733370) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826975031351) (lf 78072305057806) (lf 69826975031351) (lf 69826975031351)) (node (lf 3228003) (lf 1098962979259039770) (lf 3228003) (lf 3228003))) (node (node (lf 12617973941) (lf 1144000075715035164) (lf 12617973941) (lf 12617973941)) (node (lf 9076798002144061472918) (lf 909811795781828634) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658419772) (lf 8781559984283183562766) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (node (lf 963877532305375248) (lf 135247849619494) (lf 963877532305375248) (lf 963877532305375248))))) (node (node (node (node (lf 1188989886728896521) (lf 1116982327987077144) (lf 852018) (lf 1188989886728896521)) (node (lf 1107989974287310998) (lf 963869286773473308) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16711885001) (lf 17248600134) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186634747966) (lf 82468875190292) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 114908697059469) (lf 918828892922937388) (lf 1062960569982206002) (lf 114908697059469)) (node (lf 12819325103) (lf 8855220874082240544808) (lf 12819325103) (lf 12819325103)) (node (lf 2105553) (lf 74769340989448) (lf 2105553) (lf 2105553)) (node (lf 3375385) (lf 1098989367538040852) (lf 3375385) (lf 3375385))) (node (node (lf 15944730714125) (lf 918844286085726280) (lf 15944730714125) (lf 15944730714125)) (node (lf 118761216090248) (lf 9371927869829187059758) (lf 118761216090248) (lf 118761216090248)) (node (lf 17047609518) (lf 639588115450806284) (lf 17047609518) (lf 17047609518)) (node (lf 3260743) (lf 1107967979624742934) (lf 3260743) (lf 3260743))) (node (node (lf 11068532865974057410572) (lf 8043555114444149587984) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16174948497) (lf 88519813136392) (lf 16174948497) (lf 16174948497)) (node (lf 66528440393833) (lf 78067876003854) (lf 66528440393833) (lf 66528440393833)) (node (lf 3211639) (lf 108856349179940) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1812062219) (lf 981870486714081308) (lf 13288226886) (lf 1812062219)) (node (lf 16711622837) (lf 8043699236229295472668) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356763) (lf 17248993398) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445881518900173848766) (lf 1107970178647539732) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 151738241974293) (lf 963865988708352046) (lf 111056177938500) (lf 151738241974293)) (node (lf 1564857) (lf 8043744278822639026216) (lf 1564857) (lf 1564857)) (node (lf 62129453998121) (lf 8781325793804024987656) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473695) (lf 82465922514966) (lf 3473695) (lf 3473695))) (node (node (lf 34636696870927) (lf 1135019267223158860) (lf 34636696870927) (lf 34636696870927)) (node (lf 99740291233317385788735498) (lf 954873084245606472) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846348531) (lf 76969169682444) (lf 16846348531) (lf 16846348531)) (node (lf 3457359) (lf 1107970178647638042) (lf 3457359) (lf 3457359))) (node (node (lf 130853696299150) (lf 6715389545532692463640) (lf 130853696299150) (lf 130853696299150)) (node (lf 102762089264516544363790356) (lf 88520216051726) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69827377979483) (lf 9529868302) (lf 69827377979483) (lf 69827377979483)) (node (lf 3416479) (lf 111056177938468) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112710479126669) (lf 117660831105054) (lf 15972810834) (lf 112710479126669)) (node (lf 1126004373065261210) (lf 981880382318559262) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8389369885) (lf 1062960573539254346) (lf 8389369885) (lf 8389369885)) (node (lf 3260675) (lf 6979633172) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 116561320247380) (lf 1107994367903989830) (lf 13745439023113)) (node (lf 614467) (lf 7379535393577343860780) (lf 614467) (lf 614467)) (node (lf 62129722466349) (lf 909801896485896200) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457325) (lf 1107967979624382486) (lf 3457325) (lf 3457325))) (node (node (lf 303139) (lf 1080981569252753494) (lf 303139) (lf 303139)) (node (lf 114912724082829) (lf 8043618185729653817398) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104664330421) (lf 134149814779916) (lf 139104664330421) (lf 139104664330421)) (node (lf 3490139) (lf 891797393312874522) (lf 3490139) (lf 3490139))) (node (node (lf 11879702673) (lf 783712100156686364) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038939215052822) (lf 137449758998548) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204578660539) (lf 78072305451022) (lf 140204578660539) (lf 140204578660539)) (node (lf 734170311808974864) (lf 15838576678) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 43433863667727) (lf 900827139132686376) (lf 108856349327410) (lf 43433863667727)) (node (lf 16980091061) (lf 1135009369000722462) (lf 16980091061) (lf 16980091061)) (node (lf 778333) (lf 630578717172793352) (lf 778333) (lf 778333)) (node (lf 3211535) (lf 111055640870932) (lf 3211535) (lf 3211535))) (node (node (lf 32437539397643) (lf 981884785264377910) (lf 32437539397643) (lf 32437539397643)) (node (lf 13423403202) (lf 837765193437495342) (lf 13423403202) (lf 13423403202)) (node (lf 1135039063399170220) (lf 74773770420232) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3350935) (lf 891795194289618966) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 6420151563962208682000) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 1080976068271784012) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140204444672243) (lf 1107963581577723918) (lf 140204444672243) (lf 140204444672243)) (node (lf 3178857) (lf 111055640772644) (lf 3178857) (lf 3178857))) (node (node (lf 16376103093) (lf 810742501396021276) (lf 16376103093) (lf 16376103093)) (node (lf 5973401673) (lf 10805084196) (lf 5973401673) (lf 5973401673)) (node (lf 139105067245805) (lf 1098956382189273102) (lf 139105067245805) (lf 139105067245805)) (node (lf 89620398456856) (lf 1071965570347876390) (lf 89620398456856) (lf 89620398456856)))))))
set_option maxRecDepth 524288 in
private def p33437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x58c0fa42f785ba0bda8bac1690d8b129c8ba86c4a313057c8c451c7899244728e2c0430cbd1a06328864b0d01470e26d918aa307058c8894bed8756132c3bc4a9f8ca2193c54f417385ba05840b94b8d988e08345f64b15971a2c542858b88961b12f425f8b0c953f2c8454f84c116152da605a80da96cf2c24328864b16ce142c5b4510385ba440a5bfc77907551d263a483aa95771b440b84ab9987e0b5c16282d3059a30248c1915095632ae455d84bb15611df63be84a696fb17342e38b5c9613144c2868b5a95d301dc03c8a5e8e53462c328864d16fe142457484dd17011a065848b7d0a162de232dc1390106001432d86808d53054405c822d01cd156e073830f0e521aa22a6c54d0ab612d28e0c4790c7d46fe23d83ee86370e7c0f680b086330c6424c831aa37b0a1430651bb872a128a294c6490a5146e61ce80aea36f157c30551b58c9a08fc2ab85b6826f055c09b51b384e217ea8d8c6b90d3d03460688237232546be173838b06b546462479191029546b60a88269020604aa8d5c403018e038a8d4c155009e117409751a782a209b4026812ea34b08c42078689891e1a240715193882e03ca8a0c53f0bc51b5e36b81708d874504361518f834e0d9c27f47298e1a1ca260ac0b908b2463a5fcc7930d171dbc3454bf183b20e4c04b4b5d8c9a192c3578b5c96eb06540374b1f88be464c2fe8a4d8f8a1ad63b786b4947714ec25a49f7963e293451d810913ed2c7e58f8a8101fa2dd2174c2db02be0ba2593cbf11886094c60a46c38c9a192c2f246718ce21b0a58fc10301f62a5250ac64b142a19343258b27163e2fe458346a182a21a828d1c40702a208c405c86a181ce1a8409551a1834e13ea8c7c153231d467e15d80e50e0a1a8e3d586a296b7194432582d3059a07dc5ad519d8e0a0aea8cdc6af0acd1db63b682baa333054c073809b232f1a8c3d586868de71f2c37951958f5e1a9e3b786a6983f306c60f83051861464e138812ea3231ae43b2517b891e1a2635187ab0ed119b633686888f171e2c35cc7cb0d711d3e8bd874ea31f039c350812ea31b15f4374879f8f6a1e7a8c5c64b0d5e2d228c4c2f122fa059a346c6710d1943f687e84a68acf193c326849b078e159a8c1c21d041e460a3b9c773094d1abe16982cd03ed1a8635787bf0d411e3e336878ea30f0b5c16681a88e4f193c32585948adb1e4439345678ada12a42b35185802600423c6c7250f561e3236dc6710db5460e32582d3059a07dc5995181816a00428bfd10b0e351ef63df87bc85d30ba438c86cd02d145f636587178ec61c5a8bdc7ab0f8145e633886a897f3040c2e38bf8a2ef0bb4387c4a70e1e45d63d98772a2e70b7c020833aa2e3097408d47478756197e00287470f0e197a38ec49f0936004c18f46738f6619ca0b9c6d102e51b5e36b871d05f145be229846322a5283e8b7826b04ce283a8b7ca0304de28e2180c2e3060145b61ca8316a2a7454c097516b84fa04ce0ab8132a2cf123c8b38620a2d3123c8a491678f921d928b2c15704ee0a7416c4bb5859e0afc0dd49ad80f201dc4d64bb18a7a12d24e3cbb1176a0b6229cc6510a7126ce4d98075138d1c0e38182baa2bf457c15d516385c60042731c20d1cc5458629f85928f5319c43b8466b8cd61ea28a9c48f0d5e1efc3b343bf889a0efa094d15302511db638186dd8f7e1b721dfc463077d1d360ab806502690efe1fe83a3091e0efc3b387bf0e9919be337876d091d1ce63b78738a2bf1c043e4c7cb0f911a5e3da86969f973f2c2188fc2a2bb107c2dc46ab8f421aaa8adc1e304f6069a8acc53f0969455e13d81f8a2ab09ec0f182d881df056407751538d6a0aec3378708a2a3305460982d89813301460482d8a29f0a7412d4bcd97922f3416c40f582b203d23a2c72f0e8945363d08680a297189c2cd46f58f961bd217ec2e305f91ace39b87910d65189632184710c4945263218624a28f1efc35751458c9214a415d878f0f221c1a3dbc7a10f6d1d4e3e587528e771f2c39d46658e921524332879a8eeb1dd425346998f0e1a625c7c6510c9a192c5c7850b17152ef60d88bbc8e431d8c390513da2321b3a334c6690dad1c7633487228cb3196416e871d05f51bb6170913c8cff1ed433f46618dda19848a1c65f0009450624a8444a27f19443258518a27b0bec1d5913b8e3a1ed43a1472f8f421cba89cc03b226f0bc432ac70f0caa194e3298004a26b1c3c3d986e68d9b19a436643a985c20ea2899d10b0e81441e002910702d11a3e3d9868ea263083c1e99126a25f1d8c3a447798ef2129a896c4a707521de63bc912b8f0e1d1a368c4a70da21ed43ba512984b6178a893c2e1075607d4892c7490ec61bba891c17d02e1444e253911303e9448608f80c0a23f43dc374511d8ef2129a88dc6e722331ecc362511783ee159233dc7b30cf5445625381f322271de4888c7870dd9196e3d0865a8e631d8c398465d867a1cbc32e910f8cb60012396d0fb0e594436395910b8f661c3a87fd0ff0da14426253877b0cc719943318004a20f1b143d98652a20b047c02b510385f6440638e90ff8cb2195e32b8004a1fb1dd487dc7b50e3943e687c8c1e8eef1ddc25350f986de309a87bc7b50da143d60b08c08a1e7132461a50f182c205ca0f8c16303e10e9617083a4a1df0e3c0eb84bf0a51) (ReplayFast.packedGroup 6 0x5c28c7d0f72435307e328864d164b0b5c16691a096432c24328864f0c962c842848b24961f168461c4b0b8ca2193424f82d7059a463a558c36106811a0624d849f062a168461c8c1f0d012a7654e8b0915611a06328864b0d022c245858509161d48f61ea916ea4770bb460d4c0da2fe0bda5d3d1fd0e352e8618291768c3318645d3817d174118660bd818518191686328864b0a3514ae0ec839304e2117c0a887c50f2617ec2fe85270a56168430c82baa47308e42dc4bc183c214d25dfcbbf1782128a91bc2a3246b08dc10e52338116021c918c1df01652f9e89783aa97cb2f9c5f282d8a45f083c0b8522d8406460a6c3c2131b0d48ae12d85e8a45308440fa520d85be4832913c34922dd131e2cf84c6a44b14f42af85e6a4470ecc2a45221841e07c290fc3970a71487620e80f28da71e8c369521b840605c290ccefd060a3bda8f9c3d723e5485e1e982f8a2bf457c311472f8e5e0cf28dcd1b90f7d485628e81ed0111195616f86552381484e21283a8a4230e9c907c303079e0bf2906d1ab23f544d689a81f2a41711ec31f52098bd2178413c860ea40f004c01a5205847216da900d20100d1088e176917d02c9088611182bf0441480e18282eca4030a040d451ff841e32ca8fed10b05d947ee32a82eca3f30dc439082faa3ef04540ab84a2a3eb08440f851f38426033a8f8c2310e1547be0bd8164a3db1a5c06751eb8d820aea37dc6c10df547a639f8764a1fb43f417c51e7882a16da8f2c4250755478e10e91e1846e03522bdc57b098205c28efd1310c4547762cf8546963f2c7c253472d86e20cec39682faa3b7198c8ecc6ef03e1475e12b825905b147562e984b4a3a70a1409b51d18c5a14628e7c3712205473618382f8a3970f4c1eb8ec69c8f0ecc1db8e46a3933ed41da8e52a3830d241da82f0a37b06140b251b9879e0c028dbd12f0d9546ce1db83a7235f44940f851ab86060bfa8d2c1af0a4214728d1ce4d22df0ed44d9515583e2446c0b4510da21a0bb28a9c3b3074d44c633787d2982b0b840024b1fa25e0e9a4d9c3a7135b44cc17847cb86920bb23dfc43107551ed61b882fa8f67149c3c787648ab710342ad47ab82a2454a094c15102511e860a8916e8f33054c8d2479782a22c7a3c8c16122611e1e2048c148f0b11648d14781935a26ca354c4090d511dfe0a991aa8edf11548d747638c8a46ca3afc23b22a91c3611a821a85e30b6c17845a98c8e16a22d3c6470b4d168e32385a2825b0544096412b82a204aa097c151025d188632186208c47190c311461d8c86187230fc6430c3d02560aa809485d70b6c17542ef85b60bba176c2db05d9169632385a48bef19142fb42f985ba0be20b3c15f02cd05960af81648137055404d409782aa025a292c6490a4914ae324852a81cf054c07340e382a6038a072c15301c917e632285f88bfb19142fe45f58c8a17d22fdc6450bf50cee16f833a867b0b7c19e433985be0ce219bc2df066d0cfe16f833e8a4f192429346fd8e1a1bf2371c70d0dc51ade38686b68dff1dbc3af46c18ede1b02002c6ff00091bc637f86f08d3b1bfc34e46958dfe1a5233bc6ff0ced1a6e3b1869a8d271d8c34940458f22011239fc7910e7d1cde3c887368dcb1e4437246df8f221b7a3aac7ab0ea91c963d587248ebb1efc3ae47358f7e1cd237bc7bf0ded1d6e3e5875a8ef71e1c3cc46918f0e1a423b8c7a10f0919f63d0867c8ed71ed43c046758f6a19d23b4c7b30f2d1d9e3d9877e894f1dec253448f8ee2123a3b2c76b091d1c263b4848e8e0f1d9c24746798eca123a15dc7090575199e38382ba808b19e402240058cce00121d3c2e1074d0eae17083aa828f053c0a34149829e05220a2c14f028902660aa809883e7058c0f9417182c205c20b6c16102d905be0b0816e85f70b7417d414b829e052a0e1c4cf038546b632591c0a32719348db515d8c9e45728bac64d237945b60ad91b8a28305648c94bf182aa2fc2893c4532359448e20c916ca1df0e541b34b8f8476455a3d4cb09171d02ce0ad80b2815b056c05640ab82b602aa058c15b016102be0ad80ae826b055c09a434185ca0d0229bc6510a6d14d632885348a671944299474d8c9243ba17fc2e305fd0d16172834481ef056407b40f182b203c2079c15901e50d0e17283428c1f193430745bb8c9e16ea31fc64b0c7d16e632785b88b6f193c2db45b58c9e16d22d9c64f0b6518f6325863c8c77192c31d46398c9618e2306c64d0c19182e326860a8c13193430446078c9a181a18dc15b063503460ac80d08e0b0a043a646d9830e0aec38287ab0db11c2e15d848f0f521c2a380c7010575444e15d870d0e1531ee04e806a98e702d408d4c6182c2448a62cc4d3099641420e1c4c920e906fe0df82c10385304626884c918c11b5e16e86d6971b43ec36346d782c21b5a5c4c163224d1d260b1864f0c96165410184a70ef6444c3b18b7d0e912dee326864b22812de626584cf18e52c66326864b088214fc2f04aff82be45d257ec64d0c962bfc58c8b1715fa17045c68c108cb700fc32d4b0d8b3e15ea3abc73f0f221d5a558c65115622c3426084bd16f12c36328864f171212fc5bd47a38f0e1e8a0b4c15f02d12a763278a9c956319443278ab0954311042f04a9f98b2472463d4a9d953e2c3455084bb153947261e98c6c83eb)) (q (ReplayFast.packedGroup 6 0x163c6218c39185a0b840888b790ca2193c326864b05ae0b4c16682c50b32080c618852312e21df437881f122a12c1661c82cd058a0974328864d05ae2ddc28581bd16092c262d08a92960f03f451c4afd8072198a0ccc111033230d254fcb05160e16fc58047a982d246dc1d441999626310c0cc87a90b7e2d6a3d4c50305ae0b140de87a9153d06662818c430c9e192c16b82d3059a0b140cc85ed16ba163c8a8859315fa0f3c0b18c430996129c89783ab18592bf61708c2c83330b340cc864f0c9a0b4c88b8c3c95e30bbc357d17d02cd159e16d91088937319c24d83c71836194432686af0ace2bf45a28b4d09b62d3a577c88f111613744374aeb88ea0a6c8b34ac18536188a4bac97505e1296e51f8a8701f62d8a52ac9dd14b6040c52a4abb813a00c255bc32b2211271e070870a92eb057c38749398a521eb63c787ac8e53058455d472782fe05ba38ec2df22591b1610681f08c8304cc034461b85b61df22d0cb7301f6292a0ccc64b0ca214642d08199184d127e0098c7a838344640b34199822230d40cc81c118a5066624f85230331127e0e08c508333127c2d0811106ca1c9c5bd81988ac3057c3628166838330e43938349093e1684088836518de06660cc82d705a6064c0888651058a2bac5d7801318f607043948b091621125621883a88333306c0cc8b7b1836186c0cc84df1635066624a81990c9a15845c0461b892a0664328864d171515862d08c66892b0664577435380860cfa0cccc390b420444328864d093e0d940cc918b06a614245c34199893e16840888365187206641ba8af11836126c24a82d705a60b341628349069a2efc4e382ff0e3a0c7c04e918700d50d4e61c8c1b093e1684088836516fe066416f8af118220bfc181849f0b4204441b28651247624e4387434f8cd61c220cccc3918361684328864d1732300455b8b5d0a1211c45608c4b18ba1944326849f0b4204441b28b87069e0d4c3278b93045e30440c084b9033215845ac41998a8619343278651172625d45ae86411722101c337848f0f5e169430d8aff0332444a55bcc1b18721684088849f06ca2adc5bfc50923852ade61c85a11802312c16d849f02220d940af8c1b182219443278c5d1636138455b8b85098245da58dc5a1189630040888c3918220b6c57f4af18b4230e487c82cd05ae04440d485a1093e306c328864d15de2bc45c584df06ca2e02577c2cd05ae04440d485a1093e306c61c8aef09c22c6a577c2cd05ae04440d485a1093e306c61c865115de136c58dc3650e512c5e1d982ee95734474550d11103e11c9e08891868b43194432585a10e4e146a2d0c5a118711d2625f81648b4330b42d08c1b099212a4327864b05ae0b4c16682c505c21d242d085bd15711d262c983cf0e912a7e5ae86510c9a2c6c58b47498e9245422d0c4a90c9619342d085e118851686254864d0c96125416682c50b4244a422345a18b42109460d84c9154231b462382e102c6447489583ab079e0c0454f45a1884a306c26484a90c9e192c2c983cf0b4231b41708c4702c62dfa550c4a90c9a192c550515380be02128a7c5ed187944f653b8a69019226c2540c5bf15012d6e5ad8c6f8a4630c25fec1a900cd2ebe61a8bfd03362eba633c111093e0d9261fc1370225307e0a38671091d306e0888c3496f70d2460d4b258cda1afa58cc17d02dd2c5691f81f2962744fc61c4b0fa27a05ba585c2df0cb92c0e25b84b48b1f163c61c41118e4e044257ecb0318351c9e328864b05ae0b1428c81bc8b430b341628b7b1632096a2a0c72105ed044657e8111096e30f2088c5a118722c2c08885410c9a192c1668b0f099e30fc62187270bc62c648a74b0f8a822c2c5fe8c1b05b6057c327864b094e44bc61f8593185a0f3c8a94b0b8b4230e4618859f16292bf608886510c9a13e41b08c1e953b06c40b74a15807e198a30cd12f0e2e0ecc30c8681a41e0bba30cc3b3074913fe38782ee8223150434082e3093e126c16b82d3161e2c2c0c4831f17fa186463384b5096e0f140888a15153a2bf45898c5082232c3c16b82d3161606243408bfd0c32319c325864d0a822c942f185e1092a1114171808509fe0442633c6510c962ef644588910a1621c2585c64b0c9a150459285e30bc212542228b0b161e1a0417186510026044425684f909f601840428a1511722d9e4658509118904460888010964b310c2d08b25187113fe58586510c9a13fa012c02501652c9e3de870689ff016402d84fe964b16f45928ab98b1e2ae2592c2c5059a0b4c16b9151184e1504327864b0e4e164c6168203079e10bc8d783aa96471bc40f84b2182c6129a58acb210ca2193c3258b14963b10bc1d54b1b8a122c8a589cc67076631ba581cc3d076630b257ec6510c962c7458d850916251506254864d0ca213e42a083611649285616b82d3059a0b145de8c088b1f310c3098c3e8a831a04254864d0ca213e424f836709f601945878495059a0b142a0853f088609743618301022e163c5938b6715fa28542848b028d870fb418045418d0212a4326865109f2127c1b384fb00c60b8c258801123360b341628541248202d412d86c2a4831a04254864d0ca213e424f836709f60184031849b092a0b5c16983f305fa062c18f80f3005d141628284a6a47f44941d4521b8d8e43dc0b851a1a1fe) (ReplayFast.packedGroup 6 0x28d292fc15b132a26c61c48a72934f055c0ac89a701fa26c22f6c2ad05560abc216842b029a055c25082d5081e19bc3d787930a7216942f6852714f603f451a424d8b7a125c1618a9f0c7a140c31d856f059618340ad814d09420b540ac853924c6093453c89a116e627645b88b6f0c8a09c4118840f03b20e4c92f868d22f2444c09f813b24c32fc408f80e2849b056c0a6824d04a226d407d8a91152626649308a8ea4c7056c0a6815702b228cc5258a49131e26ac523824d04a249863228231081e07641c9911324bf1ec43ca85a50bda149a92eca4901f62a4292dc473148149664c7925587122902898c0fb08be2a4a4dac15702b226d407d89aa869f191c118840f069e169a54fc2cb0b7a18340ad815709420b544fb924f0b7e268454f913103b2495a898c15714660b2c2de860d16e6117c1388a7908ea0a6c321814d09420b5489891130faa45242b7925524af14e45b75255829a05644ec815b1342127416883930e16103c2dc8b70a26329e423a829b02b227640ad89a10c861274168814d045208c45af8b711676494c5b783930b7249042b7858916d645245b683fd2261494e25082d50a712a7e16585bd0c1a055c4fb924f0b7e128416a85030a6a2dbc2858a9f24a30b5416181bca3d7031411491eb0295493e0ab85cd0b822c222dfc1570b7e2c1e5838a7ea49b48b439182f697fb0b54165815702b62ff28e4c2ff06020c0c1e790929c8f391c8e4524b8cbe0ea2924c47707e1491e0a9814f07aa033287ec2dd060a43f2922c41d01ed490e1ff846b091d481e05792070161490611f85590b7548fe0f280b2a47700fc002522d82c20012902c27b03ed2c0e29d8b02a3ef0a0c0ed81a6a3af14fc2f451c38a7a17fc2f351bba2861a4488880c12343040c0f9433f8e660cfa8cdc1ab113d465e1d991dca2fb0bb419282f6a25b0ed41d449a389921dca4bac2db12e91ea6170912c8df70a3412a86fb0291000621284971856000422289a302b6055c3d48067000e044c1248c19182645f45e447a9832a30645fd87a91791196632c8742a327066c0b247a9876a1ea28bec3b5162900068b280008007189c28c400186820d1c6158001000610948be8ab118322ee401f8bef186630bc2208c4109961dcc88e910b22560bb41d58305079e0c0460e518b878e15aa8c3c2cb058609728becbad00722ee28bbc3d5041a46ca8b3c3d5041a2e228b2c15b010d302e0bd82229373308c0218bee93472eb44c5c03d184526060ad815702b226e44c58981179202e455989a297ff1a8c8ce4b9f88ea0a6c0a449b993722f224fdc2710bf126e64dc82d1059605640fb89cc937327ec5d68013137127ee5d6801313f6005c5d149fb973e0b440ab82d5174a27ea5e8c0c517c127ee0c489fa973f2e7c00b82d105aa2f440c48aa297a30b4416581f68cc319840fa4ba581722bc2559c49d078d26e624e82d102ae0b540ac8c0b174a2ffc0c48bd102f627ec4dc80b9078e2aca61fc477088906b605a8c3e835706ac16481aca2a300d40178413073a098a8a7c1d9072614a289fc4af0956158c2b4827f047609821fcc231081e03948cb809887eb0fe424883f4a253104c1f7511780ea0a5c0a54191846a07740c850f98462169287ac2db05be42e2879c41908220bf2850c59b0b2a0f842dd50958766424e1d3913305dd423e13f91929bb730d429b839f00653766339801e9baf0f541d34c7b8d2a1c62637cc6f18f60dd41bb908e98f742841b8909498df376c6eb836f1bb131b61d98b7e98cf11e42ef863a98bb1794629c5e90a7a183a628c5191897147c623c1e10a71311617f8301175f11dc5d74c43964e17e261ec39d063d30e61a084fb06ba14da61ac39b0a6d30c6849830721091be636f86f8985b09f40374c2782be058c7c34c1b8b2a166c608c4150b75300633b871897cf0c1c1764bcd860a0bba5dfc34105fe2ebe20982d297331d141d54b9386ce13f25c8c277021e04ca5c5c1e304ea09825c3c3bd05dd2e1634a874a9703058c6094b7f85e244cc1d44b7d87aa1bb25bdc25d02252de6313859296ef001c87d867521ee0be40108171079e2d8e06e820301ad2d760b082dd0e221c5c87d90f7094e0bdc288816e96b7058410691a096b301a41408132969f08e42dd4b1b8b124812588c4dd0ca12c1620a85b8957710441f94971848616ea3bcc6dd033d1d7e22f805309c204b452685fa8ca3074c293464f88f60a942c8863a8c9b0a0c27b860c8c97108c2ccc24501ed163e209842101ad153e21180f28947108c2dd449b8a9e12d216cc2a70a31044608891f685af04448eb42d3822246ea166c1110ebd0b16088916484c70444251426182220b620ffc261057a098a0fec1ff058e07f20ccc01301d62aea088c49b09c604440cc858f0a7a30f461682c5059a0b4c16b90f505c244fc61c90f3094e44bc1d483b71799163e24d81990c9a192c16682c50bc2178c220825a833344fc61c8c1b03322d6a271c425068906660888c3521ea30b41708c4302222de43bc8c2d0332163c29d8c430ca2138c2f68c450b7e1704170811116f2193c32583ab079e48b42cc4651a1ea30e461682e1188625c45828b1116fa194428249718332163c29d914f188519461e78be689c7126c61682e1188604445bc86510c9a25c43bb877109c62c4e1a383409623))) (q (q (ReplayFast.packedGroup 6 0x28dc2d0824d134e103c118815b02ae03f44c4839303b2192409f8469029a0b2c16a870b0cde1ebc2d285430c1e06a450740d98586055c07e89a705a20b2c16a815918ea2db451280d9018a2fa45f5852317c905b60ad815701fa26241c9864908d2269c0a68503145a01dc2d0816d146e31d45b68a2514620314201919082db103c0b645a182ae20d441882cb08a2113451c8a2f07871534307416d82b6055c4c4839303b2192424e814d094219bc33c848f0f261cec346852906fe026425d82f3002a0c74514413f82b6055c12680fd131220cc08389a701262e04156829b027e04ec14b829313ee284c5128a4918ea28d451b839307f2005c33186d502da494460786272339093612684a105aa0f0c92b448b88ea2b021e1c159049a27641e18b71081e08c424581571466056c4d08a79029a0b2c16a81d9072616840a1826d03522b8a2d0c15913b2056c4d08a79027e04ec14b829307f22c045af8015002e0644557414382860e4c0ec870b0576048c093868b0d4e2fc409c80e2828707640a18141027a0aec34586a724c10f0e245824d02b227640ab815b134229e4049849d24aa0f0c1168229155e2d7c59d925318ea2dbc4fb839308ea25c40ac89d902ae28cc53c814d0a8615642ab8b6b0b4211642048c428917093425082d50c92495a1e1c24d24ce49541e1815913b2055c519815b134229e4049849d05a2053415d87030d4e1ef45488aaf002e1aa45b5848b0b752a46126926724aa0f0c0ad89a10126494c548839316dd499e53c815705360a4c4fb8c7516bd49560ab824d146629e41658271167649542d04a9182b227640ab8a3314f212740a682bb0e061a9c3de897109162dac22c840901721c2c09e80e28ea31a9c345840d18a5122e2a185550b42117c2fc43c382b626840ec925316dd0936049815b029a055c4da824d01f609a44cc83c30902122c24284090806103c5458a8d15222a7c5b689f70d6a49943a89112a4cb12741168a5114ce15644b846b5893a0b443ea87c70c4215bc2db85430aaa1ad25b6c49d05a216142dc4a9f82ae0a241478a6d18ea27da525c22d03aa005c15d8a9f0d162db21e1c24d01f6056c4cc89b5012605340ab82cb14960f0c1558229046229b45488a6724a62a3c1c98c7513ee46a42b78589151a11b431087d30cde44c492ac5570c1d46a624e82d10b7131d624e82d10b0e16e21e1c24d01f6024c0ab83c305160a241478a5f14da27dc9288c75233b0b44161821c98eb189c6204a4989420b5428b85348787093407d815b13320f0c3a8c1d914911ad62fc8a928787093407d8a67136a056c4cc814d149609a48ce86a305761a2c6299253151e1ad488987510f8e218c07f8b81059631d430785430abe2a2c22c80b9235247ec1e14c75849a03ec049815705960b548988a930ec613740d48a5498a700641c88c3781ce2db608f809a94971924524d253151d09360ab82cb049a292c3078a490aae288254fc01703aa2ffc0734a498596055c1268a4b0c1e27bc14689b509420b545248539148e2a7c1338b6d14192f46023809a96db0b2c16a81a8953f055c0ad898f03b2103c11886470a86053488987b10b5212f44fe82d105aa062a2f9cc530c1917c661b8c2f0a4630ca126c15713de0a344da826b049a29242f58231081e17c42f2864502ae056c4c78497029a128416a82c30a72291c0ec839322261ec42f985a7228a15bc281863e8be71f1c2f580930be617dc2cf8c750eb314fc2f345f382ae0b542508539148e136c52d84a1068a0d922f8c64502ae056c4c789ef0126125c0a684a105aa0b0c63b85f10c7627dc23a85f30a72291c0ec852322bd17ce0ab89ef08ea19140ad898f029a1d6452381d90726444c38587b10be616a23acc15713de11d4322815b131e053425082d50a6a140c31187cf0fa619ac2d485f324aa19ba2f8c56f012631dc322815702b6263c0a684a105aa14e46388a4703b212f426e911313fa28343d885a50a862e3c510424d84d617ac0ab89ef051a024c24e82d109420b5412685e513ee31dc29c85b90b7631c4523856f0a86148c30f87cd0f7a17e422b8a21085b1564521424d8bd6127424b82d10586093431d85b70a7a179a126c15713de26d40ac85870b0a289c06c8bd08127125c0ab82c302b216f454f863b049a161c2c280d9012610b44da85f101f6291451380cb17c117c60ac80d914da2a340648be0885b056416585bd0c1a056c0a6815709420b5453c89a116e628cc4ec8b6d16be191422f8271080611bc11482930a722dbc0ec83930e15024e2de8497058618ec2b782cb0c1a05340ac842b086610b42f689a7160e191404980fd24be44f453b84030bdf1c243aa83dc812719140ac80d902b605340ab89e31312289451880c504520a4c20183dd17d21d643a985f122f21c0433c809301c917b60ab85ee849b2a7c16585bd0c1a055c12685ed0bdf042408185c713e917b62de8497058618ec2b7815b02ae28dc2f685ef24be03f44c48389145917be4d3840f04620b2c2de860d160e1914216842b02b605340ab84a105aa19bc3d785390b4a17bc385926301fa26240ec8a34a4c7056c4ca81d914f517b616585bd0c1a2c1c4d38497058618f4281863b0ade498c2f64a3782ae29f407e8a36960f055c583526382b6055c92f80fd052e262450983930a2e) (ReplayFast.packedGroup 6 0x127416591b50aae475c305412382b6024c09280fb133209a44da849d029a128433391130e060aec36f87370f1e1f1c8a386a70ea22a140a18a4b024e05b43858123145a039a0b6c093024a03ec0ad899904d2015c26a84a105aa11fc0b6852712e214dc0d086fd0bf6036428b8ae9151106860ad8093024a03ec4cc8269136a015c26a815709de13b452a8a87009a06848d38ba506b505b6049812501f60de45444127829a049413487030286444c3e386670f1e19b40ad809301f6266402b84d5092e055c1618127012e11fc026804f14aa296c27b84f10dfa25c42fd859f0b7a0364281863c8287056c049812501f62664134805709aa055c1c6839314b625c42788a55009a1de2092cb65029a024c53c815b134205644ec87970c26191c20785f3024a055c02b816d096e244c48a91c313da27dc14d814316de11d415884d5071201dc09381d115c613bc37e845f0cde1f142fe41278cce1c2c3368127012d1e5e24e82d10b76015c25b8913122a21422f9c2b1024a056c4d0815913b229e4049805709aa05340ab82b7045208c42f98613167631d44fb84751462155c2ac86fd16d6117c20480b90bfa1e5c3e2804d009e19bc5718a5b072613c45b74a3182b227641188613045217cc24e8b4e8563150c0b6c16d16750496049805705620acc1368125024209c45718b3b16e613bc5b78a3102b626841c9815913b212748cc8409081e2dac92086129463056c4d0815913b20b4416a8015002e064c5574a258bfa0e345934a1382ae056c4c78a330126015c0e881d9141a13bc4b849ed892e0b0c51d863a93b713b42df4735871a013c383873506b117de04985f700ae470c2a184d502ae20c441a87b313ee276c2ab8a1693b7055c4f1829b08d212741688b070b7e11444f685f48bef015c8e185430126135424e82d102ae040c0848823104e1ecc4fb85cd08ce0a3c4ed89f504d617dc4f6c7bb0f9218844f2c56f0b71276e0ab855713c125c60ab8a4701f62a3a428ca3b23511ece24b82c3160618ea309c0930c262dc237ec09302ae2c220fdc49d05a20b2c05c81fb07922cda354d11f02e11996890868f0ca5187607d8a208c27055c92e45f38126055c5af8a6901fa28922f8c665074d13ce27991d48b4b13b428c45a18dfa1f1a2cfc1d90a4d14ae0ec83930f65141620791f089af184c2be449b86c20d0a1e1c01915bd09365cc833c81b303642e385c1152903665408a788127055c08b8bee80af055c08b8bef093a0b440ad814d02ae0b2c0ac8093049a03640848103134a261c92989f10c920e4c26b85050a06015c4fb85a1051e183431189f50f9a1f24228826b0f7a19e42fc840f0a8616ec4f940578a0a140c26b8157049a0364084815b0206261c92989f1072619244138823029a0b2c2958057229e1e4c1e1866e80af093406c8109020614ac28284d702ae056c4c3925313e20e4c324810b01261274168814d0596015c313860d18ee27d4228826b09ba1c1c52a87bd0bf2150c2dd89f3097a276c5c789e080af055c4138823093a0b4416585b913e612ec4f2855d00ae0f0e228844d13ea0f0c4f540578a56140c0ab815b130e0e4c0ec8649104e208c4128b81029a0b2c3b2866d0f1e026c293910f0cfa015c4fa860f0936278202bcb1109b6015a2aec49d094228b2295c15702b22694201840f13da2db44f9450582ae093406c81090206494c2f889f08937157424d44d781b20934084810302ae0dee23289e8827f0e244f440d982b603644ca89b124a609344d3813f146e103c0a6815701b2278c22986a906f627dc233866f0f261f143e9810102b62654428809317020b2c53d86630a0a135c28185a10c46187430682a90b3e17e458345058a0a453a26bc15b01b2265412689a702ae278c09f8a37081e1aa4229814d06f627dc2338a7b0cde024c16585f302ae27dc58385e50a56148c63c437b849a269c09f8a37081e08c4354815701b2278c080845310a2024c5c08497029a0b2c25082d50586284c33787af0f8a0dec29a863f14f615bc2d285430c1e2c1c3b184d722110dee354824d134e04fc51b840f02ae03644f18453029a284c247868d02b62654539837b149229740e5807912e2025a1bdc0d914e6140c354824d134e04fc51b840f02ae278c229814d1426123c8bc868d0cf21cec3378793046204040ad899510a22e0424e84a114f6498c2938c53145229bc00a831d05e60dec517c4cd221128b600a831e945345e43468c369427093406c883388ca29ca09fc6a901b209340ab8833142604fc231846714ee2db44fb46a981b2128416a86490d51284e06c824d134e12742048a752482298a4b8c15b132a055c4f184a1008e013c1b68a709067056c4ca84a105aa0e4c354c53914f504fe126815701b2278c229814d0cde1f14126815701b2278c2298093027e150c531816d85a20b2c100413f82ae278c16589fb14fe183c2ab8a6281b30b2c06c85f3027e055c12680fd24a628d406c80930bca31dc63c852318e104fe0ad8157049a03f44c49253146a0e4c06c89f70c8604fc23489a701261274168814d0596140c31187d30b42183458384510cde103c51b816d0b7516861658c5c82db1f4c0a6815708a219bc2048a170ab228ba06cc157049a03f425082d501b214e451a40d9827e093407e8497058605b431f856f01b2)) (q (ReplayFast.packedGroup 6 0x506092828f012a119c2e680d90126040c0ac815702122694118815b130e191c02b814d0282113c4f384ed09ee27c452a81d904ce444c3ea86230a1227a20a0c0570126025409281030212049c14784670b9a03640ac8157134a103c0858647029a19e43e4862302ae20945c089e90a1e4422093c15702b6261c1c6839313ce13b44f8412581b2191c04a809300ae13540ad814d02ae269c2078231024e150c25b91c3024a03f42298995109e214c4f689f708ce050400c8391032605b433782b303a21f142fe8a5509de2c1a0a0c09502ae024c02b8127096e470c09280fd109e214c4f689f708ce056c4ca845301b2269c207864709aa05340a08735086a10c46354141812a024c09280fd02ae015c09384b72386213c42989ed13ee119c0ad899508a603644d38231081e191c538814102da13c452a826d009a298c3c384b50aa229d20b6c15b132a053453d9263072606420a0c55d14dd04960ab815b1312024c04a89a70282005c09289f88283055c0498057024e12dc8e18831106a27b44fb809513c611a40ad89890a8603644d38231081e191c26a814d02da07ec51a81410566074450184f109de28ac5128b068283055c0a689a702b626244f1846903f628d414d8141071a06844ed8a2a83f707641c9814082db024c02b8127238602542158c40824f0254049816d01fa055c16882cb024d05060a0848f0d1a02620d0c15b02ae262426a814d090e0e3451584f109da283c58391130f8e17ea0b6c16d149e036404a809324be269c0ad8995002e07540ab89e308a608c42078647029a28a4419848e82db056c4ca809300ae055c25082d502da498c0e881cb14aa29742788a71071a068428b853682db056c4ca816d13620686049809502ae27dc0d0846713c6114c06c89a7081e191c02b84d5093a125c168814d05960b0c0ac866f0f8a1d8c583860b23ae07ec3cc80c3043e0fcc89e41a1859616f430585be832700641c881919452123a0b6c09502ae278c22980d90126269c118840f0c8e06440ab89e302b6265424e814d09420b540b68a7b0a6e140c92f851714e619e42478a5d0e761a348bc8a2900f20dfc629801505e60c74537416d85a2053416a8393091e05b451441919066025206cc0950126127416880d901fa040c53e85bb01b2024c04a810301fa29f402b84b710a6213c42840d9812a024c24e82d101b217dc2dd41278402285a06cc157146e04244f940958126015c24e82d102b6055c04a8841107a28cc4c780d903a20764506897109d6049c30985bb147616e2093c09501b2055c0ad898f024e07544fe82b513de05644d582c3081e064407280c3018a1c345134191812a036450986fd02ae056c4c781d1141a015c0498a3303b225c42788a3f08b60e3415c89ef029a1a8c92d8708828304e40a0917b01c9049e0ab815b131e0754093416d802a064a06cc157012a27bc0ad898f01b201dc5204123881e08c48cf40d98246055c04a8a33012627bc082883f107a210402b8b81059603642de860b096e27b44fb85cb221103660ac8157012a26ac0ad898f01b2005c093c9fd024b005416882d5032503660918157012a127409280d90c2646d451040d982ae056c04a898f01b227bc0ac89ab05a20b0c1fc80c3018a087c513412582ae056c04a898f01b2026434187c90d1628cc4f7828d02b226ac049856f024a184c1fc80c5018e04f45138a450c4216444fb41258246055c04a8a3313de0a3441e884100ae0534092816d0576099c5068a2109ea049c2bf84b482db055c04a8a33107a210404980570c92190c5ce897113ee174c0a1c4e7096904960ac8157012a26ac1148a27144231d4093412382ae048c04a86fd08ae2acc521412382ae025451986fd04d6191406c89ef051a05644d5815b131e024c0a681230b8227dc520807708e647ac2828a2718ea184a091c157012a28cc135864501b227bc14681591356024c02b84d5093a0b440a685fb0f761f143e387c9222608a41188a270c26288463a89f708ea1884337856f081210b42db40d982ae02540ad9258812b024c02b84d51702056c09289b501f6266443180d90286048c155825105162a7c309840f02da1bf489887630f821f0c3e386a30cda06440738a2901ca047c1c4865b01290646049812501f6056c4cc89b501b2050c091828b14be0a240c88a6c82db024c09289b501f603640a18123153e184c20781570516297c1448a6d02b62664134805709aa05340b689710726068452a84f7150e013c22e835b0f261a2c39c866f012e0d641b98a8886b7056c4cc839305aa0b0c2cf82b18a0606f20d0c393009a067c370868b0136064600a8017032229420b6c15b1332055c27684ef150e01b40278bac8287056c049812501f6266402b81570c9219144b88a9309da13bc543806d009e2e5206cc15b0126049407d899900ae125c0ab82c303a2072c0ec8a5514be25c427780d90a2e18f43ac863e81b3056c049812501f626640ec897100ae055c0e88a5509de1bf42f280d91881048e049812501f609a44da814d02ae0b2c0918481090a100c204840f151a2a2c3098b6d24ca27dc88986b50b7a493c2aa860a8247024c09280fb136a015c26a8157024608a41188a6d0c26299c63a89f7024e1bf4898924f0ec61eec3e4814308da2a342c491a8828718842b791a8824f) (q (ReplayFast.packedGroup 6 0x3ca4d7c0cb019226ba506c069050201aa501c1df016127f60b38aa10d9127ee153863c93f319c43d849f7823a01ba0d1c1a5034609824fac74113e74464885876902ce27c617784c10a8d27be0f889ed8dde27ae38b912f0dfb0bc437e83a893d3105c01a49e38c4e16524efc431067926561d385f10e824464885816909c20bc236cc2890db1218e61386e185b6133438791c0898f218c26346df86260bfa340cb5900d5131e2638dad02c21b7c4ef86811bfa37fc6f884d10dc11a06340899493130c0c4c482fc8d0337344f1816105b6129c2fe87170d0126564f489e3132a37124f4cdeb0f3238124f1c4d11b89277e0b082db1b56369c6d284d10e3b129c3be87170e3a0bc41958c148e8f1b2c0b346df9b5a368436f8dc68dc30b6c88e84a70efa1dec38b86cd05de151c0b384c11bf51b7e0b084c70e1a37342648dcb093610941d48741223220f46e444c790c6131a369c17d0da5131e3708da10dbe1d1c2638dc293b3106c2d949b580860012263c9b51ba227646e783cf05fa0c0c17787110ed637240be84c693b710c489649d9879e36ec17e830305de1c543bd91dd1b6d26d64da89d91b9e276c6fd882382fa059c41191dc93b7057c2fe83a70e821da44b891971be527666dd8db5074e1d043b491971b6d26d66fc8e0102be25c42fe46d3842605c43698b0c8dbf1d1c36f89b5068a0d046228bc5077a2eda4dacded077a35d236fc7470dbe0f3c1808dc2936311e428c46df8dbe379c5e189a6935710941a143a5935a0e924d3c345188a0d023a3cda10dc2218c3a349a5a25e26868f283448e8f1d1c3cc8dc893333034177497182be0b6c4b883a68e8f36f46dd8db7060a0bbc38a877b23b91b863a38da10dc2371a4c7c41f05f91b863708dad1b8a263c6e4817d02be0b6c4ca84d3104a374c1788485231e1c424cac15f05b625d455b87a8931f057c16d83cf074e1d0488582f1104a17f24c4c3cf0bf925c63a0910b104a0bc2431cd73077a373a32ec43100861972428c2f106560ea241fc0430ca520f60be8166906b083432d483390461522418c50f0ef9209e19a8c6c904b0ca4196924a90471dec36447c1835e2c623d9c42f09a61ea23a3c7471b8d1e660be830515e11de61e782030b3a165a3a3c7470dc21de23cbc20309091de63138779084a36fc36f83a9079e1d2c24286f10f2b080c0f8477989361de23a3c6e11b421d1c1a04779895248223b1c30702f62bc23afc44700ad1d661ea86de8ea3094c2198b148e8f0d1c1b089751ba6132c6e54739882e0bf239ac1e103751cb61a08345068e10945bf469f86821a7c1a2470d8f5225d437ec425068e0d0a371c347060617da370c3b3076a35f236fc3a70e82442c35acb1305e11a7e212834718d914160a985048cb7058c55c4613977e0c022fec2e1163d17de16d91fa8247054c09145f382c61d1a2f6c041239d17960af91148bb7053c575455b82a6156a0c8c15503210d3e0a9834e8b7f0e14921459f82c648ea2aec15f238d15460af86628a9f0104396452b85b64622128c1d904a105060e681408a1f0b7491644f584de1d7a0d0c5570341024e207809289e70e4c2cf418f88be27ea0c6c18f059e0632275c40f21f1121e23b8aba890b14fc8a5442d8a7e2de2215c45f0ec50fe6151870c86f70b7487a4379848a128a1b9c41516350d6e122854e85670a8463342b1861a0bba155c24101e50a2e16082cf043509461c9809717f2167a100c2c70592062a0fdc40b0976169a0d0c27f0c15064e0ed81ba82db09e42ed860a82831434294413f9bd238141b78df2824f0774092c2a30375036616782c903ed025607282150de61a7a049c2310b4d015e0ab8057012602540928103021205044fb812706f60362093c157020604244118827059616f42f687b30c1503660ab8093028227dc06c8095024a040c0ac8109134a103c0ad89870c8e015c26a814d02da0aa40fd812713ea17ec3e2813f0cdd049e02b80d90c8e024c04a8125020604240ac8157134a103c0b682a9028227dc14589df03f6068437182ad02b6261c26a814d05aa0b0c09387650f1e064c4f3820114aa13bc4f882b10a550806028819e8327049c26a815709da064c4f841fb82ae208c41382cb08a2113c22689f513ce27ac279854d0c15064e16a82c30562149a0b6c157012605044fb80d9012a0494081815902122694207882302b6261c413864700ae135424b82c302da1e540c98a5504ce07440d0848708a2113c4fa89e709da27c4293850309e618f20d0c7c709aa05340ab848f0bf6049c4fa419382ae056c4c3814d0326123c1c6839313ce13c44f8419382ae064a0b6c0d901260254092810302b2055c08489a50462056c4c3864700ae05340c88a5502da064e228844f13ea13dc4f3416d8126055c04a81250212053406c86470206056c4c38159134a08c40c88a55028227dc2078823104e015c26a8497058605b44fa84ef09ea27c4295850323aa18f20c8c26703a2444a0b6c0d901260254092810302b2055c08489a50462103c0ad89870c8e015c26a814d04d617ec88987c503b2074433789f114aa0e3427889e6828303640498095024a040c0ac815702122694118840f02b6261c323805709aa05342e68467051e05044fa845104d617ec3e287c70cde444c1c6839303a2279c4f884f114a9) (ReplayFast.packedGroup 6 0x2a5481782dd060a480c38b84a720ba33bc0c2822297d72cec8174be985f2416a5e2cbc505f23e3a5e2c2f917d2416c5e18c271e8a28543658bc49787309c1828bc31e952fa605a905b205e2f9659d8669203a3ba45c28fda978700fc58985f696771c643cbcb1324050be65e18b3b05f23e2425b8797184e0be416e8b5920621df43668bc582ce05f47ea47978f2e2f0e17c834106c240ca50ac2dd14292cee26a84b88f2f0be43cb8f889517132c884479785ba0be45e180b5167640c417c8fd502fa059c3638a8b21ee0f3c1e981710f2e40e259dcc27202e40ec59d8f44974f0f4c5d349a587a6083c4d2817096b32d648194bc385f23b8c17c90311f122edc36a9017177f2e147ea49a5934a1b525c2c17d17092ede1ea89a4974f48844d286ee974b47b43744b9d813a00ba5ccc2dd24751c7e1828a8d0e3e44ac1ea89a0972b0ecc7554b8fa1f60bea5c4ce17016a38c2557c0b51c5d0be61a082f9155d2e161068170970310945c44b5f9c4e02d471e4b5d860a13665d38a8c85f30be4182830706060d1c17984d905ba2d745c28b5f1cde0ed45c082f1197a1c6405a859f19892d7e1828c2705ba486405a8e8316be3d625c2c305068e0f548b78e6e96e3030c05b40cd819a033c11480e696df1d2c4d04b5d85f20c14613834705e6136416e8b5d1d9602d47268f3116bf0ed401f913696bb0be4182834707aa468a580cb711e512ace10786d68e1b0f9421642f985e61364613870d06be0d841a382dd05da17dc3888717007e43ec2538a8d05f20f4c3978ab3099638e405a8e2295670d145598e11088238aa559c0b51c822acc71f470d984e0d8417984d905ba1c3458083051f4a3f347e783770992129c3be872105f63b2c05a859f1e612c0617984d90e1a0d84613834716dd29d61ea8b3115191c361b0834714ea0c145af90b116020ddc1828c2705ba129c38691090e420ed401f82fb16ba48625afc34714ea0c14613836116bd2e0600383b50a560bc40ba8719006a1a5406e80be96bf0b741a2872f084a2d7c5be83771d512d7e7538ea909921df42cf8e2116bb02d471b4a75984e0bb42fb8711007e43ec54682f706ee1cbc71280b51c7513661a083610eee2de45c08a750e5e136454a8b5e89b30d841a382dd184e0bb438b84a709b23a9c5c282ed02fa2d7483844d9868e1324754822302fa2e12111c2ed0e221dac26c822296bf309c183830516be34625c2c3611fbe13247f04b01a16213248574a7586be0d846138047152a2e141a382ed0e221c5489587190d9a1dac33a910b068a109428182dd0e5e1dcc1d583d3171e2c04753818514e92c065808e6e971f32942658cfb156633e25c2c307060a1cbc6514b81955e0d025b7c2dd16dd2de63978e4296e70c146684b71816a3b0a5b7c2ed0e5e442c72889a31c9d2db6723872c96d73e940bf8f7a96cb05f464f4b5f9a36132438683b519452d66264903494c30ecc73a4995876626523bbca611b851dc6018802f060605d411144e5894e1ddc3b987170ee2446427282ec950f1d0c5c48697020a033a530ca87068229846ee8b59150d2c060c28b0096b30d0453083471b4e372490187190d9a059c0be8dac94c30d7c1a28347084a29846e082dd096e309c3978d771af2480c38a910b2256268c1d58d7b07a62acc6bf4a6185ba12dc6138a6116b237846f283d517d92d666138b5914c202d46c44b5985ba12dc6138a611baa2d646f04a6185ba12dc3978d771af23604530920296b336546f28b3b84a6132c88a4b37876a44b45c280c0966344ec1d5452b876a14aa593ca95150d2c7e2638ddc963700148dd874b07512c461a48713238115462a88746961b46dc0b34b0987663862583c6cd02cd2c068de84d989b21312548c3b315212bc61838aeb876a2a42574c30705ed2b8e218804324952b7e2188043076e492a155c2ab00652b0663d82f095772a040174ab9877a3f6c3b18cee956f077c13047499d32343c1da82b1830a037c18682b118020082272c74909c92ace25b86271896000a17dc3d505f52abe1b084b895430ecc1da8e9682030404060465987aa19646eb4a9f87660ed473a4a95813a021a397c3b50e59197e32f8dd68e271cbc3894a93876a0c14548c2ef22fe2a32547c3052232442c3b381652406137c2624a8d87aa0be2545c9a50d952a260f281a8950f131c6e04a85876a1d62540c0ef01e610840194a7f8aa6178a53ec411078d29ee0218d9294f31c5c8978a77a4220bba53ac01f04a21312539ca1706811c3e266870e94e30d2464c4a6f86924832536c1e703da01aa534c34514cf11dc2234a6584f606a2531c30d030a2bc252fc15702b6019a523c27d04f6291c52f4a6189961c3a52fc2c904fa09ec058806694bb10441e64a5b84e607e252acdc5099a372a528c4a913c5293e89283a694970c1c57849b580860b6c4da91090e461c648be4a49854e1652523c06f0732019a522c29d04c1285e1af826293c308446c2461d942e18744f0810314cd1876084861c942f285c59d80fd14c5290613b8132947337142688dcc946f07c406480be946b0a9428f4a3389220f32518c499079928b631385e0945712a428c84e70bc128a65988a61018e2722513cd991b3a0dbc6cb4a259b8a370c1b78dcc935f26bc53280c513a528861828dc2942714bc28c4a0f846e))))) (q (q (q (ReplayFast.packedGroup 6 0xf540af81010f2e42141d9897107492c4663d804b02020cc484f84b721464204271909c89b30edc1d44331866204040258fa1099a13645808e4500863e8c2188b111f3919560f681eb0065136608083311f46012c19881011f420f5472292271f390cfe021837117320cfa198c04b02020cc432a908109b2197677b80b51ead195632a8349099a35e4080865d203935e60808c408cbb057c16e865c98e33bf405a8f5886630cc45c7c101202d0cc632a8331145f040480e46558202012c80d44d982be28ba1d2c3d518e10cc61a4815f02020f5426c83051d060ed48e08655074a1c441988b8e977f3cbc05a8ec8820304045df8f8898e30b742538721225e0bec1d58c43866244225f2cec5016a3caa5dfcc71177e35e40b182dd17ca2b7c6214d799af2040460a4d978e6e1d926cacf05096e3c226c4cef51dde12147794d819dce02d47a44aaf955e3852621cc43020235fa6bccc430202012c6bc8d7f9dc602d47a24d7982c60b748168fd5099a010c4184c15982a40ca6afc0f9016d2e965d281f498eb0f543df4c71820240ba635c4c920a52dc607c8b709887310c5e181011fa9310e080903097cb0404025902c977f040473344ff82c60ed427f49b5876a17f205dc15102a602ea3ddc093232a0392215c305151904066358c71177e31d46bc8be502020c140b182dd077a0bbc38c87150e2e1a54378877b094e03040f881f30a92134c138842b05121eec37a89b504a92f9663a8be51af20c140b189b497cb357c25b8c711af22efc6218be5077a1e647ed4c439af22efc6214d79977e416a6afcbbf18d6417263acbbf009631d47df4c778d2a1bc46ba4c759abe12dc63a8c71009641541de8c769aeb030407f81f2977f31c40b182dd076a35d45df8d77860a0bbc38a87172256129c896832f13312efe6ba8c71076a058c16e8d771f2235fc6bc8bbe9aff45dc7ee4d779aee35f625b906a9af302d456f8f4c9aef31ac8334d7598e20ed4635816300960b7463a830505de1c6438a87170d2a1bc4895877b094e44b46af84b720aa03040f881f3244609c414485cf020610ac2d082549abf31ac025905098e339b463581631cde31c46878c711ce2385425b80b51cea38bc5e691330929343e18283d514ea343c19a90fc9a733a9c25b8eaa9a1f0b748808a8c998b3a7c25b8e9c98f338d405a8e1c892b0ecc24a4c6b82c631ac63c8a2f808628ba652c2dd0b3e0dc4399917297430b745d04ac19582448264cc6c702cd31e663c8c7b8096413263cc04b18e20ed463a8f8d18ef1e647ec4c758096413a638c04b1cd531b61d98c7498d7058c0258c6d1e9a31ac7a44c6d98e231b263ac3bd1cd931c618280b502c6012c6358ee7209a2bac7354c6d82c6012c16e904f099a129c38b905b238239ba635c2dd099a0d245d04a2f85ba28ba633cfb3096e3ed2080cfc7096e3f12025c10100963e3a5f5c3bd13e52f9678e80b51eed2e5675284b71d411e5e85784b72165012e5f2810100963ba405a8f4b0076319c0af82dd000a2faa367c1c10d9d012e080804b205d088e0f8820d1fb5012e3cb822318d6057c08082dd00961b2c8538b3b0d2a001474083bd1729012e0af86930e2e198c0258e8098d704046338c4397863f6a025c3bd0182012c1784223844631ac6218bc31a8531ae1118d5897cb04041118d568f2f319c3cb8be5020240725f2c6d502022e148308223096e2f92633c10120b5317625b8d5e986f189c2f44101986e040480b4c438446353a332c03b02be1992620cee1016a3d0a61bc101186e31043978c4298a70d5c89c4c439d06309c6214c4b80760012621c2dd1c2e2cec05a8005007638c2620ca8502021c7c7414c378202088c3978d32972b05a402480c08cbf058c16e865e96db2a3489d8dd695233e5c34f8f8889c70c14548410189c604047c44b37876a2e52271c10116da040425b84e30e5e393a271c101186e2cdc1ab92030e2a44ac72184e322592cde16e8e4d076a1d6476580b51e6200ec59b4c378202088c3978d2c966f058c89b8005068e1d2c909834285d3446c0f94227876e375a080c2e9044e44bc349816304460b7459b8663007635441da81012259305625b9036966f058c16e8c0f1a61089e37786cb05ba089c60a816703e605f48188163076a2c6c07f810b166d30561118d311cce00ec2878b3b1cdd089e3cd86ef0d96088c72a816717ca05a40f981f11faa300c6038d43044e135425b8267039e094c12783b5023e3f8c3818549166e1ef422885fa979b0ecc5e64c0f8076198a5f2c6cb02d22d767ef819b1a850ba617484b716ba2f948188f45016a3b8c5e18fd4981b1d6c21c4be5876a1d645df80b51e9a1e6479a4bbf9dd61e647684b5d9cce2abc70a8a610eb10ba61a08223068e2d745df8f4d1a763d141748f4e977f088c05a8be5177e3b8c69c8eed05d30ed4182819b05d12efe1ea8bb722de1b545df4b5d9cde38bc1a380b51c2a2d747334be5a06248f47754bc38d8a2c9e88f8b8485f31bbc0f9422384460be481747978e2e1e5a55cc479088d088e1118bc3164e0be48308f8f157239b25e1c2f91f1e0be45f28bc320b52f9617c80b517ca416a600c4c922112fc622083448da31b445c24bed841a2fa60bd8bc5a436059a3bbc23303ed088e17c8f8f05e62f143bb834117d2309c1a384b705f2) (ReplayFast.packedGroup 6 0x2c8c6dd4aa194d20c02371cd7705fe1b8c1a04a6f878e15a24f9c2a5043526262f082a10c7d20fe7a580b51dd11cb602185668da3133482c42eb9d7a083479f42b184a63e6a113c04b0562089c73442b18096089c17582b1016a3d1a175c22700964104113804b05d61b4481f83b50e5a2a844f98741092a40f2175c22700960bac368903f076a1cb64f58fd70d9620f2389c6e70ed24772368c04b044e3e2a175c2eb008613341a486d1044e1cb2368c3b508621c4a175c04b044e40f2158c2270562012c7724227844e399417582270da200fc6cc46d18da2089c80e48278d9a36ea368c3b518e21b423b6c15f02fa343a368c2271cca089c1588b01044e3e8c1da8c2705b61b445718fa08da3089c7d183b5184e266458f8da285d7089c1588c40844f0ac41138aaf044e0bac3688dbb0d9a059c3b680b51e9a05f479a476d85623bac17586d11b761b340b382b102fa3b42368c2270da20ac477446d1816a3d2a175cdd5044e0ac45df422782c6089c021876d0da20bac736476d85d6089c02181630eda34e4395c4cd06921caa3b6ca6f17290bae113876d05d60ef44c4905b13e60b6c0b1883e8edb26247c742eb85d6375441342eb844e010c0b18a6e844f37746f98d2b076637ec17582db0eda167c113476d9be634ac1d98dfb05d626643b682db1ae137ee3b68e6a9a571db46958ddd8eda37747384df39cda1db64c48df2849f067c1278c070ed926261da816305b626226f9cddd209a209c1de8f8f1be627cc82d4df39332058c16d8dc7007e194a6f6c7370d490bae3a5871907520bac1d34ddd9bba379626a83309bbb377473546d187661b426eed04d1bab0ed48e444e585b60d5c0cd84e49b7b0eac89982ec9ae3167c6b84d75849207d24c4cb1b131236ec37786951ae936ee1da89da98a70b6c0b0913693e30b6c62946e9841a476a0b8c6e90dde1b9c87b87170ed227c40b84661841a198256fc30d0bed0ac656f82b11f1d0d8e1b1826295830ef41a58ac09b3336646d24adf856240741588adf0d8a1ba487b8b8520b536d6268877c9b4f037c05f4da58086406a6ccc9991b7d35f66be906697bf2f7c8284d79858e03ca635c4cd18d531ee1a48c7a9aef269c000834493ef0d1c4fb4d399ce234ae25b8e7495432a848214d0fa1fe2a7267ec34900864832662c1850e8d31ee38b8bfda3560bb2413c82720b92f36220849a95bf0ac47ed4827896e4182396c04b207d0ac661382b107661cb416d8adf10a2209c2534adf984e0ac41d98bcc85632b7c25b8f970e5a0ac41d98bfd10a21b2c63d883d0e5a2ff415883b310a21bbc63d86c5203d31ee1d991c900963f5a5fec2b10766057c5e6cbfd0e590ac656f84b70e5a0ac47f18bcd10a21b548358b8520490ac6158815f15be12dc02583b518f633145e186d1212d33161da815f15be12dc02586d1200131ee0af8adf096e012c36890dc85632b7c25b82b105b6398469c817d16b640925fec2db17fa44da638c15f0da30b6c36844c7898e34aa428c717225e21425fec005104a1df25c7c2c103511c4e38982f095bf2e3c8e48ade97bf13448384827904a209a5eec15f0acd2e3e15883b51ce12d36613800494570f9c18049df89a2129a4d5c441068513a63138a2a844f266425b89eb1b9e1e6c365822703fa059c2a389df13e612f43a08b4d075213a44d549df93323722396c9df0e5a2e3c4ed901b0de21b147ec472d8e5a2f3615883b51ce212dc54f4b8f85620ecc1da8cc493bf012c4ef903c954312dc82349df80964064550804b13d61bbc4ef4adf8562012c8214aa18562012c1da8aa1096e3a52158cadf076a4724158804b20312e2616d8989094d2c7e16d923b13b52c461d98bdd134d0bae1e7842505fa0d0c181834705d529ce1a2843b14e52b7e1588e648da300144ed42b182c60ac437086d095170b6c89b46d19c86058c15884cd1cde0b6c3688e54821b043406581f48e57040417f872b060647f251bd16f05e21c6434a86f1146d28be0dd851c93bf1b147eb4999a2ca269a158c2b10e5e26647c649db8e961c6453b499985621cbc025904f207a2624365816702fa3f624c4c3b514f113fe1da816305b6262427f497187ae17f23cbc03f1801184e129904a89c7041c1d54331800e269c1a084a117fa0db2158ce6b018602dc61382db05620d14220843d0c2600045458bde8563012c7344227a1e60f1a080c04313bd012e08082271f460ac411383310202012c7d08fa71602391425b8fa91f3a3e943cb8bcc856328bc113833102023e9c25b8fa91f3a138c7d242278662089c08090a9096e42ac85390831d020ef43cc8fea844f089c19882b08f2f1c5489589da8563057c080804b05ba0ac463d8e7b21022b7c32e42b182be040402582dd05620ed44b88d770562040416e8c7115be1e5a4b8c3b5213a1e647f442b18202012c73f8e85096e3a1c7418bcd0e2a44ac24a8b88844f2e3c1138b1102be0cc408082dd000e25c468783051af212dc6cc83bd05620bbc4cc871906e21a543668005018205a401e811d032a353c0338b1f013a33f26ccc101215535e608090a89a1f0404853497182023a02113cb1102be0cc408089711a1e31ec16e83b7044e0e9432c874b06660012687c971020239ea63dd087096e422a4b8c9711622057c6874c75a38a31d24b8c3311622)) (q (ReplayFast.packedGroup 6 0xebc34c912b0e42491c1d582fb151a11941c2830708721d843ad91790ce219e406682af00fa05224f5cb5f13d6406238ec2db0e3927ae0b88b5f044e003c006865f1bfe41241eb821123662ec482348358d320424067475f876a39da3a8c3d5150e0eaa37ad1592091197e3af81708b930ed42e446598dea09522e4c335065a20d20b8c75102e229940b885c91de9173e1ea85ca8b9305c42e48e8b076a2d7c84d83d5184e0b6c4d985fd0eb2209485245c9984e17241ea85cf076a197c6eb912b16da0c0c18387410d1e44643c8865902e20b6c88e875906663f0a3c8c3b50afa26ca36bc30502fa1b5a2e7c1711cf117263c881718ea205c42e48c40817b05440a980bc8b93173c0b885c9076a1d4461387b31b01173e2e7875102e234e22e7ce190b920ed461382db0dfa27ac34a86cd0de207cc25385cf225a1d0488582f105de0c0c183857c9c3305c43a88dbd96be3d1c05a8ee4947710442cb45cb984e17f20b8c1710b920ed461382db0b96375c89784a70eb225c6269901a8b972d7c80c457d868e001c0b38169017e03040ba819500a6037408e806f006a32020b8c5c9076a05c46eb912b1526309c16d8759223a134c82741718b920ed46138b5f02e2412410883d712e215f41d341718b9205c45af8fd682e30ed45af8227001e00342e58a3b041a411c0b881f08b972d7c82045c99cca1d4455785c91bfe309c16d83d50b9639c473b82110996129c3ba9183225e1e7c6de45cb844e003c00684b50a76172a2e4ce651bfe1d4455783d50b92003c0068b030b9737fc1ea8e1909a638722e4ce77042217241ea8c2721fa39ba2bec7430e961e7c378857d0b9648a22e4c5c90e861d2c3cf86f10afa172c0fa4e1d9cea39ac1d987589c33309c53085fc9c0307ac29a45c987ae0eac2e785c9231a07d23a8c7511cf20ed48148c2705b62b8c82c8c77876a0b6c37e8c7716351bf638c874b0df92e2602184310be51e465af904a8ea31e4426987511cca1cbc80d47918ea210cc6138e191cc91d463a88b891ca91d46700843304a61e443a8800f001a2e2470e84cb1cee2c0c7384e1d84a6309c16d911498970b6c625475197121d4473a4e19876a1ea2700cb5f1c0239a2708c4cb20853806219912d2256309c5af82db0e5e37cc88e4dff96be39a26fdc43120b137ce82584d32079379621990d29b7717fc27c44e389c6198a63dc3b505b61d2c38c877d225a0ca4178435388620d4a63cd01b1826269a5afc0bb1baa3992591c2c1235913fe16d8b5e81772c8c05d84ff20c6083c7c781f10dce4464607c16702fa416a591c0bb1fb52c7e1de91dc949f0b6c607415f89a2417a07fcf19016a3dd205dc15f017613fc58f80fe935b0e9c6f9874a81ff0ed40b182db1b761a5437880c1244207cc00280ff0dc73bcc05a8f528d3707dc11f856289c70f5c2714619846a0872271c69b225e138a0afc619135a293c1eb80bb041a030c0b1822705b6003c00686e31cea39ac0908b231cf2057c73946e39cea31ec09084d31cf1186605d89ad0c3231e47354619955e058c11382db08621b8c2698e79024239d430c8da38dde4882527c3d70766293c8fa4b01806a00c426bc1e90315093e1eb821102c6450c2f986992222033c0849228817713fc05d8e5501863774580415f899e135a090c00f001a2ec205dce55076a057c6cc8f791b761a5436686f1224202ec06080bf02ce05a40f981f1024208a40e7824e9a932b8c7c64c79868a0d0421283471b452d7e26886e2931317fc4c491c2946f17fc2b549ad89fe39da41ac9ad22591cae79c80b51dad1b8e253912f237113fe5af84ff044e003c006872b09fe1b8c16d88351fb51cae25a853f1abd13fe63c86e3044e003c00684ff096a14fc3958a37163e3dfa395cdbb0de2134c39581f0946f0ed46dd8a370d2a1b341a380c102d2014c6a444ff89fe31e26b8c043007e37c26afd04d09a6419263ccc791cd933f662c90748cc3058c33046ab84a641d2086c6ab2222043263cc00d044e003c25a853b153e472253bc3b314ed1d4e3a983de8ea30ecc3a84b89876a1d42371c6c30dc5299605a8f548dc73ba46af875f02c6089c007800d096a14ec3718a6496bf058c3714a6582c63bd45328b8909a63602532cc7916be134c21783b30f511d7e113800f001a456212fc2c30596097c3af433188624022111c1e514c9057e6f283311ae2057c1118cfd2035377676882111fc91cae1068fe6866337946ee82231ae2057c1988cfd20990cc611183310e5636ec82b8fd91be71bc49104ddd844603e45fec6c3016d0bae10882ea844737941114b9d841a084480542239bba088c80e4a47948e07da41fc0071739088e6ee904d1bba20fc1a48bfd0de2088a5fec71917f937766ea83309a93001c34a86cd0de203040b481f1023a0654106806f1a9120fe41f8d710662057c3708d8089c7138c8f94aa181f22a8263dc20f0cb50cc663d84d5066136f61d585cd0af90cc61988e6a98f735c40af82db099a31ec2534da385fe0c0418183cf1b791e8e2b1827f03ed135e88e87a309ad366676880b51e6935de0208dac9a3f010401e8d1e9ae3390c6ea8f8e9a733c9c05a8ec09a572f244d34d0f899641e2638d149177f052c5cac6710fa92c8e4d38301096a0b0c16a8497093a45940dd83f30b16147a58fc20d1603) (ReplayFast.packedGroup 6 0x176c60284ad0e8a246c3878fe70c521d6413185ab0aca165c3b1c2730eed1d664b18395060224bc3ac894e8e8b17c44b584b11fb609242f387448be33f4c258800d0bd617c412485e71fce094c08d8f348eb30bd47eb47518aca165c13e87768be317ac2588fdb0be2179c48987459fce1ce62178721868a3f622f8c5eb09621c3c7f385e1054217c42f5870f1fce12c42f082a10d2e176c25687210e72087411982390ac91ce600680da8e5708f40fb47218bd61c3c7f384b10bc23f4c0ae86271fc20d147ec84c70de207ca38fc2f11fa917c625885e10d2e3f6c2ed84ad1da21bd431386290e3e15942f885968e3f3f8434b8fdb0bb630140ae85ab04c60d141cc83011fb2021c7eb84a91b5a0f548fc46f59da23f4c7f282211bba1bd2387c4b1001a1a5c7ed8fd30b7a07fc08a827704ba0a8414e859b01b63f946ee8ed10deb0f5c47e46e992aa1b5e1da8e548d8b04540ff46af9fa6003412482530d3b046479a469984e607da34bcfd5068e3f6c1e7916f1ca904063df87450201198623d85e88b8f092425885eb0b8e179c7f3465f9fa612c40068233047e08f447e80d70b2e37722fec1fd119917ce1978c428bb73f540fe84e3079623722e4c16916ea350a271c4e31fc5167e46988db05ea23822a3c70f0f95138e1de8e5482c71abc1764161a06a06c47ea40cf8362408a002c20d02c60f5416d816109c62dbc34e8669000a033c87881af00f6022c6b944ff807234f20b1c20d09c639a44d383450002058a271c3b513dd131e16f8db489530b7c4ef44a585c217ca24fc2dd249910f632185da824312dc09043b1808229ea0a0c3870281058e1a28341084a0d1c0b1420788421ce20b1c16305b617cc90785f6836708f40fc410d8b923e2a085c6610be60924212811b1c5d041e21e8344810302040858107060a2a4c53a84311cd5042e040871f020f02040838fdc8103020408682db040e010c08581b3040e042c16d804302c6138c32b906d21ee2e147cc410b85b6042c12983b11fce30140b18a2b09fe3f8418082ff00060f841cd826287630b6c32f4207840e3f62127c27504b5081e8278bc31f1906462ff85e0821b020416d903d0086173c7eb410b8862010c0b18b89221e04348a140cd896e2ec2040c081019a042c4cc819105b606ce1278fe482173f5c066c08105b6138c8368bc31f31020604085c91f16020616d8081021617f44cc80cd036636b42cf874b0f3a00fc254816305b6450c88885471fc612dc7f08c011fbd06ce4cc84a9036503364cc84a9093e03340d9c6270006147c0f081bb057e0a8c14f90a114fe2942066c2db02c603345c2817d0daa43dc5ad8a4f0eea00fc2638dcd096e13246e540cd9afa37243cb906881030b9408585fd22b226640668697094a02040c8c03f1b5902064cc8543037e16f40b182db180e36b47f081390b3e3004331910f2212212437e8fdf0dde45340d98511076217fc040886b0bea1f1c88381f103e6081c0c844a5894a17f234bc627134e147c16182d50375033606189990a7e0b6c24f86970d3200fc01d8bb91a4229cc1f085ab21e6164c2cb80cd0ad11a665ad817d185e269a34bcc3b134d17f67eb8bc32081042e550904b04a63f5c10681f5164e4102083c2db07aa08342fe87510216041c5d245fd841a0f540b191430be620d433044e387ae058c271824f0dde48a42fe810b0d2e1d0c1d5465f8086173a24fc3b3093d17f68f98105049d17c6119821a8b9f058c37445478766151c1d3877903e117265fd89a6894b266425283b5162112960b182db13b61bc491d86c51b59127e4f686c4875f04e443240ff85ca0042066c23313e501f6066807d18820ebc0b1807d019a129424f865f076a03fc2e48d9881ff03fc39583d31359172663d83b50e3a1724287457d8bfe1402252c72f075d127e066807d1b790ebe066807d155d03360668e65184e0ebc1da82db15c6406a1d7c0cd02e31cbc73240cd875e05c406683b502c60b6c6a44171894a03342e783b502e2089c007800d093e17c41e9916f074e424c3a08303060e1a3c2be45f1a2b23f9224fc0cd0b9e05a40ca83af076a058c0b88227001e003416d876315c62c6c01f803b19da37146aa9159093e415c1a383d322dd12960b88b5f044e003c0068fd7094a1bd22e7c3b50d961b24349912f222203048d0912c894b0ebc06683b502c62d7c003820f2442455437786f1032a1a4c38b8c7b2242030417889f71ad90ebe066816318ed03366ff83af07a6033416d8b891cd503367218171044e003c00680cd176239d2066cdff075e0f4c06689951ce103360b88227024229846ff83af07a6089c37e89b30d9a0d1c73a85f102d217ac066442b8582096a1d7c171044e003c00691591ced03360ca850080fb0b6c06683b50b9e12944f583d522de209403e83af1bae1d0c87d842b2139173e4f580cd076a173a1d7c9eb150a0336732807d93d60f5416d807d0cbe0bec06683b515e22bac6eb875906061d043a5868f22321bc43c891f51f81033616d89eb00fa0bec1d780cd1cb50ebe32f89eb0e3e2edc37791f51d59033616d89eb00fa0bec1ea820d019a3a6c36b8e4885f70f5417d8333066a2df217dc16322060cbc2f940cd93d61c7c737407d82c627ac1ea89b502c627ac1ea8b7102e216f416d83a50bfa447425391090762))) (q (q (ReplayFast.packedGroup 6 0x15a331cc270cc50b466138a8a80c7018c1a38bfb032a0b4416582d505861dc46048ba3181620361868c2e8ee306540ad81590ee11f2e61387190e2a1c5c378877b094e07cc2e285488f8f01f47ea47b9883a03c23dbcdb31b720dbc6d8479f8822098a3cec2bd03ed1e5e2cb863a8f2308f407947798ef23dac6f290ca8ef31de486c84351ed91de6218842f1ee11dde191844f0ebb1c1c3acc75d08711d1617a830e86ff0bd41bf46db83ba00ba0c3c1870db61ec23a1c80d101e004239cc281034d1cae1518ab68e4307940d34437874610da38fc84f10a60042387c05f02691bd61cc805f06d117461cf85d08de71bcc6268bd5077a31a2379c6f3179e0edc62a46f387660ed45ed46eb84fa07da374c29702911b9e1198a448dc30b84331457b8f3e43dc87d83d3041e15ec90b46df87a62aca36cc9af14511b5e23c82628d5f05ec58781668d3b1a74357843108664302357d0c5086a42fa34ecf691ec610bc7b046978d2e3ccc797842f1e591a5e7e5843508663efa349d1cb07aa3ef232fd0131e7a10d480343318662403479d843520090cc61988433085e3ce2198c3311e81138e2718ff11fea0edc72c45f387ea0fcc20982fe8be30e7c29b45db859204ca2e8c1ed015d17260bd81c08b8f0a8c0f0826089eb107c2d9433d87c6085607b80d282bb057424c8214830306040b3415d82ba124410ac3c7042905760ae8215075a10946018c07180a3f4c7bc82631faa43cc72a8fdb1fae0ea458a87410e961a3c88c910b0de202fc060816902ce0bbc0f8822904d2073c18283070db10cde208847704c50ba617f83ee842b3f6c7bc8fdd02ba0cdc23b83cf084a176c60284b1001212b41d58741223208542b4856304fe059c0ba818519ae1cac8a842159fa605742128337079e0eac3a586f103e207cc3a091190bb608542ab84f4842b0a241248f791fba057419b847705d2176c6028fd3096212b42b5823f0b7215bc2c285e31fce092c1318167066e0ba40ae8c03180e3de40c281810306335c38086f3042a030c36f9248866f0cdc7ed82e906023f5c19e8ed107aa238432f80f2867b3f6c0ae8425067a3f4c006874b0de207c410180da867b0ea419e8fda8af324fc8cd84dd12750cde7ed84f5066e0ba46028009095a39540fb9205057a09f413f85790b8e098c1cb83991faa13ec033872f06d5171e2e38fd5076a228a2bcc15d0962003423c80d50dea086c2cd44f591ba0cf672a83b51fa90cde00684b11fb6176c25683370ad216b411c833c866f12c40068233047e13d2174c5db0962003425682e90ac615a413f81f7046608f47ed833709eb165c19ec0d70de90cde7ed84b1095a176c17485690ac609fc0fb823b047a39542488c050012104c8a88cd71faa3f7418683b512490ba62ed800d082a16ac2ae82e8865700f41a5833c85d31bd47ed415d9caa05747f384f5066e0d0c7ec85db05d2092491291c311ae3f7c1a48fd485d30ba434986ef03e63f4a174cfd309ea0eb4060857905d2176c27a8f79023a0cdc195855f02d2171e7bc8009095a0654037850116b90cae0ae8fe71ef20cac19b83431fb2176c2588009095a159446b85ff1fbe0d342e44579823a15e4006824902061a720aecfd309ea0eb40ae8691222203042e381f282bb0cdc1a18fd909a60b7c0ae911c8af33f542bc8fe70bb613d47bc8e5511ca157c19b8937075a0d0c7ec84ad06923f7c280819504f648140b482bf0d96097434989130182171e08e86ae8af3176c27a8fd311ca0eb49128249162a3f6a27ac32b066e0d0c7ec85db096212b42b18fd51fb615e41a48fdf0bfe3f9c21786e886570cdc2ed8fd306560c0c7ea84f50aae174449b893f05da171c89a45d189ea08fc2ed8557066e12b47ea83431fb20d247ef92050a0113d625884f51fb60cdc2568fd506863f642ed856b0ba20d247ef85ff1fce10bc47245d189ea15e67ed83371faa1b5c49a44f5866e176c2ac88d70bb615642aa8e55075a0cdc1a18fd91fa63de447288ed0b8e3f6c217843103e61bbc37386932232030427a816886573f6c19583cf1faa15e436b83a68af30cdc1a18fd90be210bc7f385d11fca0cac1e7859d05be176c258815d0e8644ac3cf911d0af2133430881911fbd17c619b8fd50bb624dc49482e712aa156447245d19faa3f742e88929060a0bfc7eb45d18bb60cac2c283371faa0d0c7ec84b102ba10bc7f385e10bfe3f7c3708e5486570cdc7ea83431fb2057417e8fd71fba0c14494891f06560ca42b3433782ba1a5c7ed82e1066e3f941a28fd906023f5c1e9895d0be625122aec42301a90cde39085db09621a5c19b859b04063f4c7ed82e10aba17a42f085ff04923f7c26691828abb176c2588697066e164c2f88fdb1fce10bc4b5855711c90cde2f886971fb60d1c60286110e1e15741a28fd90dd63f9c2e8842f09a61ee44ae8731066e0c047eb836f05ea3f84494863305a51bae2ed8c050bfe189c3148fdf1fc2098c1cb83011fae3f741b785231295174621784d30ba115763878fd309621a5c7ed82e10bb616ac2cb820303e244442ae8fe70dd61ce44ae46eb8d2e12c42ed85ab0b2e3f6c1708fd30e1e080c0f891110aba3f9c30885f10dde1bac38b87b70e3e174426987208e3f3f6c1a383a30e3d15762ed8f790bfe189c7ef855d1fc11c3e2f884b10d2e) (ReplayFast.packedGroup 6 0x1a1600a8017031a21d21c6c38d08b6025c2fd87bd0d090d7e1af83408f4712c425681fd047a1e8a522c319145a29346658ccd060a2912526ca2d02fe3df41868a45925a12f44954a2d9116223425d887c942f0024018881f102220042608cd100361f7a4f8c94d05ea24b24f3c00d022a022c089843f053e271e13c825c8d8b247428988b28233003434b86c5023126e67238faf1f8e0ef47254275801206ac13a89b8934f23744cfc9a7133e41824e0c4d503360d348cd49b9951201a24d4d0172076094c7a249a798da40bc1db8e66933f2a7c81b499d83c6265e13a81a693270904004806f00d2078c4c6c0270311262e14184ef03ce06a2362c00d0d89261e1c1832306f9260e0ed81bc9243049446147258e4a3c9a485cdfb20c920d67a4842f1e951e86526818e8f3f35441a48d548ee3242c4a085c120ea358c0cd8f9a8e57246c48c8545121d1c9669d819b1e9d1b9e026804f113d1b4623283830eed088e0048069044601ba33dc357069a40b22e3d051069640ca250ce271cc2083474343d999c234741078cfe878708bc25e85a6856f0fec24c8153056e02e45698ac7159e2b2456a84630206106c324848f0e122b5c35b91790cd61c9411884bb025a07ec02385c701ca0f6c18742b787f612641ec82b7002a0f0c57c84a10c9202cc023867b0f550f0e00a83fb0932054c23186d10f42123c02386b70166449c1e1899c8da3192457d841b15ea0e8c5eb42b787f6054c56984630da2123c32482b715ca1b5e08186a08da31adc8938ac68ab7076404c43d987f6054c32382310da2039c35386a30f5e1c242318ae715f212ec0fd83d90ab51b4632383fb0932171c02387ab0f4219ee2358aec8b8f00540598ac90032266a250cae70032267a24ec00d009612d224bc11504ee09721e8c28502650eee29f8c36877331643688cfc86c7247c49084b480030004395435580021e7a1a8c0010b8d0cee00086d6866f000419b42d780021b9a16ac00106c50b4e0008a72859b000450b42cb8002269a0d1c00103450b0e0008c4484c7000489f42618002454212fc001175d09360008b8a833b000416b415b80020b4a0acc0010599055e0008262829b0004130413d844e3e2209dc4d3085e093208fc061247d044616d82f122161dca031c0d5046e03da02bc4cd136901566358bde800329440008a8500aa0bfc0318c1c80ab015c60c8055068e2c2a031c05700aa306416d8347169a1c649018c2e80af2fbc01f8b0e8003015c00081111371015e60c805700aa0d1c51640579876128402a8367023e015c0ab811305960b0c031825c823f1dc461d80638942015460c806306ce2bc452f8afc8223015424e849702b6055c250836705aa0444003806680af056c0ab800715c5015660c834114ae01544c582db04be16f441a814d00ae0d2c1ab835106aa2e6c5e98c5f05aa047c2be8b4d18ca1d2c1de8c5b074e44b423783d10eb9015e41a82d50276047c06380c505b630ac02b8c12823f047c4c9413b82ae05644d4815b02b227040268982823f056c0ab811f13ce01344cb411f82b6055c0298051130d015652b825f05aa26342be82d5106a0b6c01d86530cf627dc399814d02ae05645cb8c23179230cc1a5811f13e2133450389e700aa26a41dc83bb067607440ce813d02760e244e3498d85aa295c01d898d069630ec516ca2d1791263624e83cd0076056c0ab8bd318ca291408f83bd15d626322bec4b70af9295e0ad815714d62eb24eec2db1699264e0ad815714ae2774027899284bf294412f4b0fa2ca2ee2585c3030bed297e0048a5e95fb14f425084b5096e0d92578c00b14bd2a160ab8a8502292bae0288a0895c70b540334835906a2f8256fd1b102892ade1a489ac8ce719cc3294ab382f6059a557c3cf15052a8616e8a8d02dd0d4e1ba84d106a52a4e03f8852951b198c36a4a8385c22a0a545d12b11452a1e87d8774906b20d46094a858882097a541ca4f075529fe33191d894f706ec28f4a6b85aa01b2532c17b0aa1292e1d98a4a80af129433184250dde35d402b4a5194a230aa530c17b02dd20d6615883514a301f460c48359856056406980d5079e080c530883514a129860ab8113022a09245c04a5180ae109400084a4949f2d343a5425f84be055c16582c316f5097e24b825e948b31945e98a2d189126064c08b61018e29aa4c0c0c9018a2a0a18fc2f7169a1c8a16aca4505aa0b2c0d3815b02ae0c7c034480d8012002c25a431f85aa0b2c0d380131832011c24e84a1063e20344c04771892e11243b84a4580c63062516c2db077a276a514cc2715f91b8661386e08a8f309c2a34a15984e31d238ecc270e3927de6138c4a9063309c4184567984e159a30dcc270c351ece61387b28e5b309c39649f3984e2b7a263cc27098d27c661389f08953309c254433f984e0cfa272cc2709c90e9661383a493df309c5d049ed984e441a4f5cc271429277e6138b9893b7309c89b4825984e20924dacc27221117b661385ec8f53309c3d449a3984e268a4d7cc27161526b6613920c8caf309c32b4653984e194a4cacc27221d251661391428efb309c3be48a3984e44723b9cc270ee5129e61384a68eeb309c3ba4853984e440a427c53f145920d616582c304b520364068ba2901f045412d45f7984e17da031c06305aa0b2c0d34771a30e)) (q (ReplayFast.packedGroup 6 0x47e1cc811e9793108c12285b6977315dc310437f88d60dfa5dbc153081e19ba5d8c2f501920f7a5d7c58523cd2eb62c28b048ab70e4c2ad4ba59f16410c0cd8d529747031c0724b9b8362374a5bec273053e05323efc42f135d1b6657a86d90fbd10261088e62863b2c9c57241d5863a2df40ea8b9b047e08e41228b9515fa2e8c40341d5973607545be84090012090c11f8239048a0b3c01a841f09ea055c2b78461174a14dc28186330a3e2ed4038880711b623bc42582950c4a03145df4ba5972a0b3c15f8ba1037a201c46d88e9115e14340b58edd174703144254ba18c6614625c5cb8b23fe33025cdc239047e23325ccc1d7039e22a25cbc8b91296142c4a84b95801a034a5c5cb2704263402535c8f902d622e23c5ca6b10151a5e198817b0d2d1a1e3e986c1173d1a1628b81bc863b00540ea8b7d081208fc1228807003a234c20f831d02ad0f163c5814a863b107c2d98a2b063907565be823f048a07544038685003a1fb41ce88d283ab09141218b8909322df4204823f172a234c0ea839f073223a446b84bf1a0e0b9c105c3c511b90756122823f04862e244038b9511a6103446d8239119a12641c08b7d0812089416782bf0fda2e2c0ea8bb5037a01c428180990b662b9434186870d1615bc3e486a30f2603943a6820b11d2189428b88ee972b091411f82431712201c11c88cd09322df4204800d059e0afc1ce839b171606f428c85b30b0a035c47080c915f92e2e3f688db115e02240b5807919152e26004802f073a00d25c2c805002e1faa5c0d00f030a3e0a5bec243047e21d25bdc7e7001200bc441880110f200340698845010e031403b8c868da3096c12e85df01f216f4368888896eb034c1fb4b73841e2dc677c83d31df52db6441815709620034180859b110e0c74314847910fa09741a2888905ea046c3bc4b6b8fce2d8600c887c96bf220444587e7001212b4035886f09fa014426f8c84964f08441068ce495fb2bf465e43d993ce0f6457eccad02fa32ba4f3c9e715fa3afc58dc1851db52bf60bd8afc9623248c1ce87f495fb05fc1078fd093cf2dac0bd81851fd9102611f82450812201a36cc01b10211026121823f10ea102436c823f002e1fb2204c6d908111dc644f8771127d16c60be8cce8813279c2d685b1048608fc11c8225058e2bf42aa887515ca23343f688db162223741c481d519ca327c20482110172039441786a5026e19b45e84b11919a21d41ec820f02fa3352587c17d19b60c1466e4b0b999a2dcc6654ae595ca332257ec4b1095a462a57dc25319f52be6441887d05ea221a57ac017003a1fc2578c47b0bc12b9e5738aeb15c92bb6466887511a600746638ae502ba05f41078d1c95d730c4184830d20fd2b9e6648f9f06123e92572ccd902fa33fa571c0fb1d712af6106820f1c5129ce43c801d11e91b664f385ad048608fc11c824514e61b6254fc59f13030fd45448a8713012a2654488fd018a2172542c00d01a60bfc40588111026205c40c88150ffe0b9c17a80cb1dfd1b6640382ff001a034c1fa8a8513021b645434a89818e03244264a879dfe3c441868cb693030fd44c0887d124e297c763817b196d2a1617f83f50b3d29d67468e931c3639f40408e3294e7279c2d88c3c93cf16c41e389e694bf3b5476f83d31db1279e1228009048600bc11f823913ce02745da8a5e94d720040b5880494bf2334457887514af05ac0ae49e7848a00241218035005e0e742d884ad047e0c540ab84b10ad6089416382cf057e45b40d381370602279c23b825b105e237400a845904da201c30e840901721a82136c26904da2b1a51ac0d307e926ce55e845515690bee11a82fa931f051c5ca862092ab11bc23a896490a70a7491a4497801a07fc14f84968ebf1cd428c42f7950e0bda085d063021640e43af871c8ddb003406a8a5101b6147c2d2c23705f70a9410e42c391fa0bd447a410b82160bec17f904912460b0c81c433383ba06ea197c1fd11b50b0e182906c82170bec08584cd20e6134483b84d320fa0c0c52b9049095a0c04161832e85f7042c266907309a241dc269907d095a0bec824830105860bfc197c47708260cbc0ab42fb8666042c21284d1204e0b7c1b8906305f6129477983cf14690cbe29684f90baa1462085c4cd20e6134483b84d320fa0034831810b065e41243768325066624dc2d2862d0c5e214c4aa830314ea3bcc2c7821d046623924aad02712520bd42524853a37e055c4ae839505ea24a22d2c4b10b4a1782197c10b20c6133483984d120ee134c83e832f10a624dc192894890a70bfc258839502ae18b442991d0865f12c425690f312aa40e41d9907b0bfe158c20a898e8217418c266907309a241dc269907d05be0ca41978431066a1bb48248a5f14d6055c08582fd060617dc81c410ba04e057400683cf07c640e477989b3076a042a535c933072a0bfa52fc4b10c5a4744499885389da1782376d02705ba003417d8ef310a60cb401e804100860cd449b8d611ba23d4c37683cf14a2454c08a485394ae0b743318b4d128a214c365874b0e661a4452f83a906720b9c81c4a5f9f320c0c00483a31cee059c05f8175003a037401a8cf894af0bdc38d910b14ae0cb4176903894af127c0ae4a35801a035406d8a51046e022c10e8a351c1d294600680d5246e036a526c2df1369) (q (ReplayFast.packedGroup 6 0x2b1c14289ff14862b243218ad908f211ec566811715a20bd417e8bf4861f1244230828304f209fc56382c7080a102c1ff8acf15ae2b445f0847708f615bc5698ad90b9a188215cc26505921adc338812d0f36011c03880ae81c309fc1418279158e0a144ff8a43000e2b240a882c70722038418789bd081a294c230828d0c3a052435f86b90cda19e415c8098861f0a14141827f13fe09e40038ac9058e038423082c914a6049c30e86bf0cda156c56a84ed0a7103862488015003203dc4de4007850a0a0c13f89ff04f22b1c1638265000e266c07081571486114c095812d008e013c565830f002a03dc51f8a330c0a0db2187c26504fe0a0c13c8ac7050a27fc003899b01c2055c5218453025a013c56586a108c20b241878ad914a62b34146814907121afc336855b147a2b54561851717ad0c3e132827f050609e4563828513fe0544003899b01c2055c5218453025a013c56586a108c2190c21c825f14a62b345688b9f061e0e2435c8ad70cf20ff42018acf137a15541bc443984ca09fc1418279158e0a144ff8007133603840ab8a4308a604b40278acb0d42011c2308ad30b9a10e4141827904fe2b1c14782c90ec21bfc34687d30ab6188c56a850317ad10e621c832121dd114e0ab84530d43294c30ec0771599114e35686b9158e27fc5218461045b1e6c52940e184fe0a0c14289ff04f22b1c132841f082610840708ad715a226f41188a43045a04aa18bca430255016e2358acc800f0a14141827f13fe09e456382650592114c4de800707f6107c20980e115ae2b44118805b002a02cc023812f045b1ac4351877f14a5016e1188a430d41001e13f828308a626f414289ff04f209941648157000e45b40598071002a00ac54b822d00b60f1c51f405b958e27fc52186a10256100c3568ad10d72225a003c27f0506114c4de828513fe09940238007002a00ac54b822d0f0e0f1c567400784fe0a0c229828504f20b1c13282c90162001c0388157112a27fc44c801100b60c5c5658477112e18741e386bb228e17aa003c15700e2011c13f8283050a27fc13c8265000e01bc3c28a3f025e1ab435c8897062f0c0418b489788c22b1c23b8a530c3a1e6e14681488f0b29f4180912288a70b1c21084528bd704b4095804f147e266c229c02901ed038620c8421147d0246141827f01220c3c5664091850609e413f8ac7051a0a144ff80fb057a124c24c809108ba114c5658ad302b60e641cb8ac913362b5456684bb00ee052435f878f229e140c2848ad90baa18f2048c381050609e413f8ac7050a27fc07d864702a20b1c2f585bf01221ae433c840b0802103c5648ad1137a0e548a08bdf159502461c08ac7051a03ec3238151029202448a3870708162b241ce8acd00ee266a048cac7051a03ec0a48147070216fc1d68647112e0994096812b0072049c33189bd0f36141420780e1176e02443d7899b073e0e7456a8ac9097615242d445bf958e03ec323815104ca2b3c2038707091e451c338812b024e28fa187c28304f209fc563828d050a27fc07d864702a20994164830f15a2283c2df86ad228e1f2435c875b029201c403b899b016200545f98acf080e1e1438389bd070a00a45644bf3850609e413f8ac7051a0a144ff80fb066e0d54569847b15b2173431183750871283e13f8283061e2b4414289ff08b2283c2088ace8b7f09fc141830f15a209e4563828d050a27fc07d864702a20b1c132812b17e62b3c51f84072282049c06185bf17a2266a5f9c27f05060c3c53e8ad097af13b429a430f850609e413f8ac7051a0a144ff80fb0c8e054416382650592100418786bb0d72451c5f9812d0cf2011c1c3838317ad2fce16482c704fe0a0c14289ff04f22b1c07d828d061e1af43aa8401057a11642298acf15a6283c248841d083226f456480c705ea0f7c2b7857115b2175431d4a0f850609fc14289ff08a62b4c5078156861f100432381510292051c03880770186031c4cd89bd0162009c00a8029152e2b24260838505ea0c3c2b6876508b248745674a0f850609e413f8ac7051a0a144ff80fb08ee11e45688ad90ae22fcc31287d30d82051c06180cb018e2b1450789bc97e70a0c13f82c90a06142429b8ad497df15c43104be18aaa16da5efc0c3050609e413f8ac7051a051c35d91470d7212641c0828513fe0544132845d025a013c4cd839f073a2b5456486490cf2102c5edcad717ab15541e44a4381f6294a2dfc2650d76451c09680470ce20a0c13f8899075a28fc44a82c7059216fc07980f70052008c564840517b6123c3248ad5073e46045ea8a4297b70a0c13f838107160e3c5ebcacb15aa2f56276836c8b7f108c210841715ae2b2456886470b7d049e563828d01f6053c16382650592051c0a480c300e203cc1ad914109320fec2108ad715a22b2432380cb158a049c4cd80af008e04b435b85bf8b7e2b32093c64700e22b1c14680fb029e099403a839115861c1c8a3812d01221c2c1178127152d2e0e1c58707228e04b4023804f015e266a521ca3f15961aec35c9147025a011c059802915920e2c173840517e619e251fc9bd01722b3a51ec07503960262226cb83148628f42268a3e9487113c22a8a429707116422e845317052f4e062822901c92f460a7838900ee2f422f7c3a308c617ba5e8c47323212f3e122842301e9) (ReplayFast.packedGroup 6 0x2c943cd458d8452032407143c18bf21d3c1e042d784e60b5a2c5c41b147515b652783a68a9b10c41d4804305c2293a2a0c7132441149615e82c903751416119821d057a07e200fc01f02dd139e313800318a214c490f44a983aa085c2cb4483a39a45fc5f34481806a00bc1ce831488ff0b2416781f882c70c1c0bd816288bf13341a489ee88a70dbc2a084a8886f0c340c28162880f1c5c58982ec878b1da43b9401f80f2007a1c8c0a1010d0e3e2368bee86ff11b45dc434f8c4e146a18bc39114790c461c2837e830f12f40c383c2861f11d403f851318e10ae6120818884e3050403f8297078904b622f827102590ade149847302950ad655e84091c2508b6153863a825713e48fb84fc8253083c5e2410384f20532070c2e508f2110a049d14f17f2156a036c03d13b5016e0f58c34800f0a0c13f8279050a0b1c1328ac713fe054400383810932016c567845901c201b44cd839f073a0e6456a8ac9159a2b2c32482e7012628fc07b8103002a009c3b28a970ada12fc1884093850609fc003806d1336016c5678399073e2b543248265058e09e4563828513fe038422c849307020544049848f0d6e04ac89380f915a6049e1a0844481270a0c13f8103159901b602d800704fe0a0c14289ff04f22b1c1638265012601b4241812715920e541cd8acb159a2b54027847108d611940ec8ad915a22b4c2ea8bad0c9e2b5c562822b14860a240944127857a0994163828504fe0a0c13c8ac7000e016c049806d0906124c1c089ff02a22b34238846b08ca2b645688ad30baa2eb4327863d15ae2b14281822b0512049c56a83970a2e2b2c1a08ac3009e11240e580f90251049e0ec84bb228901b64ff80e113fe2b3c22c838102a201b456a8649062d01b60468acf13fe0e6c1cb8ac9159601b4173804f1a69024e0468265058e2b1c4ff80e1159e11641c08151024e2b541cd839715922b34565806d05ce040c0278bb30126123a093ca3f058e099456380e1159e11641c081510c922b3408186790d72049c529410388e6294a070cacf08b212642408405080e0ff45648ad715a20e541cd8bad15962b3456a8ad9051e14240708a430bd5038635687c913ca4522049c6b7148604b202dc05b050609fc44c88950a99016e518800784fe0a0c14289ff058e001c22c8acf00b62b5c20d80918aaa16ea02dc28304fe001c23f809114a5001e0708157050609fc1878ad9000e2b241168ad5071e038414289ff04f20b1c13282c9057a0fec1a7805b082a108c56889bd147e0adc2ea863d0c76140c2c38ac5019208a407186a50f1e062c3a68a9680b70a0c13f834f159e0fec1878ad9000e2b241168ad5071e038415c828513fe054415e8ad70976016c337848f0cf21ebc3c986b70eb6024c56881030c7a18ec281856f0a520ad42d34103850a0a0c13f89ff04f22b1c2de85d515a6040c21b4093850a0a0c13f89ff04f22b1c13282bd082e26f451f912701261754569405b850609fc0038ac9045a2b5456b84bb069e0c3c56c80e105720a144ff8279158e099415e805b15a2105c4de8a3f01261754569846509cd024e31d8eaf0ade024c3d38e83228e094c095405b850609fc02d434f850609fc1878ad9000e2b241168ad5071e038415e83550836114c20e8ad115ae17544de84bb0c7615bc02d834e861f0a0c13f822d15aa03840038ac902ae0c3c20d8ad70976162a187c0e102ae0fec141827f000e2b241168ad5071e0ae414289ff04f22b1c132850515ae12ec18784d50c0616342368ad1082e26f451f8eaf0c2a185c04987ad0a49163626a81510cde16fc3c985250a122962282c3fb02a210542118ad1147e11b418bc48f0d6e0c5a187c0e102ae0a0c13f858b04f22b1c14780071592102c1168ad5071e0ae414289ff02a20994164858d15a2105c4de8a3f061e08c40a887090a0a1eac35181d9008e039c4cd80150165163623685710cde1f4c3d786210b4616f42a186068b170a0c13f8007159208b456a838f01c20d540ab8ad1083a11b42b8834f1379139e1fd8ac713fe2b4c5648ad5071e054451f9127228e1c1c2348a5888a70a0c13f8007159208b456a838f01c20a144ff827904ca0b241aa8ad1083a0adc4de422d81c20a0c13f80070592114c56c822d0a720a0c13f8acf159a2b2444a8899057a180c27684e70c762b2c25a82e70b162b4417e82f5205508b6141827f000e2b242298ad901c22b341c2822d15ae102c15c828513fe054444a889905920af41aa815715a210744de853908d6180c27387090c7612d43aa856f0b1a2ec45624453850609fc1168ad7050609fc5298475012110e623391de861f11c4566422d85720a0c13f800715920a144ff8151112a226416382c9022e14e4116860509da2b642dd83790b6a2b2c1fd841b082a26f451f84b50b060e2c5688ac508da08a40648688857309fc141889511321924321864715aa2b6456b822d8592045c16385390c0a12d42bf85b4822f139c29c40e1850609fc0038ac9050a27fc13c8ac704ca0b2452180e115960ae4116864315b211e45668ad3022e0c8c1a18bf685731244141827f080a102c5ed8ace845b0e2c521846102a22e0c24780710ce208b2070c27f050609e4563828513fe290c230800715920544070899b14a60a3415c87d5061e10e42478385159910e613f828304f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c171848108ce21da2c0c53302ae15fc1878007001e16d430285810236001c2998157061e15fc2da8605095e038423b858d0ba5160617285810896239a302c4af0bb217a423b851f0ba7166c2e945d98c5218b42e9c5b9059e14da2c0c2e305ca16022dac57f000e14cc18781e10a6e145c0ab858d80160b8c2c1826d0aa712042a9800f05c628d22c1c00f095e0b8c172859b08ee0eec08d88e70b031a7418287788aff001c1718533062a0c3c46a45338a66155c0e7c1eb039d155e0038423061e202420f88d5082a0b8c005803510ee00745858553082a003c2ae82208aa7202443b801d11c6003c17180d7119e03245878cbc8a670c3c003841b0b56267c46f43bf8c8645a2003c007061f09fc2ab408189da0d9201bc297061d001e003803701020efc2118806877f075400685b90122055c2c285870c660c0429980db09da0d6c18a8a848103075429d800d0012037404085b902ae16142c386290c6611e431b8b950a6e0d1454482c903da0974017811b11ca2db434b8cb08103075429d88750836237406e8009083e00d420a800d010215741df801d11a50efe1108ae515fa2c9c466408181ba002420f80350836003420a85870b56035c2c084e315fa23341068ae4806f001c0ea853b001200dc1df80dd0102154c20d841f0b560bf401a857f0b02237446989b9161e341c59b8d148b0300742d389248aff267c4424553896200dc040859b01ba075400685bb0aa6035414545538962166c29b848d07cf0a8c28f408181ba00dc0ea853b001a002420a85890b7602440ab8b9507ce11dc24483450322181418a8481010214dc246851f053e06e408d920707a220bc08c8af5089a152e05c88dc823303745b58b7a81030024276800d058207840f6852f14da097404591d311ca046c34e877902320cc443a8af5022e29ac1bb8080877f001c01b854b08460de41ad815707d60efa2a5c807000d14ee0f5818a877f12c401b859b0ade07541df80c3043212340f084f591de22bc14c884b061e236a246c5390c0a05321dfc35b100d00de0ea800d04da0efc58285b90b6a4574248855d044212c4256848909da17fc1a08443006e24a41b1892511ea248c408892706460e8c0648f16806f1224276834105fa00dc40b88191036204c40a832305ce0bd485c448998a214ca01bc221091207b40f5803715d9122611082fd0012062c01a8a9e83430e1432184710341119e22c8b0b061a0c1c7dd445999963ec40bf8f7c889b328c5b28c9c887331f4641817d18fd0efe2aa89d884db108c12285b8839f090c0c541a188aa10143b287370edd05b61828cb4828705ec0be8cf0825f06c46c2411781ce2e0467140e782f605f468d400781ce001c29f8117059204bc0a1860e825f001c073855322b1045e00380e7022e4562003c0e70ade06840b6853b0b0215fc2c18379039e1354276826d0a6e140c30582c7050a16ec1fd841b083e0efc379828504f20994003812f087211645a489d516662d0c02984671bda1dba097cb47143e274c5a0845500a602e43b786b3025d0efe28183bf169510e65118a1b1432190c236844d0871116622c864308da11348a487cd0f9e451c35184890172119c0978053165912264e789cd00a61c1a233c0b90b190efe4e88b45143a2cbc5a88b3f02a6117414a864308da0efa21cc455077f0e2c8b4426d8592182a0b6c16d0286073e29c82c90c1105b62a984b481cf1adc07385b50a9612d2073c6b7059e0b1c1128245047e090c11c85390a6e135427684ef0a0612d42a584f50b660fec20a841b0c1605b42de85d30bb2039c13683bf167a2aac5a18b4916ae2ccc5a88b5504ce0a240e7838b089e0b9c23183a3189e1c2a1dfc15313a909b613683bf08da190c22686230fa6119c21c8aa9154a113c1c5866e88cf054c244848d1392273c4e882e70e9d10e60e7846d089a188c3ea86432226099c4e5801d087111361478295165110e623686430c461f3c3ea86a32226039413380c916510efe32183bf039e2d4c5a389d31672119c227838b02a60a3c133870a877f190c5568ab5136626ec55f82950716054c21c426d9682190c2368b2b166a2a8c4e6829504ce073c0a9915e81cf2b64389844d0dfe2b2451f826d02a2039c4e28a9b15ee2b8400e86d681cf190c2368acb07160efc38489c315321a8c00e80e68e272b24568871315950efe1c5864305ce11543a789bf15ba054c1df474f88da190c14a857718ae45a2389c137008e11b4321838b0e0e2b6c4e18af3052a15dc0a9844f22d11c1e1c586f30ede11546cb46ff9402281c5028a11089a282c504829507161bcc321846d0aee45a235bc553022e0b3c2da4557847e155c0fc462185361882096c7a102591ac6249849907e11ab601e89ae8d4b0e5c0ab46a1807a2932347c305170d1a366758cc702ba33c40c6831902fa0c1443e46898a7a12dc51b461d85c21dca0c8c53d0321186e16e84a6878b0f148ee4343873a021a05ec0bd18510ca6256804b002102f660b8bc7076a02f4348871505e20d1c05e868f0e821a541da861b07520ca42128343184102f61da80bc8c2f000c28f81e10249185623b844885ef0c1417b4081992a321c64780811911181e18292168bd70e6427e4435886610d482645cd869a153a2dfc1db03522ac40d345a789c605ec4dc45a3812e) (ReplayFast.packedGroup 6 0x17740ea85b501b621342bb86170a86296c4254617875a12c425686170d3215aa2eec86b075a2174258800d095a158c43485450ae2177430b885301b5185e85b901504423c94106884c8bbb003406a87ff04422a2479240e3801a21741fe886d094600242de85dd0e3e0a3c38588690ae20e3c3e7866b0d46212c30b80d50ffe088454484eb04623c7c1db80e28c2f0eb43d144f588360f22251d16109460c3c258859b09ea0a8c045884b0a3e0c3c47788db115e01fc2898dcc89eb128c8b0830f03aa12c42cd856f0b7a086c061871312aa23bc14d86210fa61b040a580710c2e06fc27a474980fe3732389d16109461c2e187884a8e0f01e46e646f7828e1aec37b82548d37043c34d470590ba216437988548dff0e542c046f387fe0bd41c287530cf11b5e4aa829b131d138626f84e112e51ade5cb8b670a2614344bb46b39c1634a41ab8de28d3b1f943fe80371621128e8b084b10bc6166c14e81d50436003406a8423095a128c3b1918a8947458400684b10b3607542f1829d0436128c06a469b84ee096a34bc6490c8e25ba349c7a30ad11a262338689030a05ec7f946898c3e341a0d0c4b5034e2204441888510fa224402381a08c870a9c14f85e28c3f2c3c585460988e609c2302c16b0a1a36e22ecc5e708f2178a2e9c14f02aa26422dac29d043916ce36c8afc8b5b043c382459980ea381221fc3cf1512032c405443788ea2efc30f423f888a124c1b3400b8bfe12dc29e85630d1208fc902800a843f17fc29e81e7033a05342f1862f0c56048629b84990b71002e29e84b70bfe158c2be84fb072e04841718437001e1a2411f843f001611342f182a50b0e087a226c29d043510fe1cb85ff0a7a036c06a8423089a178c0c8827305ae14bc21f8156889b161c91c4437882a0f040c88585237d0f0623b815680171a2429e84b70bfe158c11f857d09f6048421b83c1001510de2ff853d086e11342f1808b010e077c5be444d872e0b941b3800f08f2177c043844500be044a21bc191238609cc150808b010e077c0a643c185c60fd420a92490b0a0642005c3c1096e17fc29e85630d1208fc2cc853d096e17fc2b1857d09f60e5c09082e30b02002c22684368b3312dc2ff853b09f5160620f8314889b00cc01a85d108460b5221bc12100160b942be84b70bfe13ec1cb853d0ac61a2411f8a4706cd0f062be84b70bfe13ec1cb853d0ac61a2411f84910782166c2dc440987ae084c47e44058f0226144be807f12fd058e22684051c85048609086890bfe14f42f18273096e1a6a090c1630afa12dc2ff84fb072e0d1c29e85630d1208fc2c0847902ae108c20f84150b561664090880d096a18bc2978301043a062c0a6855d006a09f421b888711fa2064493895310762b9c1ec80b9081110de21b83d507ae1a4c85e874921bd10de0e7843707a6472c65b8f111dfe0614295443799823b3c79084371e1516062be84b70bfe13ec1cb823f0a7a16020b1c57d096e17fc27d83970a7a158c344823f02c606442c0d1c3054209cc0a6852f0782055c2d58988878312442ec4163896e14f41e085ff0ac61a2411f81630b01169e08590e482c70f3c29e8121096e20342be85ff09f60e5c1a385630d1208fc23c81570846107c2d5853b006a0bf42ae81630b4e0f6c68b8fc921da10dc86141639d923b647878f0302c632ea2d3d0911f7243545e18ffa8b332c8c29b458d81b60d6a2c1cf151e320dc46c8457f87b640fa21fc43f08550f062be84b70bfe13ec1cb853d0ac61a2411f857f0782055c23c85818d32178a1e0c4b70bfe14f42b186890a8616f41fd8423082a160413e84b512a60f0440c80b910751606344853d096e17fc34d457f847e06448e182a104e603640a6442b885614da1e0c95312c6229413784570781155e00e855388b2341c0be8cda8a67004c8b144ef847a4872246cb1313dd0da62ff8368880b05ec0c28e5e839f386c0e78e2887cf0f9c7138f09076a3c721f3c3e71c3e0ef478143e7876e2c221e8c2f500ee37ba1bcc2f5150d073e1e98e1e800f073c1bc823907ce07b4003800b09de0b940408423083e00d4059806f07a2155c13c85ab0b5e067430543e78472108c20f8007061e106c1728081001623541f38035091908e6003830f04720b8c18a800b039e00cc2cc82e501022354202848d90ee0b8c233848d161e341a246c01b003a1f82202cbd507cf160c46a423986f209e411c83e70b720afc12e43e783da17c40ab837904f208e430585ad0c6612341dfc29f0a3d08e60ab85d9047217fc244423982ae1764230800717aa0b8c18a82e501020c3c2d985bb0ade0b3c11c85370a06235446f88d911e2233c37984050716115414a83be86f314cc0ab800705ca02042998bd50ba640c41bc8533039e001c00582e3062a15fc01981ed0aa616e42f88633091a0f9c2c0457f8a66001c172808117aa174c0e7857f061e0b8c818858d0b6a2c2a2c6cce9030a21da2a9c379000e14cc0e7857f061e0b8c0058245047216b42a9858c86f3001c17280810a662f542e981cf05c60c3c00583790b76120411c858111be21dc2d38d068b1b09142c645d3800e0c3c2c1857e89df079c27785388b07237c17388d88b03001c005830f0afe0b8c299831502ae16042c6826d0b6a2c2c01981ed0be218cc2c145b585c60c241868faa8b1b)) (q (ReplayFast.packedGroup 6 0x240c43c846f080608c45d1802b23621aea37bc4c301c610fc00680db00120bf401a803103d2062c11d8b71041e233235dc84d0fde445c45882a703ba1a9e04381ba8bfb12c4261859701c610fc00680db0d763b0400680db087e168400a84b10b2e05f40bc8f211dfa083c426880b1206100c5d186a70f5e16a42a185fc8d77003426180db01c60c0452f45a195fa1aec2d0443f887e2a243ff44c381c601ec00684c3059e075411a8233046e035411086290c4e055c2588009095a14dc43a85f5006a10642b486f7133e216c06388168def12b425885690d0b0f9c46e45f58d0a17d235dc17b16351a160a1815c8c43212406388048beb168431080c710d217d44334621903e20742fac4bd1f21168657e8ebf02fe3b2a261c07b054a003410d821d01aa18a42c381570842107407582fd0f460634251c8750247058c46984ad096215a434488dd11d60ef41da84c121d5038e03d800d01c6036c06a82a5046e087431481230c42055a091c12302ba063444382878286331c0bf8f9084d309a40bf81851b3d09a66d4817b1b6d063e0df81bd03be021a067c0cf02b9048e03d800d01c6036c15280d5046e08743138105117e21742de81231222063c07d883b0dd623820c7c29711c207dc13e81fd04ca09fc41d854304aa258c2d0818e82471d8c4704105850e06f2071c85d00f612c409181050c56086c47e859704d2038a175c0a10109033e0678dbe850f02a400481bf03ba0d0c01940e38246038c488885d11c20a1c07d86eb10750a1e09180e311c2003475b86eb0225041611088fd020a258414382eb07b305741078ef285d704144b08ee1050f08842514269818a0a1a082c22111fa048c071891110ba01ec006826907b217544ae811b020a042417543d991c2258c42e822111fa031440c859d122212c400684ad09de1bac4a98563022620ec2a280fb05d63d6a134c12301c6244442e800d04d22384375811315c620ea134c22111fa244442e800d11c21bac089883b01f63ad41078ebc824721740718911051a01ec2588009057e0b3c16381d512c2130c40c88e1046608ec47e8a890b2e221c2fa812304d2099c41d88a5034e017401783d88beb07240eb88bf0d0a257a091c64713ce048a261c23d11c10416488885d001a257408d81091eba3ae41098f3681c7038c03d82a1098617d408288fc8beb05742588203041a084c2cb90268987075410d84a395120a1e1ad8818820b0a2c16b88e081c7217403d82a10bbe257408284690bae258c228800d049216f47748ee11d6e0454143854301c50a1e4b187dd096212b4778828711fa08842c38750850f3b04770815d0962080c149820f028e3bcc6c486bb0b2e1ef42ce8eeb0bea05f429189a30ece130a082c0f901fa096c13b883a81c707cc47086ef14b644bc0ea83a70a8a258203dc0e3020a01ec251800d02ba083c47e822101aa238411b879d0439038e08280e312aa128c258800d0b7a1d4c11080d5046e16d410e85e3050e0af4160870b17920c3c2ff81a90186234444a82670dee03e407d8133105d1c2e0fb870a8ae3232c2b888c68eb724742b889188cb319643804753820a038c251800d01b61d3c3a987128eab0f4c1eb8ee48ea71d4c1e983d706023b923a9cee904da10fa385c8ef0ae223aa03dc10500f61c2c1e9901c8e9f15c42ba89068e2725ec2bb890280f701ec385c30120311886006870a80f7259408280e30946003403d86210e17035420e84230daf1e8c4704621844223f42b98961084620640628ee08c2f361c6d7407b80f6128c5288ee1094601ec528822111fa185c5da80e3018a03cc40c407b8c2e038c45f8dbf00f6038c54988be8c2f022c08284a314a2088447e815d04263b82082c4a3020a409a1eec39f0a310416251800d020a0f7438582211de623f483183d5060241221eec00d09460f722eec2e10dc22c821eec20301b607d4779437f82163c620fac20d02b90416251800d06fe038c082820301b63bcc06280cb103223841ad87a2820b12c42f4800d06fe038c4aa84a30b7a042c831905705c211047a983dd0186036c06a8237043a04141438911123a243c0fa862107fa1bbc3e787d30eaa1b041ef89eb02950416085905708823d4c0828a7e87bb088430b8ef286ff038c251800d06fe0f7406d871287bb12c43a785e9084a178c1bf83ad01c6128c00685bd0442030c06a8237083a08745f08301050e0f7482482dd20c60ea43a586f103ea04145a643dd92aa1b5c0a3896512f61af420087550bba0f723a7c4a3001a1d3c385c70b01b51d3e1bf80e309460884389c8fd1de610fc27788cc8c2f23f409c855f8216374482b8999071f418c1ea904886ff038c251800d0406036c77980c50196206427788e081c7128c2de885d10da0e3c110884d052a15dc1bf87cf0d46157c07187ff1512100c11480e51dbe3b3c0bd8845109608ec34c40e381c6216c1c786168abf038c42d84b10abe178a30bc4ef1095157e425855f03f90e3e071885b10da217423684a3096200342de80c314a2036c06a8849040608dc20e82990b6a178c2f48be1084a21a42b88401071e1f3c3aa83dd204e17768d783a881c721b442e84a3096200342ee80e30bd221841d1861704421c2e8f085b48c2f217400680db109a15dc856900b041a3c7a2eec86d10ba128c258800d0bc6) (ReplayFast.packedGroup 6 0x86c11a82370c422e240e480c7108a17d41cf839b10b21b643f2885505ea01e464941c9971220042fa839f0736205436c8a1710220bd45878d0c830f051c0aa8127071e0bf4180849901c601ec110843f030e090407a802d004e072406588f50fde0f4447c41c9909a21a442a853b10ce12ec1549010830f0884105828d002a08bc42688690456100418e884902d607240c3901110ce13041cd8854863b08ac15381bf0376145c0e28867097a061c154c20d216908be00a80cb12061004154822f11620a9c0df81bb0a06145c0ef88f912021fbc25e8077012508be00a8493001206bc1178265063a18fc1608ddb120212f4836431d8c5e0534298851c845f072414b822f0c8e053c1c08667222619b43d88a3d07861fbc1cf8900855308f4466428d8442082c24c80f5047a2ed414680cb11990a364268849063a05ac7c281852021051e0aa8127071e0bf424980e300f601c404582a7028e10b42af420b90f2032c4224155824e0e3c17e849300f605541a1808b054e051c2168517010e028479085a1031a28b20aac127071e01ec0aa82a7037e06ec21681dd03be3b3c76f8d911e4205f4422888300ee1f9a0aac127071e3bcc09382fd00f612c431586270b2e086c11a823717121684438815d025e3bba0a3c4b10c7e06f41458596824f0e3c17e830101c601ec258800d095a030c06d80d5054a08dc10e86270b0e049c0aa85e7028e1a642b288e509320e04425820b08020ff4146420b829e114432285ef04150a361e4895882ab0a942de85d702a909c600d843882ab115c006811b068a0e04004818f011609c41cf839b131601ac0aa8861129224a43fc8937114e0bd403b80511a45055604582a9051a21a442b885510b21f94323844f02aa1bca146c46f084e191c48c89f102122fd2138c2a9001a046c1a2838104e20e74146840112d221a448c88c7129a24f44b78109064614347b9428d8d2e022c006811b091e2184489894912ce1fe44618937051a143403b8bd11bfa28e422a87a8891f022c213885710b2219c3f288490646143403c8df684e31a5c04582a9001a046c237848f04e2109c42b885510b2219c424844f0646143463186f2884f053c213890d12660424146844f183d109e0a78427116622dc0848776891f022c4b48869118e109c4a64457868a0e041ca83970732063c22b846f88020ffc49644578d2e022c154800d023611bc4b4886908ae2532237c08b0552003408d827108de215442c88670fca212425d82f500f237a2237c457121a1fd445c894b1246042403a84bb1b35115e21388b30fd6042403b8a26884f053c14b807f2322289c21484271be109c643089491252259c24788c2828f12641c084b1095a179c4b589790d32118c32384010aca051c1ca8397031e14020a3c86b029e24fc22785ef0792256a093c07b001a036c15280d5046e08742c3862701860e3c17e849301c616f42ea85df098609c40a3811d0226049a138c46f0932124c1c0815b072e0e640c782a90d2e140422b814f0b4a09c44ac857f1299115e42d87e508ae05543824271829e169413889570afe252a2d2c925116a248c3f88457052e2f42138c14f097609c445e88b90aff115c3794271829e0a5c13889430fea115c03a91908a0321ac4bc892f129e25cc464848f897609c20a3c00d01b6035411b814710861bac476414788de0aa400680db01aa08dc06184930702051c07c8126828f12c42568563001a00240a386eb22ae044c280806f0e4a20aa0a3c147029e212a237c40107fa2562154c46f08d621620a3c6450afe123c33786710f8a212c0a382a9051a1cac2fc457f88ae116c49a44c389320f1a1c7c07b001a15bc1c780db0b4a0352204c0751b090e3e2b782210602038c1eb838f0eaa3ba2201c1df03750e3e180840901c50bf6071807b0962003426180db08061bdc17e85a70846165c1eb81cf071e1026204857e871f0f5c10988f5083a108c1c78f0f1e060c1478d438f91f612c425683d307463bfc47f83b30baa158c78941cf8962108c2cb82fd083a0e3c78f81cf1e1517f6183887c839f073c3d183b511b90f5e52f83d720060f5480545a78dee0bf400684c301b6038c03d81570c5211e41a285fd14be169c1ebc3d707b63fea2d3c70b0b4d17f603d815708f20d1400686290dee0bf426180db01c617f41bf810b0b4e0f5486845fd801a1bdc17e84c301b6038c109884d0bfa23e2109c20f04262dc22fec07b02ae18c4316818f011611e41a2800d0dee0bf426180db01c631bc10788f5116217f417a807f0812379a37bc403001a130c06d80e300f6108418081570c5211e4318862d068a063c04586f7109a23e4458807f0f6e17f43a9840907b6379a3a9c10b1bf11bde37b80cb10b231bc1068211173a1c2e1ea90028def297c5b98ef28bfb055c47c884d0c6218b40c788b1011601fc0978d8e8807038c261843f001a036c03d84b1080607542fe862902ae16ac2c5841f0d760f9c0c685a1110917f60ea843f001a036c8ae82fd14be1aec0c685a10bfa21f45758cb28d77002458045fd831a168443c880110fa2e2c1078981060e3c2a201c0e3098610fc00680db0962165c2fe8403031a21e444685751de5100e0ae84b10986165c071843f001a036c77980150bfa130c071843f001a036c03d86f706022dc4107884d1016))) (q (q (ReplayFast.packedGroup 6 0xcc04288db11d20a3428688710c7f11942cc45ad8356013c27b84b10bc216b42f145ef805a12c423b8af0847f130c2f7804f035613dc30180090bb218fc019815706ba08fc4cb82cf01ed08fe258800d0bce044c11f463f8482078c0c545d98356013c27b84b103ca0e644cb85d88bdf013c0d584f70986180c25880090bde00c401a8399133a17662ec81568bdf013c0d584f70c0613c401684b1001a047c2f781d50b7216242c282ff01a649242f04603805a12c41ca825f15e2055a2f7c18d10ea169c33844c3805a104420b84130a96079c222c18d0dcd079e00486bb00620b1c390404f809e262c0f389970e7212c42f385d9068200340898444809f06ac01683cf095a13e4270812b05061d140d38085059e078c23f804f092211ec28e86b70ec20c0c0938135851a216426187f4824f38346f190951bf9013e0d584ad09f20a0c3a2802d009e055c20b8413026e180a027c1ab09c212b427c8283034e11fc0f182cf058204ac3a28085024e093c09a804f10ea1d8c13444c380ea22e2134c2691919013e24c8085001200cc18983410a3a16ec02788450fce220c43d882900ee03ec513404f8a3a0d04042802d0bde175431f8591030e23a44728769009e03f614685b11171013e28e834101fa130c0278d2481fb143451380fd10591da628e80850ecd17be28e80850d6e236c1468d7b144e38346fb8de3158234a2093c3810356138425684f90506069c23f81e3059e07140958745010a16f43aa85ef0d6e049c3b3c8db051a38143b2c1c91b711d8e14688da824f1adc42287e7110621c44488881111611d4245807f024e1f423b0c085001200cc2dd8117177a11942cc85b1115d16661348c96822f0024019859908ca045c7e74599810a21143f38871145a16623aac00d0bae175408d475383561d1427c4685841a1a123a7c54b1cc91d161418720891f12c42ca851f05fe1adc247472b8a9639ca392c4450bc1123e0c6848f112221e44468a2d0ae641b2389c58507ed1c2e17f81228e0b12c4256856303f91bde1cb83408de7075460846e782c621d2352c02d095a17fc005857d09f6104435246d9841a083c3dd467188ca33c2301c009006212b40c6802d09f2138427e8603034e11fc43a81630a9628c41aa4631839a07643f5462d914222a428488ac8a97152c417462b8b0a18fa314c0510f3e0e3a033c0090732019c1b544a388220f84251462183fa201a2fcc8f91162144c48345ef8bde146a2fac1e503b602222f7c4b11316079c0ce85e2811b083404645b3836e48522d8c1b102b9152e2a588068b4f1b643f38b6110011696469801d100d0bf6475887505fa234a2bfc4b1095a17fc2b240c986020f5c10980c90abf167c78a450b885a2202280c593044113ce47088cd04260f5a073c11701ce3e0c0bf8fce849b12c412681e30bc60a0c0a643d1857a2e3a029c3d100a6227a270c4ad1b75013e41c87f5009e24ca261c94d097a252a260c9311256142c45a446f88de1c4c4b044a988ca41a2247c117148a3f3a237c74f12ca15cc47e446588ca25bc25f892c88cb12f4260892a86df1b64073845706de3374686817d1999115e68885b119bd039e66980e719c5114603581368873007417e442d9116137c437442781b229ba029c3d100a620aa204cdf51bc20d2c69343d1881201341e844098fc6014441b440588ca026c46b86830646113c60643fd860e05ec7fe43d180a61fca0b6c4e102d90e3e6a68d4102f63212029c6e700a61fa21bccd5506de35ba1a6c1e913190c7604d81d90396231218bc4b109510bf62608cf085d7011c12842a980a2137c128426580120992148c883062221f2132c241006206320b6c8a909b622aa0a0c4030a3904be0ee851c824f19b439f878f012e0df41a684f281c7261c22791e8818f02241cf851c814706dc0518088811b42641ea90ac805b038c1c78127018e00b41108ef306b610fa03dc1dd03120e440dd402d818e075409382fd0602038c03d862b0c4e161c016814102da063c045812f10b222e44a58649039a023420487f4811b23e445c8291029e02340f48b11031205341ff8015004e099440a8bd304522ffa097c18f011604bc26b828d851a212403c87e4825f362c6c18d8f05ea0dbc0978d8d116a0e541a0428d80fe01dc3f5416d824e031c17e80e3060201ec3138587005a18ac0a0816d06b62e220b6cbcf02da0e742d0887d06f2220a0b6c16d06860e540df834105520bac18b828d002e2e143fa850d0ff50a366578cb7051a32e218bc78b080a360a175cedd1d9a05ec65f42a9837e21143f3888b110621c428680771b1d05b62d988010fce21f400c8cbd02da32da0a0c397073e0e6c0c7834102822f3c105822f0db232bc65b8cb9197e0a361b78a6a845f0464400420b83aa14ea0a0c1d5020b14ec0aa402d80f6031c2c386270c56075409382fd0602038c21f8bcf002a04141758141005a009c29d820b109221543f2886710b2143417a80791bd5082e06588b1120223d43f78075062e1a0c39d88f90a1a0c420a0c2eb002a0e041058155030e032c4588901045e23d41ff84bf11f21d143c68140845f0e741ca87ef11f20d0403a850d01261edc0e4c17d1b55061e4268a5710910556004839f028f0e6c01940c7824e0bf418080e300f612c40aa8147030e18ac3138597037e) (ReplayFast.packedGroup 6 0x192042c02d009e096c15f82c114b6104c04583cf026601941a3839504be0f341a28085026a02c4014872a810b367451c8df7020237f2032c08b001201bc8b68061826a014c694404f805a0f3c258800d009e01940f2806100ba02141818413073a055c23b847b0bde17a408a898b050609d412d84e10a320afc14f915701161adc05880290792152c7518e91212a3ac205cc84d11f201fc4584085809e01940f2802d001202e40538151010a1aec01a82c7047606a40d0857f14b906860068085001202e401a86bb046a034c03281e5058e06a411d804f00ba018425680a702a200b41e784b10ad2152c46684a1034a16540d086270be213e20d0c4b1001202e404280350d7608d4027806500ba12b40538151005a0f3c00680d30476152c0d08157119a15a425081a50b2a0f840f282c7035202745da898b069e17543aa849b14ea0dec09686851cba384c72d8a151c59069615a8e891d06391470b86d31cad0686258800d08f60bfc2ca8a34810b013c032805d00c202e40538151013a00b420b899302ae11ec2f780851316147435b811f20d1054601681d5082a2c1435d815707d64502096cc6f019e22e205cc18d009e01940968085013e0184256805d03ca00b425984b1017217c44c182bd057e0f4414f82a70c8613542ff85e90de6455c23b8337023e055c17e84170a9616945ec81a08173013c032812d010a027c030805d005a087c414887d1102054428c847b02ae104420a8417110a047c40080b905ce3a3a0a8c04f00ca0174096821f10520544042809f00c2079401684b3096212b44c585390a2e13540d285e1066e068210fc065010a06e4027809f00ba079401684b1043e262c29c85170bde068c2f0815703aa0cdc20b87050a96058a10fc04f00ca027c02e8061005a146423d81570822105c0b1854b03fa13841114085810a06fa096c04f00ca00b41e7808b063604b40c682ff0a3a072c45a88c510e2119c25f868907fa33c20e5c5b101ce0726441807f108904b60f28195063602c41af82ff0a3a04b40c388b511721edc0c688710b3205fc30f418785fe32340b28dc3060e37020b2c92b0a1a248a096cc9b1b5636e46f18deb02f605945c691cc824f169c03ac13519190196016807500c9047e2328a2c810b12c40c9812d0c8501d62098009082e00c40c685a700d333a417f868c80cb01a4141898b009e011c01684b1001a16f403281e3031a062c11a81a9002a0afc0ea8241047613542ff84f701a6021c0c9813500ea165423d85d70baa055c1c088e90fda2394318825111b614342028849021222ca03ac51d079e01d490586b680eb38146d58db91c1a363c3698e0e80cb01a4141898b009e047c0e58065057e0f442ff91570012021c07e81bf0066087c35b876680cb072c08f80690506013c01684b1001a002407e8033043e01d4032825f022a48aa03ac1cb130601a44c5811f009e0a0c07e8009006600bc10f86b706060214023802d079e12c42568341030e055c23084770bd2093c07c80d100ea28ac1f4826d078e1e442b488db051a049a03ac0fd002a093413486830d72072445c885900ea1ba20e4c085051a1edc0e48e04849b02143f5824d0fe909a618e83890726252a0c3c009009e260c034898b050600cc10f8047005a16f40c3424d8fde05ac14687b6830f0024019831309260e0435b8303005e005435883ef01a2030c2b78187049a1a0c18e869d0fd509363e486b90916241c4a8828d056d087e016800908f61d540ab83950c81072e034898b0396021c0c9851c839701a4096c98b0c5e146208fc0690506262c02780470fce222c09681db035213542ff811f0a0609440388bb522ae21d2096c88b0726076442285bd10e201d404b86830f921ae409685d70baa21ec444846902121ba2096cbbd0916224208fc06913162114027804709aa047c4388121810e06fa08fc88b0fce01d42d6825080d3013c02380090b7a17bc0ab811f072e29b41cd8069010e0a040d484d50a5a06fc090812d057e09942618ddb01fa174c4478881111a21f444181cb0c8a102c36841cb908a1f9c438888f110221ec0e5807504d60e32096c11f0012013c2f78157072e01a41408a6d035214b4375818b1bb621d407ec087037e039c07e8268824317bc0ab804f072e002453681a90a5a0d0401684b103aa04842dd8585043e30fc2f0411f8bde013c023802d096200242de811f07a209ec0328603010e064c28e82d503aa18ac2f1824d0d6e093c01980f901ce16ec44788290a8604b216ac51d022e078c132818a84f7013c2f7811f07a200b40048069050206a416781e303b609ec261862b0dd60b52261c4b10bc21a6c2f142d590ea02143b188e911ae23b447584db097a380a13dc04f0bde047c0048069050206a40ed851c847f08541fb411f895a0b5427c404f896206ac02784f109ee047c11f80870a3a190c0c9423f83ca1c842ec873904f6130a08fc04f035613dc301802d001208fc2f3811f13d217622f3c671047f06ac02784f7096226748ad823f0bcd19c604381bf009e06ac27b860309e200b4258811703aa10542dd85b9001616142ac823f0bc1180e01684130c05045e08b863f801200cc04280fd0c7e21c444585ad8a1a220a11fc02d0356013c27b85ef047e16b439c82c10c560a0439081db03c613c412f81170012)) (q (ReplayFast.packedGroup 6 0x6740ea8235049904be10a81d1009a0b1c111812e844b053c0a987fe842b00340168417009a085431381d10c5e186406984910be50856016849109620034080821503a21864160822484eb23b42a288ea825f055c097818a84df07548f342698a3e013212fc15704b2095c28f425987ba021a12bc29f066508e611183bf0365089611a818a842b00b420a81d1009a1c3412683f90a3d080605581d102ae080412b412f8a6204ba0fcc619001a062c12080d303f20bfc1fb41d183fa07420fcc4130342055c043839b145d038e071885712821a1c24541d1809a140c01685bd03a2104c0fc849308c211dc23d85ef0156088c10f851f0c1e0a7c0f084ed029a096c0dd823901f201c446b80e3842a038c0a486bf0d821cfc3e9862312a2261c4b6421590b22184227898706461d6439e40e3829e0abc14d829312a225ec4b689070706038c11b840f104107e601681d108260134281804f02ae06841ca839b109622543f688e911b6235c03b82a883a3013401681f903a20b2410a82590a5e183c2f7822484b308540fc804d005a087c112c1570822105c0d2421f88f6146210ac1d1059e0b040fc804d001a124c24c8251042a08920e8c04d005a074420b821f057a0b1c111815701ee0946004803302aa091e0508140843f00b40e88417009a091c0a6862f04a2087c0ab4251809a18bc1df8256848f07e40e88247009a00b420b82ff0b7a0afc0ea80e9049a09441f74257809a12c42f1860f0a5a1462128c0c305fe140c23d851f0792048c0dd8879108a22344488071052a15cc21b4247809a00b420b82ff048e07541fa824d8962278a0d9c02d001a11dc0d94247809a00b4112814d08f6087e1df80aa83a30bfc0e881f9043e05340168223001a034c1128415001200d425183f4844b013401684b105fe0fdc3138c1a844717bc13c80aa843f075412341d1805a2974026862f057e07e42588c1b057a00340fc80d3005a07440998259015617ca0fcc02d14ba002401680d1006a0dcc385887483a3002401a854b0dcd070646d8513115d06ce40780aa809b01340d9802d14ba269a0dac475029506ce01684b108fe08cc28282d703f2164413f85e2834b0034069884b119a237440380c507cd065e2d88d2082d707740c482bf03790136027802d09620034256804d037e063c04382bd053e0a9c32180ab0c1e014c080815680a70e7c2f5404d809e022c02980f9034a05ac0cb8893109222e445887eb052611cc1c481d102921afc3368097009a20b410f81b5115d065e0b581a500a62fc407c808b009e16f40678da10382095c11181b311b6212c46688950fda053c1498473038e0e2437486bf0d7219b404b819702ba2eec1028700844709240458da1019e28e400680d304a1070604580cf01f200340898223038206d406981f51b09070646888db1096070444a41b584fa06ca0b5c1a500a62fc407c808b009e00b42de81b5015609346d081a105fe088c0ae8a3902d60dec2b04223909a226c47c88f3038311cc13386fa836b022c0298bf1034a28e407c800d0492095c0e0822503aa06d40d980d31b42088c067825184a21f6432d42518116033c6c28a39041a36cc16f85e48447022c10fc00d01a621244588805018a36120dac04f115e236c42588cd112a23ac0a7829308e6071c32386e90d7e1ae4372870104de23b40da85d70a2623ba0e0c1a500a6022c52d819d03d207b445788e911b62334302887480a7087c0298135073e07b429b4053811636fc029808b1b9a088c0e08849115e364c07d916b1059070612781c10a220cba127c2e11b8d07060ae8da10cb61dcc0b581c084471f6c459890d0a2217946d0421f80a6022c02781a5043e097c1288dcd0446093c45c88f902ba236c0b5823b1105097e0458dbe84a3014c0d2821f0116013c6e68223049e21646c988db01f607e413e8838849f1a5c127886712de22a448088c5029e11cc149822b04ce071c15d815d0d8208340a5424f8a1a09360fe88ae8447245c459850d1219087e045802d03aa2ebc0f2c6b71b9906960fe80648343104c1ce8156815700b425884770cc101862d8906880a7022c027802d0012018405581a1034a1adc150862b04b60b24163827304ee01bc029916d0316047c0328dc880a70024037808b00a506960458009148201bc2e88053826a014c69041a180c200b4249847b0bde1adc13c842a8157018401680ab08f617bc35b827909da183a055c0610156022c01684b1001a06840ab8411082a105c20980d305fe0d9409681a50bf2165410f825b057e296c09981e4843f09cc13b81e58a960ad20d2c4ad009e0a842eb825b09f60b2429b41a187320e541cb86b7054218ac12d82010c7d02ae01684b1001a0d041a2843b0bbe040435b839707810186045802d0962003403080ab068a10ec2ef810107820e640a8c1351b99040620a84170b2a034c2f940ab80c2022c0168dcd026a0e6405585ef02ae0d9c208841700be1054382872a8157022c6e6827904b60afc52d8065915e236c03f884a80c30194045804f001212b405581010c1e13f4520806f0ba20182080c08b00ca0d04055825b054212c42f787248157013c016800d00120b24163827304ee01bc6ae8053015e1744055849914620214069802710ea16ec2544085a2821caa032c04f010a0b2413c82770c06) (q (ReplayFast.packedGroup 6 0xdc44994051809a013c02a857d006e019c038802d02ae02ac0ce8051026a07b429a4055806e00b41cb83c102ae0d1404085ee806f019c038803700560134027802d0b7a01540ab847708f617bc10f8345032206fc4388893109222e446281350d6e232c5cc838709161f443c7874d0a4e14a445a84df097a22dc07388c70dea00a40ea8b050b1202441878b95010901560168493012e000c0718055062644a202ac0e30926025c001806700e201545da85190c5e0874016800d06320cf41f940e38926025c001806700e201545da85190c5e0874015802d001a0bfc128823e81a313342e64067805a038c033809708f602ac068808b053e063a068c1bf03c9025e01b802b009a013c016800902ae1a9404b8395073200cc04380fd037e21c204bc0970116021c1a182ff031e028404f82a701a221bc31680e681a30d040688883129624cc26f81978b8e0e3a068c0d1110224ec4a0850901cd03465d280d1085a137c3cf892b06ae1a22068c5c706f1025e1a081bf112622e445b88c509be080417f831303420342033c0e3006e00ac026804f00ce055c352839f02aa0e5c0438341037e0342033c0e3006e0134016849308c211dc23d85ef0156088c1a28191178214d4424808b1172232c16081c503da0a6c12d87eb01f20e240a486bf0cda025c023836900cd038e026802d01c6065c1cb8157078211ec055823900a20d140c8829f0dea0784353419781c60d1c015802d079e087c001851902ae18bc1ca839905fe094404381b3023e325c6f484831bbd038e0168197010e038c10f800303420ba20d9c1d51609038e0cb808b0372021c2d98503005a16f41cf851702ae118423b80ab0446096c0a680f903aa038a0cbc02d032e055c055821f00a2067614f8734832f0134027857d068200240ce85190a3a18bc2018196833b0d04004839f032f01ac03340d1801201ac4388893116e18a43f54037809a013c0168009035e00dc04580d100a214740ab86a5073e0e5c035834100cd03460d7808b006e00b4068815708ee11ec1a2819703ca00b423d804d08ee064411180090a6a0b0453681370365065e026819106c905160fb8568825f047c6e440d1835e022c01b8da100560134027800909261a940688397072a0e6417f803301fa21bc441888b00b6289428682cd1a510346004834100ce01ac053839d073e061c6e640679b4237146e589c11a4100de0d7802d006e01440ab80558a3a0e7c09a405188f6147a01bc02b02ba019c2d881c902fa41a2015c04d009e00b41e7812f01a206bc01b849308ee11ec04583450322015470086b71b9a04d40f480b100560bfc8299071208a0dc44a588a109be153a01bc0d1035e04bc01683cf011600dc0288345084a11040a28dcd0a0e093c6e38a8b07550516067802d079e16c47a8905f007e1292033c5b11f29016e0cd8dca80a300dc06881af02ae022c026804f0d4a04bc016800900b60c0c0d08395026a01ac6d08067032e14344508b1100a224ca033ce0b1bee27046ae405b806e03440d781570116013402786a5025e0bfc02d80670402137c51281af026a01fc1cc885680cf013c026812f01a2055c352803700b606bc03381350b620e6449984df20e1019e027804d025e03440ab86a5006e016c0d7808b00ce0e6449984df1b95019e068815710b20a5c17f802d009a013c3528037039a14841c083a10fea019c1b58047012e1a0c35c83f1018609940a2818b01f2176a02dc2ff035e022c423889d114201fc2868df71c1637ac02d83990fd2378c039c307060a024a02dc89f0692378a01bc0d1035e055c045804d009e1a940978175001200dc0ce81d100b60e7c17f813500d63684039889f08121acc0cb89c11b8901ce1bd8a2510b224cc3fa80730d6507460d7808b10ce252c03f8a2505fe0c4c0c6419d835e022c1cb8395073207e44a54037809a055c068802d096212b41a08397072a0e64433894b05fe0fbc1f8856f018600dc13289770316161421340d1805a06740e883450876055c06886f71189034645c8157109200241a0839507320bfc3f5813507e2030c0c680150062156c068868311621ae415b41d1833a21240278893025e013401685bd03a2124c230847708f622e40c888cb0536380446286b703a60e1c31187d10cda1e3c10a865109be22da10ac18d002a088c2f78493009a0da4023809b0fd607a402f818b057e06ca0e8c04f033a224c097804d02ae1a9404581d1073a0e641cf88b7118a22e417f84df0403289410090e106ea433a100c37706e243a20e8c08b109207441ca88b903f304d417f8a2483a31fac3eb889302ea002403588b700a23574039c0510f3e349c6a68073151a2a720cec12f037e07740b581bd053e02ac1c88156825f04bc026802d033a055c23b819118a1067628c851f04b22ed429d412f805a003423d862f0c4e0bec0ab812f03ba06ec03d834305fe09045ba412f805a11ec0ab851d07360e7c132853a809b01340e8812f03f206740f5851c83f309a4097c21503a201340ee812f033a080411c825e833b08540e8804d005a11ec317862703f104be0e881dd042a0134016812f026609340ce847b0c5e07e20cec02d03a207740978133049a09bc07c8215009a140c2de820104be2e440ce825708c217bc10f80710c1e13b4071424d842a074402686270402) (ReplayFast.packedGroup 6 0x3d2c7aa8eb71e92364c217820d1292218447f807f05162482194c329005629a41808345088e1244249831486d311bc7794329805629a40068345088e035423c81c509620ca41b4836d0a3206fc35b8dcd02ba0dcc2cd80b906d6083c7914373846a1aea1b6c34100120da401883450056111c249832903d202bc1b0847909110dae544820d087e275a1b4c18d065300ac534800d068a111c06a84790922124c1a084b1001200d41b4831b0652481c167828b0b3616e424743698b4e002401a802b14d200341a280d50602109434681c5005626a46818cdb196a459c68243598b4e321a161c2c311f107160158373038a06bc1ac80cf1572147a1acc1c5069f06bc04541c580560dcc533834f06020db41a086ff038a00ac0ff890d12220c0448482f520310d3e0158373157200ac0ff81c5122212c42c9875b204d0716258838d071e0e4c0e2859314a208842379026838b0dec248849306020d640e28315000e0c0401581ff06d200ac18f82130b820dac4b1421392ca0bd449841c586da0d041808359005612c42568519037e063c04382bd05461c3c2df859b038a13ec1a782130b8225dc26e88ac8427003406d8963120a210c43583d7042603ec7ae41c583aa003418781c50b1a1d3a1c9c38d06b2232c1c985c111920c3c4574393871e22fc1c684b10b2615c4813438f86e600ac533438d86e60e260158ab8870722dc45e82e711690dee015844706e50de645c88bf05ea22d21b9c34506db0b6c80b835912e23d0c6d289dd0ef90dae01581ff123624bc17a831e86d324344a885c1129d0d7e28f812c86b300ac814434fa0421aac7a7433d85b626d20dec29f03790b862c98b4f0b350b6e17082db205d0cee150863c8667094c0f9432f9b8a06c47ec432d873e0222031c06301b506a60d48a0d03550ca61cc8a02863f0c7c80c4323872a0c5218fc6131e8d0c760be812886170d741e08344804b4604045808703be009217ec4cd14990aee3978e54830b154c22c82bb030a3fca17dc19b1aad0ba682e84cb20c90ad639391a505690b7e31d8a7a85ab0ed416842bb82f6116215ac17f0989016e690805b1b410a5e17f830107d2056a135c3d30f6906066a781811aa1093616f824c8303060462e8d5a830701041b882008303356469e826b02fa06045f58d2e83031d040c18d591a7a09ac0be8d471a96060453b426b856a356469e82970616059c364911103e61dec365871705b60bc42a4826b0ac2171422d85fb0f861cdc1ac832d0cc50ad61de83b31a6d0a5e0b386cb0e2e2c5c5c38d368307356418281810d1e2c5c69b41819a7a356438c86cd0de2059c0b4818103e607c40be818304ce0a240cf86dd17562ea43814075876e01d2146c3d316dd09ee015915884df0e8c19c425f904e059a12dc01301fd093e20b83c082070a7c081422790e621c400841d388e6052202cc801136e0164008413d873202b2010c6730041015e26989b48097093c146825f052e0b84113804b00ae3eac09e82b51786098401f82d480af0a5c165826f04f604f415a82e1044e096c02082611f6e074c02b8c6684df0b2c09e82b5052e0b84113825b008209845fe80f90b9e2f9212dc13d056a089c12d817d1786059c78086cb016a198c01f8f6084c305f42a8413d84be0a5c130813d057609bc266824f02fa0aec16f856084df04f415d822705d2093c0be82fd096e0bec13780b51b2a0f9c13d87b31046059c16e8f0d1e161b3421284c709d23c1a137c2270cba093c0be8ebb04de083c3618f6685fb093c1138f65097202d42a18d9505f72f0c14642e9849e04f40be82bb0862089c13d8c1505bb2c3426c42d5844e012c77f80b51ebd0aee1308999044e40b215ac2271b810abe0218a4c852f089c817428d844e405a13dc2271ccd09be35481f084d3083c5f4426585be13343be4261844e012c815425f844e3f5212dc2cb1f59095e4a286911b4d093e1139030849b0104331416182c2370211fc3ad0016267a11cc02b05c60332118c03f1b8d088e20c833a843f142431242158736001a100c2dd063d0256114809483f30b7c2a341ed853610da0e9c3b70a81074626987de839b124c91941b5853606d20e4c4ab065102061cb8080838b106c5f041b3801e12720c8c41902b504be29e8a6e81c70b7c41240d185ba20c2055c59708f61652048c0b501a902160d581e3240101d6170856c80cf10540ab405580fa40b2028c2a301a5013e02f836c809b08a41188902806f08cc10e402d8d120ff4233402b809a12c4016802b082a12b420885630c0215a424884130012105c028804f00e200dc02a82610636019c28e81ca80cf231c40288b5087221c202ac02d0056013420a84ad096210442b485630c02014411d84d6806f00b4015804d082a12b425884110ad2158c300804f00e200da027c02d009e00ac02684910d4a105425684b1082215a42b1860100a2104c24c841700120154130823b0d7501560c68055011606bc623811f1f2205743578cf080ab063418d812e80a3104c0048417010e00c40c685a700ea00de5da81f680570134027802d079e00240158067006e01541a0857d00a20e7c0aa839b00d60bfc0488ba5010a025c2e38d55071e0dc444140979266215c03b87f2810b2e941a08085033603447c64091908e228403b87e8810b0d045d2879f1aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x201c3f680190369084e4438819003a249a0ffc5a7001200d465841fb829e166a0fac3491a3105b625684fd02da15e20ebca73101506d65c581b519b10716221811a8383169c67841b597162c9c657414f829211320a5c293018a2b7c5e9414980560afc163825c81970b1c10d4021819600840ae817d042606bc3678b1881ab222c44885091105008601081c500563d34129906e819700840e2802b05623c9a04ac1c111dd0086010808b005607fc04a81b5121a0524488846b03ea18cc25880d50c6a1e5c4798503004201c400680090e3e0a4c065814b0d7e1cfc1888909083e0d0c0ab4149805607fc04a81b5121a145c48b83870c9207d431980d511e615bc281802100e200340048585123208ac38f8087029e11cc14981a1121207ec20587a50f5e1cec35c866f06fa052419084290892244a0dac02b03fe247406a81f511e60a542b780950a06008403881c5001a002438f8475229224343e986c102ba083415b40d583ea15bc04a8503004201c401581ff001a002412c82ad03ae246406a864f123a1c7c1168475116645240dc81b483af07d401581ff0b0e0dac48e40d583ea0254258859d0b2618d412c8021005607fc06a821b011608d428b887b03ae245a06ac02b03fe24340fa8095096216742c98633122210042b78503004201c400680c30536242406a83430842055a14dc46b05ea0c443ab83de84b300ac0ff81f5053624742c389190c9e24442008021012a18d400682590436035404581f50ade02542818021005607fc28b890d010e245c1a6838710f60f0c25e893884b300ac0ff8258853707d42b780950a060084038802b03fe0034004822d116606e438f8475053645240dac7d30d8206d4061825904350dae04a8021005607fc11688b3037207d42b7850300e2003400481d50b12086c48880c308da1c7c14d8c70845b184404a8229835e147a0fac1c5005607fc00680090e3e07d448e8213045a0a9c23d8479060224441278a51068a23cc1eb80cb041e0dfa0fac021011600ac0ff81f5045223cc151821d04b308cc4684229801a00ac0ff80090e3e0a6c23a8611012a140c0108071038a08442bb8573036a244448c86c1082a1f4c12c815708ee0d141b941f5801a00ac0ff80090e3e0a6c23a80950a06008403881c522921f4c36081b5018608840fa88f2812b00840e2802b03fe003404a822906d605ac47980db07b10dae04a802109620dac1b6859b0c6e063c045436d82d600821b5c095004212c4194816b0b350ca601589fb01150c7e20e87a2849f00348f18220845300ac0ff8021038a057410688f302d7093c0454095805607fc04a847b123a08a4459818f0582124c486816b0a1214dc48b416b805607fc11488b3012a063c15188f308f6247400680090e3e0a6c23b8913068a11840108071038a0dcc32f87d3041a1b040da4095805607fc11488b3004227ec48e809502ae243418f839f0142245c0b5850901ce21ea18fc0870041025601581ff0012003420b8743045222cc4fd891d063e23cc14a8095096210542ca85f2863f00ac0ff82291166093e151818e845306bc109c08b0041042e0859056812b030c0e2802b03fe0fec1f183e5082a104c22389191212244c2b980950452084c7b390c90866430a114cf6f21c610cc86b421384520c1c18286d8812b02547fb83072005081e1a0839901110426544843f1031008601082130056112c1274021865200ac010831f042607140848d9306e23d22084c02b04a641641b88dd280430084109830107d20daa010c2db04260ca408480dd038a00ac1bc836d0562094c0ae90591ba60ec41b8861305fe081c18181570626050c0108afa86db0de4109832900563d2c1b68d931e920ec41b8831f155e0c021bcc02b04261124127c36d1291084e1a283a304260d1419481c5005611e423b8301063e0ef41a8851f11720e3c2d883931ba5084e1a28329021200ac1c4824f07460c042488479063e0ef41a8851f071e0c54109851306f10ef60e284b1001a166c06d83bd077e07d447e43bf87aa0f6c8314389868a00ac249844686530ca41a283a3005607fc4868329068a0e24459800d001211e428f86c50e921c7a1d1c02b088d0e261948345068204240df83890a320e8c1cb824e874700ac0ff8911001a002438f81c509620d44479859b01b6032c1ec4329805607fc48684b1001a002438f832908920e8c1808479122224741df835111e6166c06d80cb0aee160a1dfc3290056112423c800d03fe00241df871e86f70cbc6fb4373805607fc48981c52292083c1984329805607fc1b94109805607fc006800906f604241e483c106521c7a1e0c00d037e01443af432986f60f2419483c10a3e0e3a1e4c02b001a035432780d287830714015815d079a094c82c8dd317360f22084c37b06520714015800d01aa034c1d1864f06a2147c1e0838f0212094c1e6cf491b2616c41e4410982ba00ac7aa8b9b0212230a1e4c37511710d460df8525176a0d4428c43c1805607fc1dfc90d1166147c3628748877b07140158eb704a63bd21d1c02b0c290e4e1298d92871f07140158f5104a641e21c6c28b02490dee194836b8056112c0ff836b06e7244c1b6c02b06da20d47aa436d886a00ac485436b8056112c0e2836b04a641648328ef51ba610c409c886086d70574015844b038a) (ReplayFast.packedGroup 6 0x754027821b02120034089802b031e022c06f8157083e110c1a086bb031a07fc02f813c81bf013c05c8067004202440ea821b021200340898007096212b4248810708f2166c2db837f01be1bac2b540df8042024405c81d5043612c42cd830102b9013e01080b900ce024400681130602075425882bd0582037c04581b905460a9c2cd8109009e124408385b706fe052c0aec55909e5052e05c81d5000e12c425681f70ad5013e043805d000e00ac2568443068230e402740df8582008405c806701220314015800901be11e415282a702ae042420f81450c7214741059207006a04d41ac41458b563bc206fc2c1004202e4033809101be0a8c0df81370a31019e23b8066826f02e410581d5096200242cd810922ba481c01a85a70369037e15e80b903aa037c0fb806481bf147c1608dcd0a3e14dc35b40c58172150c27a85430189032e269842f0d590176140805d0e4102e6010802b0962003405c81150236125c0a482770dd60974150829d0b2a034c065810b0be60ab2065c08b119a019415840b9800e12c425680b9066e032a05cc0210122037c05c81d30962165c010802b001a0acc23c81130f2e0af409b40b9804212c400680b881bf001c0a5802101220c04258800d001212b40a2814f04420a2c08985930ea204c4152822303fa18840a68235006a08942d0816301be0574663859f1a1a2f0c572422583fa21d20a2c007029600840488301096200340848597044a044c0a482b3028a11bc0ab8f1508321a642cf422589620424003814b00420244180802b0262074c23c82230f2e0afc0fb859f1dc9087e180855e83a712c42cb8109004202441b4414b895a12c4065c563018b07f44d340b9829e08840898593026e0a9406540ad815a48c404540af8042003408940ab9c22412a026c88510fa0b9c44040078156001c026826d004200ac00680af0226110c015828522ea2ac409b404d88f202ba00ecf152006083484c4007815609b40038021005612c400684ad02260a1430582c302ae0c3c1aa8569003a08cc10e83e504350076015800d004209b408982850c160c3c20b841307f6150c8ba80d3043e013406280b9003a25342b98950803b0074038807f045a06ec50981be817321a42b9886c803b0a2405c802101f2074c4fc801c818b24642b9891c817324b42b98930803b0bfc01080f90172207c0a58015003a063444640b9804203e42b9822b0b522084062814b06123b92026c22500560034010826d02260a14305854322ea03e447c880b120623cc483884d11f623d4238804d0c8e0e1405c879b0d7a1ae433586790b52115425d83668173213447c807100ee02e420187ee843f003406984b10b2a00ac010826d02260a1430582250a8645d40ae829511f2202c48188f3120e23ec47a84710c8e13ac14783850f4a1ebc33787c908aa087c1b3c8f709da240214ac295204d0c3e258800d0b26093c06d846f04320ab2161c0ab015e001c25884770b26093c237810a84db00ac4e340af804200ac006811502360a1412e40ab800e09b40578157042202aa158c9e10c2d051601084b10122164c11081448423008400684790542046a055c2c1057e0af401084b1001a02ac14e811b08ee024428040ab804212c40068b950156051423b811b020607dc045851f021608b406788cd041e084404a8edc845b232c46385731161042e083810a828b12c40558b95020e042411640af84da00ac15e860d000e0084258800d0922051487984190822423c04880af1562110c08d829d0542162c084846f0abd02be1368021028a104404882bd05820afc00384b1001a04dc0898103053a0a84045858b021211bc05781351b21051601582bd0c160afc00384b1095a0512136c02b057a182c0038219078e00ac15e860b096212b43494219896212b420e869283df0084015800d0431001e00381ef0561086612e821d023611dc06d41ef800e107c0ab8a2b0629072e09a81e48033107c0ab82b114561602003c02b070618341c3855503aa008400684ad0032108c0ab826d000e2e840e58175031a009c0c580870582078c0ee825d09fa0d1c09a811b08f21adc6bd8dab1bc614ac6fe41cb8846055c5d08107001212b417f821906ce07bc09584fd0bea1c84019836b0396061c1b6421983aa0034004835b0c960fac01980a501b608640a6426d84da00620f7c4ad034e2e4a083c107004106d617f81b5058632da00cc1ef061e00341c18389026e00ac30681d50b722c14003855d071e088400c41ef870e15541c18389026e0bfc015860d03aa16ac0ab86bb031a001c5d0838f010e06fc0f7864d03460dac31b81cb01fa03541b641ef9742063417f81bf03de053431b80fd026a03541b68870871f12b402f805d09f90e2618783870aaa07542a586bb08890e0e010800d07050e1e010802b001a182c1c1c28504f309e4089437d990a34241a58d12805b146c186830721b600b45de43798a3621f426080e686e72fe404d436d82c2039c1888c9b061a21f21b5c009001a22d411383830d1109d613a88dc8623039c68d90c70bfa436a15bc2c105920972139c02b04e60972143c28702b9023604683d6856307548ae42ad82123bca14ac20d1de50a4e110835b0b2509662588423083a164c110846f039e1b5a129c237043508b6237837e8033002401888cd11a6)) (q (ReplayFast.packedGroup 6 0x2140c584d5058e069c47487ed008e07641b9852680c70afc160818a8053007428c401790061fa400b886e803b0f2400cc00100120064074801d072a0e5c1cc80330052146428e82a700f500a6000801d0732021c24c8297072e0e540618493037e04d401482cd06ba06ac02d88a1108e224c44e88a90c1228840b04029800200741cc8087037e04d41cb8062803b0064074801d068200040138343005201840df813500c707940008493004200ac006833b03890186010802b001a002428c851d0a4a0a9c12e819308a2044a013c34100020e84050802700be146428e82a704a1017e027816100be252c4918883097e01846e4405f809e0bfc026805f10fa2114182807f1b85017e17f805f10aa059403f876480bf0c1425f8dc300fe219a027c1bf05fe22e446288b510e212fc026c13f009a439c1b890da809b0ddc1ba90cc803b04140004019803a0062016c08705fe03f41b5804d02c10076000839700c9006600e804f037e00040328399026a126414b83950032124c010800d005a046c03182cd061606ac02d8893113a1fa445481871b8601cc0b0402d837e0004249802b00be0cec15c86b706f2326c0168de280cb000424c8021001a0d04031811b029203da031c001092600ac221404f800200840458087031e02e404f82bd035900760008493004200ac006851d009e021c1cc834108860072027c51d000212645da80f68033000424c800d00c5001e09a8087060203f457c8dc280030034027800101b600040278301003212c41ad859700ce01940ab841d000e1e8c2794065892235e40324067809e12c4000801906b6165c23780070216055a003c04f0962000400c835b0b2e001c20e842104321e8c13a821f119a405410690b680cb0084015800d042211e48b84001809e0064258808d052602340008351003208dc03382bd03ee025400c8067046e0af40fb8001011a0d4403280b080cf02340278067003203ac0108237000e12c400684ad043a02b408980af0dd60242058c001011a0d4428f8dcc815f019c00c80eb078d02b6027808d003208dc10e800106a20c0403380eb02ae041c1af847d084a147c004824900be0b5c05683ad0316376c35b8065162a37f2056c04f09620234033801901d6001c25680918ad60b82046c019046e019c010800d054a086c075815708f2046c08a805f0589019e02780190962019c0468bcf0b26165c1528252811b019c0278019062e03dc02784b1011a0c0400c8007095a108c2108090811b013c0338317248a0062033c04f00320034033841d00c61ee2033c01900ce03bc25684b1000e00640338bcf0ac6088402782bf029208f4046827508de41ea033c04f001a0064033842100c5019e02784b10602006400384ad00ce0b0416482cf03de055c2118091863e06342b180b280cf000400c82b90162024432580668123013c3764067800206fc29b8116809f006420b815708ee00ac00680210236125c0a4811504ee07dc07983eb14fa019400680210032105c0ab84770236052408a827703ee11ec01584970a3e000400384b1095a15ac5e48275012a3832000c019004200ac0068001082e055c23b808b003b125c08d4001803200340008421010e00a403180f0800300640038021001a013c00e81d50846055c05780870236022c23c800114a20d6a000c08b00e212c42b7859b02d60a8c0008503043609f4061809111c2236c0338855126224242e081ec803b013c00c80210962003400e85970b2608dc152821b18e6022c0438479022600040ab813101d602b200ec08b018a0a8c153801c818b013c046824f003b11bc00e408d804200ac006863b08f2046a00ec00700422da400e8019096212b4046896111c213bc2b189530a8a41ea046c02116d20c0400c81cf02ae041c1bf8791011a233200ec301129e258c497890512f20bd42ba801c8173017c0de404f8962013c05c814f0b2e03140a4801904b203ca062c02b0566125c04540b9809e017c0a483010032001c010802b096212b45b4808b14a2021c16b84970b260d342b2847902ae107407580b382460892027c05f029201c4045829f031e2df4281804f029e16d4061856f11c2236c03388d28123253c497896300cf0ffc14d404f803200342c640198172075402780190316017e01582b68033013c06280b903aa001c010801900ce055c20a841b00be0244045814f016616ac52d81a480bf002401a802100560a7c24b8273021e017a059c00d0172019c0ab8415009e07542da80d70012006401a82ff021206d42d3821303ae02c41eb81df0f16036406440678172075424885b9009e02e4010802b0962037c04580b3053e125c0c7851700ce02440fd40df8012006401a804f01be067418d812681bf02e40ea8491009e001c25884ad174216ec06f82732315037e0048019006a013c160829d016203f411740b38056022c14f84971362063a00cc0190171013e010800d009e046a02fc4b1095a15ac2a5805f044a39840bd8e5280bf12c4256856b0a96329a027c0b900ce075401084b1001a00240898091009e086c02f80b308f2166c28f8519041607848ae8035029a04dc09881cc8167017c05c8067004202440ea804f04360424062802b02ae107c2218145068218ec28f85190416078490f86bb0b422ac4059822e80bf02e403380210122) (ReplayFast.packedGroup 6 0x96a003cb030003005c0008007072a00241cc8031003212641554007802e0064000802b0012009c003801b001a135401085b3003a01ac0b6860d058e062c5408b888043006c00684d5004e001c28e8519054e00ac004852503261834035816c8037009c003851d0a320a9c00b82470001003601380070a3a1464153801700320004249802b096212b41d08313001a076c00e812b0346075400d86b10f2d006e00b8019000208dc1fc8b88801b009c0068009095a01ac27e8d5a800f005c0008007072206fa003c027001a005c00a80070032000424c8381118a00a43f580890c62026c345879300360084031852701e61354167801c8043001c46286310fd622e4006800109260e0401080f900561adc19d8849026a22cc23985a28037009c00388b70682003400484ad00d613f400d4029800e22e401388c50682003400b8001095a0e7405380a100ce014c17f8d5d1ab6148c0264027804e005a00dc79f1ab5003600b8001092600ac0048027001a0e541cc8031006609040c582c103ba022428e863d039500360068047002e001c00084ad116e04ac01480a90142006a014c047010e466c04b805a801b011c00b800700320004249802b095a0d1c1a0800d00ce06ac1d084f902560c4c14180890a3a04b40d382c1051618f445881350d6e3bbc1068db8801b12b41a384fd001a0d042e3401b837e0b640dd400d808e0084015800d09aa06ac0b6860d22ea09e200bc001002e0e5c1a08029003619ec0008017072e06341438880803700240008017073e0e5c00d85310a5a0074035818d073612c4256802d0fe622041388362805b00a40048001002e0e7c1cb801b0a6214b400e806b06821e7a014c0090002005c1cf8397003614c4296801d00d60d040c6839b05fe00b200bc18d0036146428e82a7000212b400b839d0732050417f8341013e019c095802902da00b6143887d110221bc1be85c7174a0c1c6b54029804200ac006917504da044a00bc00100321264078801b0a32147415380190002005c1c6819300520a1c4008119072a2d7a014c0010b4e0e540304017850e000400d80a300e2146428e850300321264249838111161f9c0ec801701260264341868b0e761e4c29384d500520e5417f811f05221c4c4434029803a2d7a00bc7e71116000425685a7072a22041548017003a1354175812a803b00240d4401b800e00040c6801d07360e7c1cb82ff068200a445c87eb10e222d4044801b0c3e0132014c001073e048200ec18d000e0034004801d0052039c0908226805306340038001092600ac0068009050e089c4fd80d4803b0634003800109260084015800d095a0e741cc8341009e0ca404f806700a6007435b80d50172044c8ba816d032e1dc200ec4ad00020634003839d07320d04027809f00ce014c04840078002124c25681af000e031c19683290112027c10386b7073202840338053003a0634046401d800e00040d7808901420cb4063849306521adc0734007835e001c013851d0039009e000800907360e7c0aa8031048214ea00ec0070032000424c8009003a0e541cc82ab0061007600381af0002124c01584ad06820074013839d014e1aec0f382bf058e0524029863d0c1a1adc0394027800e000400e839d004d00761a08007035e00041d0813506060c4c1bd8dc308a63732003c2db035e0064000818d003a00a4003802d073a0e541a0813501fa0dec6c288811116220c193850d1b722d6c067402d835e00740038029031a0064000802d0732169c5e78116805b06bc00e8007005206341a0805e800f00a40c68019000212642498021005612c4006839b073e0e5c2d380f5179e0afc0a482370c7a046c2ca8007090e00b2014c18d0032000424c851d07360e7c07885a6803b06bc000805d19ea14741cd806880330004004801900520e6c1cf82ff0062021c0c685a700ca016403d801d10fa1f9c441807919260c14648401d80f60004014839f003200241cd8031010e0e5c1a0801d031a169c032805919da14b417f81850c3e248c3f8891f00f229c203dc00100520e7c00c839b001200c40c681c080cb00740008029073e021c00c8517078101660008029073e00641cd8009006200740c685a70a5a0e5c1a082ff100a21c445b88b50aae115c30f81f4803b0004014839706820e7c043801900120e6c01882ff037e016400e85a700ba22e41b7887080bb16c4646401d80b20004014839f010e0e6c0df801d0032002401881eb031208ec04a4059800200a41cf8087037e0542014c019000212641c084b3001a00a400e8065073a0e6417f8341015a022c35b807b032a017403380a7031a039c1888379009e016441488811116220c448811f081a054c22e864908e20a640ea85b90ade45a203dc029003a02b435b806500020e640158009095a014c03d806f014e45d40c680e715de41c2056c029003200340df816b01a501ee256800100ca014c00c802907320d0403d8b890123039c046c8810a16171c6ae407b895a00040328053005200741cc8341005607a40c582c702921834039c7711aba05b42e3406780020e64256875280cb00a400e8087037e072a031c1bf001a00240318031031a039c2d387e71106089c03c8c9a80c706fc006800900c6063407387e711061c1c113406380020e541c08009002a2e24031815903c6))) (q (q (ReplayFast.packedGroup 6 0x39ac67683b514c5000e04180d5000600f404b400381aa00f404180030a1e01ec048817d0192131c2bd80f72069024606a80912061000e06a803d021e000c08b817d007a0d2c08589f319e633ac11c801d19ed000e04180d5021e05f40018ee320561b0c0949038800700fc06a810f02fa00f4023802d0696039c08580e305c60bfc180830306260f3c17687110e2a1dac89584c50f7e148406691d10006000600085f281c7038c62940e781aa043c0be834b0a5639cc0be834b0a56134407380fd12e9043e058903081ab020c01680d5011b030c04640d58232043c0be8083005a16f481683050dbe415c08f803b01a9047e19e8aa100f6127c062851120a50466087817d010600b4773903d0d8604a482b410f805a413a085c4cd09c903ce0798ca08213010c62040ff87da2da2071c3ad0766038a06ac0bd205a406c8268c2501aa39aa048c03d0696024416840f39cd2028469840ef876a1ea2048c2fd076a03f2046d04f17863b9a02bc07d202d00fe02b803f1b82371c0278d7280af015c01fc02d007e40b402080fe807f00b401f808d012603bc02080470b7a0934377805d012202a404f81f304ca05dc1048267033e1be412a40ef81e616f46108c25209a03561da80ef0d961bbc0b3816902f205dc06a40f3805a39aa077c717225e0bc417783a702120ea206ac1f103e6082406a408d811a042c02080ad049a1b2c016903101de0d2c0b482d103360ed4079410b805a03bc04c810a8213118c22783ff07161d72083c371008200ac02e81830bda1ccc173826e81df35546ac817d008202a2071d0470016410a046cd31005a39ac04c86cb011a1354068ce671ce239b411f802a8163013c7374093a03a020e0419017009e3992041c02d2035015e0168dc4807f00fc6e38083016200b401f904d1ae217b41e78069222215bc2de901d0242060c2f683ff00f619fc287878906e2057c82f833f194a06c402b4083805a00fc6b8807b21ee416c80e810720c5015e0418515071610a421e403f816200b401f8dc5008601ec02b809301a213442668e0b01de380a049c0430a1e1d2c03d854d01a20eb4268800b012603140be811f1bbd024e0568e0480af010c2188057015a382201fc0b1007e27ac4ef807b0d961bbc3918733012617b41b8826b030610c41a9810f079e0ce407182e72072042408c81218f2a121208cc83d218d042684480ef2109024e0168119007e01ec04990530212031208cd057203627ac6d1410f88620cfa058c02d021e35c4058410f805a043c08c8dc5005a29541574119821e04646e18dc11b9208e46e78495076627d208fc4951c0d04660168dc5021f043c0168119007e0bf401f80ad20cd046601f80ad209d045e0298ce8821f00b4087823f0a99043e01f86e102171b2c41e904e821305f4827410782fa48ba049c093209d03ce11f905c805b00b40798f8e80f3023c184817f1bb201e2016cbf101e600b47a540f397e203cc7a281058e5e38ba07ccdd90e3503ce0168b791f1103c60398e4e816f186c89783d313410276183840680e70eb400589b8805b01cc01682d3013a037c81780f105ca03e404480b7033203ac181883f080e05d43a340f1822e33ba016c09d00e600b406f40b1815a416a016c2e5046200b403d86d50dde43ec33a8dc701e209ec025902f003e0024677409d81be01cc08380b105e60b9404e818d0632050c5d380f3206233a481c830902122a8c0108b59005207f2079c143021e328467883b50f31027617280f900260274044807d206205f44d28021207204245ac83610d0102c603980df01e6042c6e08e6719d200fc082817b00f603dc058410b8216045e0bd810f860e101c3a3410b9942042c64640f38026043c1728e67020a0724079410f802601f404a410b876a277c37e4109956203d2083ce650e5e405a082c28d13be1cbc6e040f589ce0d02046ce6f01ea39c2039c0731aae01cc6a8872f1a6101ce0468073205d023606f803b011a03fe0569030811b00ec03486910a1e01e40468e6f02fa2a3c37e80fd847e39c2046c3b5224101ce01d80730cfa39b407e905d047e023207ec03b06ae0bec88240f7818a40e207ac17d232503ce13d9038803f05ec5748307003d03c680e922120c503be0be80c4816333a481a80b11b81037e16580d981b2037c81540e78992139206fc72f1cd102c60bd80b115390366165903e81ab099c32c40cd819a3d12026c061225e013418040cf869626b2066cf4b1e92013c71740c9860a2f7410083250bed031e2688566818b43dc313822902dd02e601682f88167442c03140b1805a1b52057c2db0789009616d82f68003000401240ad85b60982054c2db0aa1028e16d825681430004299406d85b601b204fc2db14fd026e16d87ca81330b6c514409785b6173a04ac00101fd024e16d876c81230b6c4f6408d85b61992044c001230901ee16d865680f30b6c329407385b62652034c2db1289019e16d877c80cb0b6c451406385b61dca030c2db094d017e16d877480bb0b6c5a6405b85b62bfa008c0010021016600084b480af0f4c541405385b62992027c3b5005501361e78b1c805b0b6c331402b8e3a038c168833516fd00a600080cc804f05ec00d402185b6158200ec3b314f21d1a00dc2db0e51006616d817b0ac1005e16d865a801b0b6c02b40098002) (ReplayFast.packedGroup 6 0x3d4049830901a202b404e807a81eb3f9c2658fde817702b40168fdd015a00b47ea80ad005a3f7c2648fe11fb60d1407a8425023a3f92056c0ad01ee3f64056c3b90006045a04dc4e311bd024e05d809b012602ec04d8073800600b40398f8c813703f405d80ad0135033e0be8b071675026e6af8f8f20ca0ba404d906320b60c7480e409b81de41844cf901d01361ad2056c0fd015a2de405680fd0176033c081872f023d040e3978e7505ca001c1658e691cca39dc146820f0cd2318473740cf815a1a7c07e40ad81fa02ec06780ad001a37ca056c0b1020639ac1da87990159040e027811281fb043405d810b207640bc7c48e6701fa40dc4cf810302fa40c2081c2dd02ce170c41940fd859640ac172800720722e9c80b40bb817603167ea82bb1fb502ee7ec8fdb012e13347ef8fd5016f00ac1d683b300163f8a041c073007e3e6c7c7842f00ca44ac7c4912d1c8501ce01f807300063e3c05d804100ca44ac0418f990a7e189c0d980170406083424285951d820f3c1d584250a3e034c1dd884f036e0914081408380ca44449104073800616f409a807306020f3c7c9832101fa3e241a4916f1c8501ce001832101fa08e405b403f80e600fc062407380e6020c0624073818a043c00180730055043e001810e818b03142698e79009e419209bc24b03e504d67c58003209504761e98b310c0d0216042806a811302248024025804a0c9c4f7404d823a0924026412d82f60c1c5bb412b831a0c6443f41278546292204cc0991ae501e603c8ee2824740c4737804f20b500ee6b1803b1ea9039e1a080e72465035606a902c824334ac73441199cda001470a41139cf2134c735410d818a40b2083c37106ea42ea079d067099641ba071cc792031032e1a580ca811b354401c8dc080f301f4774405da06237046a8807919d1013605a8112808336847c78f7900ba3e2c165808d009a08e408b8040809b0b2c7c682cb016201347cd408d811a00b47c680b79f1226e4015408d811a02c4020c04106790236086805d9f1e3de4083808d01e63e3405b8ab109fe3e6402e8723023102de07180b71f3103ce0798f87024203bc0718f89091a3e42079c12301e63de40938107820e3e22093c08d02473e3c7c38a910243010405885dc808301047c6411f9ce2132c73c40cf819e33b208ccf891f1e181c7c84117821e3e32071c0e31f35043e2668f92821740cc265903a8213415c003905482030fc42cb40d183860342013c0271cd503fe01e8d4e817326a402180b881fb4074044904c815302a480d40f19cd2040481540ef85ca001a068cd0f20e1012e183804a81773e3c05d8f89009e390a05dcf8d1ef200b406880bb1f21039e1cc808681c7132c7c940d19f36133c7ca40bb9f12390c18280b3876a02ca025c40700c1009e01e8d30803702ec0018089004e006c025804f1d66134c2e4861c80970c84025804f1951033e2698cfa803709a4107800301120c84025804f1956134c00d40278176000c01390c909a60c8402580191a15009e05d83210096083c00180c5004e33a205dc0891faa013c72a40899f1e02247ed8321009633bc0bd812913fa2fb4831820301fe3ba2044cf8f064203340218fdb0006419403491110665003605d800d2035015e80b807d2039003605d800d00ae0342006c0bb01c6022401e80cf001a0d2c0e8834b007a039c00182d51c89039e1a5803d05aa3a2a006c089007a3e74001800d2119022606782e30112359469f80031ad2134c21780ef1a65033e84182e30112033c6b340e381763f4a068c0bb203902be1db80ae8177012c7c6804b01764134068904f02fa097c73540d1809640b205dcfd90097038c068804b0176134c07e40bb85c602ec04480610e62013c73c8d31085e0caa071c0d105c602ec0448d5701ce1a82025c04b01a2000c05d82e3007e0224071803d00560ed469640e3807e000c19e84cd00560ed407840d1a062034402580c51f1205f401040d18106012e7ea80bb00960b8c08480891fb6038c6a182e304f6025c0688fe682133f547ee82e3017602247ed810901c6350c7f3834b03a104267ed82e3017602247f28d431caa0d2c1da886305e23f7c38a877b04722c7c7f14101876a1eca068c42f06960344907813a8097012c0508fd501c62adc067818081cf039c6af40fd809e39e207bc4cd1fbd039e07380f3807e3e02073c0031fb5038e01e8d4281ab00f46a840cf807a033a056c0ad209d02c60588f8c81a30d2c886832a8193444403240b381660bba062c4d3207502c62698f9a815b134c83740a989a640a204bc4d31fcd01e601c807881231244080406d869601b200dc163003502360168f8c8107000c7c4403f9f1e000e001803f02fa059c36390f7069e2c6202acd51011233a2001d05b00aa02340018bc30105023602b800280f71b543c182b480ab0154001807b011a05f4048804301590246025800f025209ec371408d8006020e03e903080f7000c02a807b02fa0424054407b80fa421202ac02d00aa000e001808d02fa01ec04180210252059c26890390d8e031481a4003811a01ec001845f009e0342001c08d00f6000c02780f3061a07e4068408da06202c403dc083005a0234001802d1dce40b48278d5502fa01ec81e830501220634676831910fe00445bb8c9881232a5401f407b8142)) (q (ReplayFast.packedGroup 6 0x3f52006c08b010e06bc011809304060032003c00700a9007600380a08013001c004401b800e0252008c0070021004e00380d6801b034c003c00d0f8e001c02b400da03a3f6c003c0070017083400b4007800e01e405a8f4b000e40740038f8f001600d4888800700060ccc832400b9fb6001e3e3807d202e003400980030016006c0039058803701e400680130006002c03e80b50171004e7c680831f0d0036016800b00fa405c003903a801701f46bf400780620cca000c0071fa62fc40004007800600fa000cfd91faa000403980251fb9000600d84d51fae0b8c000853f00b20604003800b079607f45f88fd9001a06340368185154d000600d8fd705c600a47f1800b003a3f6400680011a8a3fc472c8cdb007a028c76980b500ea0f3c0094001803600747eb800d00ca0b8c04381cd05fe0c041ce800080cb3f6468f8072803b002c4d5834700ca3f5c17180291fc63fc472c8ff7003a3fca00dcfd7179a3f64038801b001602248e48f7c80e33f5c5e6800d1fb2002c1718007011206340fe83cb154e061402988511ef23f746628cd680df0f5401b406b81fe406a034cb5d00b5019e1da80c0803b00740574025803a0092025c01d0095006600e8018804300740104065803a0442028c01d0749010600e8974806f00742e54035803a0192019c01d016500c600e80c8805f0074033401380d21a4404f8b63017d00460098011001f003c25782e500260104055803700a201c4017851f0a3214940f081bb024a0afc093829f0b36024401883eb03ee00cc3218081042a055c053852d010900ce172844305ca003c08d80e2806312bc017803700a201c4055851f0a320784092859b001e06ec048829f057e010417182e51da2025c92480cd077604e41988864805f014403880370156010400986350c4e18cc01780a5006200cc0a6806b043600d2035c037015600bc3198031014e03ac0ab4035813a00d2019c4af05c603a407680a9046e0402018c0ab006e18cc313863500a201c4020800f05ca00cc163825d0062085c0e2803585ca033422580e0806300dc0558033002602a40188035005e18cc25781a10b2d00ce01b80ab0c6a00bc052814d002600c401a80a70c660b8c03581fd006606442c080b680d700dc0558635005e02940a68013006200d4053806b0a3a18cc313804100ee01fc03781a30a7101fe25784ab05ca02040c8856b013501de09880e6806748146164031815601ac28e80370c6a0104257853b046a090c0568596805f02ac035851d006e12bc171801300620e6c03b802f062a160429d8413046a165a018c0ab00d6147400986550062062c0194077815601ac28e80370c6610841cd815680d702ac01b86330c6a01440388013037607740ed807f014a00cc035842102b501460208a951b5900de54a800f05c6014403b8037054a031c06d80eb237d00de05d805100ee02c405580130376147401b80a7028d02ee02880770162062c11a80ce806f02ac02880770162004c05d849105be03ac00782e3006a16042c7803701a102ee17191bf01de0c5405d80e9006902c605582e5002602c428e852f14da14c41b240b180fe077407580b081df0b8c8df800f043a036a063c2a501a501fe00982a70376029436d407780a201046d682e307ea0f5c4a3885f00fe01dc46087f7054e02940dd4051808202ac28f85190a4a078409281bb057e0b8c0fb805107ea0f5c4714051853e003c25782e305ca014406d80eb07de11dc08d85e9019a04cc198891510ca03ec4204031806609040184085810a00ca055c04105c60b9454a8dad037e03bc05580f3117603d40638fe081eb0cbc80340f381e63fe41ba8ffe81e70ddc1b8900681df06fc17182e51b5a3fbc0b081071175039e172844b01c70cc447340e186620382056c0ad09c607f41e588de81c336b41d78ed081a3004c01a84ab01a20f2c20c812e81a3010425784ab0ad2026a067c0e9001e034a020ca95008102ee00780e9046a035a020c01d0082019c366883d05ca048c8274017803a005a05bc4af095615a413f856281630b8c00980a503b600cc191806a815b0b3c53e826281530b8c12182450b5e120204ec00f095e0b9409881150886038423b859a812f06fc0098097037602940ee8aba812f003c25782e3054618d4093859b023610549244093803a05ca047c01d17b901ee00e872c80e700742b3405f803a017a031c01d00c5018600e806080bb0074246405b803a016a029c01d067900fe0398f8680170eb400584e2807304d47eb401d8126023c01c807b00a6017404b810d007e05ec6af809d1be60b8c00e812902110276049817b007e043418386df14960434049830705e605ec03d80150256042202ec08f00e600e47ea8fd91fb601cc05b807a80a702c40398f78807302b40208093018a0b2c03d801506820d1c1b0803900a6033c02e4053859600e48188093013a0c1c36a82ed0e2243ec33a801f1b9100e60498dc31aa600e4029408f815202b40208fd30176024c0bd807b1b7e409c0478ab11a9d023e19080e30126023c80b8307203a03e490b40bb808201ec0778fd3012605ec1658015031a0c6457581fd154502b603d8093002a2ac407340ab9aee3f62054c0a91f0e000c7e94097812e3f6203dc0ad00f602ac01682cb1fad02ae05682cb015501ee05d80f30216) (q (ReplayFast.packedGroup 4 0x541da8037079e007401585c90012005c10180bf01ba004a004d01b0012339a00ec001006a44ac89683b50082113c019838b006e118c1ff802f0d2a02f45f1870900421a8c00c817901ca02fa008ce67002a003c0238001000602f4017805f0cee1b3433486f121f639e45e58e151cca04dc00883210012023c0168ca117d247bc53082050412071c3338045003e0482008c001000639e401a912b1cd62c741e78011194201cc5f4804304062da406640158052005400e8001018639ac08c8e64803b0054007800100a2009400e8ca117da3992014ce67002b001c00783b500de4724012400f802a003a005c00b0001005601786cd15660002007c01119dd001e0238029002a003c003402980520002018c0991a610016082800300c200140188035225600bc4fb8433225a34c2018c03b0dc100160018039006200f477a8005205100f6001801119f6017c00d8e79025a37540124039805e1b340048ab3198500c6004802d806a44ac219912d005e1b345598ca0805300646744023800240c40be8020800303147ec800100460332000c0c51fb23f6c0148fdf1faa000472a83b50f663f9a014cfd500523f647ed88631ca900a606f80291a86002466b8fdb060e00cc72a4029808e13540344025804a40fc0788038804b036481e402380f6) (ReplayFast.packedGroup 3 0x5000600047c88e43076a00cc8e48305004900160008f8e80073e24000c02300020064004800b000a001c0008003190233b40658cfa8017008c1658025000a002c02e8cf080170b2c0258024800b014c0118005001605c4004400b800e01aa002c009000e014c00280d5005e1a54013804f1aaa016c0248066800b000400780250022006c0028e67001a0462002c009000200bc011800b0d2a1bc4002801d00ce01340f9401180a600240038010801f014c0048007001e004604680610e5e00c2007c009000200bc01186691baa022c3e08e6e8013000401786cd181d001e0038001001e00bc34a80630022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33437 : (runProg 6 (evenMask 217) (s33437,get4 s33437 0) p33437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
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
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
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
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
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
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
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
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h26 h50 h51 h57 h67 h69 h74 h79 h82 h83 h85 h89 h98 h103 h105 h110 h115 h116 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33437 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4058,(R Z7602 u83 83),(R u1 Z13 1)⟩,⟨(R (R Z1359 u74 74) u82 82),Z5090,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u48 Z2248 48),(R Z6372 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3191,(R Z7156 u105 105),Z3191,Z3191⟩⟩,⟨⟨(R Z322 u3 3),Z4278,(R (R Z7689 u89 89) u98 98),(R Z322 u3 3)⟩,⟨(R u96 Z1559 96),(R Z5267 u79 79),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2457 48),(R (R Z6719 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3385,(R (R (R Z7241 u74 74) u89 89) u105 105),Z3385,Z3385⟩⟩,⟨⟨Z627,Z4498,Z627,Z627⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),Z5537,(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,⟨(R Z2785 u117 117),(R Z6837 u89 89),(R Z2785 u117 117),(R Z2785 u117 117)⟩,⟨Z3614,(R Z7354 u98 98),Z3614,Z3614⟩⟩,⟨⟨Z1002,Z4741,Z1002,Z1002⟩,⟨Z2030,(R Z5794 u103 103),Z2030,Z2030⟩,⟨Z3028,(R Z7052 u74 74),Z3028,Z3028⟩,⟨Z3794,(R (R (R Z7494 u82 82) u83 83) u105 105),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4118,(R (R (R Z7638 u21 21) u85 85) u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z5122 u26 26),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u112 Z2286 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3234,(R (R Z7182 u74 74) u116 116),Z3234,Z3234⟩⟩,⟨⟨Z386,(R Z4338 u103 103),(R Z7708 u89 89),Z386⟩,⟨(R u96 Z1602 96),Z5337,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2485 112),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3433,(R (R Z7273 u74 74) u105 105),Z3433,Z3433⟩⟩,⟨⟨Z677,Z4556,Z677,Z677⟩,⟨Z1871,Z5581,Z1871,Z1871⟩,⟨Z2840,(R (R Z6889 u21 21) u85 85),Z2840,Z2840⟩,⟨Z3649,(R Z7386 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z1121,Z4854,Z1121,Z1121⟩,⟨(R Z2079 u103 103),(R Z5980 u83 83),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3067,(R (R (R Z7083 u21 21) u82 82) u85 85),Z3067,Z3067⟩,⟨Z3854,(R (R Z7514 u82 82) u89 89),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4172,(R (R (R Z7654 u21 21) u85 85) u116 116),(R u1 Z207 1)⟩,⟨(R u96 Z1456 96),(R Z5167 u103 103),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2341,(R (R Z6490 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3264,(R Z7201 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u26 26),Z4400,(R Z7747 u98 98),(R (R (R Z484 u2 2) u9 9) u26 26)⟩,⟨(R u96 Z1645 96),Z5413,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2648,Z6777,Z2648,Z2648⟩,⟨Z3465,(R (R (R Z7308 u21 21) u82 82) u85 85),Z3465,Z3465⟩⟩,⟨⟨Z739,Z4618,Z739,Z739⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5611 u26 26),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z6954 u82 82),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,⟨Z3697,(R Z7422 u83 83),Z3697,Z3697⟩⟩,⟨⟨(R Z1198 u85 85),Z4957,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2159,(R Z6132 u98 98),Z2159,Z2159⟩,⟨Z3109,(R (R (R Z7108 u21 21) u85 85) u98 98),Z3109,Z3109⟩,⟨Z3876,(R Z7544 u82 82),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z289,(R Z4234 u79 79),(R (R (R Z7670 u21 21) u85 85) u105 105),Z289⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z5235 u26 26) u79 79),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2401,Z6612,Z2401,Z2401⟩,⟨Z3324,(R (R Z7224 u74 74) u83 83),Z3324,Z3324⟩⟩,⟨⟨Z568,(R Z4446 u26 26),Z7787,Z568⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2754,(R (R Z6812 u83 83) u116 116),Z2754,Z2754⟩,⟨Z3533,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3533,Z3533⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4682,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1960,Z5666,Z1960,Z1960⟩,⟨Z2992,(R (R Z6980 u21 21) u85 85),Z2992,Z2992⟩,⟨Z3741,(R Z7445 u98 98),Z3741,Z3741⟩⟩,⟨⟨(R u96 Z1236 96),(R (R Z5060 u26 26) u79 79),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2223,(R (R Z6246 u21 21) u85 85),Z2223,Z2223⟩,⟨(R Z3152 u117 117),(R Z7132 u98 98),(R Z3152 u117 117),(R Z3152 u117 117)⟩,⟨Z3976,(R (R (R Z7574 u21 21) u83 83) u85 85),Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4072 u26 26),(R Z7611 u83 83),(R u65 Z22 65)⟩,⟨Z1371,Z5095,Z1371,Z1371⟩,⟨(R u48 Z2255 48),(R (R (R Z6404 u21 21) u83 83) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3206,(R Z7161 u116 116),Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z4294,(R (R Z7693 u89 89) u98 98),(R (R (R Z349 u67 67) u69 69) u103 103)⟩,⟨(R u32 Z1573 32),(R (R Z5287 u79 79) u103 103),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2464 48),Z6733,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3395,(R (R Z7246 u74 74) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z634,Z4514,Z634,Z634⟩,⟨Z1828,(R Z5543 u103 103),Z1828,Z1828⟩,⟨Z2795,(R Z6843 u98 98),Z2795,Z2795⟩,⟨Z3618,(R Z7359 u98 98),Z3618,Z3618⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4757,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u48 Z2039 48),(R Z5832 u103 103),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3035,(R Z7058 u98 98),Z3035,Z3035⟩,⟨Z3825,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z185,Z4126,(R (R (R Z7642 u21 21) u85 85) u89 89),Z185⟩,⟨(R u32 Z1419 32),Z5138,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2304,(R (R (R Z6465 u21 21) u85 85) u105 105),Z2304,Z2304⟩,⟨Z3249,(R Z7186 u74 74),Z3249,Z3249⟩⟩,⟨⟨Z398,Z4354,(R (R Z7713 u89 89) u105 105),Z398⟩,⟨(R u32 Z1627 32),(R Z5347 u26 26),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2508 113),(R Z6762 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3439,(R (R Z7279 u74 74) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z692,Z4570,Z692,Z692⟩,⟨Z1879,(R Z5587 u26 26),Z1879,Z1879⟩,⟨Z2865,Z6897,Z2865,Z2865⟩,⟨Z3660,(R (R Z7400 u82 82) u89 89),Z3660,Z3660⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4912,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6049 u83 83),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3078,(R (R Z7089 u82 82) u116 116),Z3078,Z3078⟩,⟨Z3860,(R (R Z7519 u82 82) u89 89),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z255,(R Z4198 u79 79),(R (R Z7658 u21 21) u85 85),Z255⟩,⟨Z1466,Z5184,Z1466,Z1466⟩,⟨(R Z2345 u110 110),(R Z6538 u98 98),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7207 u74 74) u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z522,Z4414,(R Z7768 u98 98),Z522⟩,⟨(R u96 Z1649 96),(R Z5433 u26 26),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u49 Z2682 49),(R (R Z6795 u82 82) u89 89),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3493,(R (R Z7313 u82 82) u105 105),Z3493,Z3493⟩⟩,⟨⟨Z748,(R Z4630 u103 103),Z748,Z748⟩,⟨Z1930,(R Z5624 u26 26),Z1930,Z1930⟩,⟨(R (R (R Z2971 u26 26) u50 50) u57 57),(R Z6963 u83 83),(R (R (R Z2971 u26 26) u50 50) u57 57),(R (R (R Z2971 u26 26) u50 50) u57 57)⟩,⟨Z3704,(R (R Z7426 u21 21) u85 85),Z3704,Z3704⟩⟩,⟨⟨(R u32 Z1206 32),(R Z4979 u26 26),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u110 110),(R (R (R Z6186 u21 21) u74 74) u85 85),(R (R (R Z2185 u74 74) u105 105) u110 110),(R (R (R Z2185 u74 74) u105 105) u110 110)⟩,⟨Z3119,(R (R (R Z7112 u21 21) u85 85) u116 116),Z3119,Z3119⟩,⟨Z3880,(R (R Z7550 u82 82) u105 105),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4242 u79 79),(R (R (R Z7674 u21 21) u85 85) u116 116),(R Z295 u69 69)⟩,⟨(R u32 Z1522 32),(R Z5247 u79 79),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2405 48),(R Z6641 u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3328,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z599,(R Z4454 u26 26),Z7808,Z599⟩,⟨(R Z1733 u50 50),(R Z5473 u103 103),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨Z2772,(R (R (R Z6819 u21 21) u85 85) u98 98),Z2772,Z2772⟩,⟨Z3555,(R (R (R Z7336 u21 21) u85 85) u105 105),Z3555,Z3555⟩⟩,⟨⟨(R (R (R Z908 u2 2) u26 26) u50 50),Z4698,(R (R (R Z908 u2 2) u26 26) u50 50),(R (R (R Z908 u2 2) u26 26) u50 50)⟩,⟨(R Z1974 u110 110),(R Z5731 u103 103),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2996,(R Z6991 u89 89),Z2996,Z2996⟩,⟨Z3760,(R Z7452 u98 98),Z3760,Z3760⟩⟩,⟨⟨(R u96 Z1244 96),(R (R Z5065 u79 79) u103 103),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2233,Z6274,Z2233,Z2233⟩,⟨(R Z3157 u117 117),(R Z7139 u116 116),(R Z3157 u117 117),(R Z3157 u117 117)⟩,⟨Z3990,(R (R Z7580 u83 83) u89 89),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4082,(R (R Z7621 u83 83) u116 116),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1376,Z5101,Z1376,Z1376⟩,⟨(R u112 Z2269 112),(R Z6448 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3211,(R Z7173 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z356,Z4310,(R (R Z7698 u89 89) u105 105),Z356⟩,⟨(R u32 Z1577 32),(R Z5304 u79 79),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2473 112),(R Z6738 u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3417,(R (R Z7253 u74 74) u98 98),Z3417,Z3417⟩⟩,⟨⟨Z663,Z4530,Z663,Z663⟩,⟨Z1844,Z5555,Z1844,Z1844⟩,⟨Z2803,(R Z6857 u116 116),Z2803,Z2803⟩,⟨Z3633,(R Z7364 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R Z4768 u79 79),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u48 Z2048 48),Z5848,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3044,Z7066,Z3044,Z3044⟩,⟨Z3830,(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4146,(R (R (R (R Z7646 u21 21) u85 85) u98 98) u116 116),(R Z189 u67 67)⟩,⟨(R u32 Z1432 32),Z5142,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2313,(R (R (R Z6472 u21 21) u85 85) u116 116),Z2313,Z2313⟩,⟨Z3253,(R (R Z7191 u74 74) u89 89),Z3253,Z3253⟩⟩,⟨⟨Z404,Z4374,(R (R Z7719 u89 89) u116 116),Z404⟩,⟨(R u32 Z1632 32),(R Z5374 u103 103),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2519 113),(R (R Z6767 u21 21) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3454,(R Z7287 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z705,Z4586,Z705,Z705⟩,⟨Z1886,(R Z5592 u26 26),Z1886,Z1886⟩,⟨Z2876,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2876,Z2876⟩,⟨Z3668,(R (R Z7405 u82 82) u116 116),Z3668,Z3668⟩⟩,⟨⟨Z1167,(R Z4926 u79 79),Z1167,Z1167⟩,⟨Z2141,(R Z6062 u98 98),Z2141,Z2141⟩,⟨Z3094,(R Z7098 u83 83),Z3094,Z3094⟩,⟨Z3864,(R (R (R Z7525 u82 82) u98 98) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z263,(R Z4211 u79 79),(R (R Z7662 u21 21) u85 85),Z263⟩,⟨Z1482,(R Z5203 u79 79),Z1482,Z1482⟩,⟨(R u48 Z2351 48),(R (R Z6548 u98 98) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7211 u74 74) u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z548,(R Z4426 u26 26),Z7774,Z548⟩,⟨(R u96 Z1653 96),(R Z5437 u26 26),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2693 49),(R (R Z6800 u82 82) u116 116),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3500,(R (R (R Z7320 u21 21) u83 83) u85 85),Z3500,Z3500⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4646 u103 103),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1937,(R Z5637 u26 26),Z1937,Z1937⟩,⟨Z2982,(R (R (R Z6972 u21 21) u85 85) u98 98),Z2982,Z2982⟩,⟨Z3715,(R (R Z7430 u21 21) u85 85),Z3715,Z3715⟩⟩,⟨⟨(R u32 Z1215 32),(R Z4984 u26 26),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2193,(R (R Z6194 u74 74) u98 98),Z2193,Z2193⟩,⟨(R Z3126 u57 57),(R (R Z7116 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩,⟨Z3884,(R (R Z7555 u82 82) u116 116),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z300,Z4258,(R (R Z7678 u21 21) u85 85),Z300⟩,⟨(R u32 Z1535 32),(R Z5259 u79 79),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2409 48),(R Z6670 u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3339,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3339,Z3339⟩⟩,⟨⟨(R Z613 u74 74),(R Z4468 u26 26),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z5486 u103 103),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2776,(R (R (R Z6823 u21 21) u85 85) u116 116),Z2776,Z2776⟩,⟨Z3561,(R (R Z7340 u21 21) u85 85),Z3561,Z3561⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4713,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1990,Z5744,Z1990,Z1990⟩,⟨Z3005,(R (R Z7039 u74 74) u82 82),Z3005,Z3005⟩,⟨Z3764,Z7460,Z3764,Z3764⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u26 26) u57 57),(R Z5069 u79 79),(R (R (R Z1278 u9 9) u26 26) u57 57),(R (R (R Z1278 u9 9) u26 26) u57 57)⟩,⟨(R Z2237 u105 105),(R (R Z6304 u21 21) u85 85),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3167,(R Z7145 u105 105),Z3167,Z3167⟩,⟨Z4010,(R (R (R Z7590 u83 83) u98 98) u105 105),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4098,(R (R (R Z7634 u21 21) u85 85) u89 89),Z159⟩,⟨Z1405,(R Z5117 u26 26),Z1405,Z1405⟩,⟨(R u112 Z2279 112),(R (R (R Z6454 u21 21) u85 85) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3226,(R (R Z7178 u74 74) u98 98),Z3226,Z3226⟩⟩,⟨⟨Z378,(R Z4320 u26 26),(R Z7703 u89 89),Z378⟩,⟨(R u32 Z1581 32),Z5320,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2481 112),Z6743,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3427,(R Z7263 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R Z669 u69 69),Z4542,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z5565 u103 103),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R (R (R Z2834 u103 103) u115 115) u117 117),(R Z6869 u116 116),(R (R (R Z2834 u103 103) u115 115) u117 117),(R (R (R Z2834 u103 103) u115 115) u117 117)⟩,⟨Z3641,Z7375,Z3641,Z3641⟩⟩,⟨⟨Z1113,(R Z4779 u79 79),Z1113,Z1113⟩,⟨(R u112 Z2071 112),Z5922,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3050 u115 115),Z7074,(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z3847,(R (R (R Z7510 u21 21) u82 82) u85 85),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4158 u103 103),(R (R (R Z7650 u21 21) u85 85) u98 98),(R u1 Z195 1)⟩,⟨(R u96 Z1446 96),Z5146,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2319,(R (R Z6480 u21 21) u85 85),Z2319,Z2319⟩,⟨Z3258,(R Z7197 u74 74),Z3258,Z3258⟩⟩,⟨⟨Z472,(R Z4390 u103 103),(R Z7733 u98 98),Z472⟩,⟨(R u32 Z1640 32),(R Z5393 u103 103),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R (R (R Z2574 u82 82) u98 98) u116 116),Z6771,(R (R (R Z2574 u82 82) u98 98) u116 116),(R (R (R Z2574 u82 82) u98 98) u116 116)⟩,⟨Z3460,(R Z7296 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z735,Z4605,Z735,Z735⟩,⟨Z1893,(R Z5602 u26 26),Z1893,Z1893⟩,⟨(R Z2892 u116 116),(R (R Z6920 u21 21) u85 85),(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z3677,(R Z7415 u83 83),Z3677,Z3677⟩⟩,⟨⟨Z1194,Z4942,Z1194,Z1194⟩,⟨Z2151,(R (R Z6122 u21 21) u85 85),Z2151,Z2151⟩,⟨(R Z3103 u116 116),(R Z7103 u83 83),(R Z3103 u116 116),(R Z3103 u116 116)⟩,⟨Z3871,(R (R Z7532 u82 82) u105 105),Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z285,(R (R Z4222 u79 79) u103 103),(R (R Z7666 u21 21) u85 85),Z285⟩,⟨Z1508,(R (R Z5214 u79 79) u103 103),Z1508,Z1508⟩,⟨(R u48 Z2361 48),Z6600,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3320,(R (R (R Z7217 u74 74) u83 83) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R (R Z563 u67 67) u79 79),(R Z4436 u26 26),(R Z7781 u105 105),(R (R Z563 u67 67) u79 79)⟩,⟨(R u96 Z1658 96),(R Z5442 u26 26),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2738,(R (R Z6807 u83 83) u89 89),Z2738,Z2738⟩,⟨Z3510,(R (R Z7325 u83 83) u105 105),Z3510,Z3510⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4662,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1948,(R Z5648 u26 26),Z1948,Z1948⟩,⟨Z2988,(R (R (R Z6976 u21 21) u85 85) u116 116),Z2988,Z2988⟩,⟨Z3724,(R (R Z7438 u89 89) u116 116),Z3724,Z3724⟩⟩,⟨⟨(R u32 Z1221 32),Z5007,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2206,(R (R Z6209 u74 74) u116 116),Z2206,Z2206⟩,⟨Z3137,(R Z7120 u89 89),Z3137,Z3137⟩,⟨Z3927,(R (R (R Z7570 u21 21) u83 83) u85 85),Z3927,Z3927⟩⟩⟩,⟨⟨⟨Z310,Z4266,(R (R Z7684 u21 21) u85 85),Z310⟩,⟨(R u96 Z1549 96),(R Z5263 u79 79),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2430 112),Z6698,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3366,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3366,Z3366⟩⟩,⟨⟨Z618,(R Z4482 u103 103),Z618,Z618⟩,⟨(R (R Z1789 u3 3) u51 51),Z5499,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R Z2781 u117 117),(R (R Z6827 u21 21) u85 85),(R Z2781 u117 117),(R Z2781 u117 117)⟩,⟨Z3594,(R Z7344 u89 89),Z3594,Z3594⟩⟩,⟨⟨Z991,Z4722,Z991,Z991⟩,⟨Z1997,(R Z5764 u103 103),Z1997,Z1997⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7048 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3771,(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),Z3771,Z3771⟩⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z5077,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2241 u105 105),Z6348,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3181,Z7150,Z3181,Z3181⟩,⟨Z4030,(R Z7597 u83 83),Z4030,Z4030⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4062,(R Z7603 u83 83),(R u1 Z14 1)⟩,⟨Z1360,Z5091,Z1360,Z1360⟩,⟨(R u48 Z2249 48),(R (R (R Z6401 u21 21) u83 83) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3193,(R Z7158 u116 116),Z3193,Z3193⟩⟩,⟨⟨(R Z326 u3 3),(R Z4282 u103 103),(R (R (R Z7690 u89 89) u98 98) u105 105),(R Z326 u3 3)⟩,⟨(R u96 Z1560 96),(R Z5271 u79 79),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2459 48),(R Z6725 u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3392,(R (R (R Z7242 u74 74) u89 89) u116 116),Z3392,Z3392⟩⟩,⟨⟨Z628,Z4502,Z628,Z628⟩,⟨Z1818,Z5538,Z1818,Z1818⟩,⟨Z2787,(R Z6839 u98 98),Z2787,Z2787⟩,⟨Z3615,(R (R Z7355 u98 98) u105 105),Z3615,Z3615⟩⟩,⟨⟨Z1004,Z4742,Z1004,Z1004⟩,⟨(R u48 Z2032 48),Z5797,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3029,(R Z7055 u83 83),Z3029,Z3029⟩,⟨Z3799,(R (R Z7497 u82 82) u83 83),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z178,(R Z4122 u79 79),(R (R (R Z7639 u21 21) u85 85) u89 89),Z178⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z5126 u26 26),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u112 Z2287 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3235,(R Z7183 u74 74),Z3235,Z3235⟩⟩,⟨⟨Z389,Z4342,(R Z7709 u89 89),Z389⟩,⟨(R u96 Z1603 96),(R Z5342 u26 26),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z6758 u74 74) u116 116),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3434,(R (R Z7274 u74 74) u105 105),Z3434,Z3434⟩⟩,⟨⟨Z678,(R Z4558 u103 103),Z678,Z678⟩,⟨Z1873,Z5582,Z1873,Z1873⟩,⟨Z2841,Z6892,Z2841,Z2841⟩,⟨Z3651,Z7393,Z3651,Z3651⟩⟩,⟨⟨Z1137,Z4861,Z1137,Z1137⟩,⟨Z2084,(R (R Z5982 u21 21) u85 85),Z2084,Z2084⟩,⟨Z3073,(R (R Z7084 u82 82) u89 89),Z3073,Z3073⟩,⟨Z3855,(R (R (R Z7515 u82 82) u89 89) u105 105),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4182,(R (R Z7655 u21 21) u85 85),(R u1 Z212 1)⟩,⟨(R u96 Z1457 96),Z5173,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2342 u105 105) u110 110),(R (R Z6492 u21 21) u85 85),(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z512,Z4402,(R (R Z7752 u98 98) u105 105),Z512⟩,⟨(R u96 Z1646 96),(R Z5418 u26 26),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6781 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3467,(R (R Z7309 u82 82) u89 89),Z3467,Z3467⟩⟩,⟨⟨Z740,(R Z4622 u103 103),Z740,Z740⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5616 u26 26),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2946,(R (R (R Z6959 u21 21) u83 83) u85 85),Z2946,Z2946⟩,⟨Z3699,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3699,Z3699⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4959,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2162,(R Z6142 u105 105),Z2162,Z2162⟩,⟨Z3113,(R (R Z7109 u21 21) u85 85),Z3113,Z3113⟩,⟨Z3877,(R Z7545 u82 82),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z292,(R Z4235 u79 79),(R (R (R Z7671 u21 21) u85 85) u105 105),Z292⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z5236 u26 26) u79 79),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2402 48),Z6613,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3325,(R (R Z7225 u74 74) u83 83),Z3325,Z3325⟩⟩,⟨⟨Z588,(R Z4448 u26 26),Z7796,Z588⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5459,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2755 u50 50),(R Z6814 u83 83),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3534,(R (R (R Z7333 u21 21) u85 85) u98 98),Z3534,Z3534⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4686,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1966,Z5720,Z1966,Z1966⟩,⟨Z2993,(R (R Z6981 u21 21) u85 85),Z2993,Z2993⟩,⟨Z3756,(R (R Z7446 u98 98) u105 105),Z3756,Z3756⟩⟩,⟨⟨(R u96 Z1238 96),(R Z5062 u79 79),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2224,(R (R Z6247 u21 21) u85 85),Z2224,Z2224⟩,⟨(R Z3153 u117 117),(R Z7133 u98 98),(R Z3153 u117 117),(R Z3153 u117 117)⟩,⟨Z3978,(R (R (R Z7575 u21 21) u83 83) u85 85),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4074,(R (R Z7616 u83 83) u105 105),(R u65 Z23 65)⟩,⟨Z1372,Z5096,Z1372,Z1372⟩,⟨(R u48 Z2259 48),(R (R Z6410 u83 83) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3207 u110 110),Z7163,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R (R (R Z352 u67 67) u69 69) u79 79) u103 103),Z4298,(R (R Z7694 u89 89) u98 98),(R (R (R (R Z352 u67 67) u69 69) u79 79) u103 103)⟩,⟨(R u32 Z1574 32),(R Z5293 u79 79),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2466 48),(R Z6735 u83 83),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3397,(R (R Z7247 u74 74) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z638,Z4518,Z638,Z638⟩,⟨Z1830,Z5547,Z1830,Z1830⟩,⟨Z2796,(R Z6846 u98 98),Z2796,Z2796⟩,⟨Z3619,(R Z7360 u98 98),Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z4758,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R u48 Z2041 48),(R Z5833 u103 103),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3037,Z7059,Z3037,Z3037⟩,⟨Z3826,(R (R (R Z7503 u21 21) u82 82) u85 85),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z186,Z4130,(R (R (R Z7643 u21 21) u85 85) u98 98),Z186⟩,⟨(R u32 Z1420 32),Z5139,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2305,(R (R (R Z6466 u21 21) u85 85) u105 105),Z2305,Z2305⟩,⟨Z3250,(R Z7187 u74 74),Z3250,Z3250⟩⟩,⟨⟨Z400,Z4362,(R (R Z7715 u89 89) u105 105),Z400⟩,⟨(R u32 Z1628 32),(R Z5351 u26 26),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2509 113),(R Z6763 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3445,(R (R Z7280 u74 74) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z694,Z4574,Z694,Z694⟩,⟨Z1880,(R Z5588 u26 26),Z1880,Z1880⟩,⟨Z2866,Z6898,Z2866,Z2866⟩,⟨Z3661,(R (R Z7401 u82 82) u98 98),Z3661,Z3661⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4916,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6051 u83 83),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3081,(R Z7091 u82 82),Z3081,Z3081⟩,⟨Z3861,(R (R Z7522 u82 82) u98 98),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z256,(R (R Z4202 u26 26) u79 79),(R (R Z7659 u21 21) u85 85),Z256⟩,⟨Z1473,Z5185,Z1473,Z1473⟩,⟨(R (R Z2346 u105 105) u110 110),(R Z6540 u98 98),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7208 u74 74) u82 82) u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z531,Z4418,(R Z7769 u105 105),Z531⟩,⟨(R u96 Z1650 96),(R Z5434 u26 26),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u49 Z2686 49),(R (R Z6796 u82 82) u98 98),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3495,(R (R Z7314 u82 82) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z749,(R Z4634 u103 103),Z749,Z749⟩,⟨Z1931,(R Z5632 u26 26),Z1931,Z1931⟩,⟨Z2973,(R (R Z6964 u83 83) u105 105),Z2973,Z2973⟩,⟨Z3706,(R (R (R Z7427 u21 21) u85 85) u105 105),Z3706,Z3706⟩⟩,⟨⟨(R u32 Z1209 32),(R Z4980 u26 26),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110),(R (R (R Z6187 u21 21) u74 74) u85 85),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110)⟩,⟨Z3120,(R (R Z7113 u21 21) u85 85),Z3120,Z3120⟩,⟨Z3881,(R (R Z7551 u82 82) u105 105),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4246 u79 79),(R (R (R Z7675 u21 21) u85 85) u116 116),(R Z296 u69 69)⟩,⟨(R u32 Z1523 32),(R Z5248 u79 79),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2406 48),(R Z6650 u105 105),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3333,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z600,(R Z4458 u26 26),(R (R Z7820 u105 105) u116 116),Z600⟩,⟨(R Z1734 u2 2),Z5477,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2773,(R (R Z6820 u21 21) u85 85),Z2773,Z2773⟩,⟨Z3557,(R (R (R Z7337 u21 21) u85 85) u116 116),Z3557,Z3557⟩⟩,⟨⟨Z941,Z4702,Z941,Z941⟩,⟨(R (R Z1975 u98 98) u110 110),Z5733,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨Z2997,(R Z6996 u98 98),Z2997,Z2997⟩,⟨Z3761,Z7453,Z3761,Z3761⟩⟩,⟨⟨(R u96 Z1245 96),(R Z5066 u79 79),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2234,Z6278,Z2234,Z2234⟩,⟨Z3158,Z7141,Z3158,Z3158⟩,⟨Z3994,(R (R (R Z7581 u83 83) u89 89) u105 105),Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4086,(R Z7629 u83 83),(R u65 Z62 65)⟩,⟨Z1380,Z5104,Z1380,Z1380⟩,⟨(R u112 Z2273 112),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3222,(R (R Z7175 u74 74) u83 83),Z3222,Z3222⟩⟩,⟨⟨Z372,Z4314,(R (R Z7699 u89 89) u116 116),Z372⟩,⟨(R u32 Z1578 32),(R Z5305 u79 79),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2474 112),Z6739,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3418,(R (R Z7258 u74 74) u105 105),Z3418,Z3418⟩⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4534,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,⟨Z1851,(R Z5559 u103 103),Z1851,Z1851⟩,⟨Z2807,Z6858,Z2807,Z2807⟩,⟨Z3635,Z7367,Z3635,Z3635⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z4769 u79 79),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u48 Z2050 48),Z5869,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3046 u115 115),(R (R Z7070 u21 21) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z3831,(R (R (R Z7507 u21 21) u82 82) u85 85),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4147,(R (R (R Z7647 u21 21) u85 85) u98 98),(R Z190 u67 67)⟩,⟨(R u96 Z1440 96),Z5143,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2314,(R (R Z6474 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3254,(R Z7193 u74 74),Z3254,Z3254⟩⟩,⟨⟨Z405,Z4378,(R (R Z7720 u89 89) u116 116),Z405⟩,⟨(R u32 Z1633 32),Z5375,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2520 113),(R Z6768 u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3455,(R Z7292 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z4590 u103 103),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1887,(R Z5597 u26 26),Z1887,Z1887⟩,⟨(R Z2887 u116 116),(R (R Z6906 u74 74) u89 89),(R Z2887 u116 116),(R Z2887 u116 116)⟩,⟨Z3670,(R Z7410 u82 82),Z3670,Z3670⟩⟩,⟨⟨Z1168,(R (R Z4929 u79 79) u103 103),Z1168,Z1168⟩,⟨Z2144,(R Z6063 u98 98),Z2144,Z2144⟩,⟨(R Z3099 u116 116),(R Z7099 u83 83),(R Z3099 u116 116),(R Z3099 u116 116)⟩,⟨Z3866,(R (R Z7526 u82 82) u98 98),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z267,(R Z4212 u79 79),(R (R Z7663 u21 21) u85 85),Z267⟩,⟨Z1485,(R (R Z5209 u26 26) u79 79),Z1485,Z1485⟩,⟨(R u48 Z2352 48),(R Z6556 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3317,(R (R Z7212 u74 74) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R (R Z559 u67 67) u79 79),(R Z4430 u26 26),Z7775,(R (R Z559 u67 67) u79 79)⟩,⟨(R u96 Z1654 96),(R Z5438 u26 26),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2698 49),(R Z6802 u82 82),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3503,(R (R Z7322 u83 83) u98 98),Z3503,Z3503⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4650,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1941,(R Z5638 u26 26),Z1941,Z1941⟩,⟨Z2983,(R (R Z6973 u21 21) u85 85),Z2983,Z2983⟩,⟨Z3716,(R (R Z7432 u21 21) u85 85),Z3716,Z3716⟩⟩,⟨⟨(R u32 Z1216 32),(R Z4985 u26 26),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2203,(R Z6202 u74 74),Z2203,Z2203⟩,⟨Z3132,(R (R Z7117 u21 21) u85 85),Z3132,Z3132⟩,⟨Z3885,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z302,Z4260,(R (R Z7680 u21 21) u85 85),Z302⟩,⟨(R u96 Z1546 96),(R (R Z5260 u79 79) u103 103),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2410 48),Z6676,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3351,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3351,Z3351⟩⟩,⟨⟨(R Z614 u74 74),Z4470,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1765,Z5489,Z1765,Z1765⟩,⟨Z2777,(R (R Z6824 u21 21) u85 85),Z2777,Z2777⟩,⟨Z3572,(R (R Z7341 u21 21) u85 85),Z3572,Z3572⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4714,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1992,Z5745,Z1992,Z1992⟩,⟨Z3006,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3006,Z3006⟩,⟨Z3765,Z7464,Z3765,Z3765⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u26 26) u57 57),(R Z5070 u79 79),(R (R (R Z1279 u9 9) u26 26) u57 57),(R (R (R Z1279 u9 9) u26 26) u57 57)⟩,⟨(R Z2238 u105 105),(R Z6311 u98 98),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3175,(R Z7146 u116 116),Z3175,Z3175⟩,⟨Z4014,(R (R (R Z7591 u83 83) u98 98) u116 116),Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4102,(R (R (R Z7635 u21 21) u85 85) u89 89),Z160⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z5118 u26 26),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 Z2280 112),(R (R (R Z6456 u21 21) u85 85) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3229,(R Z7179 u74 74),Z3229,Z3229⟩⟩,⟨⟨Z379,Z4322,(R Z7704 u89 89),Z379⟩,⟨(R u32 Z1582 32),Z5321,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2482 112),Z6744,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3428,(R (R Z7266 u74 74) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4546,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5568,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z6870 u116 116),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3642,(R (R Z7377 u105 105) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z1114,(R Z4800 u26 26),Z1114,Z1114⟩,⟨(R u112 Z2073 112),Z5923,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3051 u115 115),(R Z7076 u116 116),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z3848,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4166,(R (R (R Z7651 u21 21) u85 85) u98 98),(R u1 Z199 1)⟩,⟨(R u96 Z1450 96),Z5147,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2335,(R (R Z6482 u21 21) u85 85),Z2335,Z2335⟩,⟨Z3260,(R Z7198 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u26 26),(R Z4392 u103 103),(R Z7737 u98 98),(R (R (R Z480 u2 2) u9 9) u26 26)⟩,⟨(R u32 Z1642 32),(R Z5394 u103 103),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2645,(R Z6772 u105 105),Z2645,Z2645⟩,⟨Z3462,(R Z7297 u98 98),Z3462,Z3462⟩⟩,⟨⟨Z736,Z4606,Z736,Z736⟩,⟨Z1894,(R Z5603 u26 26),Z1894,Z1894⟩,⟨(R u113 Z2921 113),(R (R Z6934 u21 21) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3680,(R (R Z7416 u83 83) u105 105),Z3680,Z3680⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4946,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2154,(R (R Z6123 u21 21) u85 85),Z2154,Z2154⟩,⟨(R Z3104 u116 116),(R Z7104 u83 83),(R Z3104 u116 116),(R Z3104 u116 116)⟩,⟨Z3873,(R (R Z7533 u82 82) u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z286,(R Z4226 u79 79),(R (R (R (R Z7667 u21 21) u85 85) u105 105) u116 116),Z286⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z5217 u79 79),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2362 48),(R Z6602 u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3321,(R (R Z7219 u74 74) u83 83),Z3321,Z3321⟩⟩,⟨⟨(R (R Z564 u67 67) u79 79),(R (R Z4438 u26 26) u103 103),(R Z7783 u116 116),(R (R Z564 u67 67) u79 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5447,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2748,(R (R Z6808 u83 83) u98 98),Z2748,Z2748⟩,⟨Z3515,(R (R Z7326 u83 83) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4666,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1950,(R Z5649 u26 26),Z1950,Z1950⟩,⟨Z2989,(R (R Z6977 u21 21) u85 85),Z2989,Z2989⟩,⟨Z3733,(R Z7441 u89 89),Z3733,Z3733⟩⟩,⟨⟨(R u96 Z1229 96),(R Z5057 u79 79),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2209,(R Z6221 u74 74),Z2209,Z2209⟩,⟨Z3138,(R Z7124 u89 89),Z3138,Z3138⟩,⟨Z3931,(R (R (R (R Z7571 u21 21) u83 83) u85 85) u105 105),Z3931,Z3931⟩⟩⟩,⟨⟨⟨Z314,Z4270,(R (R Z7685 u21 21) u85 85),Z314⟩,⟨(R u96 Z1556 96),(R Z5264 u79 79),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2433 112),Z6712,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3372,(R (R (R Z7238 u74 74) u89 89) u98 98),Z3372,Z3372⟩⟩,⟨⟨Z621,Z4486,Z621,Z621⟩,⟨(R (R Z1791 u3 3) u51 51),Z5503,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R Z2782 u117 117),(R (R Z6828 u21 21) u85 85),(R Z2782 u117 117),(R Z2782 u117 117)⟩,⟨Z3595,(R (R Z7346 u89 89) u105 105),Z3595,Z3595⟩⟩,⟨⟨Z992,Z4726,Z992,Z992⟩,⟨Z1998,(R Z5765 u103 103),Z1998,Z1998⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7049 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3773,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3773,Z3773⟩⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z5078,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2242,(R (R (R Z6354 u21 21) u82 82) u85 85),Z2242,Z2242⟩,⟨Z3182,(R (R Z7152 u105 105) u116 116),Z3182,Z3182⟩,⟨Z4034,(R (R Z7598 u83 83) u105 105),Z4034,Z4034⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4066,(R (R Z7605 u83 83) u105 105),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1362,Z5092,Z1362,Z1362⟩,⟨(R u48 Z2253 48),(R (R (R Z6402 u21 21) u83 83) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3202,(R Z7159 u116 116),Z3202,Z3202⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),Z4286,(R (R (R Z7691 u89 89) u98 98) u116 116),(R (R (R Z347 u67 67) u69 69) u79 79)⟩,⟨(R u96 Z1561 96),(R Z5272 u79 79),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2461 48),Z6726,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3393,(R (R Z7243 u74 74) u89 89),Z3393,Z3393⟩⟩,⟨⟨Z632,Z4506,Z632,Z632⟩,⟨Z1821,Z5540,Z1821,Z1821⟩,⟨Z2789,(R (R Z6841 u98 98) u105 105),Z2789,Z2789⟩,⟨Z3616,(R Z7357 u98 98),Z3616,Z3616⟩⟩,⟨⟨Z1005,(R Z4743 u103 103),Z1005,Z1005⟩,⟨(R u48 Z2035 48),Z5811,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3031,(R (R Z7056 u21 21) u85 85),Z3031,Z3031⟩,⟨Z3813,(R (R Z7499 u82 82) u83 83),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z180,(R Z4123 u79 79),(R (R (R Z7640 u21 21) u85 85) u89 89),Z180⟩,⟨Z1413,Z5127,Z1413,Z1413⟩,⟨Z2295,(R (R Z6463 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3236,(R Z7184 u74 74),Z3236,Z3236⟩⟩,⟨⟨Z391,Z4346,(R Z7711 u89 89),Z391⟩,⟨(R u96 Z1605 96),(R Z5343 u26 26),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2501 49),(R Z6759 u74 74),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3436,(R (R Z7275 u74 74) u105 105),Z3436,Z3436⟩⟩,⟨⟨Z679,Z4562,Z679,Z679⟩,⟨Z1874,Z5585,Z1874,Z1874⟩,⟨Z2861,(R Z6895 u116 116),Z2861,Z2861⟩,⟨Z3654,Z7395,Z3654,Z3654⟩⟩,⟨⟨Z1141,(R Z4904 u79 79),Z1141,Z1141⟩,⟨(R Z2105 u9 9),(R Z5990 u98 98),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3075,(R Z7087 u82 82),Z3075,Z3075⟩,⟨Z3858,(R (R (R Z7516 u82 82) u89 89) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),(R Z4190 u79 79),(R (R Z7656 u21 21) u85 85),(R Z218 u21 21)⟩,⟨(R u96 Z1458 96),Z5178,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2343 u105 105) u110 110),(R Z6524 u89 89),(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z518,Z4406,(R (R Z7753 u98 98) u105 105),Z518⟩,⟨(R u96 Z1647 96),(R Z5431 u26 26),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6787 u116 116),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3488,(R (R Z7310 u82 82) u98 98),Z3488,Z3488⟩⟩,⟨⟨Z745,(R Z4626 u103 103),Z745,Z745⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5618 u26 26),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z2958,(R (R Z6961 u83 83) u98 98),Z2958,Z2958⟩,⟨Z3701,(R (R (R Z7424 u21 21) u85 85) u98 98),Z3701,Z3701⟩⟩,⟨⟨Z1201,Z4960,Z1201,Z1201⟩,⟨(R (R (R Z2183 u98 98) u105 105) u110 110),Z6158,(R (R (R Z2183 u98 98) u105 105) u110 110),(R (R (R Z2183 u98 98) u105 105) u110 110)⟩,⟨Z3114,(R (R Z7110 u21 21) u85 85),Z3114,Z3114⟩,⟨Z3878,(R (R Z7547 u82 82) u105 105),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z293,(R Z4236 u79 79),(R (R (R Z7672 u21 21) u85 85) u105 105),Z293⟩,⟨Z1519,(R (R Z5241 u26 26) u79 79),Z1519,Z1519⟩,⟨(R u48 Z2403 48),Z6618,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3326,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z590,(R Z4450 u26 26),(R Z7801 u105 105),Z590⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5460,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2757 u50 50),(R Z6816 u83 83),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3540,(R (R Z7334 u21 21) u85 85),Z3540,Z3540⟩⟩,⟨⟨(R (R Z905 u26 26) u50 50),Z4690,(R (R Z905 u26 26) u50 50),(R (R Z905 u26 26) u50 50)⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z5727 u103 103),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z2994,(R (R Z6982 u89 89) u98 98),Z2994,Z2994⟩,⟨Z3758,(R Z7448 u98 98),Z3758,Z3758⟩⟩,⟨⟨(R u96 Z1241 96),(R Z5063 u79 79),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2225,(R Z6270 u116 116),Z2225,Z2225⟩,⟨(R Z3155 u117 117),(R Z7136 u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩,⟨(R Z3982 u79 79),(R (R (R Z7576 u21 21) u83 83) u85 85),(R Z3982 u79 79),(R Z3982 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4078,(R (R Z7617 u83 83) u105 105),(R u65 Z31 65)⟩,⟨Z1374,Z5097,Z1374,Z1374⟩,⟨(R u48 Z2260 48),(R (R Z6428 u83 83) u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3208 u110 110),Z7167,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z353,Z4302,(R (R Z7696 u89 89) u98 98),Z353⟩,⟨(R u32 Z1575 32),(R Z5298 u79 79),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2469 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3399,(R (R Z7248 u74 74) u98 98),Z3399,Z3399⟩⟩,⟨⟨(R Z644 u9 9),(R Z4522 u103 103),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1834,Z5548,Z1834,Z1834⟩,⟨Z2797,(R Z6850 u116 116),Z2797,Z2797⟩,⟨Z3620,(R Z7361 u98 98),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z4761,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R u48 Z2045 48),(R Z5836 u103 103),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3038,Z7060,Z3038,Z3038⟩,⟨Z3828,(R (R (R Z7504 u21 21) u82 82) u85 85),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z187,Z4134,(R (R (R Z7644 u21 21) u85 85) u98 98),Z187⟩,⟨(R u32 Z1430 32),(R Z5140 u103 103),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2311,(R (R (R Z6468 u21 21) u85 85) u105 105),Z2311,Z2311⟩,⟨Z3251,(R (R Z7189 u74 74) u83 83),Z3251,Z3251⟩⟩,⟨⟨Z401,Z4366,(R (R Z7716 u89 89) u105 105),Z401⟩,⟨(R u32 Z1629 32),Z5357,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2510 113),(R Z6765 u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3451,(R (R Z7281 u74 74) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z695,Z4578,Z695,Z695⟩,⟨Z1881,(R Z5589 u26 26),Z1881,Z1881⟩,⟨Z2869,(R (R Z6903 u74 74) u82 82),Z2869,Z2869⟩,⟨Z3663,(R Z7403 u82 82),Z3663,Z3663⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z4923 u79 79),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2136,(R (R Z6054 u21 21) u85 85),Z2136,Z2136⟩,⟨Z3082,(R (R (R Z7095 u21 21) u83 83) u85 85),Z3082,Z3082⟩,⟨Z3862,(R (R Z7523 u82 82) u98 98),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z261,(R Z4206 u79 79),(R (R (R Z7660 u21 21) u85 85) u105 105),Z261⟩,⟨Z1476,Z5186,Z1476,Z1476⟩,⟨(R u48 Z2349 48),(R (R Z6541 u98 98) u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7209 u74 74) u82 82) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z4422 u26 26),(R Z7770 u116 116),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1651 96),(R (R Z5435 u26 26) u103 103),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u49 Z2687 49),(R Z6797 u82 82),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3496,(R Z7316 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z777,(R Z4638 u103 103),Z777,Z777⟩,⟨Z1934,(R Z5634 u26 26),Z1934,Z1934⟩,⟨Z2978,(R Z6966 u83 83),Z2978,Z2978⟩,⟨Z3708,(R (R (R Z7428 u21 21) u85 85) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u32 Z1210 32),(R Z4981 u26 26),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u110 110),(R (R (R Z6188 u21 21) u74 74) u85 85),(R (R (R Z2188 u74 74) u98 98) u110 110),(R (R (R Z2188 u74 74) u98 98) u110 110)⟩,⟨Z3121,(R (R Z7114 u21 21) u85 85),Z3121,Z3121⟩,⟨Z3882,(R (R Z7552 u82 82) u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4250 u79 79),(R (R (R Z7676 u21 21) u85 85) u116 116),(R Z297 u69 69)⟩,⟨(R u32 Z1533 32),(R Z5253 u79 79),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2407 48),(R Z6652 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3335,(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),Z3335,Z3335⟩⟩,⟨⟨Z611,(R Z4462 u26 26),(R (R Z7821 u105 105) u116 116),Z611⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z5483 u103 103),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2774,(R (R Z6821 u21 21) u85 85),Z2774,Z2774⟩,⟨Z3559,(R (R Z7338 u21 21) u85 85),Z3559,Z3559⟩⟩,⟨⟨(R Z958 u51 51),Z4706,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R (R Z1976 u98 98) u110 110),Z5738,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨Z2998,Z7001,Z2998,Z2998⟩,⟨Z3762,(R Z7454 u105 105),Z3762,Z3762⟩⟩,⟨⟨(R u96 Z1247 96),(R Z5067 u79 79),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2235,Z6292,Z2235,Z2235⟩,⟨Z3163,Z7142,Z3163,Z3163⟩,⟨(R Z3998 u26 26),(R (R (R Z7582 u83 83) u89 89) u116 116),(R Z3998 u26 26),(R Z3998 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z4090 u103 103),(R Z7630 u83 83),Z141⟩,⟨Z1385,Z5114,Z1385,Z1385⟩,⟨(R u112 Z2274 112),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3223,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3223,Z3223⟩⟩,⟨⟨Z374,(R Z4318 u26 26),(R Z7701 u89 89),Z374⟩,⟨(R u32 Z1579 32),(R Z5306 u79 79),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2475 112),(R Z6741 u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3420,(R Z7260 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4536,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z5563 u103 103),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R Z2813 u51 51),(R (R Z6863 u105 105) u116 116),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3637,Z7368,Z3637,Z3637⟩⟩,⟨⟨Z1095,(R Z4773 u79 79),Z1095,Z1095⟩,⟨(R u112 Z2067 112),Z5879,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3047 u115 115),(R Z7072 u98 98),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z3832,(R (R (R Z7508 u21 21) u82 82) u85 85),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4148,(R (R (R Z7648 u21 21) u85 85) u98 98),(R Z191 u67 67)⟩,⟨(R u96 Z1444 96),Z5144,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2315,(R (R Z6476 u21 21) u85 85),Z2315,Z2315⟩,⟨Z3255,(R Z7194 u74 74),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z443 65),Z4382,(R (R Z7721 u89 89) u116 116),(R u65 Z443 65)⟩,⟨(R u32 Z1636 32),Z5384,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),(R Z6769 u98 98),(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3456,(R Z7294 u83 83),Z3456,Z3456⟩⟩,⟨⟨(R Z721 u110 110),Z4594,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1891,(R Z5598 u26 26),Z1891,Z1891⟩,⟨Z2890,(R (R Z6907 u74 74) u98 98),Z2890,Z2890⟩,⟨Z3672,(R (R (R Z7411 u21 21) u83 83) u85 85),Z3672,Z3672⟩⟩,⟨⟨(R Z1172 u21 21),(R Z4932 u79 79),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2145,(R Z6064 u98 98),Z2145,Z2145⟩,⟨(R Z3100 u116 116),(R (R Z7100 u83 83) u105 105),(R Z3100 u116 116),(R Z3100 u116 116)⟩,⟨Z3868,(R (R Z7528 u82 82) u98 98),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z4214 u79 79),(R (R Z7664 u21 21) u85 85),(R Z269 u2 2)⟩,⟨(R Z1490 u21 21),(R Z5211 u79 79),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2359 48),(R Z6557 u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3318,(R (R (R (R Z7215 u21 21) u74 74) u83 83) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R (R Z560 u67 67) u79 79),(R Z4432 u26 26),(R (R Z7776 u105 105) u116 116),(R (R Z560 u67 67) u79 79)⟩,⟨(R u96 Z1655 96),(R Z5439 u26 26),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2734,(R Z6804 u82 82),Z2734,Z2734⟩,⟨Z3505,(R Z7323 u83 83),Z3505,Z3505⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4654,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1942,(R Z5642 u26 26),Z1942,Z1942⟩,⟨Z2984,(R (R Z6974 u21 21) u85 85),Z2984,Z2984⟩,⟨Z3719,(R (R Z7433 u21 21) u85 85),Z3719,Z3719⟩⟩,⟨⟨(R u32 Z1218 32),(R Z4990 u26 26),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2204,(R (R Z6205 u74 74) u105 105),Z2204,Z2204⟩,⟨Z3134,(R (R Z7118 u89 89) u98 98),Z3134,Z3134⟩,⟨Z3886,(R (R (R (R Z7568 u21 21) u83 83) u85 85) u98 98),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z308,(R Z4262 u26 26),(R (R Z7681 u21 21) u85 85),Z308⟩,⟨(R u96 Z1547 96),(R Z5261 u79 79),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2411 48),Z6682,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3352,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3352,Z3352⟩⟩,⟨⟨Z616,Z4474,Z616,Z616⟩,⟨Z1770,Z5490,Z1770,Z1770⟩,⟨Z2778,(R (R Z6825 u21 21) u85 85),Z2778,Z2778⟩,⟨Z3589,(R (R Z7342 u21 21) u85 85),Z3589,Z3589⟩⟩,⟨⟨Z989,Z4715,Z989,Z989⟩,⟨Z1993,Z5746,Z1993,Z1993⟩,⟨Z3009,(R Z7044 u74 74),Z3009,Z3009⟩,⟨Z3767,Z7466,Z3767,Z3767⟩⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R Z5071 u79 79),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R Z2239 u105 105),Z6315,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3179,Z7147,Z3179,Z3179⟩,⟨(R Z4018 u103 103),(R (R Z7594 u83 83) u98 98),(R Z4018 u103 103),(R Z4018 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4106,(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),Z161⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z5120 u26 26),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 Z2281 112),(R (R Z6458 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3232,(R Z7180 u74 74),Z3232,Z3232⟩⟩,⟨⟨Z380,Z4330,(R (R Z7706 u89 89) u116 116),Z380⟩,⟨(R u96 Z1599 96),Z5330,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2483 112),(R (R Z6750 u74 74) u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3430,(R Z7267 u74 74),Z3430,Z3430⟩⟩,⟨⟨Z671,Z4550,Z671,Z671⟩,⟨(R Z1869 u116 116),Z5571,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R (R Z2836 u103 103) u115 115) u117 117),(R Z6872 u116 116),(R (R (R Z2836 u103 103) u115 115) u117 117),(R (R (R Z2836 u103 103) u115 115) u117 117)⟩,⟨Z3644,(R Z7380 u105 105),Z3644,Z3644⟩⟩,⟨⟨Z1115,Z4802,Z1115,Z1115⟩,⟨(R u112 Z2074 112),Z5951,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3052,Z7078,Z3052,Z3052⟩,⟨Z3849,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4170,(R (R Z7652 u21 21) u85 85),(R u1 Z201 1)⟩,⟨(R u96 Z1451 96),Z5158,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2336,(R (R Z6484 u21 21) u85 85),Z2336,Z2336⟩,⟨Z3261,(R Z7199 u74 74),Z3261,Z3261⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4394,(R Z7739 u98 98),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1643 96),Z5397,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2646,(R Z6773 u116 116),Z2646,Z2646⟩,⟨Z3463,Z7305,Z3463,Z3463⟩⟩,⟨⟨Z737,Z4610,Z737,Z737⟩,⟨Z1896,(R Z5607 u26 26),Z1896,Z1896⟩,⟨(R u113 Z2924 113),(R (R (R Z6947 u21 21) u82 82) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3682,(R Z7419 u83 83),Z3682,Z3682⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z4953 u26 26),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2156,(R (R Z6124 u21 21) u85 85),Z2156,Z2156⟩,⟨Z3105,(R Z7105 u83 83),Z3105,Z3105⟩,⟨Z3874,(R Z7537 u82 82),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z287,(R Z4230 u79 79),(R (R (R Z7668 u21 21) u85 85) u105 105),Z287⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5224 u79 79),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2363 48),(R Z6608 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3322,(R (R (R Z7220 u74 74) u83 83) u105 105),Z3322,Z3322⟩⟩,⟨⟨Z565,(R Z4442 u26 26),(R Z7784 u116 116),Z565⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5449,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2749,(R Z6809 u83 83),Z2749,Z2749⟩,⟨Z3528,(R Z7328 u83 83),Z3528,Z3528⟩⟩,⟨⟨Z830,Z4674,Z830,Z830⟩,⟨Z1953,(R Z5652 u26 26),Z1953,Z1953⟩,⟨Z2990,(R (R Z6978 u21 21) u85 85),Z2990,Z2990⟩,⟨Z3735,(R Z7442 u89 89),Z3735,Z3735⟩⟩,⟨⟨(R u96 Z1232 96),(R Z5058 u79 79),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2212,(R Z6222 u74 74),Z2212,Z2212⟩,⟨Z3141,(R (R Z7130 u98 98) u105 105),Z3141,Z3141⟩,⟨Z3951,(R (R (R (R Z7572 u21 21) u83 83) u85 85) u116 116),Z3951,Z3951⟩⟩⟩,⟨⟨⟨Z315,Z4274,(R (R Z7687 u21 21) u85 85),Z315⟩,⟨(R u96 Z1557 96),(R Z5265 u79 79),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6717 u82 82),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3375,(R (R Z7239 u74 74) u89 89),Z3375,Z3375⟩⟩,⟨⟨Z622,Z4490,Z622,Z622⟩,⟨(R (R Z1812 u103 103) u115 115),(R Z5524 u103 103),(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,⟨(R Z2783 u117 117),(R (R Z6832 u89 89) u105 105),(R Z2783 u117 117),(R Z2783 u117 117)⟩,⟨Z3596,(R (R Z7347 u89 89) u116 116),Z3596,Z3596⟩⟩,⟨⟨Z993,(R Z4734 u79 79),Z993,Z993⟩,⟨Z2001,(R Z5767 u103 103),Z2001,Z2001⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7050 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3774,(R (R (R Z7491 u82 82) u83 83) u98 98),Z3774,Z3774⟩⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5083,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2243 48),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3184,(R Z7154 u105 105),Z3184,Z3184⟩,⟨Z4046,(R (R Z7599 u83 83) u116 116),Z4046,Z4046⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4070 u26 26),(R Z7608 u83 83),(R u65 Z21 65)⟩,⟨Z1363,Z5093,Z1363,Z1363⟩,⟨(R u48 Z2254 48),(R (R (R Z6403 u21 21) u83 83) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3205 u110 110),(R Z7160 u116 116),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R (R (R Z348 u67 67) u69 69) u79 79) u103 103),Z4290,(R (R Z7692 u89 89) u98 98),(R (R (R (R Z348 u67 67) u69 69) u79 79) u103 103)⟩,⟨Z1572,(R Z5280 u79 79),Z1572,Z1572⟩,⟨(R u48 Z2462 48),Z6732,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3394,(R (R Z7245 u74 74) u89 89),Z3394,Z3394⟩⟩,⟨⟨Z633,Z4510,Z633,Z633⟩,⟨Z1822,Z5541,Z1822,Z1822⟩,⟨Z2791,(R (R Z6842 u98 98) u116 116),Z2791,Z2791⟩,⟨Z3617,(R Z7358 u98 98),Z3617,Z3617⟩⟩,⟨⟨Z1014,(R Z4751 u79 79),Z1014,Z1014⟩,⟨(R u48 Z2038 48),Z5812,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3032,(R Z7057 u89 89),Z3032,Z3032⟩,⟨Z3823,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z184,(R Z4124 u79 79),(R (R (R Z7641 u21 21) u85 85) u89 89),Z184⟩,⟨(R u32 Z1418 32),Z5133,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2302,(R (R Z6464 u21 21) u85 85),Z2302,Z2302⟩,⟨Z3248,(R Z7185 u74 74),Z3248,Z3248⟩⟩,⟨⟨Z392,Z4350,(R (R (R Z7712 u89 89) u105 105) u116 116),Z392⟩,⟨(R u96 Z1607 96),(R Z5345 u26 26),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6761 u74 74),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3437,(R (R Z7278 u74 74) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z680,Z4566,Z680,Z680⟩,⟨Z1875,Z5586,Z1875,Z1875⟩,⟨Z2864,Z6896,Z2864,Z2864⟩,⟨Z3656,(R (R (R Z7399 u21 21) u82 82) u85 85),Z3656,Z3656⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4910,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6008 u116 116),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3077,(R (R Z7088 u82 82) u105 105),Z3077,Z3077⟩,⟨Z3859,(R (R Z7517 u82 82) u89 89),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z247,(R Z4194 u79 79),(R (R Z7657 u21 21) u85 85),Z247⟩,⟨Z1463,Z5183,Z1463,Z1463⟩,⟨(R (R Z2344 u105 105) u110 110),(R Z6532 u89 89),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7205 u74 74) u82 82) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z519,Z4410,(R (R Z7755 u98 98) u116 116),Z519⟩,⟨(R u96 Z1648 96),(R Z5432 u26 26),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6794 u21 21) u82 82) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3489,(R Z7311 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z747,(R Z4628 u103 103),Z747,Z747⟩,⟨Z1924,(R Z5619 u26 26),Z1924,Z1924⟩,⟨(R (R (R Z2970 u26 26) u50 50) u57 57),(R Z6962 u83 83),(R (R (R Z2970 u26 26) u50 50) u57 57),(R (R (R Z2970 u26 26) u50 50) u57 57)⟩,⟨Z3703,(R (R Z7425 u21 21) u85 85),Z3703,Z3703⟩⟩,⟨⟨(R u32 Z1203 32),(R Z4971 u103 103),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R (R Z2184 u74 74) u98 98) u105 105) u110 110),(R (R (R Z6185 u21 21) u74 74) u85 85),(R (R (R (R Z2184 u74 74) u98 98) u105 105) u110 110),(R (R (R (R Z2184 u74 74) u98 98) u105 105) u110 110)⟩,⟨Z3115,(R (R (R Z7111 u21 21) u85 85) u105 105),Z3115,Z3115⟩,⟨Z3879,(R (R Z7549 u82 82) u105 105),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4238 u79 79),(R (R (R Z7673 u21 21) u85 85) u116 116),(R Z294 u69 69)⟩,⟨(R u32 Z1521 32),(R (R Z5242 u26 26) u79 79),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2404 48),(R (R Z6632 u105 105) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3327,(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),Z3327,Z3327⟩⟩,⟨⟨Z591,(R Z4452 u26 26),(R Z7804 u116 116),Z591⟩,⟨Z1723,Z5468,Z1723,Z1723⟩,⟨Z2771,(R (R (R Z6818 u21 21) u85 85) u89 89),Z2771,Z2771⟩,⟨Z3553,(R (R Z7335 u21 21) u85 85),Z3553,Z3553⟩⟩,⟨⟨(R (R (R Z907 u2 2) u26 26) u50 50),Z4694,(R (R (R Z907 u2 2) u26 26) u50 50),(R (R (R Z907 u2 2) u26 26) u50 50)⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z5728 u103 103),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z2995,(R (R Z6985 u89 89) u105 105),Z2995,Z2995⟩,⟨Z3759,(R Z7451 u98 98),Z3759,Z3759⟩⟩,⟨⟨(R u96 Z1242 96),(R Z5064 u79 79),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2232,(R Z6272 u116 116),Z2232,Z2232⟩,⟨(R Z3156 u117 117),(R Z7138 u105 105),(R Z3156 u117 117),(R Z3156 u117 117)⟩,⟨Z3986,(R (R (R Z7577 u21 21) u83 83) u85 85),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4080,(R (R Z7619 u83 83) u116 116),(R u65 Z32 65)⟩,⟨Z1375,Z5100,Z1375,Z1375⟩,⟨(R u48 Z2261 48),(R Z6446 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3210 u110 110),Z7168,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z354,Z4306,(R Z7697 u89 89),Z354⟩,⟨(R u32 Z1576 32),(R Z5303 u79 79),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2471 48),(R Z6737 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3412,(R (R (R Z7251 u74 74) u98 98) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z654,Z4526,Z654,Z654⟩,⟨Z1843,Z5550,Z1843,Z1843⟩,⟨Z2801,Z6854,Z2801,Z2801⟩,⟨Z3632,(R Z7363 u105 105),Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z4763,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R u48 Z2047 48),(R Z5837 u103 103),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3041,Z7064,Z3041,Z3041⟩,⟨Z3829,(R (R (R (R Z7505 u21 21) u82 82) u85 85) u105 105),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z4138 u26 26),(R (R (R (R Z7645 u21 21) u85 85) u98 98) u105 105),(R Z188 u67 67)⟩,⟨(R u32 Z1431 32),Z5141,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2312,(R (R (R Z6470 u21 21) u85 85) u116 116),Z2312,Z2312⟩,⟨Z3252,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3252,Z3252⟩⟩,⟨⟨Z403,(R Z4370 u26 26),(R (R Z7718 u89 89) u116 116),Z403⟩,⟨(R u32 Z1631 32),Z5368,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u113 Z2518 113),(R Z6766 u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3452,(R (R Z7282 u74 74) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z697,Z4582,Z697,Z697⟩,⟨Z1885,(R Z5591 u26 26),Z1885,Z1885⟩,⟨Z2870,(R (R Z6904 u74 74) u83 83),Z2870,Z2870⟩,⟨Z3665,(R (R Z7404 u82 82) u105 105),Z3665,Z3665⟩⟩,⟨⟨Z1148,(R (R Z4924 u26 26) u79 79),Z1148,Z1148⟩,⟨Z2138,(R (R Z6056 u21 21) u85 85),Z2138,Z2138⟩,⟨Z3088,(R (R Z7096 u83 83) u89 89),Z3088,Z3088⟩,⟨Z3863,(R (R (R Z7524 u82 82) u98 98) u105 105),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z262,(R Z4210 u79 79),(R (R (R Z7661 u21 21) u85 85) u116 116),Z262⟩,⟨Z1478,(R Z5197 u79 79),Z1478,Z1478⟩,⟨(R u48 Z2350 48),(R (R Z6543 u98 98) u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7210 u74 74) u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z4424 u26 26),Z7771,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1652 96),(R Z5436 u26 26),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u49 Z2692 49),(R Z6798 u82 82),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3498,(R Z7318 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z4642 u103 103),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1936,(R Z5636 u26 26),Z1936,Z1936⟩,⟨Z2979,(R (R (R Z6971 u21 21) u85 85) u89 89),Z2979,Z2979⟩,⟨Z3710,(R (R Z7429 u21 21) u85 85),Z3710,Z3710⟩⟩,⟨⟨(R u32 Z1212 32),(R Z4982 u26 26),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2189,(R (R Z6193 u74 74) u98 98),Z2189,Z2189⟩,⟨Z3125,(R (R Z7115 u21 21) u85 85),Z3125,Z3125⟩,⟨Z3883,(R (R Z7553 u82 82) u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4254,(R (R (R Z7677 u21 21) u85 85) u116 116),(R Z298 u69 69)⟩,⟨(R u32 Z1534 32),(R Z5258 u79 79),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2408 48),(R Z6664 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3337,(R (R (R (R Z7232 u21 21) u74 74) u85 85) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z612 u74 74),(R Z4466 u26 26),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1736 u2 2) u50 50),(R Z5484 u103 103),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2775,(R (R (R Z6822 u21 21) u85 85) u105 105),Z2775,Z2775⟩,⟨Z3560,(R (R Z7339 u21 21) u85 85),Z3560,Z3560⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4710,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1989,Z5743,Z1989,Z1989⟩,⟨Z2999,Z7027,Z2999,Z2999⟩,⟨Z3763,Z7459,Z3763,Z3763⟩⟩,⟨⟨Z1250,(R Z5068 u79 79),Z1250,Z1250⟩,⟨(R Z2236 u105 105),(R (R Z6302 u21 21) u85 85),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3165,Z7143,Z3165,Z3165⟩,⟨Z4002,(R (R Z7589 u83 83) u98 98),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4094,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z158⟩,⟨Z1396,(R Z5116 u26 26),Z1396,Z1396⟩,⟨(R u112 Z2275 112),(R (R (R Z6453 u21 21) u85 85) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3225,(R (R Z7177 u74 74) u89 89),Z3225,Z3225⟩⟩,⟨⟨Z377,(R Z4319 u26 26),(R Z7702 u89 89),Z377⟩,⟨(R u32 Z1580 32),(R Z5314 u26 26),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2476 112),(R Z6742 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3424,(R Z7262 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4538,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,⟨(R Z1866 u98 98),(R Z5564 u103 103),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2822,(R Z6867 u105 105),Z2822,Z2822⟩,⟨Z3639,(R Z7370 u105 105),Z3639,Z3639⟩⟩,⟨⟨Z1112,(R Z4775 u79 79),Z1112,Z1112⟩,⟨(R u112 Z2070 112),(R (R Z5907 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3049 u115 115),Z7073,(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z3842,(R (R (R Z7509 u21 21) u82 82) u85 85),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4154,(R (R (R Z7649 u21 21) u85 85) u98 98),(R Z192 u67 67)⟩,⟨(R u96 Z1445 96),Z5145,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2318,(R (R Z6478 u21 21) u85 85),Z2318,Z2318⟩,⟨Z3256,(R (R Z7196 u74 74) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4386,(R Z7730 u89 89),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u32 Z1638 32),Z5386,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2553 113),Z6770,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3458,(R (R Z7295 u21 21) u85 85),Z3458,Z3458⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4602,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1892,(R Z5601 u26 26),Z1892,Z1892⟩,⟨(R Z2891 u116 116),(R (R Z6910 u74 74) u105 105),(R Z2891 u116 116),(R Z2891 u116 116)⟩,⟨Z3675,(R (R Z7412 u83 83) u89 89),Z3675,Z3675⟩⟩,⟨⟨Z1184,Z4937,Z1184,Z1184⟩,⟨Z2146,(R Z6102 u74 74),Z2146,Z2146⟩,⟨Z3101,(R (R Z7101 u83 83) u116 116),Z3101,Z3101⟩,⟨Z3869,(R (R Z7529 u82 82) u98 98),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4218 u79 79),(R (R Z7665 u21 21) u85 85),(R Z272 u2 2)⟩,⟨Z1502,(R Z5213 u79 79),Z1502,Z1502⟩,⟨(R u48 Z2360 48),(R Z6561 u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3319,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3319,Z3319⟩⟩,⟨⟨(R Z562 u67 67),(R Z4434 u26 26),(R Z7780 u105 105),(R Z562 u67 67)⟩,⟨(R u96 Z1656 96),(R Z5440 u26 26),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2736,(R (R (R Z6806 u21 21) u83 83) u85 85),Z2736,Z2736⟩,⟨Z3506,(R Z7324 u83 83),Z3506,Z3506⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4658,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1943,(R Z5646 u26 26),Z1943,Z1943⟩,⟨Z2985,(R (R (R Z6975 u21 21) u85 85) u105 105),Z2985,Z2985⟩,⟨Z3721,(R (R Z7434 u89 89) u98 98),Z3721,Z3721⟩⟩,⟨⟨(R u32 Z1219 32),Z4996,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2205,(R (R Z6207 u74 74) u105 105),Z2205,Z2205⟩,⟨Z3135,(R Z7119 u89 89),Z3135,Z3135⟩,⟨Z3919,(R (R (R Z7569 u21 21) u83 83) u85 85),Z3919,Z3919⟩⟩⟩,⟨⟨⟨Z309,(R Z4264 u26 26),(R (R Z7683 u21 21) u85 85),Z309⟩,⟨(R u96 Z1548 96),(R Z5262 u79 79),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2428 112),Z6686,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3359,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3359,Z3359⟩⟩,⟨⟨(R Z617 u74 74),Z4478,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5494,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2780,(R (R Z6826 u21 21) u85 85),Z2780,Z2780⟩,⟨Z3591,(R (R Z7343 u89 89) u98 98),Z3591,Z3591⟩⟩,⟨⟨Z990,Z4718,Z990,Z990⟩,⟨Z1996,Z5748,Z1996,Z1996⟩,⟨Z3018,(R (R Z7047 u74 74) u116 116),Z3018,Z3018⟩,⟨Z3769,(R Z7471 u105 105),Z3769,Z3769⟩⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z5072 u79 79),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2240,Z6319,Z2240,Z2240⟩,⟨Z3180,Z7148,Z3180,Z3180⟩,⟨Z4028,(R (R Z7595 u83 83) u98 98),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4110,(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1409 u89 89),(R Z5121 u26 26),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2285 112),(R (R Z6460 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3233,(R (R Z7181 u74 74) u105 105),Z3233,Z3233⟩⟩,⟨⟨Z383,Z4334,(R Z7707 u89 89),Z383⟩,⟨(R u96 Z1600 96),Z5336,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2484 112),(R (R Z6751 u74 74) u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3432,(R Z7269 u74 74),Z3432,Z3432⟩⟩,⟨⟨Z676,Z4554,Z676,Z676⟩,⟨(R (R Z1870 u98 98) u116 116),Z5580,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R (R (R Z2839 u103 103) u115 115) u117 117),(R Z6888 u83 83),(R (R (R Z2839 u103 103) u115 115) u117 117),(R (R (R Z2839 u103 103) u115 115) u117 117)⟩,⟨Z3647,(R Z7381 u105 105),Z3647,Z3647⟩⟩,⟨⟨(R Z1119 u21 21),Z4808,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u112 Z2076 112),(R Z5974 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3054,(R (R Z7082 u82 82) u83 83),Z3054,Z3054⟩,⟨Z3852,(R (R Z7513 u82 82) u89 89),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4171,(R (R (R Z7653 u21 21) u85 85) u105 105),(R u1 Z205 1)⟩,⟨(R u96 Z1452 96),Z5160,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2337,(R (R Z6488 u21 21) u85 85),Z2337,Z2337⟩,⟨Z3262,(R Z7200 u74 74),Z3262,Z3262⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u26 26),Z4398,(R (R Z7741 u98 98) u105 105),(R (R (R Z483 u2 2) u9 9) u26 26)⟩,⟨(R u96 Z1644 96),Z5403,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2647,Z6775,Z2647,Z2647⟩,⟨Z3464,(R (R Z7307 u82 82) u83 83),Z3464,Z3464⟩⟩,⟨⟨Z738,Z4614,Z738,Z738⟩,⟨Z1897,(R Z5610 u26 26),Z1897,Z1897⟩,⟨(R u113 Z2930 113),(R (R Z6948 u82 82) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3684,(R Z7421 u83 83),Z3684,Z3684⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4954,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2158,(R Z6130 u98 98),Z2158,Z2158⟩,⟨Z3108,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3108,Z3108⟩,⟨Z3875,(R (R Z7539 u82 82) u105 105),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z288,(R Z4232 u79 79),(R (R (R Z7669 u21 21) u85 85) u105 105),Z288⟩,⟨(R Z1515 u89 89),(R Z5230 u79 79),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2364 48),Z6610,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3323,(R (R (R Z7221 u74 74) u83 83) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z567,(R Z4444 u26 26),(R Z7785 u116 116),Z567⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5454,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,(R Z6810 u83 83),Z2750,Z2750⟩,⟨Z3531,(R Z7330 u83 83),Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4678,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1954,Z5658,Z1954,Z1954⟩,⟨Z2991,(R (R Z6979 u21 21) u85 85),Z2991,Z2991⟩,⟨Z3739,(R Z7444 u98 98),Z3739,Z3739⟩⟩,⟨⟨(R u96 Z1235 96),(R Z5059 u79 79),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2214,(R Z6230 u74 74),Z2214,Z2214⟩,⟨Z3147,(R (R Z7131 u98 98) u116 116),Z3147,Z3147⟩,⟨Z3974,(R (R (R Z7573 u21 21) u83 83) u85 85),Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z320,Z4276,(R (R Z7688 u89 89) u98 98),Z320⟩,⟨(R u96 Z1558 96),(R Z5266 u79 79),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2456 48),(R Z6718 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3384,(R (R Z7240 u74 74) u89 89),Z3384,Z3384⟩⟩,⟨⟨Z626,Z4494,Z626,Z626⟩,⟨(R (R (R Z1814 u67 67) u103 103) u115 115),(R Z5534 u103 103),(R (R (R Z1814 u67 67) u103 103) u115 115),(R (R (R Z1814 u67 67) u103 103) u115 115)⟩,⟨(R Z2784 u117 117),(R (R Z6833 u89 89) u116 116),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3613,(R Z7353 u98 98),Z3613,Z3613⟩⟩,⟨⟨Z999,Z4737,Z999,Z999⟩,⟨Z2002,(R Z5792 u103 103),Z2002,Z2002⟩,⟨Z3026,(R Z7051 u74 74),Z3026,Z3026⟩,⟨Z3793,(R (R Z7493 u82 82) u83 83),Z3793,Z3793⟩⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z5089 u26 26),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2247 48),(R (R Z6362 u82 82) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3189,(R Z7155 u105 105),Z3189,Z3189⟩,⟨(R Z4054 u79 79),(R Z7601 u83 83),(R Z4054 u79 79),(R Z4054 u79 79)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33437 ok33437)
