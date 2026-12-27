import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s30373 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94568939094046) (lf 90117) (lf 90117)) (node (lf 1378131176279400482) (lf 88520081571852) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 16443416773) (lf 8781596013080202592270) (lf 16443416773) (lf 16443416773)) (node (lf 16577847487) (lf 137454523727976) (lf 16577847487) (lf 16577847487))) (node (node (lf 95667176464522) (lf 1080962877555081268) (lf 95667176464522) (lf 95667176464522)) (node (lf 11585104751533025091610) (lf 108862456250418) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241820701) (lf 9076680872263355498518) (lf 6241820701) (lf 6241820701)) (lf 3178789)) (node (node (lf 17044376608779) (lf 6862891436130552741904) (lf 17044376608779) (lf 17044376608779)) (node (lf 1630403) (lf 130851011411976) (lf 1630403) (lf 1630403)) (node (lf 139104396091597) (lf 8781713113267584204826) (lf 139104396091597) (lf 139104396091597)) (lf 3162451)) (node (node (lf 26940786663461) (lf 8043618171436002656284) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886822541) (lf 7305586271203111387150) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528440148023) (lf 135247849472038) (lf 66528440148023) (lf 66528440148023)) (lf 3441021))) (node (node (node (lf 9740061028098951421956) (lf 774711505823563816) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 31339772698647) (lf 10066599958) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 84672461881366) (lf 135804116164807) (lf 135804116164807)) (node (lf 3326211) (lf 1107993268392067122) (lf 3326211) (lf 3326211))) (node (node (lf 114910844559503) (lf 954865386523361338) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094009373) (lf 7305550239107557474312) (lf 4094009373) (lf 4094009373)) (node (lf 106390194915959185433296928) (lf 84665751076890) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440941)) (node (node (lf 119857237680266) (lf 702645106767003672) (lf 119857237680266) (lf 119857237680266)) (node (lf 14027382981) (lf 9224479997138087886856) (lf 14027382981) (lf 14027382981)) (node (lf 16175194287) (lf 409636) (lf 16175194287) (lf 16175194287)) (lf 3490145)) (node (node (lf 1044936280432255112) (lf 918828887084204062) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 114912858267791) (lf 78068681310222) (lf 114912858267791) (lf 114912858267791)) (node (lf 113643749955257345633878072) (lf 1108000964973576230) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 918823943845543952))) (node (node (node (lf 10403029131) (lf 810742501865848876) (lf 10403029131) (lf 10403029131)) (node (lf 3825655861) (lf 1318948) (lf 3825655861) (lf 3825655861)) (node (lf 14564384981) (lf 1107967979624366102) (lf 14564384981) (lf 14564384981)) (node (lf 3375377) (lf 8781541999571487998020) (lf 3375377) (lf 3375377))) (node (node (lf 14228553884) (lf 981897981551394894) (lf 14228553884) (lf 14228553884)) (node (lf 4228341791) (lf 693629112761401352) (lf 4228341791) (lf 4228341791)) (node (lf 197920146923560) (lf 10335174682) (lf 197920146923560) (lf 197920146923560)) (lf 3359035)) (node (node (lf 34636696870935) (lf 7600842268271616311320) (lf 34636696870935) (lf 34636696870935)) (node (lf 1044953874766020804) (lf 882782497342259212) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 132507191877809) (lf 1062957271447273508) (lf 132507191877809) (lf 132507191877809)) (lf 3211631)) (node (node (lf 11142328850567662002190) (lf 1135009369000722462) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 14027448465) (lf 1098956382188912654) (lf 14027448465) (lf 14027448465)) (node (lf 1702428837122228314) (lf 14093533234) (lf 1702428837122228314) (lf 1702428837122228314)) (lf 819744752580083736))) (node (node (node (lf 112710479126669) (lf 927837191689322542) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622837) (lf 13288128545) (lf 16711622837) (lf 16711622837)) (node (lf 8255135827) (lf 129752439291926) (lf 8255135827) (lf 8255135827)) (node (lf 3195163) (lf 8781713137456840015942) (lf 3195163) (lf 3195163))) (node (node (lf 14362787991) (lf 1117012565295038554) (lf 14362787991) (lf 14362787991)) (node (lf 499745) (lf 1071931485487136776) (lf 499745) (lf 499745)) (node (lf 1941613) (lf 1098962979258777626) (lf 1941613) (lf 1941613)) (lf 3293509)) (node (node (lf 1335331) (lf 1134992876326076444) (lf 1335331) (lf 1335331)) (node (lf 1486237360290627594) (lf 882782497342373900) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 66528305913909) (lf 13153894438) (lf 66528305913909) (lf 66528305913909)) (lf 3277175)) (node (node (lf 7583703085) (lf 8043735281518988918842) (lf 7583703085) (lf 7583703085)) (node (lf 1089990970819895490) (lf 1044913185855258638) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 68727732019261) (lf 127556637229126) (lf 68727732019261) (lf 68727732019261)) (lf 810737553593761820)))) (node (node (node (node (lf 1597579) (lf 102265520603166) (lf 1597579) (lf 1597579)) (node (lf 31339638579237) (lf 945844441829752844) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232641470535) (lf 9003056021156922195982) (lf 52232641470535) (lf 52232641470535)) (node (lf 16510730430) (lf 137454792163436) (lf 16510730430) (lf 16510730430))) (node (node (lf 113261375774858) (lf 918834390481076278) (lf 113261375774858) (lf 113261375774858)) (node (lf 137451705696443) (lf 630578717038575624) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376087639) (lf 9076689879462610255894) (lf 6376087639) (lf 6376087639)) (lf 3309861)) (node (node (lf 50029725442059) (lf 756683904920043536) (lf 50029725442059) (lf 50029725442059)) (node (lf 178126521466949) (lf 882780298319118344) (lf 178126521466949) (lf 178126521466949)) (node (lf 1135039063399416012) (lf 9224470999834437779482) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3293523)) (node (node (lf 57728185999399) (lf 7600977378459460927516) (lf 57728185999399) (lf 57728185999399)) (node (lf 129756131000460) (lf 9002686725987477143566) (lf 129756131000460) (lf 129756131000460)) (node (lf 16712130803) (lf 1044942872669356070) (lf 16712130803) (lf 16712130803)) (lf 3383707))) (node (node (node (lf 1188972293469110281) (lf 819747502097350696) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 65424633258023) (lf 1071945232067444758) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108004270019068102) (lf 8559982887014198624278) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3514795) (lf 1098987168514752562) (lf 3514795) (lf 3514795))) (node (node (lf 6493974569610265067656) (lf 1080966176089964602) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685107373) (lf 9076437670186895654920) (lf 12685107373) (lf 12685107373)) (node (lf 14497218720) (lf 1044919782924910618) (lf 14497218720) (lf 14497218720)) (lf 3359023)) (node (node (lf 1286173) (lf 7526974227183351070744) (lf 1286173) (lf 1286173)) (node (lf 15638077639) (lf 8559928838321111941132) (lf 15638077639) (lf 15638077639)) (node (lf 16040714415) (lf 15570108452) (lf 16040714415) (lf 16040714415)) (lf 3195235)) (node (node (lf 130304007577741) (lf 837768490630152222) (lf 130304007577741) (lf 130304007577741)) (node (lf 114363102445710) (lf 1071934784022020110) (lf 114363102445710) (lf 114363102445710)) (node (lf 136905775456473) (lf 1099005860212703270) (lf 136905775456473) (lf 136905775456473)) (lf 963877532305375248))) (node (node (node (lf 42334217674763) (lf 927836092177694764) (lf 42334217674763) (lf 42334217674763)) (node (lf 3825639465) (lf 137447611514916) (lf 3825639465) (lf 3825639465)) (node (lf 1777877) (lf 891795194289373206) (lf 1777877) (lf 1777877)) (node (lf 3490065) (lf 8781695121958818873412) (lf 3490065) (lf 3490065))) (node (node (lf 47832447000599) (lf 1135020368882270286) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325111) (lf 8559982879317617229832) (lf 12819325111) (lf 12819325111)) (node (lf 16712016041) (lf 127553684439066) (lf 16712016041) (lf 16712016041)) (lf 3350935)) (node (node (lf 52231030431771) (lf 756690501989810204) (lf 52231030431771) (lf 52231030431771)) (node (lf 1044953874766020744) (lf 1062926485121449996) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1085498367650955440) (lf 1126008766681628708) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3342703)) (node (node (lf 104465417232526) (lf 981902372551442462) (lf 104465417232526) (lf 104465417232526)) (node (lf 1974481) (lf 107761669537806) (lf 1974481) (lf 1974481)) (node (lf 16980599027) (lf 16375513138) (lf 16980599027) (lf 16980599027)) (lf 954852741401444376))) (node (node (node (lf 918828891648401546) (lf 981880387217866798) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9150418326558640242840) (lf 15570108449) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 138003407855771) (lf 137449020801046) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375389) (lf 9224435013918372233320) (lf 3375389) (lf 3375389))) (node (node (lf 84628054252200188107210760) (lf 1135039058432458864) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564861) (lf 882780298319020040) (lf 1564861) (lf 1564861)) (node (lf 59930564993069) (lf 9002893898167406329882) (lf 59930564993069) (lf 59930564993069)) (lf 3227975)) (node (node (lf 29140078370853) (lf 7600833263271384809500) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 8560181039900245147660) (lf 1679437) (lf 1679437)) (node (lf 1675407238955171892) (lf 15838576678) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3424633)) (node (node (lf 11879702701) (lf 9298140900131284402234) (lf 11879702701) (lf 11879702701)) (node (lf 64327403610195) (lf 1107963581577969678) (lf 64327403610195) (lf 64327403610195)) (node (lf 114852675792889672658288700) (lf 135253218738246) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 918823944650850332)))) (node (node (node (node (lf 4630585349) (lf 116559171977246) (lf 4630585349) (lf 4630585349)) (node (lf 64325524299813) (lf 10805690382) (lf 64325524299813) (lf 64325524299813)) (node (lf 65426781003799) (lf 9076861011850404134926) (lf 65426781003799) (lf 65426781003799)) (node (lf 3162371) (lf 135256305746036) (lf 3162371) (lf 3162371))) (node (node (lf 82208726765350394861289480) (lf 963870386754863158) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1548349) (lf 8707493781512778776584) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 9076843001849941131286) (lf 6376054815) (lf 6376054815)) (lf 3227943)) (node (node (lf 50031738740763) (lf 918813493921300496) (lf 50031738740763) (lf 50031738740763)) (node (lf 14295867589) (lf 9224254817156718952456) (lf 14295867589) (lf 14295867589)) (node (lf 1957999) (lf 108856349081636) (lf 1957999) (lf 1957999)) (lf 3359063)) (node (node (lf 89464347826477860678565896) (lf 8043744272225569259548) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7449731143) (lf 84671925010446) (lf 7449731143) (lf 7449731143)) (node (lf 16577650871) (lf 1107993268392067110) (lf 16577650871) (lf 16577650871)) (lf 878287698908119056))) (node (node (node (lf 1138699) (lf 954855490918711336) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855638) (lf 10805788698) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 9224065673668950442006) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260681) (lf 1108013059601662002) (lf 3260681) (lf 3260681))) (node (node (lf 12147990681) (lf 954875282128011340) (lf 12147990681) (lf 12147990681)) (node (lf 12685058205) (lf 7305586267904576503816) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 1125984577425539098) (lf 1925283) (lf 1925283)) (lf 3195187)) (node (node (lf 85837127663781805736280076) (lf 810731499300306968) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15637995657) (lf 82472767504396) (lf 15637995657) (lf 15637995657)) (node (lf 62129722695729) (lf 16509747236) (lf 62129722695729) (lf 62129722695729)) (lf 3342691)) (node (node (lf 129754184654988) (lf 981884780365135902) (lf 129754184654988) (lf 129754184654988)) (node (lf 5436465229) (lf 9529769998) (lf 5436465229) (lf 5436465229)) (node (lf 136905641238713) (lf 1126029657402867750) (lf 136905641238713) (lf 136905641238713)) (lf 1116982327450206224))) (node (node (node (lf 42334217805837) (lf 981891932693938220) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639529) (lf 127550328455201) (lf 8120639529) (lf 8120639529)) (node (lf 1777817) (lf 1071939182068547606) (lf 1777817) (lf 1777817)) (node (lf 3277079) (lf 9224434994127162933316) (lf 3277079) (lf 3277079))) (node (node (lf 10256777044239291973655) (lf 1117009266760155220) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1564855) (lf 9224065665972369047560) (lf 1564855) (lf 1564855)) (node (lf 8255283307) (lf 135250265948186) (lf 8255283307) (lf 8255283307)) (lf 3473729)) (node (node (lf 1318945) (lf 837755296490438684) (lf 1318945) (lf 1318945)) (node (lf 5302231051) (lf 108861046964236) (lf 5302231051) (lf 5302231051)) (node (lf 16443662547) (lf 1108013059601661988) (lf 16443662547) (lf 16443662547)) (lf 3506545)) (node (node (lf 130854635823246) (lf 8043618178033072422952) (lf 130854635823246) (lf 130854635823246)) (node (lf 50033618231379) (lf 129751902421006) (lf 50033618231379) (lf 50033618231379)) (node (lf 139105067032763) (lf 115461874925636) (lf 139105067032763) (lf 139105067032763)) (lf 1080953530968047640))) (node (node (node (lf 17043571204107) (lf 819754099167117364) (lf 17043571204107) (lf 17043571204107)) (node (lf 67624059232283) (lf 15839010924) (lf 67624059232283) (lf 67624059232283)) (node (lf 16779010202) (lf 1071939182068645910) (lf 16779010202) (lf 16779010202)) (node (lf 3490077) (lf 9224444023316650246252) (lf 3490077) (lf 3490077))) (node (node (lf 14563877015) (lf 684626310210977808) (lf 14563877015) (lf 14563877015)) (node (lf 1548473) (lf 1107960283042988040) (lf 1548473) (lf 1548473)) (node (lf 68726792233005) (lf 9224263834251578359834) (lf 68726792233005) (lf 68726792233005)) (lf 3162443)) (node (node (lf 10773132748219717271556) (lf 6862972507520915324956) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7315628109) (lf 8781695091172493295628) (lf 7315628109) (lf 7315628109)) (node (lf 139104933028021) (lf 16778215462) (lf 139104933028021) (lf 139104933028021)) (lf 3539321)) (node (node (lf 11879686313) (lf 137449759055994) (lf 11879686313) (lf 11879686313)) (node (lf 119311307530437) (lf 8707745986390446866446) (lf 119311307530437) (lf 119311307530437)) (node (lf 139105067245757) (lf 130855977467986) (lf 139105067245757) (lf 139105067245757)) (lf 981874339434151964)))) (node (node (node (node (lf 1122313) (lf 119859854393374) (lf 1122313) (lf 1122313)) (node (lf 16443220149) (lf 1098966829294845966) (lf 16443220149) (lf 16443220149)) (node (lf 119311441748167) (lf 9224470993237368012814) (lf 119311441748167) (lf 119311441748167)) (node (lf 3252619) (lf 945863679390810162) (lf 3252619) (lf 3252619))) (node (node (lf 79724190736521) (lf 1116992774085738550) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107771) (lf 639585916427550728) (lf 8389107771) (lf 8389107771)) (node (lf 761945) (lf 9076897045045469675542) (lf 761945) (lf 761945)) (lf 3408169)) (node (node (lf 10404369013426501148682) (lf 7895981161854204739600) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 21878194247) (lf 9003056017858387312648) (lf 21878194247) (lf 21878194247)) (node (lf 13503521126143666798638) (lf 130849265991716) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3375457)) (node (node (lf 127555698294953) (lf 774711497837576222) (lf 127555698294953) (lf 127555698294953)) (node (lf 61028197523471) (lf 8781343811501069385742) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528440393817) (lf 1098987168514752550) (lf 66528440393817) (lf 66528440393817)) (lf 783715955024183312))) (node (node (node (lf 1812062219) (lf 1080956280485314600) (lf 1812062219) (lf 1812062219)) (node (lf 135252682408119) (lf 1071941381091762202) (lf 135252682408119) (lf 135252682408119)) (node (lf 5973401625) (lf 891795194289356822) (lf 5973401625) (lf 5973401625)) (node (lf 3244301) (lf 1126030756914511922) (lf 3244301) (lf 3244301))) (node (node (lf 12080873624) (lf 1080976071694614604) (lf 12080873624) (lf 12080873624)) (node (lf 16980091037) (lf 9076473698983914684424) (lf 16980091037) (lf 16980091037)) (node (lf 1908841) (lf 945840589646381082) (lf 1908841) (lf 1908841)) (lf 3326259)) (node (node (lf 103914386186381) (lf 1134990677302820888) (lf 103914386186381) (lf 103914386186381)) (node (lf 14564237449) (lf 8707556834106585333772) (lf 14564237449) (lf 14564237449)) (node (lf 132507192107241) (lf 130849266090020) (lf 132507192107241) (lf 132507192107241)) (lf 3342697)) (node (node (lf 61026184060967) (lf 963872580610506782) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965201) (lf 945833992576614414) (lf 7583965201) (lf 7583965201)) (node (lf 1121531562716496056) (lf 1126034055449444390) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 756694357796782104))) (node (node (node (lf 95118293049483) (lf 810743601377476654) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416639129) (lf 1318962) (lf 12416639129) (lf 12416639129)) (node (lf 6241869851) (lf 107762206408726) (lf 6241869851) (lf 6241869851)) (node (lf 3408153) (lf 9076743949046417866822) (lf 3408153) (lf 3408153))) (node (node (lf 12215058583) (lf 1117010366271782998) (lf 12215058583) (lf 12215058583)) (node (lf 516145) (lf 882780298319003656) (lf 516145) (lf 516145)) (node (lf 1007723) (lf 945840589646479386) (lf 1007723) (lf 1007723)) (lf 3178821)) (node (node (lf 270353) (lf 963856087935860764) (lf 270353) (lf 270353)) (node (lf 7181393999) (lf 130851279847436) (lf 7181393999) (lf 7181393999)) (node (lf 1126035163149394130) (lf 1108016358136594468) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3309941)) (node (node (lf 3288719377) (lf 8043618184630142189620) (lf 3288719377) (lf 3288719377)) (node (lf 185823505596499) (lf 137448483930126) (lf 185823505596499) (lf 185823505596499)) (node (lf 2072701) (lf 134153572876356) (lf 2072701) (lf 2072701)) (lf 107212852936732))) (node (node (node (lf 43433863667727) (lf 954862087988478004) (lf 43433863667727) (lf 43433863667727)) (node (lf 67623924949019) (lf 16375619700) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369947) (lf 7305793441184017317910) (lf 8389369947) (lf 8389369947)) (lf 3440927)) (node (node (lf 14563877001) (lf 7526956208386795044880) (lf 14563877001) (lf 14563877001)) (node (lf 1515681) (lf 108860778528776) (lf 1515681) (lf 1515681)) (node (lf 132507057873069) (lf 9224317877447106904090) (lf 132507057873069) (lf 132507057873069)) (lf 3293515)) (node (node (lf 1324083581899038754) (lf 7527109337371195686940) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 100344827939109294114897932) (lf 675618011981463566) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135043461982863540) (lf 127550328553510) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3277179)) (node (node (lf 16174686377) (lf 10805641224) (lf 16174686377) (lf 16174686377)) (node (lf 16443416787) (lf 8560181040999756775438) (lf 16443416787) (lf 16443416787)) (node (lf 139104597409980) (lf 129757942218856) (lf 139104597409980) (lf 139104597409980)) (lf 1116999920441557020))))) (node (node (node (node (node (lf 286725) (lf 95668450738206) (lf 286725) (lf 286725)) (node (lf 1378133375302656034) (lf 9395511308) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1098997070630109380) (lf 9076743918260092289038) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16779231470) (lf 130857722298476) (lf 16779231470) (lf 16779231470))) (node (node (lf 113259362508938) (lf 1116991674574110772) (lf 113259362508938) (lf 113259362508938)) (node (lf 138001394393243) (lf 945863684692525124) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369933) (lf 9224254824853300346902) (lf 8389369933) (lf 8389369933)) (lf 3195173)) (node (node (lf 32437673631771) (lf 7600761199080276983824) (lf 32437673631771) (lf 32437673631771)) (node (lf 1728707) (lf 134149546344456) (lf 1728707) (lf 1728707)) (node (lf 139104396091565) (lf 9003074042152501477402) (lf 139104396091565) (lf 139104396091565)) (lf 3195219)) (node (node (lf 22542605918217) (lf 8855274910680699322396) (lf 22542605918217) (lf 22542605918217)) (node (lf 129756332400836) (lf 8559964868217642598414) (lf 129756332400836) (lf 129756332400836)) (node (lf 205616728432694) (lf 137447141163046) (lf 205616728432694) (lf 205616728432694)) (lf 3473789))) (node (node (node (lf 1188963496839159812) (lf 783718705078321192) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 65424767508519) (lf 10805755926) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 693636809342795798) (lf 118211661586583) (lf 118211661586583)) (node (lf 3350935) (lf 1126007667169984562) (lf 3350935) (lf 3350935))) (node (node (lf 97316510998665) (lf 963872585778118714) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107757) (lf 8559928836122088685576) (lf 8389107757) (lf 8389107757)) (node (lf 1777873) (lf 882790193923653658) (lf 1777873) (lf 1777873)) (lf 3457325)) (node (node (lf 119859250954395) (lf 6198808653873847435288) (lf 119859250954395) (lf 119859250954395)) (node (lf 14564253893) (lf 639588115450806284) (lf 14564253893) (lf 14564253893)) (node (lf 132507191861423) (lf 13153894436) (lf 132507191861423) (lf 132507191861423)) (lf 3514795)) (node (node (lf 1417261) (lf 981879282806915102) (lf 1417261) (lf 1417261)) (node (lf 131405666967695) (lf 882783596853886990) (lf 131405666967695) (lf 131405666967695)) (node (lf 136905775554793) (lf 1126015363751493670) (lf 136905775554793) (lf 136905775554793)) (lf 927831143100301328))) (node (node (node (lf 10403045515) (lf 819749701120606252) (lf 10403045515) (lf 10403045515)) (node (lf 3825655849) (lf 1056804) (lf 3825655849) (lf 3825655849)) (node (lf 1777879) (lf 1125982378402283542) (lf 1777879) (lf 1777879)) (node (lf 3408145) (lf 9076689904751377694788) (lf 3408145) (lf 3408145))) (node (node (lf 1237015) (lf 1080977171206242382) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 7231817306008113594376) (lf 4228309039) (lf 4228309039)) (node (lf 16712081641) (lf 107762474844186) (lf 16712081641) (lf 16712081641)) (lf 3391803)) (node (node (lf 52228882915351) (lf 7896026202248525037592) (lf 52228882915351) (lf 52228882915351)) (node (lf 972891882010476680) (lf 1062926485121433612) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 132507057856721) (lf 1107993268392067108) (lf 132507057856721) (lf 132507057856721)) (lf 3244399)) (node (node (lf 91277957943850287122137102) (lf 981896874993221662) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712333) (lf 1107963581577871374) (lf 1712333) (lf 1712333)) (node (lf 1702428837122097210) (lf 15570108466) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 837759151089598488))) (node (node (node (lf 112711552966797) (lf 927848737299611694) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416524441) (lf 13288611910) (lf 12416524441) (lf 12416524441)) (node (lf 6107586587) (lf 130851950936086) (lf 6107586587) (lf 6107586587)) (node (lf 3244315) (lf 9076897071433748742214) (lf 3244315) (lf 3244315))) (node (node (lf 1253401) (lf 1117012567442522202) (lf 1253401) (lf 1253401)) (node (lf 466993) (lf 1125974681820889096) (lf 466993) (lf 466993)) (node (lf 68727060930667) (lf 1107970178647736346) (lf 68727060930667) (lf 68727060930667)) (lf 3342661)) (node (node (lf 303139) (lf 6862945485923151052828) (lf 303139) (lf 303139)) (node (lf 1486246156383649802) (lf 1062926485121548300) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 68727329169461) (lf 13288128550) (lf 68727329169461) (lf 68727329169461)) (lf 3309943)) (node (node (lf 3288670225) (lf 8043744288718243676218) (lf 3288670225) (lf 3288670225)) (node (lf 1089990970954113218) (lf 1062927584633176078) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329366077) (lf 129755660517446) (lf 68727329366077) (lf 68727329366077)) (lf 819744752848519196)))) (node (node (node (node (lf 13020446858) (lf 107214866432030) (lf 13020446858) (lf 13020446858)) (node (lf 64325255864371) (lf 1098966829160628236) (lf 64325255864371) (lf 64325255864371)) (node (lf 52232641470487) (lf 9076842997451894620174) (lf 52232641470487) (lf 52232641470487)) (node (lf 1056893) (lf 134156391448686) (lf 1056893) (lf 1056893))) (node (node (lf 1187857) (lf 927841589735833654) (lf 1187857) (lf 1187857)) (node (lf 1126004373065261210) (lf 630578717172793352) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376087631) (lf 9224263832052555104278) (lf 6376087631) (lf 6376087631)) (lf 3326245)) (node (node (lf 50031738724379) (lf 774698303697960976) (lf 50031738724379) (lf 50031738724379)) (node (lf 178125984538628) (lf 1044909887320375304) (lf 178125984538628) (lf 178125984538628)) (node (lf 1135039063399415980) (lf 311332) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342675)) (node (node (lf 57727112241161) (lf 8043699236229295472668) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062963875027648652) (lf 9076473702282449567758) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136905775538359) (lf 1062957271447273510) (lf 136905775538359) (lf 136905775538359)) (lf 734170311808974864))) (node (node (node (lf 11342585993) (lf 837761900606865448) (lf 11342585993) (lf 11342585993)) (node (lf 65424633258007) (lf 1098966829831716886) (lf 65424633258007) (lf 65424633258007)) (node (lf 972895731106496662) (lf 8781343815899115896854) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3547567) (lf 1107994367903711282) (lf 3547567) (lf 3547567))) (node (node (lf 7674566190327676371080) (lf 1116994973108994106) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685107357) (lf 675614713312362504) (lf 12685107357) (lf 12685107357)) (node (lf 23757406242) (lf 1062934181702828058) (lf 23757406242) (lf 23757406242)) (lf 3457327)) (node (node (lf 33537051025421) (lf 8043483061248158040088) (lf 33537051025421) (lf 33537051025421)) (node (lf 14027382921) (lf 8707502790911056789516) (lf 14027382921) (lf 14027382921)) (node (lf 1080995317913600174) (lf 15838576676) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3228003)) (node (node (lf 130304812884109) (lf 981883680853491742) (lf 130304812884109) (lf 130304812884109)) (node (lf 130855844044942) (lf 1098956382188896270) (lf 130855844044942) (lf 130855844044942)) (node (lf 136905775456441) (lf 1108013059601661990) (lf 136905775456441) (lf 136905775456441)) (lf 981874338628845584))) (node (node (node (lf 24740957921293) (lf 927848737165393964) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639449) (lf 311329) (lf 3825639449) (lf 3825639449)) (node (lf 16711885013) (lf 945838390623125526) (lf 16711885013) (lf 16711885013)) (node (lf 3522833) (lf 9076843027138708570180) (lf 3522833) (lf 3522833))) (node (node (lf 47832447049751) (lf 963886879429279828) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325103) (lf 8707556831907562078216) (lf 12819325103) (lf 12819325103)) (node (lf 136355549880488) (lf 129752707727386) (lf 136355549880488) (lf 136355549880488)) (lf 3375425)) (node (node (lf 86441664369572614550798358) (lf 774704900767727644) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1044953874766004360) (lf 1098955282677284876) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1085497268139327664) (lf 1108000964973576228) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 3408241)) (node (node (lf 130854635831471) (lf 1080983764853276702) (lf 130854635831471) (lf 130854635831471)) (node (lf 1712273) (lf 108861181181966) (lf 1712273) (lf 1712273)) (node (lf 16980599019) (lf 16509747250) (lf 16980599019) (lf 16980599019)) (lf 963859940656201752))) (node (node (node (lf 918828892453707914) (lf 1080959579020197934) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1531963) (lf 15570575464) (lf 1531963) (lf 1531963)) (node (lf 16779010258) (lf 882787994900512790) (lf 16779010258) (lf 16779010258)) (node (lf 3391773) (lf 9003083092232709718120) (lf 3391773) (lf 3391773))) (node (node (lf 10330573028833030774792) (lf 1135043456478969976) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564857) (lf 1044909887320277000) (lf 1564857) (lf 1564857)) (node (lf 68727060930637) (lf 9224254827052323602458) (lf 68727060930637) (lf 68727060930637)) (lf 3260743)) (node (node (lf 29139809902597) (lf 8043555121041219354652) (lf 29139809902597) (lf 29139809902597)) (node (lf 5436448837) (lf 8707754992490189996044) (lf 5436448837) (lf 5436448837)) (node (lf 139104664576213) (lf 15972810790) (lf 139104664576213) (lf 139104664576213)) (lf 3449251)) (node (node (lf 11879702697) (lf 88520082333708) (lf 11879702697) (lf 11879702697)) (node (lf 51132995625029) (lf 1125977980355887118) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672121417788) (lf 137452242026566) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 927831143905607708)))) (node (node (node (node (lf 2483134469) (lf 117658683621406) (lf 2483134469) (lf 2483134469)) (node (lf 11363716799950966136882) (lf 9530515470) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 65426780905495) (lf 9003083042754686468110) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 137455329034356) (lf 3187075) (lf 3187075))) (node (node (lf 82209907429036952849072140) (lf 963877534855512118) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124085) (lf 9076428662987640897544) (lf 4094124085) (lf 4094124085)) (node (lf 6375989279) (lf 9224416954439885979670) (lf 6375989279) (lf 6375989279)) (lf 3260711)) (node (node (lf 50031738707979) (lf 981863889644011536) (lf 50031738707979) (lf 50031738707979)) (node (lf 116561924366530) (lf 9002902895471056437256) (lf 116561924366530) (lf 116561924366530)) (node (lf 62129856929839) (lf 115454224154660) (lf 62129856929839) (lf 62129856929839)) (lf 3424599)) (node (node (lf 128104984289417) (lf 8855419025868775440412) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302181903) (lf 7305604285601620901902) (lf 5302181903) (lf 5302181903)) (node (lf 1117028513516011702) (lf 1126007667169984550) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 89619861585936))) (node (node (node (lf 1006739467) (lf 963862690173468712) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669463) (lf 10335821850) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 82465922514966) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 1126027458379579442) (lf 3293449) (lf 3293449))) (node (node (lf 14295474329) (lf 963882481382768716) (lf 14295474329) (lf 14295474329)) (node (lf 16980091061) (lf 7748308125674411048968) (lf 16980091061) (lf 16980091061)) (node (lf 1990851) (lf 10335076378) (lf 1990851) (lf 1990851)) (lf 3227955)) (node (node (lf 10478164998020239958028) (lf 837753097467183128) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 15638077637) (lf 693631310979350540) (lf 15638077637) (lf 15638077637)) (node (lf 111225898279995991998988336) (lf 16778215460) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3178857)) (node (node (lf 129754989961356) (lf 918836583665713182) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436465169) (lf 78068681326606) (lf 5436465169) (lf 5436465169)) (node (lf 136905641107641) (lf 1099009158747635750) (lf 136905641107641) (lf 136905641107641)) (lf 878287699444989976))) (node (node (node (lf 81000833945388945089052676) (lf 1080958479508570156) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8120639513) (lf 127554154201126) (lf 8120639513) (lf 8120639513)) (node (lf 16711884953) (lf 1107967979624382486) (lf 16711884953) (lf 16711884953)) (node (lf 3293463) (lf 9003083072441500418116) (lf 3293463) (lf 3293463))) (node (node (lf 1252047979033067543) (lf 1135023665269669972) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1564847) (lf 74769341120520) (lf 1564847) (lf 1564847)) (node (lf 893035) (lf 137449289236506) (lf 893035) (lf 893035)) (lf 3506497)) (node (node (lf 270367) (lf 918820090991067164) (lf 270367) (lf 270367)) (node (lf 7181393997) (lf 115458116829196) (lf 7181393997) (lf 7181393997)) (node (lf 16846348531) (lf 1126027458379579428) (lf 16846348531) (lf 16846348531)) (lf 3539313)) (node (node (lf 1450033) (lf 8043618180232095678508) (lf 1450033) (lf 1450033)) (node (lf 1522266157846528083) (lf 130851414065166) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16846119099) (lf 127556503011396) (lf 16846119099) (lf 16846119099)) (lf 1116982327987077144))) (node (node (node (lf 25840603766799) (lf 837768497676632116) (lf 25840603766799) (lf 25840603766799)) (node (lf 34638576115739) (lf 15972810785) (lf 34638576115739) (lf 34638576115739)) (node (lf 137453652033690) (lf 1098960780235522070) (lf 137453652033690) (lf 137453652033690)) (node (lf 3522845) (lf 9224471044914414518380) (lf 3522845) (lf 3522845))) (node (node (lf 101715094462601) (lf 6198790635077291409424) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548465) (lf 1125974681820905480) (lf 1548465) (lf 1548465)) (node (lf 13429734148749316948012) (lf 8560235090792355086362) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3195211)) (node (node (lf 10773132750418740527108) (lf 8043564128240474112028) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6241755149) (lf 9003074034455920082956) (lf 6241755149) (lf 6241755149)) (node (lf 136905641074869) (lf 107756703334438) (lf 136905641074869) (lf 136905641074869)) (lf 3187075)) (node (node (lf 11879686289) (lf 74769206878216) (lf 11879686289) (lf 11879686289)) (node (lf 14564368595) (lf 8781532962685419290638) (lf 14564368595) (lf 14564368595)) (node (lf 139105000128748) (lf 134154512400466) (lf 139105000128748) (lf 139105000128748)) (lf 981891931620196380)))) (node (node (node (node (lf 13745036271621) (lf 131952334995486) (lf 13745036271621) (lf 13745036271621)) (node (lf 134153036562613) (lf 1098956383061966862) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311441748119) (lf 9224480000436622770190) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260675) (lf 1044942872669356082) (lf 3260675) (lf 3260675))) (node (node (lf 114908697059469) (lf 1135007172595253302) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094074925) (lf 78074452492296) (lf 4094074925) (lf 4094074925)) (node (lf 761937) (lf 9224470997635414523926) (lf 761937) (lf 761937)) (lf 3424553)) (node (node (lf 102814874558603) (lf 8043618164838932889616) (lf 102814874558603) (lf 102814874558603)) (node (lf 179226167328839) (lf 9076842994153359736840) (lf 179226167328839) (lf 179226167328839)) (node (lf 1648378493627121710) (lf 134148203528228) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 3408225)) (node (node (lf 127555161366664) (lf 837761893560287262) (lf 127555161366664) (lf 127555161366664)) (node (lf 61029271330831) (lf 9224065669270903930894) (lf 61029271330831) (lf 61029271330831)) (node (lf 66528440393785) (lf 1107994367903711270) (lf 66528440393785) (lf 66528440393785)) (lf 810737552788455440))) (node (node (node (lf 122891) (lf 1116985077504344104) (lf 122891) (lf 122891)) (node (lf 135252279746710) (lf 2550431777) (lf 135252279746710) (lf 135252279746710)) (node (lf 8120901717) (lf 945838390623109142) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 1108019656671526962) (lf 3293453) (lf 3293453))) (node (node (lf 14228357272) (lf 1117004868713644108) (lf 14228357272) (lf 14228357272)) (node (lf 1564735) (lf 9224047651573859532808) (lf 1564735) (lf 1564735)) (node (lf 66528037642281) (lf 1044919782924927002) (lf 66528037642281) (lf 66528037642281)) (lf 3391797)) (node (node (lf 12684861581) (lf 6346436649659320827928) (lf 12684861581) (lf 12684861581)) (node (lf 15637979273) (lf 9002704739286475030540) (lf 15637979273) (lf 15637979273)) (node (lf 132507192107217) (lf 135247849472036) (lf 132507192107217) (lf 132507192107217)) (lf 3178861)) (node (node (lf 34637770711055) (lf 981886979388424222) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448525) (lf 1044913185855160334) (lf 14027448525) (lf 14027448525)) (node (lf 1121530463204868280) (lf 1126035154961088550) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 774708756306296856))) (node (node (node (lf 112710479093899) (lf 819750800632234030) (lf 112710479093899) (lf 112710479093899)) (node (lf 16711622839) (lf 1056818) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978075) (lf 108861718052886) (lf 67626206978075) (lf 67626206978075)) (node (lf 3424537) (lf 8707908146763358076998) (lf 3424537) (lf 3424537))) (node (node (lf 14362542231) (lf 1135024764781297750) (lf 14362542231) (lf 14362542231)) (node (lf 1056831) (lf 891787497707962376) (lf 1056831) (lf 1056831)) (node (lf 16040960235) (lf 1044919782925025306) (lf 16040960235) (lf 16040960235)) (lf 3195205)) (node (node (lf 1319069) (lf 981870486713778204) (lf 1319069) (lf 1319069)) (node (lf 6107553803) (lf 134149814779916) (lf 6107553803) (lf 6107553803)) (node (lf 2007157) (lf 1126034055449444388) (lf 2007157) (lf 2007157)) (lf 3342709)) (node (node (lf 7583703087) (lf 8043618185729653817398) (lf 7583703087) (lf 7583703087)) (node (lf 120410953392339) (lf 882783596854001678) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727732084845) (lf 135253084520516) (lf 68727732084845) (lf 68727732084845)) (lf 756694358065217564))) (node (node (node (lf 9961593097067841052682) (lf 963869287243235380) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11584834534455804051482) (lf 16509747233) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241869853) (lf 7748515298953851863062) (lf 6241869853) (lf 6241869853)) (lf 3473695)) (node (node (lf 119309428007049) (lf 7600743184681767469072) (lf 119309428007049) (lf 119309428007049)) (node (lf 1450145) (lf 115457848393736) (lf 1450145) (lf 1450145)) (node (lf 139104127639757) (lf 8707908122574102265882) (lf 139104127639757) (lf 139104127639757)) (lf 3342667)) (node (node (lf 1324087979945549858) (lf 7600896313666168111132) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 130306155323589) (lf 82472901722126) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117027414004367540) (lf 129749620244518) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3342715)) (node (node (lf 16174686353) (lf 9127862280) (lf 16174686353) (lf 16174686353)) (node (lf 134704738771141) (lf 8707754993589701623822) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846348527) (lf 130857453863016) (lf 16846348527) (lf 16846348527)) (lf 1134996726765027356))))) (node (node (node (node (node (lf 141839281766404) (lf 98966985670686) (lf 141839281766404) (lf 141839281766404)) (node (lf 1378133375436873762) (lf 10805673996) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1761367) (lf 8707908115977032499214) (lf 1761367) (lf 1761367)) (node (lf 16779231422) (lf 134156257230956) (lf 16779231422) (lf 16779231422))) (node (node (lf 927837190414786698) (lf 1135006073083625524) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 138001528610971) (lf 945864784204152902) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241755165) (lf 7748524306153106620438) (lf 6241755165) (lf 6241755165)) (lf 3227941)) (node (node (lf 50029859676187) (lf 7895909104260166680592) (lf 50029859676187) (lf 50029859676187)) (node (lf 1613893) (lf 135249057988616) (lf 1613893) (lf 1613893)) (node (lf 132507057627309) (lf 9224434971037418749978) (lf 132507057627309) (lf 132507057627309)) (lf 3227987)) (node (node (lf 57727112241189) (lf 9150422815860589019164) (lf 57727112241189) (lf 57727112241189)) (node (lf 114362968211596) (lf 8707538820807587446798) (lf 114362968211596) (lf 114362968211596)) (node (lf 1684412239320891446) (lf 891820483057057830) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3506557))) (node (node (node (lf 1188972292932182020) (lf 878297596123529256) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 34638307680295) (lf 1044923634303172630) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804116164759) (lf 7231817313704694988822) (lf 135804116164759) (lf 135804116164759)) (node (lf 3449251) (lf 945864778902454322) (lf 3449251) (lf 3449251))) (node (node (lf 114908697043081) (lf 981886984287633466) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107741) (lf 8707502788712033533960) (lf 8389107741) (lf 8389107741)) (node (lf 1777825) (lf 891797393312612378) (lf 1777825) (lf 1777825)) (lf 3506477)) (node (node (lf 981886983818403978) (lf 6346382606463792283672) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 15637995717) (lf 78074720927756) (lf 15637995717) (lf 15637995717)) (node (lf 16040943823) (lf 13288128548) (lf 16040943823) (lf 16040943823)) (lf 3539297)) (node (node (lf 59926403915789) (lf 837765192095219742) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532684431) (lf 1044913185855143950) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905775554777) (lf 1062977062656868390) (lf 136905775554777) (lf 136905775554777)) (lf 954852740864573456))) (node (node (node (lf 84671925944459) (lf 918828892922937388) (lf 84671925944459) (lf 84671925944459)) (node (lf 3825655833) (lf 127554154201124) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 10066640918) (lf 16711885015) (lf 16711885015)) (node (lf 3440913) (lf 9076743947946906239044) (lf 3440913) (lf 3440913))) (node (node (lf 30238650343447) (lf 1117005968225271886) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309023) (lf 7305604282303086018568) (lf 4228309023) (lf 4228309023)) (node (lf 136905372803241) (lf 108861986488346) (lf 136905372803241) (lf 136905372803241)) (lf 3473723)) (node (node (lf 34636696870927) (lf 9150404799263056248856) (lf 34636696870927) (lf 34636696870927)) (node (lf 1044949476048404616) (lf 9395552268) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 132507057856689) (lf 1126007667169984548) (lf 132507057856689) (lf 132507057856689)) (lf 3285391)) (node (node (lf 131403519221903) (lf 981897974504865822) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948557) (lf 1125977980355788814) (lf 16174948557) (lf 16174948557)) (node (lf 13946297033705294348346) (lf 15838576690) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 878304192119652376))) (node (node (node (lf 774704907479523466) (lf 963865988708352046) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16711622825) (lf 14093533217) (lf 16711622825) (lf 16711622825)) (node (lf 67626072694811) (lf 134150485868566) (lf 67626072694811) (lf 67626072694811)) (node (lf 3277083) (lf 9224471024023693590598) (lf 3277083) (lf 3277083))) (node (node (lf 10330428900450345598984) (lf 1135026963804553306) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1056817) (lf 9127116808) (lf 1056817) (lf 1056817)) (node (lf 68726792478797) (lf 1125984577425653786) (lf 68726792478797) (lf 68726792478797)) (lf 3162439)) (node (node (lf 319523) (lf 8043537106642709839900) (lf 319523) (lf 319523)) (node (lf 1486246157188956170) (lf 8707745985290935238668) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 1675407239156768820) (lf 14093533222) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3375481)) (node (node (lf 7583703081) (lf 8855419042361449857082) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 1071934784022134798) (lf 1744981) (lf 1744981)) (node (lf 114852675792889672658419804) (lf 130855172161606) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 837759151358033948)))) (node (node (node (node (lf 872488965) (lf 112161125400606) (lf 872488965) (lf 872488965)) (node (lf 33538661834789) (lf 78073982910478) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003847) (lf 9224416950041839468558) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056889) (lf 135255903092846) (lf 1056889) (lf 1056889))) (node (node (lf 9346855575561) (lf 927848737836482614) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451571470490) (lf 76974940848136) (lf 137451571470490) (lf 137451571470490)) (node (lf 6376087583) (lf 8560235088593331830806) (lf 6376087583) (lf 6376087583)) (lf 3162407)) (node (node (lf 32437673615371) (lf 819734300642754576) (lf 32437673615371) (lf 32437673615371)) (node (lf 178126521409540) (lf 1107960283043086344) (lf 178126521409540) (lf 178126521409540)) (node (lf 1080994218401956012) (lf 3355754532) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3391829)) (node (node (lf 57727112224777) (lf 8043708243428550230044) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 9224047654872394416142) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 1071964470836232230) (lf 16712130775) (lf 16712130775)) (lf 878285499884830736))) (node (node (node (lf 11342651529) (lf 918826693899681832) (lf 11342651529) (lf 11342651529)) (node (lf 65425170161703) (lf 1125988427595989014) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108004270019068054) (lf 9002704744784033169430) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178761) (lf 1108000964973576242) (lf 3178761) (lf 3178761))) (node (node (lf 7674638256168252850316) (lf 1135009371618508858) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091067) (lf 675614713446580232) (lf 16980091067) (lf 16980091067)) (node (lf 1990891) (lf 1071941381091786778) (lf 1990891) (lf 1990891)) (lf 3506479)) (node (node (lf 51129237069837) (lf 756688302966554648) (lf 51129237069837) (lf 51129237069837)) (node (lf 15638143175) (lf 9076437672385918910476) (lf 15638143175) (lf 15638143175)) (node (lf 1974385) (lf 15972810788) (lf 1974385) (lf 1974385)) (lf 3260771)) (node (node (lf 103365905588364) (lf 837769590141796382) (lf 103365905588364) (lf 103365905588364)) (node (lf 130855776862350) (lf 1107963581577854990) (lf 130855776862350) (lf 130855776862350)) (node (lf 136905775325369) (lf 1099008059235991590) (lf 136905775325369) (lf 136905775325369)) (lf 981891930814890000))) (node (node (node (lf 42333143965709) (lf 954857689941966892) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639541) (lf 1318950) (lf 8120639541) (lf 8120639541)) (node (lf 14564368537) (lf 1044917583901671446) (lf 14564368537) (lf 14564368537)) (node (lf 3162391) (lf 9003074065242245660740) (lf 3162391) (lf 3162391))) (node (node (lf 1252030385236410391) (lf 981901277938794580) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1564859) (lf 8781343808202534502408) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 130852219371546) (lf 1925227) (lf 1925227)) (lf 3408193)) (node (node (lf 86441664369572614550798350) (lf 783712100156686364) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 6107553869) (lf 9395650572) (lf 6107553869) (lf 6107553869)) (node (lf 16577896691) (lf 1126015363751493668) (lf 16577896691) (lf 16577896691)) (lf 3457393)) (node (node (lf 130853696299150) (lf 1117012562409111582) (lf 130853696299150) (lf 130853696299150)) (node (lf 16174948497) (lf 115458251046926) (lf 16174948497) (lf 16174948497)) (node (lf 16980599003) (lf 16778215474) (lf 16980599003) (lf 16980599003)) (lf 981874339165716504))) (node (node (node (lf 918828892453732493) (lf 1116988376039227438) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 33539064487963) (lf 15570313320) (lf 33539064487963) (lf 33539064487963)) (node (lf 14698561690) (lf 891795194289471510) (lf 14698561690) (lf 14698561690)) (node (lf 3440925) (lf 9224471042715391262824) (lf 3440925) (lf 3440925))) (node (node (lf 10268893321) (lf 1135043458626453624) (lf 10268893321) (lf 10268893321)) (node (lf 1564849) (lf 1071931485487153160) (lf 1564849) (lf 1564849)) (node (lf 68727060930605) (lf 8560181047596826542106) (lf 68727060930605) (lf 68727060930605)) (lf 3293511)) (node (node (lf 10773132750418941878306) (lf 9297933718055750565916) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 7315497029) (lf 9002902897670079692812) (lf 7315497029) (lf 7315497029)) (node (lf 139104664576181) (lf 16375513126) (lf 139104664576181) (lf 139104664576181)) (lf 3473785)) (node (node (lf 11879702673) (lf 88520216551438) (lf 11879702673) (lf 11879702673)) (node (lf 64327135158341) (lf 7305793436785970806798) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792886373586534460) (lf 127557442535506) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 927848736091652124)))) (node (node (node (node (lf 4630618117) (lf 117660831105054) (lf 4630618117) (lf 4630618117)) (node (lf 11363716799950966136868) (lf 78073983025166) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 103367511432038939215151126) (lf 9224443971639603740686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 137455463252086) (lf 3195139) (lf 3195139))) (node (node (lf 82209907429036952849072136) (lf 981884785264377910) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124077) (lf 5534662808028219293704) (lf 4094124077) (lf 4094124077)) (node (lf 778333) (lf 9224434968838395494422) (lf 778333) (lf 778333)) (lf 3309863)) (node (node (lf 10404368998033204142090) (lf 9150341744470226436112) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1630279) (lf 9002956938666584981512) (lf 1630279) (lf 1630279)) (node (lf 62129856700463) (lf 127550328455204) (lf 62129856700463) (lf 62129856700463)) (lf 3539287)) (node (node (lf 128105521160329) (lf 9150566931048665137180) (lf 128105521160329) (lf 128105521160329)) (node (lf 6375989263) (lf 8559982882616152113166) (lf 6375989263) (lf 6375989263)) (node (lf 2039929) (lf 945864778902454310) (lf 2039929) (lf 2039929)) (lf 756694357259911184))) (node (node (node (lf 1812045835) (lf 981877088682983464) (lf 1812045835) (lf 1812045835)) (node (lf 135802505322647) (lf 84665751052314) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401685) (lf 10066624534) (lf 5973401685) (lf 5973401685)) (node (lf 3326217) (lf 1108015258624950322) (lf 3326217) (lf 3326217))) (node (node (lf 14295670937) (lf 981896879892283468) (lf 14295670937) (lf 14295670937)) (node (lf 12684992669) (lf 8559964864919107715080) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 84665751093274) (lf 1990819) (lf 1990819)) (lf 3277107)) (node (node (lf 10537361549) (lf 927825091356770328) (lf 10537361549) (lf 10537361549)) (node (lf 14027366537) (lf 84671790792716) (lf 14027366537) (lf 14027366537)) (node (lf 111225898279995991730552880) (lf 107756703334436) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3211625)) (node (node (lf 1062952877965025420) (lf 927843783054671902) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965261) (lf 882783596853903374) (lf 7583965261) (lf 7583965261)) (node (lf 1121531563521933528) (lf 1108016358136594470) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 89620398456856))) (node (node (node (lf 81000834017453136196747268) (lf 1116987276527599660) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416639157) (lf 137449758998566) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 1125982378402299926) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 9076897070334237114436) (lf 3326231) (lf 3326231))) (node (node (lf 1252047979033116695) (lf 981902377450422358) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 516157) (lf 9127100424) (lf 516157) (lf 516157)) (node (lf 8255299691) (lf 882790193923768346) (lf 8255299691) (lf 8255299691)) (lf 3522881)) (node (node (lf 270365) (lf 927827290380025884) (lf 270365) (lf 270365)) (node (lf 6107537419) (lf 127552744914956) (lf 6107537419) (lf 6107537419)) (node (lf 16577880275) (lf 1108015258624950308) (lf 16577880275) (lf 16577880275)) (lf 3178869)) (node (node (lf 3288719405) (lf 7600977387255553949740) (lf 3288719405) (lf 3288719405)) (node (lf 185823237144659) (lf 134149948997646) (lf 185823237144659) (lf 185823237144659)) (node (lf 138004481663163) (lf 129755526299716) (lf 138004481663163) (lf 138004481663163)) (lf 1135014318682636312))) (node (node (node (lf 43432789811215) (lf 918833290969448500) (lf 43432789811215) (lf 43432789811215)) (node (lf 67624193450035) (lf 15973228654) (lf 67624193450035) (lf 67624193450035)) (node (lf 6241869909) (lf 1107967979624480790) (lf 6241869909) (lf 6241869909)) (node (lf 3359007) (lf 9224480052113669275756) (lf 3359007) (lf 3359007))) (node (node (lf 119307280507017) (lf 6346364587667236257808) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548449) (lf 9127215112) (lf 1548449) (lf 1548449)) (node (lf 13429788191944845393964) (lf 8707809043382299934746) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3244363)) (node (node (lf 30239724216359) (lf 6863008536317934354460) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315496973) (lf 5682272792713718054926) (lf 7315496973) (lf 7315496973)) (node (lf 139104664330421) (lf 108856349179942) (lf 139104664330421) (lf 139104664330421)) (lf 3219847)) (node (node (lf 16174686381) (lf 74769341095944) (lf 16174686381) (lf 16174686381)) (node (lf 134704470319301) (lf 9076680867865308987406) (lf 134704470319301) (lf 134704470319301)) (node (lf 139105000128700) (lf 135254024044626) (lf 139105000128700) (lf 139105000128700)) (lf 1080953531236483100)))) (node (node (node (node (lf 22541129293829) (lf 136350381572126) (lf 22541129293829) (lf 22541129293829)) (node (lf 1499191) (lf 1107974028549603342) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 693636808403271702) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 1062957271447273522) (lf 3293443) (lf 3293443))) (node (node (lf 97316511015049) (lf 918836589504331834) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094074909) (lf 639585917232857096) (lf 4094074909) (lf 4094074909)) (node (lf 1056857) (lf 9224480004834669281302) (lf 1056857) (lf 1056857)) (lf 3522857)) (node (node (lf 120407060603019) (lf 7600977371862391160848) (lf 120407060603019) (lf 120407060603019)) (node (lf 14430101703) (lf 9224434961141814099976) (lf 14430101703) (lf 14430101703)) (node (lf 16175194347) (lf 135247849373732) (lf 16175194347) (lf 16175194347)) (lf 3440993)) (node (node (lf 127555698237576) (lf 981877083783626782) (lf 127555698237576) (lf 127555698237576)) (node (lf 100949364644900102929432590) (lf 78067876003854) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 113643749955258445950812216) (lf 1126008766681628710) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 819744752043212816))) (node (node (node (lf 221195) (lf 1134999476013858856) (lf 221195) (lf 221195)) (node (lf 135252682399894) (lf 10804838436) (lf 135252682399894) (lf 135252682399894)) (node (lf 5973385241) (lf 1044917583901655062) (lf 5973385241) (lf 5973385241)) (node (lf 3211535) (lf 1126034055449444402) (lf 3211535) (lf 3211535))) (node (node (lf 116560313417880) (lf 1135019267223158860) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228341815) (lf 693629111821877256) (lf 4228341815) (lf 4228341815)) (node (lf 1621361844068098088) (lf 1107970178647638042) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3424565)) (node (node (lf 846764701413228684) (lf 6420223625954293252120) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15638077577) (lf 76968364376076) (lf 15638077577) (lf 15638077577)) (node (lf 132507192107185) (lf 137447141163044) (lf 132507192107185) (lf 132507192107185)) (lf 3244397)) (node (node (lf 61027123585063) (lf 1080966172666970142) (lf 61027123585063) (lf 61027123585063)) (node (lf 1712335) (lf 1062927584633077774) (lf 1712335) (lf 1712335)) (node (lf 2056315) (lf 13153894450) (lf 2056315) (lf 2056315)) (lf 783715955561054232))) (node (node (node (lf 112711552835723) (lf 837765199141748782) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416622761) (lf 13153894433) (lf 12416622761) (lf 12416622761)) (node (lf 6376087579) (lf 115458787917846) (lf 6376087579) (lf 6376087579)) (node (lf 3490073) (lf 9003056051943247773766) (lf 3490073) (lf 3490073))) (node (node (lf 117659959230615) (lf 1080983768276009050) (lf 117659959230615) (lf 117659959230615)) (node (lf 499769) (lf 945830694041714696) (lf 499769) (lf 499769)) (node (lf 16846266603) (lf 1062934181702942746) (lf 16846266603) (lf 16846266603)) (lf 3227973)) (node (node (lf 1319065) (lf 1080949679992324124) (lf 1319065) (lf 1319065)) (node (lf 7181295627) (lf 135249326424076) (lf 7181295627) (lf 7181295627)) (node (lf 68727597867093) (lf 1126035154961088548) (lf 68727597867093) (lf 68727597867093)) (lf 3211639)) (node (node (lf 3288703017) (lf 8043699252721969889338) (lf 3288703017) (lf 3288703017)) (node (lf 981902380739748034) (lf 891790796242960398) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 68727732084797) (lf 137452107808836) (lf 68727732084797) (lf 68727732084797)) (lf 774708756574732316))) (node (node (node (lf 9961593105863934074890) (lf 981883685752750132) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 11585104751533025091634) (lf 16778215457) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241820749) (lf 8560172038198548529174) (lf 6241820749) (lf 6241820749)) (lf 3490079)) (node (node (lf 7969822190145161576584) (lf 7822104113566684741648) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 855787295642878112) (lf 127552476479496) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 139104127639725) (lf 9003056027753991962650) (lf 139104127639725) (lf 139104127639725)) (lf 3391821)) (node (node (lf 1324087980348203042) (lf 7822257242551085383708) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 114912724033677) (lf 675618012786769934) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135041812513849524) (lf 130849266090022) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 3391869)) (node (node (lf 8855234388183685070992) (lf 1044909887320236040) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564368581) (lf 9002902898769591320590) (lf 14564368581) (lf 14564368581)) (node (lf 16846348479) (lf 134155988795496) (lf 16846348479) (lf 16846348479)) (lf 1135014318951071772))))) (node (node (node (node (node (lf 1335435) (lf 100066497314846) (lf 1335435) (lf 1335435)) (node (lf 1482805) (lf 891801246301208588) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 8781695092272004923406) (lf 48934106587207) (lf 48934106587207)) (node (lf 16779165886) (lf 135255768875116) (lf 16779165886) (lf 16779165886))) (node (node (lf 113261375783055) (lf 837769597188259894) (lf 113261375783055) (lf 113261375783055)) (node (lf 104466222637210) (lf 1126029660020228204) (lf 104466222637210) (lf 104466222637210)) (node (lf 8389369885) (lf 8560181045397803286550) (lf 8389369885) (lf 8389369885)) (lf 3260709)) (node (node (lf 32437539397643) (lf 8043483056850111528976) (lf 32437539397643) (lf 32437539397643)) (node (lf 46734412128261) (lf 137448081276936) (lf 46734412128261) (lf 46734412128261)) (node (lf 139104127393965) (lf 9224443978236673507354) (lf 139104127393965) (lf 139104127393965)) (lf 3277139)) (node (node (lf 57727649128487) (lf 9297996768450533867548) (lf 57727649128487) (lf 57727649128487)) (node (lf 129756332400780) (lf 8781325797102559870990) (lf 129756332400780) (lf 129756332400780)) (node (lf 205616661053494) (lf 945863679390810150) (lf 205616661053494) (lf 205616661053494)) (lf 3539325))) (node (node (node (lf 1188972293469052932) (lf 810740302842593320) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 30239992635415) (lf 1062938032812687382) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 7305604289999667413014) (lf 135804116066455) (lf 135804116066455)) (node (lf 3482023) (lf 1071965570347876402) (lf 3482023) (lf 3482023))) (node (node (lf 114910844559497) (lf 981891933633462330) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685107381) (lf 9002650693891923230728) (lf 12685107381) (lf 12685107381)) (node (lf 1712289) (lf 945840589646364698) (lf 1712289) (lf 1712289)) (lf 3522861)) (node (node (lf 119859250946186) (lf 6862891440528599253016) (lf 119859250946186) (lf 119859250946186)) (node (lf 13356277897) (lf 639588116256112652) (lf 13356277897) (lf 13356277897)) (node (lf 16040943791) (lf 14093533220) (lf 16040943791) (lf 16040943791)) (lf 3162467)) (node (node (lf 11068532865974057410572) (lf 981880382318559262) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130855844044998) (lf 1062927584633061390) (lf 130855844044998) (lf 130855844044998)) (node (lf 136905775554745) (lf 1071984262045827110) (lf 136905775554745) (lf 136905775554745)) (lf 963859940119330832))) (node (node (node (lf 1155085) (lf 918841537910636588) (lf 1155085) (lf 1155085)) (node (lf 8120639543) (lf 134151224066084) (lf 8120639543) (lf 8120639543)) (node (lf 14564384921) (lf 882787994900414486) (lf 14564384921) (lf 14564384921)) (node (lf 3457297) (lf 9224317900536851087428) (lf 3457297) (lf 3457297))) (node (node (lf 47830836387863) (lf 1135020366734786638) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243487) (lf 7748326140072920563720) (lf 4228243487) (lf 4228243487)) (node (lf 16175145129) (lf 115459056353306) (lf 16175145129) (lf 16175145129)) (lf 3506491)) (node (node (lf 52228882915343) (lf 8043618169236979400728) (lf 52228882915343) (lf 52228882915343)) (node (lf 1044953874094915720) (lf 882782497342275596) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1085498367919390896) (lf 1107994367903711268) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3309935)) (node (node (lf 131404458745999) (lf 981901273039798302) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432081) (lf 9529868302) (lf 14027432081) (lf 14027432081)) (node (lf 1702428286225432634) (lf 15972810802) (lf 1702428286225432634) (lf 1702428286225432634)) (lf 918823944382414872))) (node (node (node (lf 918820095555379338) (lf 963877534318641198) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16711622809) (lf 14094180434) (lf 16711622809) (lf 16711622809)) (node (lf 8255135771) (lf 135249997512726) (lf 8255135771) (lf 8255135771)) (node (lf 3293467) (lf 8781713156148537688168) (lf 3293467) (lf 3293467))) (node (node (lf 10330573028833030774806) (lf 1117024659922944112) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 96718788214909369626001440) (lf 74770146443272) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 68726792478765) (lf 8560172040397571784730) (lf 68726792478765) (lf 68726792478765)) (lf 3211591)) (node (node (lf 417827) (lf 6862963500321660567580) (lf 417827) (lf 417827)) (node (lf 1486246157188972554) (lf 9076680866765797359628) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 1675405039931916340) (lf 15570108454) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3408249)) (node (node (lf 7583703057) (lf 9150566947541339553850) (lf 7583703057) (lf 7583703057)) (node (lf 48933972369477) (lf 1098956382189010958) (lf 48933972369477) (lf 48933972369477)) (node (lf 114852675792889672658419772) (lf 134153707094086) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 878304192388087836)))) (node (node (node (node (lf 2483101701) (lf 113260637044766) (lf 2483101701) (lf 2483101701)) (node (lf 64324987412517) (lf 9529729038) (lf 64324987412517) (lf 64324987412517)) (node (lf 47834326425623) (lf 8781713106670514438158) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056881) (lf 137454926381166) (lf 1056881) (lf 1056881))) (node (node (lf 44533509398537) (lf 954863187500105782) (lf 44533509398537) (lf 44533509398537)) (node (lf 137451705688218) (lf 7231754255613330292744) (lf 137451705688218) (lf 137451705688218)) (node (lf 6376054863) (lf 9076743922658138800150) (lf 6376054863) (lf 6376054863)) (lf 3211559)) (node (node (lf 50029859659787) (lf 837748699420672016) (lf 50029859659787) (lf 50029859659787)) (node (lf 1459212463857246212) (lf 9076680864566774104072) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1135037413930401964) (lf 107756703236132) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3539285)) (node (node (lf 89464347826477860678582280) (lf 8043735265026314502172) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6375989319) (lf 693632410490978318) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 1098986069003108390) (lf 16712130743) (lf 16712130743)) (lf 734172510832263184))) (node (node (node (lf 92369178460297) (lf 927833893154439208) (lf 92369178460297) (lf 92369178460297)) (node (lf 65424633159703) (lf 10335035418) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108004270018969750) (lf 9076491721079005593622) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211529) (lf 1071984262045827122) (lf 3211529) (lf 3211529))) (node (node (lf 7674638256168252850312) (lf 927853684363739212) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685058221) (lf 675614714251886600) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 1098962979258662938) (lf 1925315) (lf 1925315)) (lf 3162419)) (node (node (lf 10478164998020239958042) (lf 783709901133430808) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14564253833) (lf 5682272791614206427148) (lf 14564253833) (lf 14564253833)) (node (lf 62129856946281) (lf 16375513124) (lf 62129856946281) (lf 62129856946281)) (lf 3309923)) (node (node (lf 129754989985965) (lf 963870381587218462) (lf 129754989985965) (lf 129754989985965)) (node (lf 1712209) (lf 1125977980355772430) (lf 1712209) (lf 1712209)) (node (lf 136905641238745) (lf 1108015258624950310) (lf 136905641238745) (lf 136905641238745)) (lf 1080953530431176720))) (node (node (node (lf 42334217707533) (lf 963864889196724268) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825541145) (lf 1056806) (lf 3825541145) (lf 3825541145)) (node (lf 2040025) (lf 1062931982679588886) (lf 2040025) (lf 2040025)) (node (lf 3211543) (lf 9076861041537218084932) (lf 3211543) (lf 3211543))) (node (node (lf 1252047977422454807) (lf 981901280086278228) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819292335) (lf 9002704737087451774984) (lf 12819292335) (lf 12819292335)) (node (lf 7449976939) (lf 134150754304026) (lf 7449976939) (lf 7449976939)) (lf 3440961)) (node (node (lf 86441664369572614550765582) (lf 810733698323562524) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 7181295693) (lf 107761535320076) (lf 7181295693) (lf 7181295693)) (node (lf 16846332147) (lf 1071984262045827108) (lf 16846332147) (lf 16846332147)) (lf 3482023)) (node (node (lf 1071961176731410574) (lf 1135026961187029022) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1728595) (lf 127552879132686) (lf 1728595) (lf 1728595)) (node (lf 16980598971) (lf 108864805060676) (lf 16980598971) (lf 16980598971)) (lf 981891931351760920))) (node (node (node (lf 1171471) (lf 1135002774548742190) (lf 1171471) (lf 1171471)) (node (lf 67624059232307) (lf 15838576673) (lf 67624059232307) (lf 67624059232307)) (node (lf 137453652033690) (lf 945838390623223830) (lf 137453652033690) (lf 137453652033690)) (node (lf 3473693) (lf 9224480049914646020200) (lf 3473693) (lf 3473693))) (node (node (lf 12416393367) (lf 5756068777307456864272) (lf 12416393367) (lf 12416393367)) (node (lf 1564833) (lf 1098953083654029320) (lf 1564833) (lf 1564833)) (node (lf 62129722466349) (lf 9002902905366661087258) (lf 62129722466349) (lf 62129722466349)) (lf 3342663)) (node (node (lf 10773096719422698307588) (lf 6715398554930970476572) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5167947789) (lf 8707908114877520871436) (lf 5167947789) (lf 5167947789)) (node (lf 139104933028053) (lf 16509747238) (lf 139104933028053) (lf 139104933028053)) (lf 3506553)) (node (node (lf 16174686383) (lf 134151224172660) (lf 16174686383) (lf 16174686383)) (node (lf 12544308438262711230532) (lf 8560172033800502018062) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139105067245805) (lf 129756465823826) (lf 139105067245805) (lf 139105067245805)) (lf 963859940924637212)))) (node (node (node (node (lf 4630814725) (lf 119857706909726) (lf 4630814725) (lf 4630814725)) (node (lf 16443187381) (lf 1062938032275816462) (lf 16443187381) (lf 16443187381)) (node (lf 103367511432038939215052822) (lf 9076897040647423164430) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227907) (lf 891820483057057842) (lf 3227907) (lf 3227907))) (node (node (lf 82209907429036952849055752) (lf 1080963977066709046) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124061) (lf 639585916293333000) (lf 4094124061) (lf 4094124061)) (node (lf 778321) (lf 9224443976037650251798) (lf 778321) (lf 778321)) (lf 3326247)) (node (node (lf 10404369013426366930954) (lf 7600833256674315042832) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 21878128711) (lf 8781695088973470040072) (lf 21878128711) (lf 21878128711)) (node (lf 61030076637231) (lf 129749620146212) (lf 61030076637231) (lf 61030076637231)) (lf 3318163)) (node (node (lf 101166882300040) (lf 9298140883638609985564) (lf 101166882300040) (lf 101166882300040)) (node (lf 7449731087) (lf 8707556835206096961550) (lf 7449731087) (lf 7449731087)) (node (lf 66528440393833) (lf 1071965570347876390) (lf 66528440393833) (lf 66528440393833)) (lf 774708755769425936))) (node (node (node (lf 106507) (lf 981891932425502760) (lf 106507) (lf 106507)) (node (lf 104465954168982) (lf 84671052791834) (lf 104465954168982) (lf 104465954168982)) (node (lf 8120901719) (lf 82466727821334) (lf 8120901719) (lf 8120901719)) (node (lf 3178765) (lf 1126029657402867762) (lf 3178765) (lf 3178765))) (node (node (lf 14295670941) (lf 981896882039767116) (lf 14295670941) (lf 14295670941)) (node (lf 16980091053) (lf 8781325793804024987656) (lf 16980091053) (lf 16980091053)) (node (lf 133056612024482) (lf 891797393312628762) (lf 133056612024482) (lf 133056612024482)) (lf 3309875)) (node (node (lf 12684861595) (lf 981868287690522648) (lf 12684861595) (lf 12684861595)) (node (lf 15638143173) (lf 8559982881516640485388) (lf 15638143173) (lf 15638143173)) (node (lf 111225898279994892218925104) (lf 127550328553508) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3309929)) (node (node (lf 1433647) (lf 954865381221548062) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 891790796242862094) (lf 5436448785) (lf 5436448785)) (node (lf 1121531563521802424) (lf 1108019656671526950) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 107212584501272))) (node (node (node (lf 86321394720907) (lf 1135001675037114412) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416639145) (lf 409633) (lf 12416639145) (lf 12416639145)) (node (lf 51133398278171) (lf 10066739222) (lf 51133398278171) (lf 51133398278171)) (node (lf 3375385) (lf 9224480030123436720196) (lf 3375385) (lf 3375385))) (node (node (lf 118209782161559) (lf 1080981569252753494) (lf 118209782161559) (lf 118209782161559)) (node (lf 516153) (lf 74770146426888) (lf 516153) (lf 516153)) (node (lf 909419) (lf 891797393312727066) (lf 909419) (lf 909419)) (lf 3547567)) (node (node (lf 270361) (lf 954848888546902044) (lf 270361) (lf 270361)) (node (lf 7181279243) (lf 129751768203276) (lf 7181279243) (lf 7181279243)) (node (lf 16846315731) (lf 1126029657402867748) (lf 16846315731) (lf 16846315731)) (lf 3277173)) (node (node (lf 3288719401) (lf 8043618181331607306286) (lf 3288719401) (lf 3288719401)) (node (lf 185823505580115) (lf 135249460641806) (lf 185823505580115) (lf 185823505580115)) (node (lf 9298289549712696230074) (lf 130855037943876) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 89620666892316))) (node (node (node (lf 43433863553039) (lf 927840490224205876) (lf 43433863553039) (lf 43433863553039)) (node (lf 67624193450011) (lf 16375513121) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241869901) (lf 1125982378402398230) (lf 6241869901) (lf 6241869901)) (node (lf 3408159) (lf 9224471046013926146158) (lf 3408159) (lf 3408159))) (node (node (lf 12416393353) (lf 6420151563962208682000) (lf 12416393353) (lf 12416393353)) (node (lf 1515697) (lf 107761266884616) (lf 1515697) (lf 1515697)) (node (lf 132507057873101) (lf 9002956948562189631514) (lf 132507057873101) (lf 132507057873101)) (lf 3260747)) (node (node (lf 10846928735012546469922) (lf 8043600157037493141532) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 59928551661581) (lf 675618011847245838) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135043461982863572) (lf 115454224252966) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3244411)) (node (node (lf 11879653521) (lf 9127075848) (lf 11879653521) (lf 11879653521)) (node (lf 14295916741) (lf 7748524301755060109326) (lf 14295916741) (lf 14295916741)) (node (lf 139105000063164) (lf 137453047332946) (lf 139105000063164) (lf 139105000063164)) (lf 1116982328255512604)))) (node (node (node (node (lf 22541666230281) (lf 138549404860446) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339772796967) (lf 1125988427059118094) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 693636808537489430) (lf 135804250415255) (lf 135804250415255)) (node (lf 3318163) (lf 1098986069003108402) (lf 3318163) (lf 3318163))) (node (node (lf 114908697059465) (lf 927843788759089210) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107765) (lf 7231763262812585050120) (lf 8389107765) (lf 8389107765)) (node (lf 1056849) (lf 10335059994) (lf 1056849) (lf 1056849)) (lf 3391789)) (node (node (lf 102265051635850) (lf 7896125277042280857616) (lf 102265051635850) (lf 102265051635850)) (node (lf 117661570228418) (lf 9224470989938833129480) (lf 117661570228418) (lf 117661570228418)) (node (lf 16175194319) (lf 137447141064740) (lf 16175194319) (lf 16175194319)) (lf 3473761)) (node (node (lf 1044936280432255112) (lf 837764092583575582) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 131405666967751) (lf 9529753614) (lf 131405666967751) (lf 131405666967751)) (node (lf 113643749955258445145505848) (lf 1062964968028782630) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 837759150552727568))) (node (node (node (lf 9597722763) (lf 783720904101576748) (lf 9597722763) (lf 9597722763)) (node (lf 1515577) (lf 294945) (lf 1515577) (lf 1515577)) (node (lf 8120901657) (lf 1071939182068531222) (lf 8120901657) (lf 8120901657)) (node (lf 3244303) (lf 1126035154961088562) (lf 3244303) (lf 3244303))) (node (node (lf 14228553880) (lf 981897979403911246) (lf 14228553880) (lf 14228553880)) (node (lf 4228341807) (lf 84671522357256) (lf 4228341807) (lf 4228341807)) (node (lf 197919610052648) (lf 1125984577425555482) (lf 197919610052648) (lf 197919610052648)) (lf 3359031)) (node (node (lf 17044242358287) (lf 7527046284777389129752) (lf 17044242358287) (lf 17044242358287)) (node (lf 15638143113) (lf 9395535884) (lf 15638143113) (lf 15638143113)) (node (lf 132507192074449) (lf 891820483057057828) (lf 132507192074449) (lf 132507192074449)) (lf 3342701)) (node (node (lf 61026049777679) (lf 1116994970222805022) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948559) (lf 1071934784022036494) (lf 16174948559) (lf 16174948559)) (node (lf 68727731871803) (lf 13288128562) (lf 68727731871803) (lf 68727731871803)) (lf 810737553325326360))) (node (node (node (lf 95118293082253) (lf 918829992434565166) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416622745) (lf 13154656324) (lf 12416622745) (lf 12416622745)) (node (lf 67626341195803) (lf 127553416003606) (lf 67626341195803) (lf 67626341195803)) (node (lf 3522841) (lf 9076843028238220197958) (lf 3522841) (lf 3522841))) (node (node (lf 117659959230615) (lf 1080983770423492698) (lf 117659959230615) (lf 117659959230615)) (node (lf 499761) (lf 1044909887320260616) (lf 499761) (lf 499761)) (node (lf 16846282987) (lf 1071941381091901466) (lf 16846282987) (lf 16846282987)) (lf 3260741)) (node (node (lf 1319057) (lf 1116978477548159004) (lf 1319057) (lf 1319057)) (node (lf 7181393931) (lf 137448349712396) (lf 7181393931) (lf 7181393931)) (node (lf 68727597867061) (lf 409638) (lf 68727597867061) (lf 68727597867061)) (lf 3252619)) (node (node (lf 3288702993) (lf 8043708259921224646714) (lf 3288702993) (lf 3288702993)) (node (lf 1089988771796639938) (lf 945833992576712718) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 68727732019293) (lf 115462009143366) (lf 68727732019293) (lf 68727732019293)) (lf 783715955829489692))) (node (node (node (lf 9961593105864873598986) (lf 981891933230809140) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 94905178124558541550665754) (lf 16778535034) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369941) (lf 8781532967083465801750) (lf 8389369941) (lf 8389369941)) (lf 3522847)) (node (node (lf 1269787) (lf 702640708720492560) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 129751499767816) (lf 1614019) (lf 1614019)) (node (lf 130307900154029) (lf 9224416956638909235226) (lf 130307900154029) (lf 130307900154029)) (lf 3359055)) (node (node (lf 1384489) (lf 7896044218846057807900) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 7231799294908138962958) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 134148203626534) (lf 2023543) (lf 2023543)) (lf 3416479)) (node (node (lf 32439284441139) (lf 725157614727577612) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443449557) (lf 9076689875064563744782) (lf 16443449557) (lf 16443449557)) (node (lf 16846282943) (lf 135255500439656) (lf 16846282943) (lf 16846282943)) (lf 92369915805726))))))
set_option maxRecDepth 524288 in
private def p30373 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d409246cb8d960b9a7ddc2e70dae1b527dcc3a5063d3ede01f809900d13ad60b28eb49f5f010c0444e7d881a3eba3a1c4ab1cfa1d0a0e8c1bf1ac507360e682ed03a118fe01c863e9f6b00f47d9c36d1d413b1e01d8ec68f13135428d46a98f121aa27d8ce7f0d051a5e0b286969d7b059c75e4faf88c23b327d6ce7f0d613eae2cb85849f530c6c7a5c5850dd61d863a287608ef31d143bc420582ce0812340c17309563d2c3404f5b82c63d6a7d3c4cf1d553e9676d8e789d3b059c74e417d82fa1876002861d0d293d9e0b38f669f4712ac002861d0e5d1b9e18d80050dce1dd430a468f8d1e05ea3a0c6f30a361dd43a047318e6212aa76ec1651db93a5e03a8077134d18fe09f807f000a3a5c31f4fa182aa093c075456b8ad612da28cc4d70a320d8c37c8746868f03dc05f4345868a128c1a34f9f857217da7cec3bb07513e6e1e184a88a6b183c29a4f99879602b27cbc5750be93e5615285ea8caf19d432b4f2388863c8a7c9c153076201e47b9c4a11ee6053a7c8c439018e039a099c159009a12140994f8f82aa0a8402581329f1b154418183f907c13db6129843f09423db407346978d2e05ea312c15904a610fc31280949f171d44324c7230c913e260f383b901253dd62438f750bda1e14338c7230ce119fe2a684b687170c441c5462b8c5619fa7c3c4bb04a23e1677185369e9f0a9424385e91e9e16727c1c4871f0305540994f6982ae3da27bfc2e701d21b3c32dc76b0cb53df636782e69e733ce41734f5782ae3d5a7bdc65b0ed6191235fc7890d7d3de6129859d01d61dbc32ec7230cb93dde06b8ef69eeb0a9409946298c52055c32e80ea9ee719d438c4f7181320ea27b7c4a11edb196c3b5871c8c8f0f9405d46278c4e191a33ac7890ce93dae74683629ed303ac33581328ebb1dd43ae4f6784f23a7230dc61b00091af635e82129ecb03b406c4f6381da0372189c2ff06253d867a6830c9ebf15e47aec0b70aed0c4e20083129eb70c3c7a681708c9718ac3254edf82b2079c1dc8097087e094c3124e819d0212aa34fcedf0d3d1c9e39384aa9d3f12ac74f83628cd719ac3bf86588e9b189c3a6469d8c561a727acc01106153d5e04b86258c8a189432d80ea80bb01740054f559d161b927a9c1e7077214da7a8c2a5090e16842f68f4f8ece1df63bf877c9e9b1a24370c7170dc11af635e876b0f01197e315865e8db312ac36c8f4b8ee61c9a7a4c03b06c53d1e02181269e8b0f64383c0050e0e1d1430d4ed5804a1a36346862d8ee618b234bc6971daa0c627a1c423063d3d06021800a9e7f047409e4f3d898a16ea4b6c1f1032d259e4b38299052a25b24b3c9670546261a79dc2e70b3e3ce63b486ce863f0c0418f434387860d0a78ecf1d0265046e08d800a9e6f01040344f1989423c641f74f35860610aa795c3bd1e553cce0ad84a89e630bdc797c2eb039124be03b8075125d3cb62a784b69e570c741d4434386220d0a794c04100153c9e0f5819692830c441c24935926a01cc4a046cd8d9a0b9a790c3bd1e4212a2792c2ff06253c8e1de84a89e430c8c1d44f1f8082019275bc62b0e49193e75b864e8ed318943b44f1d894219ac3bf871a9e371dfc34f41a1898e068278cc71b0e1b1dfc38647218c521c842504f17889202fa78ac7750c9d35362318d4c8d771dfc35d4f1385ce1aec3bf86cc9e23113c2dc4f0f82321c14331c75f0cc53c3613c8dbc9e1713742874f09899216ea783c76b0d793c162a984b69e070abc10d4f0189ba12da496c15d12593bfe52c82fc9dfb293417e4efb8602002a77cc0b91df20302770c2ff1dc13be62268ef681fb057422880fc9def057407e4ef585fe002a779c2ff096d3bc637a87049dd30a9477446918d223bbe3af863e9ddb0c0421083e28d831e243604eeb89be12da774c60b090e0b9c09986cd1dcf1dfc3354ee58c1e14d4771c2e70e9a1d3c3684ee187ee0f8276fc77f0e951dde3af87768e231e2438846ff8f121bfa39dc7730e753b7634781788e531ca425546518e8a194276dced1062d1bb638b86ec9d333a641b346178c2e001276ccea70d19187e002861d8c3e1872746ce8d062d188e31186969daf1a5c18d8ed58c461bba31ec7750c793b4e21180e09d8f0e4c7634eb182ca08a47588eac9da31bb438b86949d9f1034766c31b1d970f64764c6e70eea1c0a763c4d30c311bd63af86f49d8b0c3c309c6d90c26184630880048d5f1b643b986ae9d5b0594756468b8c461a2a761ce8b0e013a1e0028e8702e53ae60b28eb89d833aec1eb47098e2e1c22396c4ab07ae1cb475fc7450e0d1a3e255868f0eea1ca275ec3d9040a3aee38487170d6d3ae60df817c9d6f1dd43584eb5830a05ea759c16504523a762558e9d04093ac60be8eaf9cf61ac2756c22904093aae39684aa9d531abc753c7730d013a967518e9d09553a8e10782028c6f1dcc31b4ea189a63a3a74fce7d0de93a7639686b58e8a1ad274dc3651d33001437a8e978ebe185a749c3031d253a5604c803f01093a4e1fb83128c3318641b346f98e2e1be2748c36d06c93a3e1b286198c321bd2746ce7f0de51bc63788e8b8ee61b62744c31107053a1e34087730c213a1625884af1d0700fc0054e818e5239fe3ba86e68c331864395c72b095539f63af872a9cf71dd43474e7982ca05f2100c1670401) (ReplayFast.packedGroup 6 0x8ac4d75101a1ba273a87fc105130d43f6019861e8eb31b843ac50fb8ad20f5c3848758a1f3005c18690f79e9a05c287ac38d062d43ce41e883909da2082873d0e7061d43c63948725201543be4c589c3020627724d1c4690241267e4a589a30216267a876c3db08d943ae3c290e98ce204ba098c1311f12189c33750e782c61b62347c1650d1d43960c58178a1c714d47c58094a1c3089c10050df8086020a86ec9e90206265a855c0392155436e21183e2a1b33a9c0b850d788c60f5a86ac03d06cd434e00b830a8f131da438c47438e861e22868c0170619433e1f6830ca19b3aac865c6b504013e1e0208f86a193081c863c135018143164dc89ad019224ca861c3f907bd43062698e9e8bc7178c36a4e8d87263a347a44fa184563e8285fc031001542f60a5862b094142ee18084b6a173005c18750b7830a05e281dc017207542d676183d49d833b0410150b39db205e2858c6230e711bc600b86f0a15f136c25b50ad9fd60c6a855c13f00fd42a618590a79e9a05ca852c6ed062d428e3bc85c6a14306fc0bc509f8db20c3284ecf531f163e2284dc1670955426623083d8a12f089c74e5095802e05ba849c6831cf605ea848c7250981423e30e817aa11b18d4377508b8cb603aa314c62905cd422618590879eaa0c5a842c5290c11420e12d85b88e7704f415880be89e714bc39d84f2a103155c23483e0a0ff0b3c12c82389f5b3eb41004a25944a0bf283ec2990bd21df43665017843a405a83dc36d061e0d9483cc3e508aa0f8283bc22902f541d6117817aa0e71014838c3e507bd41be234901ea0db08ac102506b86063ca2834c3031e81419e30d86650229419615781e905f9418e2cb84c0a0c30fb42b4505f8452080282ec5970ac9416e1ba836d168d41660fa8546a0af1d843495055843a05ea829c5e308f21b52802c411200941462068318a09f1bd41b24fd19fa224d2826c52b03f60212825c3e508aa0f5a824c4050635411e0088ad2a0673d0c1de9032a08b0db418746af8d5e080a821c6b50c3541062ab83df083212a281fc25b0b6d40e681c8066a04b155c81283dea07b155c1ef503b86163d340b7423d87260c5a11dc23d05d608ea81cc2b5035d40de2028318a06b0ca4819c32d095140c60c5817aa05f0fd4792502d8aae0fdc1ef8419064212a2815c22f04522df2814c229155d409e22a8405203d4096221842ea04708bc75a473b8e761c9a810c3f507bd407e2ab83e2a03b010480dc13502410c261ea87011d160c22309c613061540661c986ed0635405e1038200a02b004430b501383e201a2808c367201f3bc41eb500d89be3ef2805c52f097d402679981209f9b118c7e6500784563fba802c22f01a91bc6378830aa007094c36a4fd583063f52740ce8120030e4418d4fff801e187a7fec22f1cf13fee78a80d49ff319f417346c78cfa1b1a7fbce8106313fd61b68e9e9fe711142db4ff18d861b32574c017001e2ba27f7c20f04013de67bc84aa9fdb3c941f283191fd73b241ea4fe98ca2186a7f3c0ed005d3f96008861e9fc7187c7f0c6b704010a0e1418fe08be3153c26f85d70bfe17c417e4fe1850a0bf27efc453017d3f762e484b68ecf1d9c3be85e89fb70db47ac4fd9840e15ea7ebc18d1fab003c0b74fd386ce3f462028fcf871a0c7a7e6c3671de224d27e5c3d51d7608027e4c20f04023aa675481729f8f1b7439784f49f8b004c0b74fc380823bd27dec2ff1e593e8639485858eba16127c9c2c71f253e5607680ba9f231aac3104f87826a01aa7bcc70907a93dd677883649edb01047de4f5186023ca21b1c37506c53d3e1b186f106113c7635c86fa9dd30db4185493588c60f62497c39306351dfe29987758e9a1c6a340c1630d011dce0f28f868ed7055478e475f8c163d3a3abc1571ed91d560aa8f748e9f182c7a847458c1a3de239ec92f12691cd60aa8ee88e4710f47d0471782ae3e4236bc60b1f291b2612b82368b4318342d0459f8c1a167a098c155026104be0aa812e81230564048459d8c1a16722f3c60b0bcd05be0b1816e82e7058c0b9417182c605c20b6c16302d9025e0ac80968127056404945378c1e14da075c15701d5039e0ab80e681cb055c07240e982ae03a22f4c60b0bd117b630585ec8bcb182c2f245eb8c1617aa299c60f0a651a9e36b86a68ce71b5c339467d8e4619f2002c6c900091ae636486b88cab1b2432a46358d9218d2333c7170ccd194e38b86528c771c5c31d46338e2e18ca355c74f0d551a8e3a786a28e271dac38946fd8efe1bf2361c77f0d851cce3a287568ccb1d14332472f8ebe1cf231cc75f0c711c963ba87348c5f1dd4317471f8ee61d5238ec7730e6512ae39784aa89431c94250471b8e3e128238cc71d09411b4e38d84a08da31c6425042e78da60b9a310c6d105cd001631080048c2b18540024fc185fe3a0a0a5c153029505360a9814c812b056404a4ea382ce3a8a101c167040505ee0b2817a82ef05940bb417982ca05e20a7c153029d3e660af8f989f1305647c44f538c1e3d4a1a1c44906853cfe0ad8f3e9f7f09744b649418786250275bc25d1e0502ae0af80aa8153057c05440af82be02ba056c15f015904f60ad813c87bf0c0c1ef43dd86060f721f0c30307c10f8e18183e28d9f063c34dc2e70d9e1dac34d46d585ce128475b86d49f7b)) (q (ReplayFast.packedGroup 6 0xbbc13886090c0a16dc26f854f0bad09c60ad895b23a205742c7858d12ee037c0628a2284631b2c35f8230811f056c177815d0b7a1814138858f0b1a037c047845b23a21784081899112ee032c51145e182ba037c4d889c90192288a22dc15d01be0bd42de85f702be05440ad84a705f626ec48d89e91302251c4f189db0c16121c15280cb0872124412282c5144e176c51585a30a9627940f383b90da9023e2de82ef0c0a15fc30382f50bee05440ae845b08ca117c16d85df21fe182c04781050eda43144dc84390bbb1c643898414811f182c0ae80df02be05440ad8951120225d44bf80c5048a0b1421c8415144e1c5438885e10cbe1b2c368808f01d10b6e0ad85dc84e30bd42de85f702b609c416d85dd8222042c2df896085b716f417786050afe181c0af815b130a0b6c2ee876d020a24041dc83b31306147c4bd45dd8bbe10fc12982f50b7a17dc87f860b08be116c0af815102b6129c17d87890e4212e43b7854b0b3a177436a8927020a24040f38982924f057c48781e713790b6e17a85bd0bee43fc2ef82ef0c0e1444302857f124e0b6a4c2c15b137e04144c250ff82b643fa493c15f02b61db408282c7120225c41dc852113051db60af890f07720ecc4de851f1369177e0ad815d124e041449942db85b20b5c16d845f08b605440ad84a705f610fc3c4872109721dbc3a8854b0b3a176c29989bd020a260a138c5bd05de181c28886050afe0bd42fb815f02a2129c17d815d0bbe152c8eb82711376246c4f4894713ce279430582a504a610fc0f383b90eda197c7dd814101cd09c60af815104e209dc8e88103139a273c48991cf1395475e0af815102b605744c08997132a241c495899304e209dc8e7c60b04a610fc0f383b91f761db63b887530b3a176c29945df8b7a0bbc302857f0c0e0bd42fb815b0972473c13c827104ee177c3b6896f932a040c4e6476da3a215fc0af815102b61834129843f0b3e1d943b687710d7e1d347dd91d70f12476408184930922050c483898d132208c40ec85290b2225ba8ecc51102be244c8c081d9139614844d351d78a22057c8ea8103122646041d989cb0a3e27128eac51102be056c48391810766264c28f898c8bbf0bd42de85f702b6474c4cb85df14e1474e0818487139d47460ad815d126e040c49547898c1a094c21f87890b3d473e288815f02a2056c0ae89bb123627a44c0894713ce182c2438253087e167c3b6876f0e9a46044f2851f13be124c1d98720a39b131c2a551cb894e0bec262854aa3930bec17781caa38f02548e2c6270c413fe606282451ff2053a87fd0ff1381470e8db86ef062d47068da834aa0cf055c0a9840f019d29460aa815320cd27f6331811493eb29444fe818513e929460c1818d14a10de6009801706f146fe30291230c1146f613085730b7546ee2268402a37300e400243fb87f612a28dbc16500093f3601e8fcca36b0ef418f44e789ce15a28d9c13f019946c615b81e9035946be3318118a35b13742a785ef0bad3a661cb8e98a3571acc382820307ae081c1f280c0a35306c442251a786160d3c18b5135899e1c9a363c2c105021b1c0a65133a2660f3c23691352331467617a82fb035d44d60af815b00620194018815b023e068c135913502b605748ce8a409f8b06947e244f3899e13ca8d2c40501b53b6676c816ea347060c81d51a1807628428ced19d233f081c05c519d80023aa67548202a267056c17a82ef0062467453389a32265467601e8a30a337168c2bc5199806e28128cbc38114bd4656097814b0cea19a2854c0172151464e073865b1ef919ae16a82d70cd63e028c8c2a50bd119163b48644a087410c102518f87ca02f24ffc07313fd46362cb830d22ce13020d9c46507b106c60d882f30365462e1c986e6a31300bc2219187879612a28c2c399062d460e00481f703d602128c0c1e7077214d28bfc3010a3e0efc1d34f7b84a610fc0748f7b012945f618183010752128c214517b86060c048bcc443085145de03982c7029d45d617f85ef070545ce12b81eb033d45c6129859ca2df11941eb516d87aa3b0e761830ca2d70b448b4c5910c113e5e1598f96a2cf1b8439b5165881e0f528b1c135023d45768ae8e27872e0e4c713516187ca02fa8afc55f18e545765f2839117b9456e0b381651abd45661f6913aa2af0b4c842515585a218128a9d143063d40462309010a2a318bc36d830ca29f0f242a4514d8dca1c74805514b884e0372351c6a30d89452612e80bea25f165c89784c0a28f11848415145888202fa8a1c4431f3545061cb8366a1070d9c77883d88b17420c2c584b6a27f1b7437a8f48a27b059c52c513b861e44e676183d6a26f103c766513585f20bd417d82ef1dfd44ce144811ea263056c0ae80baa25f1bb439b512d87ee3c9419c8f9a8cab035418d86550ddd44ae22084a8a25313642338366a11f0594113908ea24f40fc2c58f00a24b11041ed842ca247137c7965121884a15541ef4f0984ca3c2288fc2bd04821b3288ecf1b034d446e126855f0b39446616885910c0942c60c584c1216205ea88bc44308a2037288ac547222717dc26f91119e5a17e2887c13b01714436213831e8cd719ac073510b88a616ea884c2d3220f14e4295510580d6019c0f980aea20714e4286428f98de0fb4635428d851a0ba414749af827e) (ReplayFast.packedGroup 6 0x25442538047009a0e2c4d941b5894e0bec0da424b82be243c25382fb0772092a06fc10702b6021c4a8847b02a2129c17d87210da612843c28ee70e1a197c06f824b937a06d6261854a81bf041c0ad808712a2042423d85df011e0bd406f855b0bf243fc0a2c6d709da267c0ad8951054a05140238f82828b0bd417d81b481bf057c487815b12a244f417a9191138217e42b78571136e26a4125829d07dd021e0a2815f02b6041c08289010fce1f94246808f094a0be40a884a705f6037c4c185470bc2147c28e872312e225ec04386bf21fe076403983b3142e287c30585fb224628742db8a19130a16642cd85e281bf05140ad8107020a1f9c3f285df011e129417c82ef02ba09c42938789130a1c54538897501be031451685fb14d51e26288815f02b60414480897100e60ee40f3860f021e12342ef913d02a210fc3c487210da2128435687510cea192c0e1853522ee025425d80c502f6006c30e478982b60bd423c898712fe17da293c107020a056c0a282ef0a4d09c60a28107020a056c17782710a4f1824303857f0a4e26143c48479130e25fe2e586be8f13041c2ef843f04a6057c0ad810512020ee40f3860f028a12340a882f505f61b54390876f0b3a156c2fc81af12cd149e177860902be056c08289010772079c30787e70fca12342ef82f902a20bd417d815d0e2a29c44ba80df12fe03141228a27087228a42978a250b4617e4515905321fd09c60af815b020a24041dc860f0fce1f9424685df02a21444293852912f601d435f8271130a1c54538897512fe031421c8f7284e310fc13846bf82b61f9c3f282f508f211d44c3897d08b715ac2fc427182be056c48083b903ce183c2528151094e1c8436884a10ea21bfc3258535073a025425c8177862a1e220a2c15f02b6041c08289010fce1f9408785df011e44f416c814502820b1c162897112ea178438a8983130a0ee47bd801f0036187c34a8177239229542fd89aa820f041c4dd845b13ca09c416385e113ad09c60ad8107130226ec45388a5094e0bec22d89e50a8e1c8c86e82a5090e05744a3827113ce10fc12986bf094e0bec2a3815f123626ec0a885e10a3e275c4ef81d909260ecc36a47578ece1682391c2f52225116e0ae8107128e09c44f386bf02b626040af891b1376054417a814921ba17dc2fc88a5114e116a0a4c1e7087e094c15287230292050c8c94723854a121c1dc81e7087e094c36a81410ead09c635f8107114a229c0ae894704e2091453f46bf820e229445389bb011e056c17a860b13e243742e5911084e3041c74489e304e205744a3815b1302057c48d89bb011e129417c815105ea0bec17386cd0c9219743be86bf13a2007c39189e1139a17e42dd90dd0986121c36b89e5077213b404b89d3008e06d235fc1071d12278c138815f1236023c8e586bf07722792744c8a5114e26ec1628a7f8e2a276a4f1c15b020e26044dd82f5053a0a944ec89e321b91afe0ae894702b626044dd84a502a20b9c366865d0efa3c244e689e1090210f435f86d4939b156c2b790dd090e17a2138c15f1236078c0f389d123962792083d1d104e2040c40c8817020e10e421f89c9139a29c625282f905de1634535d1bf0b6d27b640b8819057a1c544d8410784e2040c0af8913052e4744083899d003e078c12789ed13960ee47ab815b05ea0bec023804b036a267a314c24f0c5127b60af891302a2129c17d85470a3e17844e28087134e0ecc74b82bf13da471a083c2710206205c40c91d1020e091412989b10e2a27324f1c5710bf11c5625282ef0b1e46fc81f410784e2040c0478107057e0af44d389b123921c544d5c2f905de08e238ac5fb14fd1c3e22d85f88bc3129c17d85210a8d041e138810302be244c08381e7132a272a083c271020617844d591d102be244c0a88715052e3df432d82e7132a272c3388fbb0e1e1e1c083913d05ea278c2fc855b0aea271c24083ef81d604cc1f7801b0c25278e1388103011e056c17a82fb23a6273c36b899789da06bc4cf4995894e0bec8e647158c1e18344e591cb139917861388103102e206417a84a705f61784307860b139644544e745e184e2040c0af8913040e0a5c0a8815b094e0b9c338813321de178474489c68bc3056c0ae918e84e3056c17a815d04e2265c2fc85e10ae215bc05e4629803e078c31445e185ea056c13889970bf2256c16091d1094e0bec4ca8253087e17842a589930e2a0a548ce896a8e2b056c0af890703ce10fc129860d0ab605447dd87710b4212ec38a89648f1300641a4471585f20bec0cc45e794ea29ac2978a708bc3056c4ca860d05ea17dc2fc855b12b60b040af89070fe61fc40a884a705f612e489185a10a8e1dc44c981e71f760a540d7896a88b70bbc2e5867f237d09c60ad895b0582057c48391d1094e0a6413889950bc212e422d843f04a6182c0ad815f120e256c0a882ef1f761b2c3b887530d52167c2bf86090a22475477289930a3e14844c6897300ea07022f0c2530c16056c0af890702a2129c17d854b1326079c7dd82e70cba1e1c0ad84a7011e17842f385eb0aba120c4c78e8921dd17860ad82fb094e152c4c9815f120e0ee421f82530c16256c0a884eb21de178425086bf8286039a2f0c15b094e11fc744898e88b7077c0ec81e712d625cc4c9852120b109c62ec84a505f2))) (q (q (ReplayFast.packedGroup 6 0x138425282f902a23a2421e89ef0b7612e44ac84c313c910f645288a705bb021c14ed1ad0bcd050e0ae8947114a229c12282530a9604ae38a859a81cf05744a388a5114e021c25282f50ab6050c4f485f501ce0914129854b224e166a073c15f123604ac4e981df020205744a3815101ce127424c843f1f1e166c3388e8905cd039e04382f50ab6050c4f485f509ba2294453845b094a056c0738485090243bc4f08311080605b62ab84b681cf057c48d815d128e04ac4e9804b03be156c08089bb08b612940a88f8f1ed219b4338801f0cb627440738f090282166c30682e68287057c48d812b13a6012c0ef815d128e26ec22d84870286166c21f82530e6a050433541438ab6057c48d812b13a6077c0b689e5094a0be426185ba8257156c080815f123605744a389bb08b6021c25282f902561784305848702660b8c0f181e713a2279479e85050b36277421f83b7009a3e043b5866d0286196c0734133825617840af891b1376021c253816d13ca14144ee83b7009a04cc313809300de01cc03a89d713be148c1d5413382be246c043812b0bc205b44f2850513ba0404337813282db182c0af891b02ba251c4dd845b010e138425282f902a205241dc859b0b763a2425c8f530ea21d4c324870d1e122742095c10102be246c04385030a0e27944ee804d090a04ac3378f808257057c48d83b903ce021c27084a70c4e1d347c4853300de0e5c28883ab13bd040622d89bb0202057c48d815d128e021c16e82df054204ac14e82a513a627644f4850313ca10f400f816d13a2156c75b443d82be246c1dc815d128e021c27084a5012e3d5c324843d087e1d444f0859b0a6e12e48de416d93a6021c27e89d902be246c0ae8947114a229c89e801f0036187c344816d096e15b4523495983ce0ee47c2494f82b6057c483898108b6021c0ef81e712d6140c387477587721dd47a9477f8efe021c8d6815b124f1f943f385e68f13130c4c1477f810e46b422d815b021604443eb87d90bcd1c8e261895c8e1f056c4c9810313951c3600f824f012e04ac7dd46bf894e0bec2a685a3215e15222f3c2ef0c0e18142f1c4db0cfd166e22d859b13cd178622d815b22011726757817a8b37056c4b7454b88b6056c4ed89ad020a25d22a3c4dd1fb914762eb85532109138e26e8539096e1724284445b82b6048c518438b871a1862138c5551dd9092e0f38532836b079c1dc877e828b10fc801408782b6048c0438a30820f168c26540df881a42b205ec253087e3cea047d0e905cd021e05e85110716056c08380870222057c08588ff01be25741dc860f0fb21f5c0a882f50212023c8c087510e4211e423a896112ae17dc2fc85cb0ad5023e08380870222042c08480bd0716056c0af88ff01be25741dc860f0226023c25282f902a20bd425c81450afe17ec2fb8a8712c211e414c84ed0da61c644cf877d0ed217a42ad85bb12be12ec88d89491d6e253a0a2c4b90212056c3ec815d12421f5c25282f905ea0bbc30285b909be257c1298145036a11e423a896108b6255a0dac10902b6057c47f83b90c1e0574490815121161c620a2c15b02be23fc1dc860f02ba24843eb913d094a054417a84a70032006c1a5861f1f7a17e44b08479053212ac36984e30efa17aa05ec0bd02b6041c043811102160bd42fc8961053211e41c5815f11fe037c4ae83b90c1e023c0a882fb02121b4c3be89970bd504260ad87d902ba24843eb8108817b0e2c0ad8107010e04440af810b11fe037c4ae83b90c1e1f640ae89210fae023c0a8855b017a258423c82990bd21e143908109887210fc4ac8a7112bd02f62ad838b02b6041c043811102be042c47f80df12ba0ee4307815d1242054405e85710aea257c4ab8253087e11d438c87690b4212e42f340bd820e021c088810b02b60bd42fb87d902ba1f5c2e5856b0179037e0838087021604440ad84a705f6151c06f848b0a3e255206fc107010e0444085810901be056c3ec87d7094e0bec2a3872312c211e430581510942197c084815b02be23fc0ae8921036a26544af894904a6007c075410982ba056c490843f036a257a06fc087020e0444085815b02be23fc1d9824b12a9021e0af8087121e037c1dc83b3137a092c4da40df820e177c06f8985087e094c28e815b010e2544084847b02be243c047913d02a20bd425382fb05de0e2c39084a10ede1e140a285470c1226f42bf83ef0b3a006c2ad85f921fe1b5c2718fa2828b147408385df01be261421f815b010e254423d81510716128432587210ede094c404815f121e202c25382fb028a26d42cd854b0bc212e439189a50b4243fc0ec80770aba024c13889b68b37021c288851d020e177c06f8985087e056c4a8847b02a20e2c25087210ea2094c084815f121e44f44de89270a660fbc00d84d31f450516288851d020e177c06f8985087e056c043895108f605441c584a10e421d4412982f905f6092c4de8927028a14d425d899b0b330fbc293c019033d0fbe32f80ea8717117408341458972021c4de810702b6254423d880902be243c405808f0a221c8c8c090ff0ea21d2c338877d0289092e25382fb0a3e151a06fc51d010e2024405810704960fbc06f84890715147604388091016023c17a860b13e21c3c4e043ef810e202440581070bbe10e41c5ca71137109c60af890f02b6) (ReplayFast.packedGroup 6 0x13dc280814281cb177c0af890f003e056c4a8847b10162024129843f0c1a13840a882f507de1e1c250845f01c90406073815b12a211ec405880902be243c04b845b0bbe094c21f860d010e13840a8812b026612e40808775137904061778539020104ce0af890f094a054425382fb026626f42a481090a221db429089b50da212844d286ff07de01dc0bb839c82670be40a882fb07721664250412b88b611740734109894e0bec28f854881cb1b5c09990fe812f039c22d84a501ca041408589bf012e3c24073845b01ca0414085880b10120b7204bc0e708b60394082810b10162024043899b053a116c07380e502160574082893302be243c00f81e3137e202c404808709c2129417c815b0b6e16ec0958109012e012c026899f136613fc16b410982be243c17c84a50b7604ac25c81e30c921d4429b810882570ee4084c4c313790396073845b010e138425282f902be056c095877f0b76052408485df1202039416f83b90f110b7e0af815b1202258c00f81e305be0252072c15f02b624044b1801f049e254417c84a50b7612e4270813f0986260c7a987510cba039216fc15f02b624044b181e305f212942dd84b90c921d4429b878882130be425280e70efe16ec25c845b02b604444a4872302ba056c22d80e7022224840af88ff003e021c2708f530ea2042432e824f01d5052622d80e7025612943bf8f088257056c4c2811112bd039e22d8087094a0be40af815b01ce1fcc3f88981120e04ac0f181e712ca1c3c0a4859b1e7a131435f85b88293039c095845b02b626040af890703ce1c3c17381e312ca0b8c4ad815d12560bbc21f814901d2030c06286c912ed0526073812b129e17840ad815f120e077c4b5808708b626040f3870f0a0a262c24183b705be0b944ad84e102a2196432d877d0e3217ac24981491319051e09f81471ede03a2173c15b02be241c0f1896505f20bec0d0c019034109de21f82531efd073e17d82ef0a52073a095c15b01ce04ac3f887f3010e151c0ad80e70fe21fcc043824585ea05162f385f48257056c073895b02be241c0a2898d025601cc4b98529239104ae073815b028a26342f0812b08fe263c22d848321de12544c082990c1609dc4ad82c102ba24ac0af89070fe21fcc0a88ff912ee1c542cd82530c420b9c313867d012a053c00c80c713220c741a1414582b6039c2f0812b08fe263c22d848321de12544c082990c1609dc4ad82c102ba24ac0af89070fe21fcc0a880751ff225dc38a859b04a618843138093008e2502095c15b01ce26042f082990c1609dc4ad82c102ba24ac0af89070fe21fcc0a882450292263403a84931ff2051409541498b7a0bbc0ad845b01ce18142bf86070a221fc43f981490a4a475c16bc589096d09160ad80e713020a64305895b0582057449587f10fe6021c27081510bd61e1c7dd824504a604ae095897684ef056c073898112b60b040ae892b02be241c3f887f308b6021c27084a502a2127c24d83b707720ecc877870f131a141427b85010bc2259c0a485eb0f0e3eec127824504a625944bb859b098a162a0a4c2ef025b16f428f860681cf116c04384e101ce47440818149073604b416b827713da166c21f843d0bc2474c36b87810cb603ac22d80e70206057c48991d102920e6c096808709c209dc21e91d30bc21b5c3c1874d057e269c15e89b10032007c4ce91730972131c7a9870e887b116c07391d1020605241cd812d13da166c21f815b057e269c15e89b102be244c14b808709c20544253843d0e1e0ee424e899f0a0e270c02684850a461d44324872101260e5403789c50a520eaa291c15f12260ee417d82ef049613e628881ca893b0ee402581a70d4a3c6c324874b012e14dc00c801f097245cc4ce443d82be244c0ad85010a06270c036804d14090e6e0af845b01ce040c489808702b6183c305870f139e140428189c300da01344f5414982be116c07381031226021c0ad82ef03be07640f3899f134e1c3c27c85030a42181c30481438aa6175a096c45b01ce040c40b881923a204b421c843f139229c42cd412d88b6039c081881710324744096824504a604ac4d8412d82be116c073810312260a5c8e8808709c212940a8815b094e188436682e70e9a19740a18629025a052436a91d3090a120487780eb138e140400c83110e1e0d2c25c89588293116c0738103133a057c489808709c2129c17d81490a661c3c26385490a3e148474b89c4829301bc22d80e70206129c288839b07562712096c15101ce0a5c36681431f761e1c310874d0c4e057c22d81031226021c270815b05de04b40498495009601344cf90ef0a0e14142f0870f0bd6092c2de85110c0d050e0af845b01ce040c4898297010e13840ad83b7077243bc3878505133e012c88e40e7810e229c452829d01cd04b631086d50c4e04b404940e782ba251c21e859b0c1a057c48d89bb114a229c22d808702a20bd407389e5029227a4099c5470be9039e4dd88a5114e021c17780e7058e275c29081018c0e18242a98f0081cf05744a3843d0b3610fc306814301ce04040af891b010e13840a8815b094e0bec24e84b90a92148c7dd81330f0e274c0258a0b00da14042f084870bd9148e0af891b03b214844eb449d8c1a13843a785a113d21dc42818fbb03be274a21ec14301ce04040af891b010e)) (q (ReplayFast.packedGroup 6 0x40ea3bfc4ab0eeb1b8486947738e063af478a810d01a91db61f68d228ed709e4268831c8eab1ae43bd458b881e162a3a9c3ed08b7118c01e845a8e9f421c869474b881e0c6a3a2c36922751c1e38391648dbb413c36e4735881e0c62397c03d17211c8e0c2818315451c6e09a80ba8e2b134c36c470f84360ac405d470d89ae3a0237fc15b02be019208bc129022d1b5e31986888d930a9c10d45e1802e178235fd16500223b0a342c4d317a1139e0b984f50e5e1a12272c6830d123a9c73f86e1234e1c9a24dc01709ca126c27346a7a0be1a9675d83d48cdf429c85c466d8dde0c62335c2c905f9197e2cb839c8987058c261465d8dc60c3232ccb9907222e4a325cbcb07222f4a314c067056a01a2312c15d02b602e22f8c17121961a1a2f6c2d30c0d06ae0d581a905f9179e89c830c8bc33a2c18645df88c60d922eac1630e62005c2c445a189ae2f4a2cdc183004d1666201844d017115b60c2856c8b17162438589348b1300f4002456d845e05ec82b8faa8ad7083c82f454b8836151e1f983de8a6f03b454d452781c602fa291c0e3004d1476843830c8a0b1254100450188c600f474d435586aa0f5a27fc20f21c113f621083de89f31bb437091a689ef05c42b084c089d3134c1b682da89cf0c3c37186df0d161ccc273817289cb005c0b18eab0e620b6c399868b0ad213c40b944c5a36e1cc2261c0171f45127e26c8bd8893b0d4c1ab845a8937005c27484e502e641843998686892f118426c872c892b08742c9448b880a08742ca859288f7083c5ea447584f2119475e445f84f21194760445d97b213445e8445b8e0e0f5a22bc011231910f626b8e9887df059c866439d82ce3e8213bc15704ed02f60ab80bc8737059c7a243438076462a18ec1631d490b9e26790f085cb134c7fa42e38082402216fc60d0ee5025e15e8096825b077c09642dd82ce46e216dc01721cd0b66149911e85af058c7d3429d82c63ffa125c01b0be109161528754839f055c3a241b58aa24082075c1e701d5021e15480868343137c782419d8772092a0cdc487232105de0ce82f70335052621f9170828f136c883414589b644220a1c03d22510506133910a826741442068fea8257115420283e2821314e4265410185da0bdc11b40eb8772024c7c5824a81cf104c18c40e583d2072204bc29304821882043c5d50511006e0ad82ef010e138422d80e70036042c08880e5012e125424b848b12aa03ac4b082990bd61e0c3a681010c0e182426e81428203056c0af88ff0a22147c125895c81d7056c22d80e70036044408580870fae1f642a3824481cb056c08581110fae1f6417a85bd028a0b6a04bc15b08b6025c073801b021605740888921087e057c47f860d010e13840a882ef01d60b5415f894d025603944b085eb0f0a1c841db83b90766254c4ae895509ee148428e860681cb021c04b860d08b6039c00d810b022205740ad8921087e03ac16a82bf129a04ac08486a705b2057c47f84e102a20bec17780e50e361d340808953025a267c281895d09f206d2096c04f034d040607284e102b61404080895c8257056c3eb87d905ea11e423b847512c2254c4ab84fb0a8e15ac2fa410185f60bbc27c853281d7056c22d809701ce006c085815d0222248421f87d702be23fc3ec860d010e138417780eb0ea604044cf829503be042424d847908ee25844a9850112ba14cc28885470c0d04263c384e102a2056c25085eb01ca2582080c15b02be23fc0a8810109420edc1dc89530a0a2572080c15b021103ae04b845b01ce006c085815d02b60444490825302be23fc306808702a204044cf80eb021311e423b89610a0e254a075c45b02b6039c00d811102a2025c306810b02be23fc0ae892104a604044cf843f0fae1f6404384e105de03ac4b084fd0a0625740da85111fba181a080c29503be3eea075c09708b6039c00d810b02ba056c088892104a610fc0af88ff0c1a021c2708151053217ac7dd878503ce077c390895d133e0edc282895281cb056c0af88ff076e0ee44a9850112b9006e073845b010e006c8d680e5020a202440585e681cb056c043801b235a249a00dc15b01ce116c0728105021e177c04382f5020211e423b847508ae43fc4bc897d0bea13ec00d845b01ce0394082815b02be24040758983012e177c084806f00e601d44b881cf12f5006e0ad89790fce1f940af8901227a006c30984b70622155c541410982be056c48083b903ce1892080c15f02b6039c22d80e5020a240407589830772079c24680970bbe094c21f860d010e13840a8812b0eea12844b184b90c9604040a3809482030be417d852681d7056c073845b01ca041424680970bbe10fc306808702a204cc08089630212128432f85df04a610fc17c82fb034203aa084c0e708b60394082815b0202258c0af8901076625ec26381088203021c22d80e7020a04cc0af815b1202123404b85df04a610fc306815105de04ac1d9897b025a04140ad815f120205442ef848d026604ac1db89790a0243fc2828967003e078c27081010bd605043c0865b01d104ce0ad847908ee43fc28089788257007c0f181470942192c04a410182be056c48084e102a2126c1db89790a0a14044b390ff1f761e1c2f540e58202266c0af890f012e039c22d808705de03941db83b90eda26cc4de86090c0e) (ReplayFast.packedGroup 6 0x4643a983ed0416005c698841104560f54381875d0b0d0436802810d1ce11d4e08c8d2f002e38442e1c03d1ce1046608c85c30d37004400b833115a9170e08c8505802e349208cc1190186082c2d1855302ce3bb422d840507ca164c4f285fd08bf095411b420b82ce082c22f87531a5d117e0b3875306622c0c6b6803d1451082e0b387531bcd04662e185050eaa0044105811908be0cc4571445f88c6117a105c5c30eaa14144bc87030e163c5473d86b91a22347c1138f09040a0804139826d0416004425c817b1cf2075c0c88a490d3504667098463007a09e426c8997060e177c37b86650d6a3afc08c8ed90409265e4cb8475044e346a3aac50508c600f453887550a9a29ac1f289e51cca081c4e68d1e8eab1d54709450588c600f40b380171b322c7c2a685a314d60f944f28e65040e27341988af31fca14147764b1f802e00f43aa8db906622c7c514c183211d1d56231803d04f22724514833115dd170e2e187549a23118c26c80028eab118c6888d4908bf136422f83e50ea934466f389790e161ae4688820504f23dd2688c2271a211d5613c87548a0b101435b85048b87005c01e8d990b861534231803d14d60f944f28207139a3674732c27909b21d524e6c1671399366600b8a708b8739947408d9889170fb4107856707aa122c1004495880a125222fc27908ca45bc22f8705040e1ddc7b785d90b85206609f88188eab15344f28ee7040e176410187550b89265e232827922de1c043858e8b0d720814065899700020c327bacd9d1a9213fc7324f6f8a9a466a785c5ef1e153da600b916c9eab153c5cc430f9eaa0c3a7a9c40f1e9e0d741af91369e9f059c373835907353d2e25583551f45000e00180010e5a0c1c7474269832a09a27a2c651022203523b9c40f0ee60f6279ec6c105011a9620686a51d593cee26d8dc69e3711042c94f0f806e2d42784c15302ae033260ac4d718291cd637687349ddb00f4231839a9dcf15342d1857693b31ad43bc89d904053b6606581b293b327642e24ecb86de3a3a764c4d91bd52ce6231803d0e5a2ce47474ec38bde14224c8c9910c3d3b0626b84d91a0d39de26c8e769c73135c26c8e389d7b118c86a4ebb9d722e42057c1f7015d3ade231870b0df63f4486a4eaf85da1822752c4d718c53a6e1e5834a9d33135c6e34e9789b231a2748c7550b8d3a2626b8df093231044329870913213a0613c89c89ce3104411581670c360e6c32886b501aa04448364d37845610447e549eb89aa27aa65ec54f1e01325e26b838a8817059c30943e788160f9a4efc9df23592e662f7857c972f08a475c4b9386de2d221c5c4ab0e120e2a59cc3071f452a8e236801a871724d4231803d07152a1e6b884d51ad52a0e26c8df694ff09e46fb4a7187da29ae0b3845a94ab13647094a4789b23822518c4d909ae39c2516c463201e177a0e7c43f039d27260b389c8945709e47044a2982ce405430d839b134b198c35a89a4944f1364669472f80761cba512c167000a0e6c37d8fd2943f081c493857a882f1c4420b438b880a0e2c18f4a1d87da1cb221ec03b0879286626c84d7192d285e849816e94173ce42ce49f1988a08ac6b749dd845627720b6c4df02d927b6113822b1b4126464c8900492c700e409f89ed0c35251e10389468dab104411581671d563a743288ebf200a04441ec43eb802a258a1f3c3eb07ce1b524f7c5951fb127b632880d493d73aac3b0858693d300ec5d849e78a9a27962d1857a93c7119c1b249e1880a3ee24efc2cd0c1125360b2894c93bb30bc1138cbc93b317644ec49db84f234ca4ecc2070af905f6113817c93af109c7dc461d82c6061430e42778c1a09da3bfc3770efd274e1358204939f059476249cd844e3f8a03fc1bf00fd272e05182fc9393089c82149c78022184a4e2c37f0951270e26b873093830db43ba49bf86d2434a30ec61d21410e861d084a8937b0db44d4c1631351199e333820486ab0004370870906aa0c3a4ddc2ed035d26e601e8cca8dbb1b7418749b789ae0e5c30c49b589ae380a4d9c4d709551d0e26a87429363026403349ab802e34824d4c0170c25269e2318fb4934b0464065820486130c24202831f071a3d3a4cfc7090ec526760e4852a93370b3c0e449979e1e0f5a4cac2271d71264e13c8dea9323043c1ec498f8b260b44303497b89a625ea4c6c03d08c6134c74845df807a177a4bdc36d12f50d6e2078fa309561bb4384874b06b60f624c5c405125d261e6348c630bf6319a4c2c60f0c1a12f24c1c35907b1246e48d820493030e4c31f497f87263f320e1c6a9038525f659c8acb1f6e2e5a4bdc03d08c63dd44bcc3ed21ad25de87a8e9492eb3d2c0734973871a41224b8c1851db242da383c1670e0d25be39a8ec922c925ae59f80151a45259e20783ed1fd61cd24b2c0330009258e01a861e92c335a40d28b4492bf13fc757890e92bb18f403d46678232199c35b495b882608ac32a4959899e3e8a36cc6d90615255e0c18955a12605c24a7c51502f1253601c8fa2928f1764273492b89a23d9a493c5950981243e0c2890e92373fec358491381320192487c22702f5241e85a90b8920308a434b47f3881e3b2c39a47e7830a402a24dc3ed041e126a3f2d0871eb11f660088ad48f1334dc0c58d0c89ef063427b4787a29a0c5a3c1c02f02fe)))) (q (q (q (ReplayFast.packedGroup 6 0x81c0c4845502c211c48638b45006e3b2a338c03706de0d9232dc9e51ac9179e10384e5149a12d4200857b1e4a113c7cd44e9840e139452684b509ce15ec05f845309d235847cd8f2489d313a465984e5096a081c273857d0bde35a40c4845502c23ed2274c30509ca12d410384e70afa17bc6b4857b218e0e241b689b689cf062422a84e51a160f9420083f91ac2359400b85e684e704d4033418989ca342c25a818909ce0f9432d840107f235846b284611ae209cc10385790bde13a46b44273896209cc32d84e509ce0fe46b284611ae2357c68584011ac2005c0c484b50d5e15e42eb80b704d619c475446af84e6196c27284e707f235942308d71080235842ba85ef142e21d2338cd0b000e12c40d1806b0a1e258232dc18904e622d427384b109ca293425a84011ac20dbc1b68b451ad2196c6b885ef235a15e42878217059a06aa32dc4e509ce0fe46b283e502c2125a273c2731e4a3584273836f168a269413984b507c2359427281890aee3c946b084e706da35a42f78d7108c21c5c6af44e79a1609cc7928d61002e12d40c484e50af6081c2bb85d907c2359445a846108c635c465985ef1ad2134c27381a3034a3e1c5a2418984e613946af8d0b0cb63c946b08671040e15c40c488b5117a434c4b386ae831319c4272857104e6196c7928d61089e12c452681888ce312d432d83e11aca09cc7928d6109ca357c2be867106de0db45a28d690bde35c423090c70e2f32cc14689968ce312d432d83e11aca09cc45a846108c635c44db8cb28cb709cc272855b1abe342c1f2856f0ae628a445a88bd10ea11e4104820d08020fe46b08d65120e118423185e90f021e1432d8671025e1fa405987c70e2e2032514c4e50ade113c2588273149a10046b0818986da35a40c48508942f0db46b449b789ca342c2b885ef218e35a45a281a5235109ce52684b5136e0f8c6b2827313ca117c7cd499784f2229222fc0f101b50b5e22980da84e729347cd89b7096a13942d285931abe09cc10e899704021ad416b845f1ae1265e27284b5040e0ffc2bd445f88be1acc3bb899709b217024cbc4b5136e0f8c2308d6485af139468585ef0bf635a416b8d6a84e7117c25a89b707c635942728a4d11b623941e888d3078609ca22fcd5f096a001c25885d908be09ac2eb8d7104f2049c659445f8bb212d44db83e31aca12c422f85d7132e229222fc5d9142e35c425a82cd136e139422f80db01c2096411c858f0af202d42bb445f896a26dc1f18d6509ca31144f285fb145215e422f8592945335ac25a89b707c635942728a4d02c2001c2d284a9078e0eec8da80831ac626cc5d8840f203127966228d5f1ade08ec4f889e4942f001c2de828d02420aac166828893cb104444849c989a635a24dbca4d228526d649a8ef10bbd2696003901a932f11846b8496784d612d425885d90b7e175c6b847738632358a272c4e508861dca48dc3ed1ed1139648d84e5149a259c4cb80be92cf246c25a83df1aca269410d825504c2097c4b380dd0b2631142088d6e934b139452682b10176265e22884a8932309e46b849679abe12d412a826104be224406e859313e1246e224877389ca29342544735843a3d8a272cd5f1a1635b4107800707860f2c3a984e51ad2134c34081a3034a01a45a244e58ea612c41e183c909ca359c6b6850d0a12068c2ec82b70e6a17d23a9cd0b002e003c6b0833515c91cd66858d5f041e1a040b984d70d0e35ac39985fb20ba35ba272cd0b1ada357c107816109620ca41e183c906660cf46b18d6115ca2ba438a8d690a1a068c27281728e2b1c547ed46d5a1ee0c2a366cdd7037e358235dc1bf1b8d1a6e01d89b68d33124c7c9458ba2863c92122c60b0489141600b8f5a8817134c4da436b89a641ea139c3ff095109b612f821a842b034c105820082cf04d405c411381c64582001c00308c61fca086c3011d05000e0868011002e2b5408680171a16043400b8113002a2cfc23183010186089c00184cd09ae13646968d33042a2e7c09f816707da34bc2a784b7100e17ec11d4215813200fc0c3c3a50105059e09f800107ae1c0c382870b1e2a198c35c91b3022a08040718129233d044e282810d86d600f40c3858b030e00f40898167021a18546ff8e7b121e34c20c3c69904f2061c6b88167192e17ec6b54189879212a20c3c69904da09cc13c8463007a044c0b389cd0b12116c30a8a51040e1bec1f283ed1cf62634205890f211e06240c382150d76290c366440b9c0237f46fc855317310f9e154828686d7044c0b3803d0d3209cc1368d631bc2298c53089cd211e102c22d8eed0492061c1b583e682fb059c0be469988c600f40b38eed0c2e269430d45c3809e00922c5ce711add149e0c28a16832300e45d8411987ca081c05f41138232044c25c819108eb005c68541918022005c11387350d2a1adc73c817b040a08040eb826d0492064434c86bb12ce0852089c11902ce162a087c40f044e11d43b98113021e246a23ac227081e059c30d839b1e8a2722105c2070a4d046608c820b0b86005c34d80c304760f3c2188de9082208ac449889108ea35246b186d5099a3cb22e1c20b0232170c3a9410d8822059c4c88e710d6e41b408681130eab3c5438183d88ea735bc0b38a6b007a16241f289cd13921bec1038279131a38547aa8e068417) (ReplayFast.packedGroup 6 0x1d3e0d1815f02ba1e0a382c0f107fe02ea1fec3fd09511ace2258fde8d3b111c22683de8cc72efc1c88bb68c9f164c302463b848207fc109434783d600ba0c7c18f0d3a1dc20fdc7c30f8a002a0b2c2b5035905460f981ac82472024405800a82370ad402f813c813b0f340fd405782362884076809d07ca055c0aa815902a6087405f8207147e295c10086b70c761ed43db88f10016015c0188a030026014c1b48f2506de2972068c33506720544254409d81a2299451f812302362884076809d017e100452e91a51ed1027610e8a5701a2299404e8a7b147e05945018013040e080435b86e10e120f542068a61064e0c3452e416582362884076816500af055c0aa81530f6a1edc02b892082cb055c0ac815311e10276091811b14420344532815702a2056410e8233046a456c52b80ed147e02740b288fd068e100453841658146059410c82fc868f055c0ac878b0f1a002c79480310e9e28ba04ec15101da28fc0ab815502b2280c0098347040e086410082fd0d6e43f4507809d11fa02dc477434782a203b451f8a03002602fc05c83ff080229741a382fd05723dbc0cc9187005d0d1e0768a0302ae05640a9834703ee23c21a3c02f013a0c3450789650dc5048e08d8a2102460f9407680bf01760954158821a849727f4382412394ee295c331812282cb443c4e541238236288410e8a5701a2299407682010d6e1c248d283d482370344532821d023600c40b281231fd23c22091c12314ba00545018041145e000c52b416582ca292a091c32714c2419c20786510dd60c6208dc21d1496046c53b8a571e123c5435884ff147d046e10e8f091e2a1ac408d82070402295a08dc21d01a229947848f150e061ac452b811b040a030413583e508020f5c52e84550006048c517411b843a03445328f091e2a1c0c0a8811b04960f941ff83d522ca10144838a60849708745258f091e2a1ac4102826b0186040411d864d0e3a0d1c0938a2f04f229f48d6824b13ce29bc5398a690fce28fa08dc45507ae0f641f28405081e02fc53080f9236a3cca068c15702a6087452b811b0c9e1acc5108a3f041e29dc2a883f907be101406886510d26292c11d890f0842285c53446b38c9e046c52b80ed017e0fe453b8663841e28fa327c21d14ae046c0ab81530c9e288407689308237295c0ab815502a60874359811b016e248208dc21d14ae198c3599081017629f415880bb2102055c0a987b5026a0c0c0ab81530016046c79f8933126e3e342df85f51271193e0ab81530c9d1ace103815702a603b43278a208cc7081c52b830302aa05640a9821d145e29ac05a80b112a211543318115006a00e45288a03141e02643c746638cc61acc1004951945e295c0aa815307c2155c1468a7d04f22542535c15702aa054c4908303056204f40ab815902a61ed45354a71802e2972535c8f100af015c0054a51806a00e45018e83141d293612c8f768e9f118c528416382c6005c3a783171cfe470c1ab872894930b1c0a649f1856a27c2335c2550cd5290e23691ac945339fc82841138c661b8401381130619285e1fc855107be279c2f3842e8c9f080432780cc93e304f405c4901881a24024f2c00f030642cc0b849b788c6119c72349a5934a32c42308ca6934b119c6a6496792ce368c2338cb892cf11842318cbe8eab10443aa80d48f03097c06c4773888610b238bc2930e2d09ee361827a8ea71604620471784921b2a343c0ed01b507ee0fd80ac81cf08043588e7f01cd13a622785b489cf153c2be8577089e09842dc44e5802e058c84f42d78a7206262868509056e17d20b0c4e7149a0b5c254818908aa1c5c20281611aca0f643808e8b1d4e1a1c2748a4d1a1612c419e833307922b946b087531fb635a20b0c717031210140b084e5196611a46b884d90ee63fdc6b14773949a0b5c25483290d0d1d4e00b81730346450c28644e5831203fc01e8471149a1c5c2c58d610d0e0b5c0c4845509ca058425884a90ea63ecc6b447538a8617bc8a185088d0f293438b87811aca162c6b0840505ae12a43a989670d061a243438ea71cfe1b8435a89a51ac6108c3b949a582c20c2c393834f06351dce38b840509d2357c10089f108421dca4b3ca4d05ae1c5c25487530f0235946858d6709d205c40bf818d15ca46244b3899781da0cac21749678ea6293438b858b1ac210140b084211ac63fdc18c86e50dde3a2c002835706151e060c484e5096a0f3c4b387810aed259e38b82d709ca265c2b880bf04ce259a4cbc71705ae139425a857d04c2259e2c685b88e2f0b5c52687171ac6241e8da84a88e2f1c5c1c684b507be35940c4845509ca241c4b38ecf1add241e18a871705ae29347cd83bd1e4a0d0238bc4b507be35940c48455063e358c38b87f318891c5e18f8d630e2e12d41ef8d6505ae062422a84e5149a241c1ec840d1ade3e6c79280ed068a259e3c08ee6920f357c274870b0d72080410e80e08e2f12d41ef871703121e062e6846a8e2f293416b8189017612a425a83df09623e6c1e48f250a1235846b4846d06da04d4357c8bd235213b445c42d7896a0b5c32dc44307bd0b5e2218d6509ca12d42f3821705ae196c2c982d108be08da32dc45f13c90b5e27284b5088a169416b83df0cb5179e7ef857a89d313a40c484e50bce0fe423545e789d235c426c85e71ac2)) (q (ReplayFast.packedGroup 6 0x8a458549498972015c4fa8a3b031627ca2cfc2510976167a49fc1e7012924f61fb858a80b303b405c805913e124ee00480071dd524b609082ab051124968da828a92472c6456f820f1615247654d803f1519244623883e2920b0c0c2ab8f009207118430c48ff89a6291a446c88b111a002a20ec41d11f30cac14548f3872642b2477c03b07263b2a2c5c58b07bd1f1676b817887fb004428e401b80360ff23c6c01b225519ae00d866a8e9f006c4e243a180360e820d5c01b03550fee00d83fa8dff006c8a9464780364622312c01b2285162e00d858a8953006c89644a780364192252c01b20590f4e00d90348623006c81942fd80364102141c01b05050bee00d8f9a85f3006c79142ef80363c82145c01b0951067e00d82fc830f00ec002415f9d161c9a0aec4d702b7118c498406d89ae186200dc15b02be006c3c680410516019200dc06d003605740ad83110175006e0c38a1100361894511819f140e249450482e3881e0d0a0cfc01b030e01b46a484a5094e0a2c1d488ff05c601d43a78a2311fe0be4063815f02b6241200dc06d064e0bbc17d8a05051623fc0cf8625144627e404682f9018e031400d8a5885f701b46d18a6685f3057c0ae88f911de191a177ca11030f1e34021815b0242067c3128a2308aa061c4928a67081e0e6c52c42e382b62474481804f009a25a20c3c187033f44cc3c6815b1221061e312800505c6061c385806d02b605746d18d4d1509061e3c68187051601b41928043008205740af832705f2056c17d82ef0392067c3e286ff0f1a0a2c0208a2302be056c06383d2830f288c0c380c700da057c193878d05f2056c17d828b1246067c78f87c507a724244a483d31331061e0c3892305160bec17781c911e5248e192806c91e70574036815f064e1e3417c815b05f6067c78f87c50dff248c479893b127a24b402589fe830f057c041838d030e24fa1e9c04b14090b8e171878d0c4a057c0ad83d30dfe010c8cc89a3000a1bec500818701060e34520839b1d120d9a520ce9906cd28063128a8507362a021e9c92523420f4a4eac42120dd0b8e49284a508d61e3425382e323320f4e89883e514ce18941e946ff807e0a2c37f47c58f8a27e24a9c2ff034124fe3128a7509ae2e62494ce810e951e363c689259b4601b2312c06d1b46056c0af862505163c7c3c6474f9b4610aa312ca410026281217ac3690f6d01b60368a5f094e0e1417c815b05ea05743a780410f1a189405d83f904352446018812091eb134425548ef80a223d2323c15f02b6057447c8925009e23ba036ca5f0c8e005c00a8a0102be056c036490b881e1b9a323c9d506de00dc0ad815d0c8e1eda47fc8ff121523e60ad815d1252057c0ae893f009623e247fc15f02b623fc4a9804b122123fe0af815b00a2013c47f49d582be056c0368a0493430f943db4989881e39924a5c4111cc9242e0af815b1342252c026890a923b057c0ad891d13aa012c4c44ecb89b2451a36ec01506de0f9436e4ec787ca42b231cc68b0e61014e02986390c2d3b1600286e2944735245114eab8aa6164a754c20f0be10d8e01b84d306c528c62698a309d4318b43084e9f83063b540bd4e8f880a19b2529c91902f129161cb891f89ae3af248cce7b0c291f1648c87c514a524660c1818b14892416482891900a2247a743cebf120d3a0673f87289ce3005c0b84d499a9229621e9cc9707a51d3e0af815b0dfe1d3c0334e65992e0f62723c61f1fc101b6145806c9a9335240ae82f901b20bbc06d84250471368e0ad815d07ee02ea6cec00f03063666538817093a70fb487c401b8736187c22a86b713a6006a6a6c64707ad3526533815b02ba02ec31283e5040e057406c80db043a10147e54d11801a187a64bc0050e151a5e0bf86968cdb0014336491786ea202a481c15f02b6245c028890297330d9c59cc6f50c2d2c7e2cb90b095c73eac551c761120d29ce18b80050ddd061e0af81868f1b0bd41778a7285172a8c17d82f5035a06bc0af815b00ce001c00480410516137425b828b0aae11b43c6428b88e20a2a551c74f05ea0bec0d79197035929ce1438aa294e3187c3444a6ba2b643f2528d15b1f651c568ad87148e1b456c3864a3da2b63d2a4f5d15b13d50fae8ad83ea898b456c262438ba2b60e2a24bd15b092d28768ad8b38938f456c4e349a7a2b6269a4e1d15b1385285e8ad8a1c92c7456c4b1469ba2b61a6a4acd15b12b126ce8ad89b28eff456c3bf435ba2b60d6a4fed15b23711b668ad86d89397456c7434981a2b62602280d15b0a01116e8ad845a8b13456c2c44965a2b63fda24ed15b093925468ad8fa28687456c1a1443da2b610f2396d15b0e5924e68ad91348c33456c30c4937a2b64302173d15b05cd24ce8ad8f788e87456c3a14931a2b63a3a279d15b09e524868ad8e9e85cb456c1724615a2b61852308d15b0c21185e8ad86168c37456c30d4731a2b61cc2483d15b1d551c9e8ad87268e57456c39544aba2b612aa394d15b0e51187e8ad861e800b456c002463fa2b618fa373d15b0dcd23f68ad8ec69017456c75047e7a2b63f923e2c18d031628f23e1c121050d184e8ad86128517006c25282f5094e0bbc14547b7a2b63b123c6c4a505ea129c177801b05c60a1a145c2e305151d3e1b48a4103460be417a82fb05de1d3c77e91a313f1) (ReplayFast.packedGroup 6 0x7940ee88528f7f22fc791915c8bd72aac1178b0c8b4f222c0ba886086e738743e040c981923d6a12dc5210395078e1148c368193098413380c91eea1efc2f583cb0f350326133826104ca3e0457387bf04b621c425183af06e6169c1e583c90f3622040f18f851f0612e42da858d01ba21ec06489689f0b1e6c43b800710b202140ba807715313e0e17b82eb1e62072c037851121c53e061e5802e9eeb0dcc12d82671eee3dd47c085ab02c2060c69082291a613e061e5826704b60dcc7bb84a30b4e001c17882eb0b6a1dcc2fd81ff05121e7c00f81fa9eff1ef400f87989efb369c0c68d189eeb099c132837305ee0bac0e5825b1eee3dd40b04f778f82007c1e5879c9eeb38740ba801f07961e62573c3730b4e0bac5738f770b561822573c5a715ce0dcc7be8f7512453df60038f791e623dee1e580829ef312c429f852a95cf2b4c5734f7792462b5c5698f75830a2b52569caef041e2b4a7b4c44f05153d862278d4c9de30f24145437384ca099c3dc815704c2209c12d8829047e0bc41758f5b077a20bc1b9857f07960f0c1e48795105a20e40f3860f0b1a3bc47b0882b03fe0af414982309ec30a242e98b0a86e709941338f5b077a3d1412d85a70b6a0dcc19480d9085d0dce25c882f075e1ee40ab84b105d620cc24784390c12144429f852b10723cc430783cb078601bc3ca882d03ce46043a886490e420dcc0494f5b9e8a0a2a7a5cc6d081a31ba7a2c2610d653cfe63a8c41041e326255ac82d10721e5400384b100d22084286804f09de2a42555c22b044e2bc24b4caab15691e263c4896915572aac0c28aac8f131dcc3c48c331db30634626478983061e226a8c3cb0f451e260c582291aa11dce3c48183031a35e22d3ced90b4e16c42d9826104b6099c05f83f908020d2c1a291b501b21dca791c89510fa07fc4524b0b869a20d256bcb0b15ad3c8613c8b068c770a4c31d4b0b95ce06145854efd8206308a778c829019220ca770cee1112203144094ee1818e03244034ed98b660994133802f1dab0f2c1454ecb9892314c2068c4a9c3b1ee40ba87bc93531584126859c8dff001c14682cb12591b9674083168a8f1ca473f84c506a20c5a177c5471bea34c417780070dfe37a4372828b07860f2c4d48ddb143a130c668803704e62d724d4c6ff1bd21b9414583c3077a05842a38df51a620bbc7928333066a0f946ff8177030a20bc416834d0e591b9669886e5002e003c6ed833916091b9622886e50a8e37d4177835b13511bfe3728d3102c20bbc8da828b065a0cbc1918dff160a376c0c2800f0e6212ac3458113040e39c2372c5471a620584177844305f20a2c8bc83c306420cac1948ddb160a05dc0c1882d105e0d44261465b896a196a2a3c4b5127a376c698801705de12d425884ab0e621bb4370868b061a434c1f2836906da0f7c703840508860a2c18c83c91bd21434195832903462c147eb8dfe86c30da44904353896a151a177c6e506a6134c70384d71c1a136470a8dcb1a6205841b08de90dfe0be41de83a505162f5c1778451065a00ec6ed8dff002e061484789a981b6319a37fc4b10dfd1b961a984d31c0e135c70684d91c2a12c41c686e51bd21bfe18f86ff088626a414546e586a6134c70384d709b2385470684b50dca37d470e865b8892196a70ec4b105160bec4d4c53b0b9a1422372c31508aa0f3c3f98c6722f22c621a9c4d71c1a136470a86e51bea0d4c4d48de906c20d3c45a85ff05f6114422487f318ce445c11c8da384aa02fa4d4c3530dca37d42698e0709b238544d482fb116a0d3c45f8d4d877a0a2a58dc39f051526a625a8449119a0c8c6ed83ed1c2217bc227857686a7135c7068d3106a60d641af83611bd22c6c14583231352376a58dc39f078622ba372c4d71c1a136470a8d31096a0f8480f844116361014372835906be35343738de89a9b372c0b084230476319c1458227073e222a372c4d91c2a407c6e581610dca37a4211823b18ce089c44a46e59a9a376c1b0834f06ba1b926a6c4b51dc11b9669884b507c22c6c4d0436182c234c418b86e51d160d846fa8d4d06a60d7c86991c31bb6003c5828d4186720cd4145436186c20c5c37784d31c0e34c425a83e11a820f9458d8357006e0d7c28e8b5d116a0e046ed436182c20c5c37486f509b2385469884551a9a37d42348cd1007a470c58d83609a9b0c5c3758ebf0dd21bd43728e8b09a6381c69883d707ca0d841ab803721a62d746ed8d4987023c921b0cd3102c20d848e18369002e3c946ed4d419a6212d41f080051637005c1fb8dda9633036c070825905a208e2529c0db20fe0382321c183001e294a2f5c019003e209c2648176876f0edc24180930bd61df43214173802e3d840b94aeb91d6234c2b088848f93001c452810502451d4e06e88d111961f2444780c90ea52b7e1568288950b13840d2837523512a0600b904494eb37141078e0494cf0aa40d64503856e140c0fa81ae824b0aa40924a5f933621a252cc83d09da20e2502ca05193d291e2318df6948311846634a3b86de3872511ca0916ad28460c28756811f040c0474a0986da2d3a503c0730fbd228645688ab0aba2282502cb35034a332a500c04b009a21124ffc74f035927e625881b10a1207d40d649f396ae27c61b78dd4938b0dbc6a0499985a208da4b4caeb1636))) (q (q (ReplayFast.packedGroup 6 0x28841928a69004229940da8a7713ee0fdc0108a652242295c58f8a7a805327dc011805314c2008453283f707be155452b8a7b045641ec014402380a629840118a5d00ba27dc03d864d0c5a00a203dc05314c200845328423144210140ab8153019d017601180d114b9015e2ab893c804701ec0298a61004229942118a21084229ec202815702a6008c4fb80cf0ca21a4c5258a3f045e05ec0c2833114d1008e0298a61004229942118a21080a055c0ac8153019e1934316802280a7055c02b805d13ee00040ac805314ba008c31984ab06ba41c202ec05d00af014c52e805700f7005c51f40579d8a185473f83170c2a39fc02b8a0300a629741c98a0f063210140108a6506063a0c25a900e80af014c52e801502aa05647d64053804229940ab805300ae0cec5348339127a15542a88a7b0b6a295c53b8a4b0b2e25d41148a2101da2512029c9f7004229941fb802114ca014c20283df0aae29f40668a031e4a0da426c8e8d00f6283a066c15702b20034011862f006e1852029cf25004229941b4805314060e042c58a6f0aae0c6453e86ed11e9014e0aa8159001a00dc029407b9f8212d42c5402182ae008451080cd02a601ec53080cf1e2a1c0c32886eb0e960f641ac89068043008452e807b14c203345258fed07860c6437786230ac2107206bc4d91205033652580cd043a015c4fb8159147e003c74f40cd80f629842079053144101ee0108a5d02ae054c03d8a21064e27dc01486310ca20332014c15702b20c940148a690316292a03dc02114ba01ec06b832501ba29a410e805713ee292c0ab8159031640c4346802881af008452e832700f6008452e80d7145e0bfc0ab815902a61ed4478890d0e01035e202803d022901ee06b8a2f004229740a980ed00f628fc19289f5126501ee4fb802114ba0bfc005803100f6101408ac15502a6118c125893480f7008452e82ff001600c40aa815300f6280c23181150cca3fa203dc03102aa05640a9803f141e118c08a86610c7a3f3c03d40d78042297417f815301da27dc06b832514d2179c3c8890d140625247a08a0f1f9e25724a4c153129224ce0bb87fe921b05540a98f51026a1f5a3c8c00f147d035e076802114ba295c17f815902a6109c06b8a7b149608a4403890d1f861c067a083210155179e8da841da22e0a2a024c4d90726240a010ca4b083a27dc4998a77147e055c00881590306008431786831faa068c73882070c2a00c436d879107ca0c143808a7b0a9a434c1b48049140601a44f385e71d351c0620e8700926710744fb83ed147e1e46008815702b2060c8a880208e0327dc008815702b228fc0c180210c661a547d4817a883b1e4451080571ec603b420e83e5017e081c51f80170e0239c40bf86468e031a2402e861e883b1e4451080571ec610141ea87011d1628fc3c88a2100ae3d8c202841d14c242e4856834f1265107602b879114423d8c3c8841d14413ea61148a568f231e4451f40cd819a295c1138a4a8f233ea43c889f69f53005c0ab815902a6292c0c180210c6219447d4507b8c6219447844791802e055c0a98a4b00ba185478a8fa880bb05540ac8031007600f401b8a0f145e280c04c813500ca1e443c7805d00cd3eb61b780529f5303341138a568ac3015c4fb821d02f6060c51f431b881a3ea418d90ad0ac23eb2838c15702b20044011908d062d419e2698afea0cb004400b8ad485930b2408f40e78456039a801c4d3200525d62cb8413045625d2183c3070e5925ce7d7897301c13bae2ab83031dd5418626684aa92f7378c6ef8cc51bce25ec6e7474189ae1d0482b4361872600ec1b08f24a0bb128c1d450598dda08f282bc03b09ae45023aac22b0ea92576019808d12ba1852829c40501c1413e210904987be46d448dc44905151b0e26a84aa84ff0a4c0ff82d90d8609fa097c105025d19ae153866a8e670eec145465d86660a2a2b3c3ed002e246c107830d0cba1b7c35c8733040216042b342158ca21ad410a4f1b88963c6a822c2e905e60722821c5fb12cd3cbe0f58f2f032d41062cb90910e5140fe12a823905d2086a7facff502f140d61149030a0670c8c14546d78dae0092816c68701b603c41a5502981da408601783cb06811c3e38780bea02b061411490931ce12c7e1148b1ea01f41c4186500b85e60bdc10d46d583061b52804c4d3200b0db436c500386da3a327ffc391214a26ca58ac1851ce12b7656e820f162913f61fb84fc9ff70fdc8404ff987f2420239dc73b01753fde22380ba9feb01dc0124feb813e020a7f4c035001a186a7f2c1f904ae067a7f1c60b058241f20c7c4bb031e167a7f0c263032d3f7e16986049fbb14248d8850c9f17110c145459986060bfc2cc80c0927f46047c5893e9fb300240414fd38aa2430a7e8c1f9098e453a7e6c03b0c313f2e2d4828a9f6f16bc1454fb580e6076404a49a9887626a27d3c153076601d47d34fb387a212242ee4fa789263dca7d1c26708a63bda7d0c03f1f6e0ad40334f9b88a6099c2db4f93876a14ca7c7c58d1fe524fe1dc893e9f0b34946f181a516a103a606380e89f070a9c165819e9eeb11844984f5b9d024142069c22f0826034a544c011002a2a22791d0a3120d03267b080c89c5f2aac56b4e1d82ea0582586cb0d030a39ac1078e2e961b36cc1078d7c8bd717ac8148ab895cf) (ReplayFast.packedGroup 6 0x196c3358c868cef05040bf84b5124a4084643893d0cd7103464645e580ba038405e828b065e196c765414192d217940a045498a923b843da405d80ba15f612a82591e2e0a2a11fc57d047d17960c18ed88afb1db40b0423f828215f4063881d047e206a2bec7d30fa208fe25d8d28828325a4619818b18790176168805d046d02f605e805d017a038416880db04b208e42c785fb028212f42be856f047e065a2bec16102ee20cc2b8c76d15aa062c694456f8792132a13ec27d031606345ce427d974a060c5dd423f85e62194409800709623f940fb81f111ae1e9c040884f078601cc459850d00d213bc0278b2a844315bc0b041e5800e09f20a0c687017b204c25a85bd0282228c05e81e50bfa17ec11b88910b2608fc06287cb08a63e8c14586b30442058213ec09f0101088640982c102a6001c110827d014e12f404088650adf1aec5e3427d9b8e296c77f81cb0522219413e81b91fe112f600380d1039908fe62b84b503ca02f42fe82370b2622440a088a3102616f40ff887b0ae2236c25e810302c21fbc10f823e897b12d40f280bd0bfa08dc2c98141114622440ff887b0ae2236c40980070b7a0584610821f023e08fe0a982b10436067c05b855b03a6232c23f8fe283cb05042de823b1122079446c823f0b9a12f42b781610452319a2b7c5bd0282079446c823f0b9a315c25ec8a311b60a6411d8891102612d406287cb1f36156c25e856f119615f423f80b10bd21fbc3c2810321d112f611d86b3112108fe11d88911146204c00388d5024e12f4335823e83cb08ec44880bd0282228c409800703ca17942e688d5024e12f4335c11113b917962ca823b1122228c25a88db0cd621ec2bc81ff0abe1792335c8db102608ec44880c50f96165445184b5000e02d412d88cb0aee047c3f7855d0206277467041e58b2a02f40a088a31026001c11f85cd03ca19ac12d811f1dfa1fba335c8db0b2a12d433b887a83cb08ec44888a31026001c0ff887b04b6047c3f7810303c9096e25a82b11eba086a11fc23b1122228c409800711aa049c25e811103cb307c1148c2e817b204c0a088a30582054c25a82eb05ee0bc411f80c911b219ac3e580bd10f6095412e88911dc2164c41981e50efa0a5c14a82990fde213c46d81ad00be140c01784cb0f1107960eb81e510ca096c46b477d887e18348c940bd8cd61f2c06488d90c1a0bdc17588130282228c16082930efa08ec12b857f0bf620cc0e5886503ae02f425c84bb229e235a3bec2070cd61f2c06488d90282228c25a88911dc2164c0ff84bd0b9a236c33bc57922bd19ae06488d90282228c25a825904be22442c9887b03fe12f42e688db0af2157c63985e59afe08bc71d44bd9146204c00388d5024e04446718c23045e32d21eac007054e02c43e1414187aa204c16685d311aa28fc2e788db08f212d42de8161028212f446c85e51122040411b82570cd608fc12c883310f615e43e5829f1a5e10fc50845e582c212d410e8227045e164c6e544bd82c212d400380c9046e224477082270f9633046e48121016202cc2be414182c20f542e788db096a156c25e88911dc2089c11787cb1b96164c2298fa3028214be19e828a897b08ec080858f0cd623642af887a87ab204c16685d311aa28fc24685cf11b611e425a83e304d6001c2de8c5d18ae30d46108121097a156c1ea44bd91b612d463284bd112208ec2c78f5e897b319461a8c5702c212d410e82c50452052c63389870cee164c2d1877d0b2a317c2f281850a5e24e438e84bc947f03fc082828705561fba1eac20f1d4621ec35b86c90e1203241ea855d11b128be662840d198d283e79e86ca93ff10342088c5a9213104450146bd98da08bc6ba456f8ab615bc2b980b311b621ec3f78241053e1af40cd48fb800e022404083c105151f2600380d08da3187c84d46b3844e05822f3c0b301b5150e2b886b2893312648ca4417882e1b42278c4ef09e223a229ec3a30515042e3e4810b0206205a273c60f0c1a239a0d4cf550a7a0abc2a785ef0aee09840d481f50a86067a0d4c54f0bde15dc0d485af0bde137417d8508870b054c0ac8908835317bc27385ef09ba14247aa853d055e153c2bb85a513fe153c2f785770b4a137428485e70bde1374284853d03520f0c1c24549880a3b8406587c08a8717fc2fe85490946150c2dc45499f6e152247bc44f068123c6208822f11211cf639e88fb11e201e447b4a038826377a29ec54f09ba3c2c2f7850b078a15dc7aa8261051616bc2d28a030bfe14f410c819e94073abc2a449f7802a184a4face9120d925d62c7915489e70dd4279495d9e4a0ef400d415b86d200f40ad4955807e252604c8080928b00dc1b78920926707ac16781ca921b168c75585fd046d240e09a8f1e8f230c0c2aa90ae8ae30acc2b846b38d660a2a0fcc1f903311db60c1818515f91d2e68d8aef031a36a238fc1bf16f51c063788f7d15d91bc60c18185162d1a36693876d1a5d159610787270e3e159227dc4fb0bed15c613085710435198601b89308c9b39fc8004631878a0a2a2f3c37b051516d60c289548b170c0c85745618aaa413a20ec3f707b90ce61b686f106c9092e2a8893c822b0f0c1c340d1877a3dea067c41f051503361988af680f7008c0298a61236a017622f828a8053014c53083271496008c0298a610052)) (q (ReplayFast.packedGroup 6 0xf2c00380d1077a07340c781ed047e032c00f8f7f0f4614543d740cb955a032c558423f86e61cf45bc41ed98a230fc0c18ab6831f07343ff8795107220bc411851500ea2e1a065c3910b4d00b6063858f0bf604a402e91b5017a15247d184bd005a079400c82970792052c065885b112e0f2c1de879d111601cc28a893f0cc605560c28ba88297201c70e8802818f04a402e80bd096a05540a585fd0b2608dc12b82590ade3e040f680c7031e1ffa0f6cf810ade1ee40c7c3c9047d052e0a5815502520a6402e84a3017a08ec2a4818f04c600b477b418f847615bc14b82d5003207b4403881d048e10dc170880302ea075c0c783c910350b8612382d3039a072429081d3103612ec0c782271c6107b600c856f0196226421b82e105de216c16981cd0392455c288852103da222c44b879d097601d449f42ef803206dc177829106fe1824176914f112e12ec6ff437f896217fc0cf8541077a14aa177c1d7058e09443068153075e18847dd86270ee23ed42cf879d079a225a170c15305d60bdc178825f1e62182443882e110b50b5611d82970ade128c77b82eb05ee0bc412f8f310c120b540a980cb10b6226443882e1858e0b8442181691a610b861d784b1035a06bc270837f0a76142444b85cf05be0a4c44342d5900e200c71781751a3a06346d5414b82520a6402e812f05a6052c2fd82ee852f20a406587fe82ab017400380d102520a6402e815505a607340e485fb0a5207ac0f68c4118a62e2c2b78c91030a1ffc41780750f290556094829918ce04a402e84b50bfa17ec2c9823704ae09642b78f810282208c0b0871f18c5052e25a8609039604042c9412f800e02041e0808882530a6402e91b5075e02f425a84b10b7a030c07080db05a2096411c85fb0b1e04a41f181550bae052c1ea860b025e205c470887d02a6124421b911b049a157c3b7875f0e421fc423f80b3119904be1d78007091211e414b812f086e10d416a80d1079619a40e687b10cea45dc436412f82a611e4244860b09421c647d986730ed20b5488d887901661f84152812e85ab11e44688883053e02cc09787f6852f20744028437053e446c2af876682ab0b442e783bd078616bc1e482d5075e0f2c0aa843711c223141a688ba82ab139c0038089024e055440b88a5117e23743d58869116a0b0428a80751f4e30042d0847d0e590556003808902aa20341a6880e82ab054c0aa889f115e04441608477217905560aa834d10bd05560a982c700f23dcc22c86588297128c1d784b50962175c47288eb07aa183421b85790786207c0a988bd08ee3ecc469840312ba16bc463869910dd04a607082d101b6096411c858f0532017405e80070b7a17342e98155052e0b840a58129023e11b2170c4a305f5052e21980e101b609641d7814b103e234c3fd88eb117a054c248847d04b6183438c88850ed226a20a5c43302960ef416a414b81c2036c12c80c3075e052c07f846c829712d42bb80070962052c12d8f03023e143c0358a050fb9052e20a814b02a60b8440e8811100a446c2ae8766886710dc21a88d085ab1244247880e8297182c20a84a10e321c8431587690f0a052c40e911b1009052e0a582d5058222842f4441588fe120c4584297800e11b4059811e82ab174c2e680e105a2036c12c82390b1e030c14c805d017a0f3c8908155052e179c3eb87fb09221fdc20a87110eca446c05a87e0852f10dc05987f682ab030c1d78433052e055424881030582052c33c8713093210520aac155075e207440f860d086e121c2ee848f077a203a219c155101222ac45684910c1a10dc24385dc853315fc58c857f00ba46d405e84b504760a64837901f07be174c2198549082602cc2d286bd19ae201c44381030fc516961158807110e1f8c0818cc4886715fc21981610452315a219c23b000e201c219888b22ae0f0442d879d010210e60398b7a8867201c3e48b7b00f210ca14cc57f047601748da80bd051e0a644ff8c5c886701d442d879d07530b4c1a9c1ed03910a6602e91b5017a23c4501428f9d960a3c6cd840f1b410a3e20884131b2907de114822f1e95017602e80e988a20a2a02ec0e900ba0cb4492405d8b4a01740748439097202f42a480e10b7a0d4c0fb85cd0ba60a2c2198449066e0cfc14787c11132223c44d888704a60a6423f855d0ead0a3e25a85771d96195c2f583a9051e23443a988d30b02060c2af89d319010a3e32b828f07da08a464043a998e608a464c41f7817a01742a480e9087203841a985a51d96001c6338f4b045222542f2828b22ae0e9c28f83a908920cfc2658081017e09740fb81968caf323c1148c6e8bcb3b2c445828b08920cdc19f888f017e0f441038c3b18f62acc1a680170da916be00385ae8b4b03a42d2828a8b5f072c0e681ed01051696064844b0b5e1c3a21cc4b51f96164a074c05d096a03a406484390516169478d870e8873032478840e9817a01742a480e1096a164c2f280e902ee20a441d858118cd03a60b084b500ba164c05e854901c2319c00c85e5096a01742c980bd0a9203841a986771e9608a440387c1113220a4248843904a603a401586570cd519de197892486a70d4c145466b900e001c3ce917710b60b4c8ab81eb010607222f2c4b500ba164c05e854901c205042f28c3501c215240a084b50b2606146488677065e) (ReplayFast.packedGroup 6 0x79623d822082eb074c016414b805a07940038089178e052c003808917a608fc0ba880310b607fc42c81611722089c0818b7b0fbe02c406c417597aa2e7c10785a102c22e7c1f7872702ea089c7538b7b02e203640078536847f217444f851717aa0c745cf41ed805a07960e981308297001c044804d02960b3414382f3055601ac7cc800700d60224098805116490276003808900d6027409880510b1d0136016804d03a7110c76a4145845208ac6284097900e222c03c885a80ef11047fb404d805a110c016800700ee140c15b8097009a05541db81e901ca06bc17c8144809b00b417c8007005a01dc14585cf010607340988097056e140c0268047067a0f0c0f282eb22d2074a0f2c02d12da132c7c784f109060f520e9c329067a12e417b80c9035e15bc2708fbf082a427412d409780ee0adc281804d008e00b400384b10b7a025c0f881770332095c0d782eb04ba138428382f90106039429581310b9e1734145832b082a096c3df853f01d6074c28a81ed1006044442e41d3901e227c088823e812f074c04b85a702a2013403b81e5005d096e3cd8d51086645720f2c02d096a001c2e6828b0786019c2ee80b307c1074e03b8503005a001c25885ff02aa03940fa41558a7a020a04bc077056e140c0268047070a1e5441c81e703a607a40d784e10bde141c0aa882d0a223e4c075874d00de0394798899b05963c0c04b41d390720ee40f387ff104601cc04986410cea173c2e6882b106a12340888a4882ab01dc28187ff009a011c016800709c2055441181cd05f2020a0aac8390f2a01cc075851505f220ba03bc28b079201da0a8c0070106073422c847704fa2a6a03bc14b009a05441ea828b075e011c01680070b7a019c15a81af03a60bdc0f881e907ce13c412d81e5000e020425a84cb0af201dc23c829f02aa22ec43a84bb09090a7e273881b11ce1ebc44088e902a60b1c1288093053e47120aac4b50af20554442888309d612ec6024155890a12ec3d8815511d512165f08ba5041e302223cc85910d621bc3cc815510bd01de25a857900ee11e417c847688f3132c17c85e487cf001c026815100ce0ad40d781e9076f00b425881f585f214aa0f2c7ff0f2a208c41e882d1072209c0398155853e13ac1db415189621d3c284404d809a052e312802c809b013428181f513f2299c0b282af096212d42eb8007023e179c016413180ee203c3d1807310c101360d884b10a120adc0d682f7090600b4026828b0f1a0416223870e809b06c424184b10a120adc0d6900b03e20bdc0e982ed1fba001c0a8808109c200b41d784a30b720f9c09e8105009a04c40a5815503ca1e4c3cc87af0f36054c16084910c1e12120f2c077005a05640f2807305f221820f2c02d0b7a206c402860f01720794526880682ab11e40ac81551036200c402860f09220afc242c24905263b8c29944798f26040c3c741558206281a0a5c8090f3e01cc42e413183e20bdc54d827d1f1e15ba026c7ff0f2a208c4168839104e20ac3ed80730526040c242804d026104162518007010200b4258832b05f20cf429585bb020a1ffc3ca882f10561f6c03a81030cb10416258852b000e020401685cd0c1216440a584150f7e0554082847780ee12444304105896214ac082847708f22ca2082c5150cb204143ef4155896214ac003808102a9179e87680c08b7306c425885b90a1105562f28077180e05545df45e590ee11dc5868d4e8bbb128c076832b085516e600385cf0b9a049a2d3c2f90059054615b81508b4b4524323459f96862d8c1078b72885f1634217458f96462c9c1148b2c8abf00b425885ef03523c2c28584410c6114fe0ed81e70f3114a60d887bb0f721f1c25e878a89e3163430444bd809e28241bf44a1800e12c40e2904c89330ffc0d44491837e0582244c5ef0af110e621c882c88b31c0422c8d190316353a243c2f303950f5617489ba80a30f540288844890712c476144798fd61e8c02688ae88ef231425d88c288b32b843788aec887320e4277882080a30f5402887dc886f2fc41b78b2a87ab10dc02583d4886f1e3c02787e888671e740ff879e83db05641a681ec847f1e8c0ac823e882b0eb44618897115222040ff915c812f20e4414882b104e183c04b43d580a21e82170c4f105c10dfe5a48b4303062a42028ca0100a21e5a1b9c04701d50bbe02784ef01d50b8642984eb10ad0b561e1889c853312ec77241ed911222e444e81ed10e90a5e29f84cb03d60ef47bc427f8a7e128c25885b7099602f41de81eb0a5508fe44588c3113e21dc0f6c60f03cb0af413f419b83e206620c7c4b107820d4c29541298c4e1d340498375033902861d18007038a028404240c79c56103c71640bd8a7e132c19e819680bb066c24390ea805b02f402e84a3053204a406380c9005a08ec2dc8c670a920cf47d140cb800e07ac0cb8feb039100b6094805d236a17f42fd802d0196063c0f281eb0395079609783ac831f16bc097818f101e21840f284390f4507960458d50831f16bc097818f079601de170880300ee1e4a0c7cb8107222e1a065c05d236a04a406385fb0b1e00b41e480cb097a079411f83bd067a063c0a581ed052e0b541708b77030a2e0a170c07900ea1e6216ac39316f10a5e3d188610b4e01cc5bc423f879601720f6cc491872061464340cb9f46))))) (q (q (q (q (ReplayFast.packedGroup 6 0x165c551858287ab11ac09343c593b6327a1e0c10113350ede7508026830f061c4e143b3898212fc306859d0a623ce216fc22905bd0e1609f875486a7375c26b838a867309fc14e86888667134c1c54309830a0b7e2e48fee858f08a414842c589a61cc215ac00f15ed052e230814a85571b345e442a58b46263a14fc20f04fd0a6601683010a9e42ba14bc4270d0d0a460078956850f2cd45a6827916bd008e0298023063d04b6277812c84ff063413ec00f02e1096e1f688f282bb00f40ae425189a60ce2121c3970e8108fe26c8f748437136480840bd852e02f202ec2a500b907d601e89e283db005c54441e588920bea0efc02114c9014e0298a6080f701ec510418f805229720a0c0170cdd04be00784f68217168c2a685770566279a057c1b103e240e2015c3cb005602ba05ac40f12c9023e66d8227197501ce8008ccc809706947ea402d805a110c025404f802e2602025cef100950136457880d00ea1e82025c28b0b4e013c01680730bf6012c4cb8f808097013400385a700e602d403785ff031e0f0c03485fb02064114025855f005a042c1949179011e01445ab8f8d0b9a0b8442288af07263e12085c5a700e617ec05a806f02063cc42ff8239009600b425a8f11028210b406c81df0282169c039802d009617ec1e181e5064202d403785ff031e040c822804d0abe001c085811f0ba60482085c051000e01a4236828716ae04bc085880100ea2122085ca051412042c3f4412f8f4204bc3cb41418b4e01cc016804b0bf60f0c0f28321009a001c05a806f0bfe063c03481031e6208e4822855f009e3d0c77b8529011e01445468b570872050400f8f77018a1e4a047c08f009507961a2902f22f1077e05880b30af502d601682f9016904be27787ae816b04bc778807380e6013c025804d005a0a2c2af83c3000e03440e6883f10c2217c43584ef016a0c8419581d302a504be17d802d000e04bc0e98154825f0a2c025804d1e1612c400381df0a5617fc1a9812e83bf001c1e6812e82a7001c0348823107e217c25e8798825f01a40a940738516001c0db812f011201cc025804d0abe0f0c0038153079601a2097c073036e0a2c1dd83c1009a001c034812f0096157c0a9cb9f17a22a145924073836e00b4039828b05f2040e258852b079a04c2039c1030922012c02680070516157c0a983c1077601a4039810516b1054e0db814d879604c20a5ce8707b1040e2488d2c809f00b417c804e813b2e7c081814b00e221141ba843680e306945e8404f813a01c40db828b025e012c026855f029a00b400381d3078604c40348b9f0206052c28a88491aa2013c4574103981e2a145ac409d80e20a2c0a6802d1fa206dc097881b05f2230c03c864b06520cac0bb4071809a02740a6804b0516157c1e58070816b192c1c983971cc101c6097880307861e6441f817f000e01a442f804f16b201c419a833302ed01c60278a0916562d0c5a48b6500e2428400b8918813b053400381cd01a20a2a049c3c90a55023e7fc813c8097012c01685ff011e0bdc05a408f805a012c2fd808f012612c414581030139053601685ff051612c405a81038a8207ac0fa40b5800e12c40f2409d84fe0662047c04b009a00b425a84b10b7a077c0a681ed04361b2414882b10566175c2fd8f8f047e111c05a828b011e20443ff881d100e207c21d847f0aba090c04e87570976206a047c3af000e047c28884b104a20274285808f104220ec41587db107a296441881030aba340a047c2c502a609f4121808f04b62b9c14c885284b7054c0ee86210d961d34360825b097614d212dc7f504b622a204ec51f0a420f1404e408f82a609f43fb885511a222ac47581dd08fe023a13ec60b0c1a23aa12dc103050109460a98843113220a444387e3111e0774306825105821204047423f81b2449438741ed83be402c025802d000e12c417581e585f2110c0e9828b01060f244ce41df805a110c17c804b0a22013400384b10516074c1d783c301a20f242fd850d00d214ac2ff90451e6217e411c8ff303be07940f6880d108a222445d88b9117a20b40a982c5053613b416f41ed896a0b8449e859f14762714107836f1c99079640288410f36220443b887500ea0bba0efc04d000e00b40e9844305160f0c03483c90962143402585fb22f20c8419581df1082209c3cd84bd10e9077e026802d03a6110c14583c30962001c17c83c90a1a012c2fd917906420cac20181ed01a214ac7988ff304fe41142fc81df03ca1a3470290f303061d2a0f6c00700d2213441887a5097a22c20f2c56315d5077e026800700d212c42868923151a2bdc55a8ad715a62b74833803706de0614346830882eb027c0c7404b805a45ac025414d805a164481f404b805a0be4025414b89222c92082c1a51c0501ce40080730f2d024e22081048097012c16985ae809701340038089029603fc0f6817503ca20fc401886110b61e640a982c509260ecc0ef814d0cf619d4313809300961f7c11f82ab10b20a6c12086cb143628541078a0c83cb07b40a5804d0b7a0794135800701122e7c12d8bd483cb001c0448b9f03ca088407f811f053e09f415580d90d662dea13ec87310ee201413e884085570ac4136429f900e210c445888704fb124c14a86c684b7001c04482210b420c7211fc0d91006216c3de80c516f5) (ReplayFast.packedGroup 6 0xffc2a180ad051600b430282b90bea12d42bd8443096a164c12a80db046d0ba60168ade815b0a2c01682e90bea0ffc07480750e36048c03a8443015a0b4c7d740ad81b6048c17680ad05a60b44098810316f50b86496812682c30bb4179828882470ef414582f908be048c1688237077a15f20a7c57102c1048e17c84b502463d842c9412380ea00b40038d4d0cb61814088c2cd07a903f62fb8aff019712c428682e10d5d022601682eb05e20a2203ac1610bae048c07e83a9044e022403a80cb071a06dc01684b505f23e942c783a1074a3d84228898f077d03f6044807501960e340db8161024600b417c80e101b608742288fa50742163a065c51f019603f40b08185011206dc85b86930d6a0444417802d029e20b42388b0a829f175c1e181e505161144221814f05ab405c05f414f82c2048c16a85d68223032c0448075022207140b081230bae066412b8263029e0b5606e834c829f053c145808900ea04440e280cb0332098c12e9144829f01d40658177000e3faa065c08900ea04440e381b702c2048c016814f02fe0b5414583290b1e05e434a86ed076e032406543b7805a12d405e8257206e193a16ac14f011201d408881c7005a12d4227833f088610dc327414f8222022416a80c9029d0b5604480750222071c003808307960a2c16a8239046e107c22f42d58112058409185d705aa11142d4845314a60d362ee83a885ab02240a7c5210995044616a807481fb048c2eb802d199209e4700408980ea12c404480fd0a560b5207ec02d076e044423780fc8223048c1db8111071a0d3403a806f005a0afc0ed83c10a220e942c7846f0382179c35691371d9a19f4204814f102d0f0609183b7069a00b425a85fd0a260f847b083c08a3f048c2eb802d07890f862028123022212ac38485e707b10ede03a802d076d0d36016834d00ea0ede25a85e512220f8422088fa869b0224016846f0bce2372044c075069a0edc00380891f1600b425a851f0783263c30143bf8476040a1dbc0751ed20d3600383bf0b5d0b5601680070bda02220fdc60d041e08345054123805a0a3409184b50bca24442f4412388860a2c1e582f900ea001c04141118bae00b453f8cc682073b842a487ca818b3b5c0bd407580ea179406284b5051601e422483e102060ea42f54103896a179403a828b08920f840b085d7005a089c08191190bce2252081c0c500f2175c2ee8da3133103f62f3886880eb0ef403a40c580ea0ef40744075818a01d407185d7005a044407e89db04f205845ec872f0726264c228828b06520c8419585310eda3c8400b83b681fb044403a84b502461a7414580c500ea00b45c88393072e163c2fe8f430656040c79880fc824704440628075005a331c2f38b91193e1cbc1c9858f063e1144202828b1cca0c8400b8530822300b423888bf0bce00b42388111117e03142eb84b507c20f8c669802d000e16fc46391191f2e22340ff8876822322fc0628111101d03160168471005a0a3444f8075114a0314223828b069a0b52080c4b101250316016828d096a0f8c2f4407580ea01e601680db2232036203ac02d051a001c03a81fb00f211c4452409796f60e4c62d4079800e00b41468123113e025c42e807917b2119c5c84097800e00b414681230782221c062802d1842119c63440758202175c016807508aa0ea404b83c102c2089c445880702222e441c9858f04e23f7a04bc3a9096a11541f185d7005a058411385f904f22e4488c80968bf30ea42eb8161044e11540168bd919a6025c088823b101e09c41c9858e8753175c0168c2104f231a203ac5f916f6179445f881700ea1eac1d4807910d117e601684710bf117f62eb802d199a09e470745f9820200b425a83e30f9a205c0629119112904060168473051a04042f445eb805a0a3423985e9914a179e01685e71482334a2f3c467005a291a080c02d08e6175c08082791bee31a45ec8463027e205a080c161005a11cc2eb8cc719a630845c88461044e22fc40b889500f2040452f45dd9dc2089c2a489428baf175c26c85dd0bce330450e8dc08bcf17742eb84d90bca348425a83e107ca13922f2c02d08e117766de8d410bae17742f28af5005a11cc08b85e6866f0cdc14545e782ee1dcc41a45e588c2119c66c45dd896a24f22ebc02d1b99173e1f2845a8b9b3b6c87245c99b8a28ac66545bb8bb214222dcc279040516be1e680848b4f00b4775459f835e18a40d8459d878640ca2c7c58f1b7d16461e183408b1f264c66245798832157208bc3370cb9030608b80c08ac700b4796455f805a24122aec32105150fd61fa81a88a83136c0a385391fb914fe269895088ef1bec23b453d8aaa24f223cc00f08f108561f282148a6f2f344fe8cc68a6b06945a945319bba14a67868cc28a2f145c009800d15b1145e5a0800f151d141e0c584be8a07060c7384071964a01c45cf44f781323e82278c9e7128e3b9a22bc40d125d04be38e8ea7031a04bc22b44ef89b21cc2276c4bb0d2913ae26c84c2897b267c7d544bb8076187a249c03b072629ca246c4d315020db47e34485872639f2241c3f706c112060df89950d2242aa23fc54b2051068601681a088f7005c262447994e23f5223bc6e306d511664128823001510e61808f34886f095c7934433888610aa216c4db22051056020916287cf)) (q (ReplayFast.packedGroup 6 0x445c1a5400b800e002a0bac2b91599053e0818cb302ea289c39886b9029e327a15cc17b04e705fc08485950b0505d65138c9f02ea327c15c8cc7000e289c3948e7b0606154425b90af056e09cc7428b34857308a46604079884601e215bc36f0cc241e416d42b1802e048a156c3ed024509ee0038921128a1cbc7418b3484e73aec66641ad840e140a081c10319a1048e51e849d0f6e0d7c89d4103820632cc0918c9f035a331420682630e521d741108cc084c7134c66541ad998606b4662840d199e33041f6820f0d4d06b666281ad198108861148586835b0f3c0d48a4307ca09ac352419784523aa20a6cced19de335c1078b148247330c64f8123035a065c6608ccb199e08a40a6804c835b0c0c09b8cf4832f001c79684cd02eb04c46654153841e08a41f74103820633446598cc302a6327a0b0ccdb0ad633f20a9c0170602054c6608cc9199e08a40c280c902c2332a0b2c4051ec50586269868e82b30614347415399823324094c229041e06142f8410399a2330c0818129193e32cc0a8cccf07da005c0a786b706aa187a0a7cccf0ad63302094ccd1020604a4661414d8d6a3fba094c129193e04f6665813789a604c64e084aa8253157c65c8ca719ee336410782c706622b1a093c03100a1048e2af8cc68207001c18080c92246330c6668c9f19960db449c8e8b21a504060c180fd84521a3a074c1830d1d03861f281a881a345e47b140cb87023fb2064c007197902f6398872709ca1a2c38e83e5143e39c2059c73109ca1a2c1f28e71040e279a056c00705fe03b400584011e4a3e54016c0bf056200b2054d12f20a1029e1cc81bf0f89012e31c804a814303b48b0409fa19e459c831409d85e23be204ac20707ca279a049c0072175022618c8fb10a05020e48c8eb880f3154482440758846412200fc3e508aa007a028c0071df501362698906805b016c09e401f88460f72003c0ad0786048c03a802d000e02cc03c801f009a138404184a1020201a40284083803e01342708123016612c403c852b05a600b4003904501ca17dc03480ca803f048c05984b100f214ac169801f02ea02b2026c123016612c403c852b05a6001c026808301c90136059800709620134034850d16ad01e600f80ad0246001c03c8feb039901e603a8007025209cc0948079016600b425881b10a120adc04a4079815a007c0598335000e024c42f84b1009a01a42868a22809b02b405983c300f2011c00f8093015a12c442f8fdd009a029c04f8088809b011c0918007010646a4091804d00e101e60238123005a12c41b48079036214247ee82b70a56025615c81ac80f30da403c84b1003e02b4286833513e1022616981c880f3011c03a802d000e13840d88051819617dc7cf82ad023d007e05683c9013a02b40918007096214ac00f80d11e5d007e05683cb015a01e4251801f1dee3e8c070808904be09640a784e700ea03fc41c8795105220ac413815903ce0af414981ff04f60b6200fc09d00a2025403a8123096214ac056800705a600b48228289024e039425a801f07863cdc286846b00e217dc49e804d019627ca04ac1230962027429582d300a2039482280ad00ea00b41e18f370a1a03f2028c0950246001c056809d014200b4258852b1fbe0b4c03a83c3029e041c26580c9033e18a42a081b10be6032c1bf813700a10256056809d014201bc09184b10a5614441d788390f2a079c05480950c921d4429984e10786040455a40a98f2a20e405684b1078620b4177801f020213841b98fdc813b02b40918007079603a40038123015a02a404e83cb0ade038405e809300f2128c0168823010a3dfc21789750262040c54a409d805a02743034101800e167a074c083039902a60bb8093005a001c0a785ed08b1024e0568123000e06dc04983cb0109024e0db8093015a048c0a64093812602a205ec3290159024e04980bd01c2048c0db80ad1ef201e4016849116f6180c30382eb05da0b440cb81030b1a15ba070c079015a128c77b8fa304c615ba05ec0ad067a024a054c123036e02b40498f7917a5024e0db8123096202cc29580ad0796048c04981b7015a04c41958bcb1ffe2f4a049c1b700f202b40918177012602a405983cb078604c40a88b9f16f620b441c882f001e0d4428a8bbf211e0882059c3c9015902a605681230201024e0db80ad024612c40548093160102a62488a9a813b02b417582ed032e0cf40cc401f8f761e5c00f882080f301e407680ad079202b41e180e101d207340918075000e12c405e8127024205847f08135016602a40b28f250262143404e8152817b038405e802d08d610943014129879602b2074c7c90159038605e812300ea00b400384b10a560b4c302842508d603a205ec0ad024601d401684b5000e12c418f80e104b203441e481290a5625d44cd80bd02c20d14093893d08d504a605683c907860f2c00380d1005a04a47f082b985da181a094c123039a00b4094815112ea132a094c123026202b41d7807501fe001c22c882d0f2a20e441787ff1066076428a848f025219ec52440e98dfe049a056c0e9015905860168160815b0a2c22780ac816313642308660815b02b401684b5123615dc05f870f04aa0bac7c5864e815b01d400380ad05d2047c1458543005a12d415c85f505f21134058857a85f30a2c01682b90bea) (ReplayFast.packedGroup 6 0xc4c200810b09f63b9a0b6c2ff0aa606840818325198a098c25586f90e5239fc11e8165999633345c88391068a0d8c59a414d86762afa09ec391125104de03980950a7a331a04ac073027a0b4404a8137029a328c6758ce719aa33a426c895f041e1c9c4838c2507de3a9c75f821d053e42640b28ac2829b09f400b82bd02da0dac26c87270e62053474591b70dca0d44185436b830a33946848cf107da083c2378504857b005c15e836a826f0b4409e809500e6153409b8ca319d6339c26c81850e4e1ca4483871d1cf63afc84c84051d6a0874177c9270b250a6e4938470826f0b4409e8095193e334c26c84610e4e3a9c6648185162a04dc84a829b030a136425586f90ce21ca473d855b216e1a3c0ea81a70d423c1c31d8f2285d3109c8da902c857b118426c80170e5212ac73d86f90ce20af417484bb05de243c66042ef965e04345ba42e9966e12ec0868b94857b44341c6812701ad09f61e78cb1134a0ba46574095812a330a0d6c18304f902ce26c8950812b0b4409e8073012a289c669846105dd025664f8017012a289c15e8726812b06b466984610b46289c04a810902fe02ca04ac5a30a9a289c6608ccd198a1cb404a8458835b334c5138727092e3a9c1f2833113ce06b455f4471884e263a1b5c2ad1a11012601d804885a3330c6638471027a01cc64f855505a2332c39586f50e4e3a2c00b8303056e0daa248c00508ed0dae1b58b3507ba1cba238c073193e11c46638453198a3334246c39102c511c62b08cc6827b04f4661446f802e13941a7851c82db0ab467e413d82da04f464f445989ae1c3424a83ee857b3a2c15e4007800e3bd2229c0070f211116003858a886f001c806442f800e254a086c007021910b60038f048813001c27143e1800e178a1eec0071d050f2e00390ae8783001c89143bf800e3c021dbc00720d50ebe00390688753001c779439f800e3f0a1bfc0071e810dce0038fbc86ab001c7a8434d800e19fa1a5c0071e510d160038fc084f7001c25b413d84f604f215ecee9199509ee15883e507da06a466740cf819e3d8a105c3e521a1053631c814c82db331c1058007120a0c0c0b682bd1986098c181836d198a33341c8827a8417082c03942bd800e2414665420b8aa6413a0a0c36d09a6005c27883e5091a05042ec8197840e3dba039ccb300e633420b0c3e50e590286317852280e701cc0508c9f032e0f3c105855905da0d1439886b9057a0d3439886b902c206141aa834b0ad6084c677435586aa15ac1938ace86ab0c9c560434d8e621ae40b081850e5239ec81a834ba08233821a2c3cf0ab20bb439886b906760d14567856b15810d163948e7b030641dc7ad832519ad0af6672856b1a11082e10582bd068a0d2c23084d9069a06142778727120e188c38e8ebf02f613042c09098869b2b2467680ad0fe630a21a5cce519e233fc114840d14520614062870313061ca215ec327068a2b2456882bd158103f626c80fc868b0d1400382ff08023c941b490bf047d0d166728229144e03a2105c32504160d2c2068344869713640a54345868a0cec562434589b203a47ad822919ad082e678820b19ca060c480408d89d2023448a422d86d23c920cbcc9f00e602840cb822d144e1ca473d83451d6a1cc435c8cdb1fde33f21a2c22919b6338417cc18520810bb6760817505a108b60508073193e065c1168cf919e6336415ec4d9030a03f2116c24b0141065e192822d032e33e467b8cd902a713640a94197832e082c26c833b158a259420284710839082e19d8ad0832f060c00783f7032e13bc31a868b004e082c0b84197801e060c67281971a1108b61258cf919b21364080833b158d088e25d8b9a82eb001c17f90ae80e733440508c9f02ea08b40398cc9030a333c16f8cc080e7001c1e78fbd201a13343948e7f04460c9c039422384462afa116c22d0141088e3948e7b05f105d666880a1193e08b40ba833b044501ce51780731989088e15e822304c6054c66042bd800e0c947de900d099a0f3c3948a2f198a193466642239a062b3c67084d3020105d617f80c90676088c5678ac10ad608a410786b107de39ec3ae84d702e9088e192818304460b7c67782bd081a032a111cce1157e088c66042bd99c22b3c59d8183001e00dc48c9076845b015c6634223841e0b1a0a8c7031305053e2bc81b48207001c17f8f008143330c66880070206053c1e78c9f002e028465f896709b2084c65b84ab0df219c4599810d171e00ec5128cb48143327c081814f0142054426c846109de241c35c8ebf0426335c114872d20be426407483e5040e104456280bf01da309a109c4d905d905466788a271eb5028664f80170206053c0a88cd309b2118439384ef09563a9c74586230df219c405082bd0426061484a81a321a60da41b684bb12f9028626c84ef0c461c9c38e8e8b1d4e084c55f90d306d233240c28b15212a41d425f8207034614b405080bd095a1432109cea70306084c83b812f19b5028600b809f09ca0284616415199a6136419884ef0c461c9c75381510ab62afc109c18301d2140c7ea90771dba088c116829b0426075451b8a351e250ca6202909885f3060c83b8cc085df285c66742ed881a052a174c4d9142d053e0a78cd085b3068c4df842c85a313642698d04857b12ac4e08cfa85733d0c211839f1ec6))) (q (q (ReplayFast.packedGroup 6 0x14fc01c861f0d2a37e46ea8dc5030a000c83b8c6105d2381a14dc039000a1bec5228de509be0e6c6df84b51bc201cc0c2829b1bcd138e27183250072001437d8a450602143c4c6857d1b7a150e6ec8331041e367457b450f8072001437d8a450c363afc6ea8e0312f20f0470244e38072001437d839b148a0bfc01c861f0d6e379421b81a10b010e6e01c80050df6378c4c68dce8417138c2cf84e30416143c01c84630c363afc332861f0d2a150c2d185a9073606142c6845a8b53374c4bc8dfc8a1f167c01c861b1d7e116c1f281a91bce25e46e7420b84160c9426e8301085a158c01c861b1d7e187c35b86950662168c287818320ee376c4bc8e108b4737244bc8dbc8417082c2cfc3810b9e3c92105c0390c363afc3088e8b1b9e25e41058de689c7138c17f80ff008a002a2cac61f0d6e13c22c6c17b1b32081c0ff80c08b17154c0814585830a41da21fce291cc610fc58945819b7e379c2b58de88ad30dd42b4457d86020f046eb455989ae2542271c4e30ab2373a2bdc4091bad15c60c2829a84fb135c13e456f880602fa2b4c4d30a01138e271855981fe0114028454989ae130a2a1c3010191138e6ef84e30c36001437d8ebf0a8625e44c68b6d16d6173c0d4454389c6098a2a0c01512a1126e6f38de3093636fa1d4c553075103c61f7816b0d1d031607880db01b2101410e80c4863708a418d453d83061f12299cb3f001a2b52292c3e503521a32291c3451ba11486117841301890f462588c6281830f941e880c0856b005c15a451f8452391a273c4e716b5147600986150c5e060c23c85c3138d145637690508a2717ec6ed450f960a15ac58145079bb615ac6ec450580262c9227dc01703063fd418b44f19b8237d42b58df289172f1c2458bd489d7187c35b8bd7178e15ac5ea44ad895a37ea274caf71bae12745e444e783522d5a271c03500722c92267c20f1b390f5e64b83d6896f133c3bf44b58c3e1a546f0818520ee37a2258c0390c3912b601c80828943005c6e8449d801e060c48c90a0892b005c0098b4e82a31034514822902a20312238c40d1d8e06a2237c295141d11661ae83572111082e10581a8887f060c83b442787f206a21fdc03716690ece01d83930765052e207814a8767100479283691ed50dae1158e9c805b100400380ad1e4a0f0c1a480f1005a1c121a7c40d1cc90d3629c850a8653406425542ef801e2542176c20f07dd0b462ab80748537083c6cc427f89b209d606b84ab071a1c24194831e84c70dbc309405980b2143a123c03b09d50906018800a84631b9c8138b988447005c261821194e60d3c309418b9d0240020b6c03b12a105962f0861082c300ec261414d841e00ec72341498b0a1ca209ec22b1c8d04de1b481611e49025654087590ad1023e10e83ee804f009c659407385fe0d32013c137079e0534039857f027a05942398027193e289c04781850e5239ec04a8cc1121e241c75f86b50e5239ec6699099080a05247f7821d1ec630820a4cc2d0e6a05ea04ac08f0e4e3a9c3948e7b030a05dc1b5817b02f202541238461051a05244e84095858628dc51a8ce519c22b04230827f1fae090410881d50fe608c2047cca919fa33fc66d820f09b2118439383ef120e3a9c10e808f1d7e30a41ec84051ec606b4564402782ca04f40a6809500e6009c0b6818b09b23b046728d0912be0c9c6188ad1048e275c00782230d11062e0c58026848f342414f8ad083170c9c3938ea71982333c14f8abe82db01cc04a814d026e04f40b2802705fe328465884d90e5239ec1938abd2062089c60e910d00160e3401880d6804f32a467e8cff19b6083c26c872707de18b410e808f18520c9c8a58ac901c6060c007802682cb04dc04a80730316091c64f85fb0aa6040c2bf82d109561be43948e7b1cfe0614662816d02f6330410e822704c63d8c4c58164848f0534664418b812a01cc17f81a100e602540a6813d0aa6040c6648c9f05a20c9c3938ea7030a3304667829f15960b9c566413d826e01cc2bf8095029a15340c5829b05fe09ec266855b1992327c0c28729120e39ec3928ebf027a05d46608cd308c2125c84c83e5086a27642e4826f04ea13040bd8029048e0eca0a4c1ff04fe2afa09ec2ff0a9a09ec266855b0afe0524056813c8293061455f800f02910a6e17f827b099a040c21b8cc9193e05b43948e7f1cf63314660890f015a098e21f8c2a82db0bbc66581850e521c9c3178e7b1d4e331475a817904c605b4161821f159a28e40ed418b812a01cc0a682ff0a9a09ec266818b1992327c3948e7b05360fec292910c85371ca43928e7b030a0a6c1fd418b864e0bfc2a6827b099a040c21b8cc90316061417782ed0e5239ec1fdccc1121e3082176c427236a249c17642ef8e4a1ca2176c2ff0a9a09ec2e583fb0aed062e55e8cab195a062c173413d85da061439489070d1e1c9475f821d027a426420282ee827b33c4618813d1a0d10fe800840f1841052639484ab12a218bc39284bb006e009c01284bf098205243228f8883b70614007827f004e141c260843f03b607ea1b5ccd719de2b141a8c639053d0b4626b84d31a0105b666f816d19b90af62108323124909f60df8edc84c70614662816d87221e1a0a6cc9f00e602540b68263144e3304667820f0e4e053475381ac84c705b4085c2ff069a) (ReplayFast.packedGroup 6 0xe167408456828f051c7ce840880db0e440364333930a1b2a195c03d0ab10c261c8891e8417101449a40a7872e135c7a4409787961a12026c097002e029c0268557127a2f2204bc04d014e025c01e8557127a0c0c18480ad0c3e2fcc1e5820a861300f42ab8303015a187c248830907961a1425543098abe303a118caa9153a1c8c83b420b97e2134c25540ad8722135c1184097814e01342ab80970306003c5e5820b05a200f430f80ad0d2a0c2449e8bdb121e2fba184cb7d16fe41dc19940ad860a00f400781830aae187c6ce84910d2a0c2483a8385015a17ec1954385884e3f4c2108c108613155c5be8309041e109c5c4433389fa2e2a195c00f0ab2143a105c04d014e025c1058bca861300f45bf84911709082e2ab855f064a003c01e8bc909222f4204bc097002e029c02683030612082c00583e9094a2fbc15581850b423b72105c0170aae082a184c0170aae082c1928bc8841724f45f64097814e013404b8aa1007a082c39182d1152a423c54e420b807a155c192855f153e12445524097814e01342ab80970416014412180310612413c056c32b015a187c84786b7030a13fc604432b96fa2e0c5c5812917110c2602682fd87f20cac17e420b97ba2fe401e8185211e2e0407680db084a2ffc11485f1040e083c05f83f917f9025e02680a70662155c49e8bdd17da00f404b8b810c3e124435b8bfb09fe109c5fe40ad97d22f845be8185123241d2053c04d0aae24f405382b5009a029c2ab893d015a157c01c849d0aae169c27484911c0502b62ab893d0072157c57b849115fd029e026820b070a005c1e88309066602b46a08393014e04fc11384070caa10147e983f30bf639244af8e5287e7392c4af8e54814f31f4640818507e6101405385fb18fd0fce2ab83e30bf6115434d8c7e815b0e4c18a857f015a31641fb90248667155c1994309809a082c1c280170612155c49e80170b1a01441f48c59080e375a184c5570486152c184828a87a3005c2ab83d10726025c214813f044e195420283df07e614ba214c557127a31621e8c557127a0cc42c643858926013410583850072185473d861b0d6a0b74214847f07a200e430a8e7b09010f4602883e90072185473d83d1044e243c25643d187a2317a240cde1121e316a23fc24301da036c2128de8885308a45cb9077058a3fbc0c2842900a20fa473584271ccd10a672d84271cb90e162498384882f15ec6ea4385812e0e12203c39709010e1601c86151cf6186c35a8303070a13fc4ca83311bca0f046f343858aae0c0c01c838512a10fa62ab893a872b0c0c0d0420b809a082c1c784a91b790e3e1c9816286673504199438589a63a941e58c6086670c543438f6508fe101410e86968417082c00b804d1b7e12946de4309866a373a105c20b1b7e013402885571b8612c449d8dc68487108c343420b866236fa04bc5570a9614ba026c04d179a0134105800f012e2a6a0a8c40d019a24d204bc333009a082c1218371062a005c00084631426077c19d8bcf030a054418486190d1e257c1c8821d012e0e145e9415185fe16840a881a117ad0dc600b8bc8866701345e34137826e24c2184c9310c321ca439683b1071e39fc23e8319080e3c62121c04d0416005c5e48327179502b609f895a809b0134105800f15f6082c02680ad002e3744199839306e237c419d824306110dc60df848118ba15c419d8dec8667082c02680171ba20c9c6ef4309885e37d2121c393062a37b40c2852118ba0e1410e817b1da208f2056cdc1009b082c026846306660e4c767824306e2003c07f83951d9a1014056842f160a1a1c63340ad801e2c0463180ad1ec60cec705821d061237ea1cac20b009a118c19983931d9e0dc417f800f072a105c1f481a11609105e2178c6687d30c541c2821d067608f437786231d6a370a1cac393047a1ba437a8e991d790e1626f8f6308860ea42144371801e005c1c98463226e3b342028af70d0e3162199c393226d033638586b90e0639ec83b816b20bd01362c2820b001e03340268301066610dc0d08371070a0c9c5824385864e1db416f8b0286e30c9c57a4333809a0ccc18081a08667005c2cf8ddb1ba6061416f833305323762026c4df002e00046e783850afe154c03981751b7e118c0ef8a631bc2379c6f1895f009a134c4058ebf0e5a18641d88371126a0fa41ca8416870b118c0078dbf1bd237840c282df15f2379c07f8de9015a0e1462d40cd84161654192800f002e03322cfc0171b79165600780171b9e0cec57c45858416090c2c2458d802e373a199cdcf066637522c2c00f002e37946eb83271601138e6f283311601090e23181bf0485082e10584e31799160682c84aa8afb37b46e085851be915c60c285cd0f8a2bec245c4050d0d082e10584e30915143e6038be50ae2304a245c50f091615f426b84d30bf6303a2bec03d0989122e2a98103007a187c35b91b70eb61c2c22d83e50352122c5e4450f807a118c1a78bd689d7103433644e38926082a14dc21d20a5082e105803d053612d629f8dee87370a646f9429b84160a6a174c30107950a6e26e803d1bbe0c042b1842d0b29082e105829b0d0a00f44a8429b841613745e583010ac6137421680ff0e5e13aa105c20b09c60a6c01c80050df62914174853f007237e470181851b3210dc53a42e98072)) (q (ReplayFast.packedGroup 6 0x38342a981031c0508b601e82ff000a187c34a86b706760c941c7857f0ad610fa087c097004e0bfc1e0803d08b600141f286fb0352118c01e840b045a0d9204bc04d004e00f42318097021e46dc22d8eed0c3e0d3c16284050d6e0a040dd83e5057e37641078fef1b3a087457b8f6318b10afe0d485fb1c9d0a0601e91b70df60c246eb81bb807a46dc37186ef234e131204bc04d004e00a40dd84df007a025c14085431b9d0a0623182811f7210147764281879e379c4bd820f07da456429c90fb06d216ea04bc4df08c6153c0498dcf050214e40d485ef012d0a066e78463007a29446f141bb83760a041a98dce850300f414085491602133c705428188c6088426b8a170662379a110cde51c1604348ac836f16b106ee2a7855b007a06ec04984cd000a3ada0ddcdcf08c6379426b89a70e5a0f940a3418b8a9e024a047c10d15250136014804d002e004c6de8345169901360138029007a023c18291b7009a1c2c29f83e50b4606a46e240cd94a2371204bc3e50e8a1422047c463007a36f41a28b4d064a36fc1a78569061e13746e2404da36e1b8c8684029809a009c014808d011e0e7c1b8408f811a1414014408d812e01340138029011a0e7c0098ffb16a50236046802903160134013808f012e0e7c17f8013019a2d545ae818504fa069e0d08b588317025c014804d004e0e7c009800f03032d44055c3271519025e04b80290026005c02680ab004d025e0468097011e00a400b80cd1ba6376c0c2827d01a5033620684570dd61d84110408f80520134013808f073e003c009833b1519023e014804d004e023c00980170157069c5a7408f8052003c00b8af7009a009c0148017015602340668013169e376c1c98181011e24a462c408f826a03b47ca816707ca081c8568405011e3d8a0c0c4d701a717ec6eb40cd8026005c066840d07b2115480e8b4e8157025c014800f0026013401380ab064a2be2055c2ff06620d2c5a840978052005c02680271b9e01761aa8494805302ac069805d011a013401381bb05fe00a41af8bcd20de169c202818b17a500a617f8097045216f475987310d1e0fbc3118181041a39e415f82810052284c1d44097979a155c04b41bb809a0bfc0dd824105fe1b441afc4cd085a2f5a0ddc5bd03763d6c100c35f06ba3b3a055c20101a60174026802701562f2c5eb8bcf0b1606143428bd10e621a2c7e28355164902ae046820101a60174026802704522f3c0c285f105be081c5ea8401218e02aa100c05d01a60c945e541bb8452187c28f86950d6e083483b8e791d5a06044a882bf0502135c0e086ab0d89034e24980d300ba0234026803b09761a5435b81bb000a16f401483bf0b160dcc1e8820f1fde272c6cc821f03020614536820087a30b147024373a0c20dca1dfc03b1bfe06140c38d991c1a083c21b8e10837716f4114851f20ee3ab473c820d030206140dd8281005229b41d4c6c10e2d034e02e808d0076013425d86950d6e034c1d4833105fe0efc830842c877f2c1424e8e0d0782133c70843a98076001417f838f9bd2154c1df82c51bc5034e17f85bd0452147c83b8b970ad63ab473c820d0302060c0dd82810052138c36083c114f21c5a02ec05d1792013401380d3071e0edc5e64097812e16821c7cb25179a00dc1b789a12101034e09183e507da2f540d48685200a2f42055c5bd164a2f5401b805503522f4202ec04d004e02ac069805c834f0edc6e8405d86aa0172069c04d004e02ac04680d309761a240d3803b00820e3c103820f026a431c1f287b706d201ac0d19095030a37b47fc8dfc81a702ac046804d004e00ec30a8f150c2218b400286ef09761a540d3838f040e083c1d4892f09f610148378afb1be6059c07680f701c6317448680d31be90ea610783551bbe3fe46f3438f8076001437789cb034608f40208f8706d21edc1f2908100a2377a0d3c03b09761adc02385bd034e081c14ad0c707ca048a0d3c005139636647238203058a06041128295034e1a8c14042018402080c112846e8643431c8258f6c815702ac5a7803b06422d4c2ab84910abe2d5a190c03b0642124c5a84321800a1b8c19090cf16b50c861808563099a130a055c033011a01342de80550155096e57f81a91605051e6f381a91bc502ae0468a6b0d6e02ac6ea80df00bb124c6e740558c2218dc002873f09a60dd40d284f513960154107805c81bf0c0426e80c9085a141a055c033000a1b8c1b790d2811b0134013808d0b3e0bfc1a58013169902365e3808d04b502a61cb8455173102365e38147009a009c0468dc30152037c2a981751b82275405540df9b82372c2ab846920de420420280df1b9215b462b90db07ee02aa06fc29907ea02aa054cdc3030a3a6435d8edc811b02340548553075205d406f8dc9055a36f206fc299015736f41c78dbe8153051c6e1408d809a009c0a38dc3030a0f446e580df1b9202340548dbe811b372c6e4859706020d2c5a6809f1b7a0c9c190817715ea02ac04640df853206a46df83e50726037a1e8cdc307531aec27690b6861f372c1d48dbc828f2f1c0a3825b807614fc6e2414787a2169c1f98dc10bf62f1c29c830f07260c546e58dc9081a096c6de82ff0676051c57a81b70a790c3e26e81a90bde10dc1f2850906d2372c6de830f08ad0fce1e98dbe87a32f1c01d8e9912a1) (ReplayFast.packedGroup 6 0x166014804d0112015400380310086009c77684050da2135c6f08fb91bf5015602a801701120134014810f019a06144808fff07e5015602c80e1030a01540448029169e027c6e7814118b202f401e8027077e06dc4b88edd0346134c1ae8f871baa03143a740bd8c3e18544d9815c813f0434014405981c2061402a8059201206ec091802707ca0fb427390c7040e39c434186891d4e39fc37091a70e4d0166070818500aa022402c82270006048c4af85f10d1e009c1f2820709a60a54273405981c2015401480bd021a2cc402c8a8d0e2a048c1f283ed09cd01660448185005201440218027052e269c5ae8b570452027c26e85f116b6139c10385ef1282016205ec0e100aa00a45a8818507ba12cc05e8147024502f627084d3017a126a070c04d1ba60154044804d01c206ec0a08123004e317c1f283ed16aa37f409a90c703523e541038df915fa0db436a40e18052013402a8b55021a378202ac089009a038401b86151cf6243c4e6820f0b7a374c6fe836f0006273c02a832a81c300dc07091b70c2a088c4e1815d94520fca070c037011203841408af71b9e133c23c8951060237640d284d70a9e0d7c6ea40e181c2373c082c32f11f10386014803706de038412d810506023ee4202830b0dbe3afc49a82b4820b051c4e740e181120c3c0c2836f00520b6c180815d06fe009c81d8463020a44ec070822082bb0dbc014815d05ea009a16dc36f1bca135c25b814705b50cae1f281a91bf10c3e0148037009a317c6f08dd306020dbc1878dfb13ae37fc2b38dfd137a03246fc430f8052057415a42d587ba2d520b1c031000d02ae5b48b6f05d22dc2044c0ab01120bfc0148345169a004c01b8163056b0dfc013416388c60cac1a782d4811336f405581bb004e005c15a8029169a058c0448af48377005c0dd42b59b7a004c1c7416387ba02647ec838d02c508b600b8c58819b005c6e940ab80520334009800f045a0ad408680aa856b08b417f80cd002600a41ee8b50845b08b4066c0cd1b7e00a41a28b4d006e0bfc1bf80270c3e118c4d98e6513c2371a066cdbd00520d4c01480cd0712009a066c36f006e118c8ac913b07ca37240d480cc84b7134c3bf408b9f220702026c02901160ebc02641419ea60d6a06fc0371661022e0458029009a028602180068117022c15a808b0052013400b8001021e12546e8833f03620da43a78dd509a624dc7ad839107e5022e014804d02820ea412d808b1ba203fc0508dcf01be2d3c1878409030612ac0748edd06b61bb410e81b712e63162204c4d704020fce2898dd6861f060c321908f036e0efc62c40df830600dc68880050c86423c34a86ef036e31640bd821d12e502862de810d169e00dc02a861f1baa1adc06f408b809a00a41f9818300860c3c5a9808b06d21b5486982070db602840b343f3809a00a402181230e2a0f941f6830f09ce022c8638369040e1b5212dcaf715f6048c1f283ed2012096a1d4cdbd028237040268af501120ea2045c183026a3e1c03381a301161b5c7ea4089805202245a6830f806e1472044c183061e06dc1df8c57081e1afc1b98088877f010c7d78081071a026c062828a86af0d741ab87e48753013401483899b7e0bd6180837e85ab372c2fd8dc6828300a402681410086002c6e88dbd05aa00dc5a7833f013206c43998fd885ab010c0288dcf0712186c62c840f044e085438341b1808604d44d84141805201341d481b1008601446ef800b05022d4c09a833f0132240c03381a306d21d3c17a8def01da317421582271f9237cc0a08df50476104c44941b18752013401481b102460f941f68281077e06a41f9835b09561cc437086b905aa3ba463042d581da0b547b243f39ea6134c6308b5707a304d47ca43bf96b60264863871b120603dc78141b1875200a40268043001601440d88b51026a0cfc04c890300ce068c1b4874f05ea378c0768c5b0856089c7e48de7028237a411d8411112506c6023803706de273c0a384e10361051e1f283ed028d0ea6014804d008601446e08dbf07522d3409a833f0132240c03381a306d21d3c17a8dc501da134c1ad8c56875337041c7c36f006e1edc29f83e507da37140d48dc887133a3c343437387ca43220d8c1a503610d4e6df810d16990a061b780370c250136140804d00520d4c2ab893d00520a04026835306060f7424a43538026128417f82bf87ba2d4a140c28100ae0a040268027007a187c35b855905fe37c41e081a109e10a061a982bf0502009c014830307ba00f400280ad0aae0c0c1af8389058a105a1afc3cb1bad0d4e15f8281004e00f4056855709220d4c30f86b70aae0c0c26e83cb085a371c70682291fde109c70543538b4e380a187c18313ca05e410381130d290afe0268dd1004e013415f42f581321e0a0d8c3890362211a15fc03d096a00f46e082f505b214e410782bf1be50bd674484c285b3001437182d913950afe26e81a90bde0f9417a850885030f4c01382810b4e0cac6f24281809a377a069c0050df60dbc33890790f6d025e181800a809b00a403780970026003c02682ff06762474005404d804e025c026828102a2118c00b80011bb601b40694281812e08b6014810f802e373c0868494812f01340138097021e118c01e82ff045a46dc1a786fb058a0c2419d8281034238442678b048503)))) (q (q (q (ReplayFast.packedGroup 6 0x12ac00f86331a6a166c58441a78076069c61b801f064a34d20d3c03b034e0cc419280e9003e2c2204dce35013638820d3c0e906622aba02cc56100f2016411481b5034e2eb20dac07900b208a40b6818789a6136473a4059829a061c22e81b500b22dda0dac079120e03a435a83311fde2a9a0d3cc171822083c198832515522fd47ed8f4d0a05061e03c816d09a613647398d57041e0cc41488b1c81370db404d414d8ac20532098c13117b5059626984d91c6d053603c814d044e08bc6e5414d91fe05b40978bc6828f00dc01d8b24828b0c8c2ae414189b235c209ec7e7095504be1f78bd5041e2e7a081c4d9003d02b626c8e00813f13646e6401f89561b847a1838d061a007c30c409ba27e0c2a044c00509de35c203cc07901122754013803d015a2ecc5ce809f1776187c344809b176a053c193812e815b01e404480ad02060af4687410393aa009c01e85570922345c22981871a3102b603c808913aa009c01e80ad01360af46b940ad80f202244ea8027007a108404f8d671fa612ec4d9809b09761a24056829f0bf636341938aec815b0af46c740899762022403c8557015a343c01d895109a6040c68b40ad80f20224056803b030e0014162814f1b1a0a646c540ad813e01e404480ad0aae04f46b9803b000a0b140818d7a827b00ec09e81471b6d04f601d85570976061c00286b7058a04f47f79007028208747694141828a311c0ba8c4e827b363c6d981751b5902b601d8d151af236ac6c480ad1b520fd429f8da4815b00ec05640899762342c6af8089060a01e40b084d309ae05347e98405084604f462781a7028105366d782991b6904f60d4829907b6277a044c0790112058426b80511af9022609e8079011210642118d6d09761a2435b829f1fde053447c8aac829b23e455541418456258c01340898aae00ec044405187d2014209ec03b00f2155c04f8d151af236ac09e85490922369c14c8da4827b00ec04f8da9015b083c09e82d1189901e62b0807881371554210808987be0f940b24079828202240568dbb1a3a2f0c6c0803b00f236dc04d8147841e364419c832715e1026e5e184d901363472056c08908460504056814709b2347c5e28d931b0600ec19381b515e636e41078338828f02b40a0808908461cc4345816d17662ed45ce8327036a04be54c829f178102b60a08089015a108c26c8d1f178a360c01d80791b72083c19c868715e502b60a0808908461cc439386b902da2ecc5ce81471fde04bc10e8f631531026e01d84ab0df21b847a1838d21a2007c1b340898112134c04d816d16f1026e04484d3013605b45e1409b829a15447e983f9080a06ec115839d13de0fba044c1ed015a02240e0814d0aa20ba42a88f8d127a115404d40899b6202245de40ad815a07b662a808916f102b605681ed150e12ac25d8bb0829b05340dd41ed85d215440dd814d038336ec0448bc283772ecc0448d82829b08ac0dd8d1f178a05346dc41bb8456136427784ab0d7212ec5ce8fef178102b668b8db1048e2ef204fc09f064a157c2ab81a7004e00f46b48d61015a2ec20d3d08107ca35a46b08bb106da00ec3db41a5892a25aa0cdc3f10515060601e83fa82f707b428b415d84ba066a0a8c4d903e9044e00881128283359c04fc325013e108c18f91b50756016404f40958bb6025204fcbb10ac205046af803b060631146b78d0b1ac208ac723820f1ada15441e5809e828315840a08bb316f22f145ce8bc3177e136411589eb07de101410781479fa62f020a0c03b1a162a1c087c4c31ac1031626c846713e902f6115892a815b27f423b40ab86962cfa04fc4911ad1026e6c6843d1769022601d80b280b3108c02c831e80f71674749406d884646d41d58f4280b30cb458d404d8042348a014cd270043008402680290606004c00b8057011100860268013002e008405e8028809b00a402683af00d9013604d807b00b20134013803d00da02b4055851f013d02ae036809b004e00f402c807b009a083c6fe8e8f1fa5027e6ff83951bf5026e03d804d005201b418182b51bc2043401e80050aae254416284d7015624f41318dd280db01b403dc09b00b200a4037809f060601ec062409f8052043c0c280590042013403781df0282027c0138043000e37440a38df50afa08a434a84f90d1d051e24685fb1be1027e01e809e828306146ef8141021a08a429385b50d1e14d41078e89073637ba0a0cddf1bea04344eb8b531d1200dc4a8410f8136008462e40e186060f7204dc059044e16d4103852703460614847803112be0084014803d006e009c04d89a3026a3fe45ad409b9be62d4c86389031f0e0ffc200809b0e9e0e0a066c9b31be102f62918b5280b3016401480bd06060f745a640bd860600a415a8557127a36f401a836f13ed02261ee8b4e80db00840268dec80b300846e0405588c604da010c0290042004c02a808900b2000417f83dd06fe009c0a8846316ba01b40d34021811202f402a82ff005201bc01080c5813e00f415a40bd80aa001c02c805505fe01340148031008646dc01386fb08c60c241a78dfb034237fa02cc05505fe00a402c8013001e0f740c040598042016402a8089005201bc0b1809f830a366430f8209041a1a2434a8737136605bc85b817b03aa08940e086a90665016602a82ff009a00a402c801305a9) (ReplayFast.packedGroup 6 0x40c0bd84d7024e02340da4127824e3082046c4d7030e38040468cc8830f135c114836b0d1e06141e2417b894a0312081cd6b188a03146b7822b0496129408140c5818a371c09880c5003e0c546de8cc113660fac1a940c5818a318c09880c518ce31141148c2109ae3a7413c8c69004230d2062c0c51ad6007c1d78187004234b2062c131018a05ec0dc8d6f19a2385426a81a68373031411584d7038233241f38cce8207040c6b8417b803e05ec66884d7007a06ea0bdc5bd02f608ac26b8eb30d1e241c39483ef0492194473d82931e123ff40de81b9038228cc50741c1807a135c00f81bb92a204340d2417b9ada359c6b08cb30aae007c26b803d0cbe101408683e3207a2d1422a86dc818b04c4062404d809a3582062c4d7018a007c086818102f62542062c2fd018a35bc0daccd11c2a069e1138f66818b0bf42a8801f021a03140134187999a383c7068075011905961d78cc082630ebc00f412789ae315c63480ff84f2119c79140c5818a03fc1b589db056e0a1a062c0ff0a6237740628dbc820713546b38d6f07ce35b207eceb11bb5023613c836a81071f64084405d9902005c620401f80ba129400f810302620174028801f0486020c07e81268107007c0b283b7004e020c00b808d1ac1020e61a80831a1505960d2801e82bf343c0098b4680bb158402e41539a8a003c588414d89b23a7202ec05d048601ec098c01f20ca042657b800f1a4501fe574807e80bb0424193805d173e01741b8801e824f2e7400b8bb48213017400f807b02122a5c00b8a9e8213003c0088ba280bb007c02e8109186e005c0078c6b064e2aba084c109024e30d2097c2791d65049e00b800f024e136455d83271905049e007822d024e03c611480f08213042461a4127864e2ae2084c22d064e003c55641038b3e348204dc3b7004d01fe8238d0e80bb051400f809b020636f469182270002377402e807e8207026c00f80171a42005c0718d31034a0c041a5802713b63aca03fc027027e09e403f409b803e000404d89ab1c4634d426c801316c20edc0138531027e119c8d7872a8137026c6ed801f02060edc0d241038456009c1468531027e45544d640a980262d9a04dc475003d01fe233866680f3057c186406d9b8a15441e5401f80f2007c0108b9f00f2026c00f802100da2754168802700fe30dc61f82dd09ae0e5c0df87490a3501fe4ea80270076008409f86171dde01fc0548d3880ff00ec1cb807e8153275401380210107101c696406d80f2026c00f80210076155c03680831882356486d84d70151020e0108d21007608a4041406d80f2026c00f8021007601b41178083810634b2036cd3b00da356207ec021173d022e1498249011502ce0108d208137169c00f409389b2377203ac4d709b2383a02cc4d91c29007e00f855106020164093895080db06fc0be4059899a09ea00fc56100b201e400f806d00ea38e4398862302da2fa45f08ba120462df203ac093021228640b6401f80b201e403a801f17d22f845f58ba117ce061426c9040803f016403a80790076026c03d801f1a7a040c69a401f8166061400f84d91c7e38f483187390c46415415c401f8e4e007c38e8e2120c6387a059ce330206386a04dc03b013602cc69e409b813606140b684d918ee38fc2769074813700ec0598e3280eb016403c8075084601ec04d80fd175a2e945d58b1f0d0e2a5a07ec079025e061407e820f02e21a0c75387250e4e418c26c8c1a81fb01e460c80fd182d04be03c8c0b181a054c604409b813604a60b680e389b234ca04dc03b0136083c0b684d901c616d410e82b881c7147c737409b94aa05b203ac07900ea024e097809b09b2303460c895f175d01d601d807512a2136464e8c43192604a464d40758076089c4e684bb0d2a1d8c4a884d900ea354c6ae8d5b0b2e160a03ac90f041e39b202cc0e3178e01d4071805904e2115421e85551e76024a071c0750aaa024c266831100f205b404d8b7a80eb0c4403c80750262038c03a8131143201e40b68b8b17122ddc10782c706622a52098c07500f204c471c816d17d22e8411780e906622a72098c07500f2042409884d9182904c604d80788213089c01d8083139a34b41078e7712a101d603a8c5700ea01e4084812f97162e245bb81531719042602c807500f200ec0848229025e13646218c9b041e0b1c1988aba825f1ca4347875d04e504261928c411e7e0b64640407580b201e403a812f17d22fac26c84ef0e52188c3ae8108825f016403a80790076254426c8e3f09761a543b18109845e09cc83a407580f2016403a849f0137089c097407580f200ec847817f02120cb42db82eb0c0901660a680590aaa01d40d38b7a80b301640a68079013611740b2842300f612ac37081b50376061c0988be283772e9c7748ba2836b30447748bf4830f1ca473d822901d21a1c118416597062e2c5be8b89170a2ddc5c685970bb6159204dc059029a01e401d81a71e860e3403d818702ca026c00f8d351c360be470f418782da134c26c81871cd239cc6ab8e51041e40520d3c16d09a6136464a40e398e22df463b8397037e1d0a02cc05900da0c94518814d02da2e1c5c28b77171a2dfc4e086c280b301640a6807901c62fac5f188f506620c943708a9d1fb62f6a071c1650076069c10e8c5708460374198832501c6)) (q (ReplayFast.packedGroup 6 0x45418941718412004c7e28a7502e108265468b4d06a22d6a0b1c10511fe04dc0b18aff05de0d544dc4163820a04dc081820906260da40b181fb847e07ea104c163095604141cf81fb04120bbc581876b157d082614e8af483f70bbc58341bf95fa37e40258b54819f087406741539c02054c5e740cf866a033a0ddc00b006206346f7413781c6007417f837f134a349c17f800b006204da0dac5db09a217020c5c15b169900b617f802c82bf028400e41538076054a0adc037122d04be2a781b4825300dc0974103803e062a06ac54d0549031625180c4814f1374761407d81aa057a011c24d03f500765cf81bb1a16090c69281030046041400e8d2d010606fc01d839709ae187c3a3851a803b041401d831306d234b40df8397014e04a4379863d1cf601f4850801d15a904a6189836900762ce40534103820a008c0818299086e020c10b816c8207038c0948209193e040c01181290412327c071815b0625082608283550a65008e1218d250412008c691868d020a2b5410cc0110245040e0818d228413082426982191a5634bc0828d210b162b541928d31163e34a2104c20900760c9c11842199a66086469282438046349c121824704b60e4c13a83b304e600ec1c9838504e109d610b827388e234c2138cd4305ca355212dc26d048d090e011824302ee342c690839304b6090c136c5fb0191096e697831b1a61092617f81a10191091e1c9803b01ae34ca0ddcd27004706ec011805701c6120a011c01f1a4a090c2ab80228487038c2c040239a460c0c064839300760b9401142318a662542116c0a3120508861ad820112960d64485421b8072330a10cc4d9007609d2104c38b0411054e1c98152842f134c6954209873e009a102c3691d2504ae1c9803b065204ac30c41ff80760e4c23084d91731050e1c9814283eb1c6c13690c683971ad40e541ed8856164a089c2070225075e228834883973afc0d9c27903660a6c10241c1a18e11340b341bd8432443a0ddc01f1a4902a600b80a88373118c01341b5842e12220d3caa30b0d06761c88362832f0e041894055807a01520c6c461026d030637b86650181062e0028dc0830f00dc5a6409d85120a9c04e417b813200ba0bbc0291a25054e10d83e506c1053e07a841f01b505261ee8b3e824f00443948e7f063241cc03c40ab806e02ac01340c99ffe34b2062c3c70e66437a047c40f12fd022601b8b3e805b0dfc016400181120084002800109b2385426c8021011e003c0c182c720ee081c34a86930e12187c35a803d006e3ab4513826b06420142047c021018900060478089000200140b182ef0042041413f8b20811f00040b1813101130324000808902820014047816304fd023e1808bc506fe0e2c0134089811e003c01d8089019300040b180c900020c94107808f0672359a064c08f00020c946b68301019210dc6b38d691ad6063417340c5820a2c1a047c10515c900060628021000a0004093808f1c2a1364230872701d23a9c28181ff1e45023e00b8021020a2c8426c846109561be425d8671011e2aa2093c01700420c041148127030603a483b84d90d2a187c01e8037029e009a093c1050602052401e8037024d05260108105098613645834127951a0d2c55f4001818a00840938e5709b20414000830112a200f401b8149004d049e06281050452008404980e915ed00060108001001e054c58784d9026103160828005060203140a0838b0956009c572834b017a0a72062cd61020a01fc00280c5099a062c1568d6c818b041403f8d61000a0c041c584ab004e0d2c3ba836f024e03120a7c34b16bd05261a58b66825b00dc2a040cd807a187a012c00f031a3f5c7ac8025097e04b434f819c800b007c693801f000a35940828afb029237bc1aa8b53006e003c0c18301099e185430f8df31cf641dc6fa83e10199053601b84c28293007c6b280211506041457d800506aa012c5a94005803e349c013801f020a00f46b28afb099e00840c1800f1be611cc6fb828d1506001430d846704f21dec35a85c513a23ab42dc85d902ee065c6fa411987de046403c413181e22542097c375047d049e25586e100f2433c1f281a91695013602680928207118c01e8931060e253203dc9ed0cae312a011c3cb1a55007e03d832d00463d0c1d0801e80f7040c03d80230846117c8e041038486008a06ac017002a2cf2069c4d71ad5031682d8b928047158401140bd806e2d12046c037169d01b617b81ca80a313645af402387a6008c62b801f075e008c00f808d1f7210141808d5f1b86372c660822f007a01446e680bd013e119c6de8ae314a201b46e440bd803e15e47dc408b802a034a011c131003e02347dc84050b4e02f4062802318ca319c62f8e9704522b8a011c08d003e3ee420285a7017a03141d282270046334470a82790299008e01184050a2201bc04580ad00461014288806f011629544af80e2818b35b46228d671ade050432f40bd803e0e940118fb9080a144403783010aa20f2c47f80bd018a3084633812f18d10316113808b19a238544958e068117089c75981490d1e12ac1f787290c1a194c73d80d51cf20b040eb808a817b35c46228cb31ade02f46b4408d811a315c6af8dcb045e370c0628e99029e0f9c6e4408d818a007c0508103018a02347068ccd00ae383c03a812e811b) (ReplayFast.packedGroup 6 0x35946b18137210106360a480ab0112038c00780931ac205d41d78d6482eb02ac091c12d010a048a049c1490126038e07180ab1a15024e0a481550156034c0a481550156022400782ff034200046b78d6301263fec6b24155860a063c0a04149813e34840108d5e826709543c0412d9392064447f40c3818608ec6bb8cb9177226bc6d04089811204b40108d21011202ac096c08900ea027a081c55703360f7a04dc017003902260698ae5013635940a084d31ad202246b080850562342a068c099007e055204dc0d30606134c6b481b9028102260448d6500ae0502044c3271ac6050421b8d6d09a635a40ba85531ade357c206833b1ace02245d88343003a032c0c640899ade103418a82ff011224d41bf8cb2811335bc1e787030eba0342042c3e507da06a46b6404380860212041c0ab00ea34cc4838ebf0112349c24b909907ca103c61a801b1a46020c50e812d193e0f4459f4089803a01d4181801b011225441ee81a4811300f404d80888107348c04185470db102ae03a80ab0042040c69380c9036a08a420681a68207155c18180750042007400d8d2300b60522055c021003a16f40c48133037e34b47dc8405003634ac08181050602348c041836d1dda02ac30941bf9a56041400e801b010625640868088826700840828ad50206007c00d8d230a4a086203ac4d909ae01d40108133031234b4081821705320414697801b1a46020c156413380ea008410b813300ea00840648d2703770c0c0dcc557079504ce099807500420542099c07503220f3c01080c9060a149409981b58bf634c20c8c021042d024e100840d1e9d01d60c780e3002e01d426c8deb08b2088a03ac0750602001426c801b1a660004082819111fe024c1f082ad14a906b6137820d040506460108017001e006c588418f8036024a0c6c013168903467d5821d04560344622418b89d635ba0c4cd25004237aa0bcccb3188a000c6b040cf881612ac37c80cf177e2edc1848b8e819f06e406741719b2a367c6c390031771033e20584ab0df2033c82b8d96821f102c0138191021d02be057806882c73a541de83a682a703b40bd41518036348a089c1830226140a0a5c7291cfe39ec73c81b712ed050e16691ac826f0f941c983fc822f00fc489411583020ebc0a340d5884a0352085c01f1b7d04062128686819f0e4c7e640b387260e5c72040b1802a187a056c36f0161022e2fa850a80e711ac7a3405b806e022a02cc01b1791014604c890280732dec01c8c2080672d3c0198bc88053373c00dc01b00ae0514014801b00423492014c0290166006a014c01b00420bfc01483c1019100a600d802100a2045c0148d2f1a6208a420685150ec63eac694405180360084124404b80420072022c1511e3a16e200dc045068a350400d801f00a2038c0258e9306f60da419b83490886107422a80891261012e025801a80a3350400d804507ee007c17f811700a23a4c1bd81d706fe1cea028cd41022e0162025ce9307860142022c05b1a82006c1fb8e9306f6352400f8007008a045c02583490176110c08e841c80b7007400d81171a82016c02c837d1d25016e6a0801b022e00741fb804b01760164003805b1d25016647f811480a30e1c749404b803e075a016c013006a131200dc117026e012c00d819700e601641898369015a014403a84ab0e4e1cc40a586ed019e1c743118185097e243c0168c5b18c6253c18b40ad820a1db4082807505fe02b41bf818103f502b603a810a80e72a0c0a1405989b601cc189837b06d2065c0288101015a01640c2890120663b22080c19709b601cc0a2831306d20144255873102961bb4311890f019e00b462d905118cd033e0a3815280a337340588b4c8037012c028801b00ea241c75f810102c5014608b8137150637b46e08df3030a0d444af82df0d1e2bec62e80cf1be9006e08b813705fe006c0b18a55015a027c028820f030a004c1208d9882c704dc17f824102a71314009818d16bd006e02584db1a920e040c4853b0035050e5a98013006e1312085c147031a383c13e8bd8820335241cf83e521ae009a025c04b060a063c47f8163026e1c9c39889070c5a3a9c38e86231d7e04046fc8dc51c1237bc6f18185121e084c75a81792132318410e8225043e10140ed8f6315fd040602588ff09561be43938ea702c604dc17f81011bee377c6f681851f8a2d4c1ee8bcd0696050c663410191fe012c4838ebf0e62188c3938ea702c604dc17f810106260da40a581851f8a054c08582ff048208fa0a9c8ff06260da41e18401022a0d24228871b03f600f4013414b9bc2054c05a802d18bd040647f89071d7e1cc431187271d4e0bfc0b88101030a3f1408589070ef23afc398862308c2062c75a814b043a42642028f63036a31920c5c1b51bcd042e6e68b5f121e3ad4634821d06963d8c1058cd282033784700846102b623f416a8bce80970cec47f82ff009606ec704404b91fe058c09b82ff0202377c57d858100960afc5e6410191fe1ca473f82ff02e2042c080905104123852080caf91b7e04046f4417191fe1c9c7538171035a062c0df82ff041309040c641bf85fe384c5838241099d062e17f8dcd08c20f740c541ad920e1de42c08bd917aa11840da41719bce2be46df820f0359058e192813711fe04140b181158eda1c9c0df8ea702e2))) (q (q (ReplayFast.packedGroup 6 0x5c206cc03906060bfc180800901ee065412e8257005616440b380bf08da100c057802701b2022c0978966823311cc4b38144822f259c045410782e63582068c2ff0602099413385b10b664082045cbb11032311201cc08b00720c0406881631eca24cc0a9406d85d601b2068c0390116041c0a780d0820f031c01c40dd813205ec8bd80dd020e048c11c408b81160c0c025801d0602045c08c81251c5638b40248e3e824b001418182ff060200ec2618e171c46121470c411986060c045ee8bdf17d6084c5f44117800a007408b816101162f5c002801d022e005c01c80ed0452046208bc2ff17920014045801d05fe0c0401d81110b02390a088c0050261041e079825701b9031e8bd8686811700e404582351ec9022e01c808b018e041c063808b0096045c0cf82af0221045e01c823301e6097432380dc82230bfc00484af02760acc032806b014a0e0c1a68606820f03b4887819f046603c413440c7811600e4343841f01da0bfc180902101b208cc0cc408b8072028c04581f11fcd022e051808b0072053c0838193018d041e051800900d20bfc180859081eb001434740c785fe0c0400481fd00d20f242c885450705022e025803905fe0c0400484af03920bcc05181e903d607bc017806901ea16441e1810701160e0a03dc2ff0602002405181e900bb16440344043800a3b7201cc04305d60bc402e807b00960444063825504b200e4181816708e500e6025801d00120b84144802700720492088c00500860174078807b00960074175830309660024088859308d610e407d864702fe1a3c11382e1029200ec5e341118086095412c8f170086096412b80f7805e029414540c7818e03c617f830104ca099c2d685ab2041031e18184b30602164c21584470882169203dc30309660c0403d813d0866164a03dc26504ce05ea02ec303060210c411d805d018e0174181823b18ba00141818301086201ec6368c390452008474e83ef1916241c1358279040e3afc190802680f710340aa88930042078a02ecc67000a0c0c11d83010862010c02e80f11c56351c11381590042224c72f807b032a03dc0bd405d800a0c0c17f83011cb238b47228d4b044e130c0a5803b1805010e002830306020444218823b00ba010c63381171cb238b4113814a822f0c046f480f1881e224c1138dca8087001408b83030222010c11d830108620bfc06380f102aa31b461c8c79045213941b983ee82ab10344498229042631da078c00500ba0c0c0888301190a195c0a540c786060c041178909112501761818111008608ec1808431003a017444980f1018e055420984111c490556181830116fa05a463740f1800a0c0403d80f102aa05b4206895100762e020b6c30318b9055600280f106060c04209841102da2fda03dc00506060bfc03d8155180605847224155800a0bfc180840f1c8605845ff407b86060c046448b8b193a0124647405d86060c0402e81550452089c03d8c89171623bc64e415586060c040aa822f2056195c0b4cc6d090a31da0aac303060238b47158e3f00922fa202ec30305fe0c040fb80c7044e01ec6448b8b193a01740ff40c786060c040638c7482930c0c0138473051a04960928148822f0014181802700860bfc01e81551a4e11ec6e840438096010c4aa81b702d1010e0218051850a1052021c04b00a202640d58175008607a40d784f70786045a0bac04b02ea0eec0d84175809601440d582ff070606c208bc2ff070613da088c009022e04444a4801c822300840ba800902220b84181846a82730c0c004813908d60482088c303004205d4004811082eb045c4aa801d009605d41818473004e00f4146812582fa0494453417d800a0bfc29880170da105d60a48026824b001418182ff098626da08bc1b7022e05a40e68601039203941164117836e0c0c0b48175022e01cc16584870511045e1818009038a071c235819f0272049408b4175804209b41808d2482d3009c0a4830305fe02ac01e81551ba231740be80171a4d0556146830308e60bfc23188a7025a14c20a4c30305fe0c0401e8dc11b7a315c6908dbf08c6005c4c4414590fe20dc0b4885082830014261404f9b0e013c6ca413d84b2095c0bd41378132002409b8f83010104de12f825d02f5048e0048122825b001450e4123859e0202081c3031ac903fe002858081a7001409e40cb800a1b6204fc0050e4d024e00284aa80eb2f1c00280ff00e900b6002802c80eb01d45ec4089800a259203ac04b176100364a88005801a01d4002812d0282034c6228d63003e0a646b28d6d011235842c58325012635bc6b38cb31abe1044231822b097a0f62044c08900220ab2006c089001a004404f400d80ea05046b0800d00ae3592006c075000a31140a082ff01a604b40d08d6f08260224110800d01962d1204fc21106ae0222026c1891ac50016002804d00ea034c0a0812d013e06ec6b2409f81120044091407580ea348403a8021013d001600d80d30206052400d812d026e05540a2838105fe00140d081810316358a081c01b025a04dc1bd8155020635920a4c089001a006c096813707022d12081c28b0836040a09bcf2502aa006c1f280050112015c0138d0b1aca00f4231800f07ad038e0f98080800b0524002807502810016044814901c6003c04980ab1ac206345d88175000a) (ReplayFast.packedGroup 6 0x19e00d8d5e80a3006c06c4041876e037402080e7026a0a2c03b845f076e0104073901d0516070409a8355040e01dc22a80cf00a20f942258eab01d2008407240518082039c7c3828b073e0e0c24c81c103ea0a9c20a4041808201440624041826a010404e83b7023e09ac15482890096019c1b489e901c61154090406780ce027409a804100124412033c09d076e04d4020811f05520a24025826b0242115404385d113d2038c1b4806701b60f3428481ae81c7018437a8d5f23563592062c3b701b9027602080c5055e0274099819f094e038a04ec041026a048400c84150ba60272074c06d02ed0376235901c818b006409a816701ba031477c8fa305ee0bc40d7812f051203a2062c1c102ce04d4020811f01de0aa4144828301b6031414540dd873e431c1db80dc81d30edc2358f6c81cf240c1e38f8681cb358c6af8c4501ce35ba06ed1bb02cd036e09a804100ce07cc7c340d985fe0dfc06340d18ed6342a023cd0b008e0c946b040478026011c05e8262819f04d402082c9046e096412a8166818f03fc5d84005800a053202dc00500b5015600280548187001409540bf800a049a05dc00502b101e60028078817300142ea40b7800a0e1205ac005173102ce00282b6815f001407440a7800a1392052c0051369028e0029096813300142624091800a28b2047c0051299022e00285de81030014280407b800a0fba037c005063901b6002872c80d700144984069800a241a032c0050e55018e002868080c300141b2405f800a171a02ec0051d39013e00286e4807302f40a0402f800a0bb2004c009069500ae002873080330f74004c06300de018401580390c0217ec00c80a3001200bc0cf804f01da0022027c13900b900be18184b3060203cc07d80f104b207b2004c02b00c217ec300806300de00e41818009005e0bc4144804f04660f5402ec30300be009a027c061005e03c400c84b303a6164a017c019014600ac03086010012067c0de813b221e02ec78181e500d5006601584af0032013c295806105fe12cc18083c900ca0174017834111ee07e422182570b25019601584af0032013c29584511de1013e01580610c02018c0378009039207a402780a300d2114417d406380722ec400c806280c300e41818301018e3114218823b051e224c0308d750456366a030c0051abe02d44f6405d898e00ba027c2d30392028c1a340198032013c0768060809f01740158039008e013c0378099004e144418182ff22fe17ec239828d12ce229c3d688df0a6226440758d0d007a0942027c0191e561a1a00cc05d004e013c015803900322554032405f88e6045a00cc05d004e013c015851100720c0c1808047003210c411d828f10ce01b4037809900bd01b61808303051e10c46228bb1027e2052032c30300ca17ec23940658606410c045406181ba45f406d405d809e017202fc303060210c414787a91126076404882c30386190202ec135060201740528f7080bb0c04004806701023e72027c38d00560c0c17f804f0746071402e81350362105402f838308d604dc39984990b31017601c802706063594002803d05fe118c6af81790916420a027c38d009e0724051805c809f001401c8303176200740db82ff06020b3c1658f65082a3114013863f009e005c0478d8480bb0c0482e80090392039403d8065067a3cca015c061007200ac0768c4500ba018e04c8fd880c300ac07c8d4c80bf002480d405d860200745d883ad039a017400b805f0206218c17181d11b2d017e1c983971b2d01760e68301075a2ec417f82ab0166218a015c30100ba02641d6803906062ec400e80a3014a033c03682ff008e006401583410972017c031836900c202e405d820707ca0e0c20184e10ab606f42b98575033e132c15d852d014e02bc87c81dd016e389c05f87d511da1ff40ab824f0c1a0a8436740bf86060a8c12287f90f6635940e78d3704ed02de3f68245119102be5d889e90185029e18083ad1762007417f884b215202ca02fc1a300be02e405d820707ca041a031c05d019e0c0404c802b075a00e41818bb1003a01b40048f8700d6009c031870f014e06a4239828d12ce229c46089911c4d029e17f810e80c70c0c17f80b70806018c785810e80c70c0c08c405d819e01b417f8301001200bc02e81990b22404a02ec06d019e00bc7e8805d00720c0c17f8009095e011c00c84c9014e019c03480af026a06ac28484030bde11cc03140a7805e01b40678fd103ca0172031c3030286259c46f88e30f9e3b7c3d6405d805e00e418182ff09660c04004804700321c6c05d870f017e017419e84c90aee029c031917508e6259c46f88e30f9e233c42887ad03c20ee406840a78606002402380af014e11cc4b388b711be238c3e788cf0f5a0ed40f380d184a610ec7ab405d82ba0172067c06d00720c0c25983010012128c1d3844f019e1124017871b0e1e02fc221833f004e11b42bb819902ba460c03480db22ea045a067c03906060bfc18084af01460264224833f0e3602ec8a780f681870aac6c680b30a3101b60688f4501a20c0c036812305ee00e42598301095e036412e8255005e191c88b859308920cfc622828f0e3602ec8a780c30236018428680ce81b33c5c068c06d0246034406c412380122522068c30305fe0984068856e81ef046c030850d019e)) (q (ReplayFast.packedGroup 6 0x2a340568b0680170004001800b001e000c0c3400f801a00040018021001e01a408280110302051c00980df081e25bc11382148027001c03980151ec9003e00080030015003600f80071ba2000c012400b80460032001c0010036002c0008021000637740208cc308ca000401080650eee3774294805e80070004010800b00d23afc01586b9002e000c0208027011e003c00c8bd9178e06cc5bd400f800200840078013160d003e0078013807a034a007c0650dea014c4fd803d131a00a2001c00f00160504020802700060162007c001008200ac013858900f636f2005c0071ba2001c00b802b00162bec00c80410a6d002e015868b0126044c00040098036000600480130016293c0298d69000235c4007802980d23afc24b823f01ae426423e848f076210d436986fd06f20032007c00f0027001c6b280130052357c659827900de35b40168b45006a10047928369008a022c04880a5040e0302016c009032e35a2014cd5f1966004c0bc81cb00d1004e6b8802700aa118c0048d691ac20214036400f808202f2005c0071ac9002600380291ad6004c008800b1ac2359404986f9033a0c245a28cb3068a00244f4800f0ab100a600380131aca002c6b080930df200a46b8802d068a02845a28cb306ea022a016c007002235945d880b7085e35ba014c007002600446b2800b1ac21184024815b007e2ec2009c007005a35940148b45002613844b0800b1ac204a46b884371ada018c1078d5e805b00a45a280471ace35ac270896109e500a60058d61012604345d8803b064e0a74572400b800e002c5a28d65025a03ca005c30500fa002a007c00f01b1005610e80e2802334940088b5100260142008cd63003600540088d3e802b005406e40118126007400c8adb002201040668ca4804b00145a940238036069200fc0070036359200ac0b91b9d001e00380ff003d001e012800700ea2e4400a804100e10056074802f005a007c012802b0d1601d45c88fd515360024592801501d9007e085801f005a00a402d802322420f94212801f009a00bc0748fd31bce083c04a4023804a00b40258022805f001c00f8de3004a001c5e880e9005a00ec00380c30aaa37140888e06805b007c6b180c7004b0384012802d005e2cfc00a8150805f03840128031005e0262018c01b092900be07083af030100b60038d2b01c2001c5ab8013006e0392012c0e1005a0c0c1bf8cb31abe092c6b6802501a2015a016c0071ad2358400a8b448047007c6f480231a4900960038d68802b0054005c3770195001e005810b000e157c00f8d631a4a373c00b8093004637a42aa80b309762d440708bca804701a435a805b003e08a4756802f015e163c6f380e715f1002e074800b01261bb4011823d178d008e00581650016009400380eb1b79002e01280070016008c22285510aaa37640438dda804701740a0400b804a001c016800b00a6061405d80430056027c11282ab0d161c7400b80a701122c540b784c1086a0754011402d8066002c6fd804f179d00960038d5f1ac2024c3768025005a35ac8c28bb0804b157c6b880690d6a06b404f871d01261b84015868b0c6a138428884db00622b9401280bf21a6359c2a8836905ad00c606d8038800f007c003801b1ac5001e00d80c70abe001c0188d71075e32cc233820500d5016601e8cc0807f0d145a2402d80b2002e1d7806101920c0c0058031007e009c033824b0059019e08880a90019018603080c9075e016c89083e5084a006c03c830307ba3f4c016c02d00cd01e60538cc280cf0084143806f16b5018602d912100c20fdc6b0406180b644841f2830300f200541ee8b44806701640648033002e017404c404f8732013a02ccfff1ad500ce0648061006601646b08ae5068a003c033405980c2032404b801b15ee060c02c8dd9041e027202cc0210306016c06a807f1bb500ce063805900c2031c04b801b0132086c0208032812f006c084406186763584030805b0192008400d82ab012e14c408080fc812f018400d80c9001200cc088805b0202376a030c0610032032400d84950169018619d8d6080bb00c404b405b80ba007c6b18d2500c23c3c0888de90aaa016c0144061803e02ac07780a30082163a02ec0e900ba018405e80cf1689018602e80f101b62b9202ec0ef00c2089c041802f0156384c062801b00ba024c0138dd904d602c420a8b5a80fb01f404d40f181de03a4078800f001a02f401e80f3808232ca078c227015e020a02bc0571ae103be62280ef00363162077c0e90282037c01e80dc81db0c0c00d837f01fe2f22073c30300160fe47c6811d1f29016e00f805b16a102d6046809880c3039c1258f8d008211540d28041003e0c0c1bf81150c2e02d437a806101da0dbc5e483931b9d03b600f8b5107262c92073c0e7004e02e407440eb802e00f404c40e9803e342c0418d2481cf092c691824b004e35846de8c59004203146ee40e5813235a2071c26b00b901ee113807b02d603d206ec041004d01fe11480f4804708a4011407d80fe006403e40db8032031a06cc0411515033e009800c816300dc058405380a6007c0ef40c584f2028a04ed0d9013d020e0418d20810f08a40174001800200840558d2080ef145c00640018082000403e8067817a0032028cf0f001900062c580510036057c03380011ac5) (ReplayFast.packedGroup 2 0x6004400080831a15000e00280030002342c00e82f5021a327c0118b3f06de0202002c0070002349a001c0030002348a001c0010036342a000c0090002000c046800b00ed00060068003000200840078005169a2d7c0a08069015e3afc10e82272132414c06f400f801a002c00180010042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30373 : (runProg 6 (evenMask 217) (s30373,get4 s30373 0) p30373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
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
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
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
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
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
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h73 h74 h79 h82 h83 h85 h89 h100 h101 h110 h111 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s30373 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4194 u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1278 u9 9) u57 57),(R Z6046 u82 82),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u74 Z2182 74),Z7154,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u127 Z3255 127),(R (R Z7677 u21 21) u85 85),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z347 u67 67) u79 79),Z4454,(R (R Z347 u67 67) u79 79),(R (R Z347 u67 67) u79 79)⟩,⟨(R Z1490 u21 21),(R Z6498 u89 89),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2361 48),Z7360,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3488⟩,⟨⟨Z620,Z4757,Z620,Z620⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6825 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2774,Z7479,Z2774,Z2774⟩,Z3697⟩,⟨⟨Z990,Z5143,Z990,Z990⟩,⟨Z1969,Z7059,Z1969,Z1969⟩,⟨Z3009,(R (R Z7586 u83 83) u89 89),Z3009,Z3009⟩,Z3876⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4254,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1368,(R (R Z6245 u21 21) u85 85),Z1368,Z1368⟩,⟨Z2229,(R (R Z7295 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3327,(R Z7695 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z389,Z4526,Z389,Z389⟩,⟨(R u32 Z1533 32),Z6739,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2471 48),(R (R Z7400 u82 82) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3530⟩,⟨⟨(R (R Z666 u73 73) u79 79),(R Z4904 u79 79),(R (R Z666 u73 73) u79 79),(R (R Z666 u73 73) u79 79)⟩,⟨(R u100 Z1845 100),Z6883,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u127 Z2822 127),(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z3762⟩,⟨⟨(R Z1041 u82 82),(R Z5213 u79 79),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2010,(R (R Z7084 u82 82) u89 89),Z2010,Z2010⟩,⟨Z3078,(R Z7616 u83 83),Z3078,Z3078⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4318,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1414 32),(R (R (R Z6354 u21 21) u82 82) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2269 112),(R Z7318 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3392,Z7737,Z3392,Z3392⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4632,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1575 32),(R Z6782 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z7423 u21 21) u85 85) u89 89),(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,Z3589⟩,⟨⟨Z736,Z4971,Z736,Z736⟩,⟨(R u100 Z1865 100),(R Z6949 u82 82),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2876,(R Z7526 u82 82),Z2876,Z2876⟩,Z3820⟩,⟨⟨(R Z1172 u21 21),(R Z5266 u79 79),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u112 Z2065 112),(R Z7104 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3126 u57 57) u63 63),(R (R (R Z7636 u21 21) u85 85) u89 89),(R (R Z3126 u57 57) u63 63),(R (R Z3126 u57 57) u63 63)⟩,Z4074⟩⟩,⟨⟨⟨Z288,Z4390,Z288,Z288⟩,⟨(R u96 Z1452 96),(R (R Z6457 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u37 Z2312 37),(R (R Z7338 u21 21) u85 85),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3443,Z7787,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z4698,(R (R (R Z564 u67 67) u73 73) u79 79),(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨(R u32 Z1634 32),(R Z6802 u82 82),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2734,(R Z7441 u89 89),Z2734,Z2734⟩,Z3639⟩,⟨⟨Z830,(R Z5071 u79 79),Z830,Z830⟩,⟨(R u37 (R Z1893 u33 33) 37),(R Z6982 u89 89),(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨Z2962,(R (R (R Z7568 u21 21) u83 83) u85 85),Z2962,Z2962⟩,Z3855⟩,⟨⟨(R u32 Z1216 32),Z5733,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2134 u73 73),(R Z7122 u89 89),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3167,(R (R Z7654 u21 21) u85 85),Z3167,Z3167⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4210 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1309,Z6074,Z1309,Z1309⟩,⟨Z2200,Z7160,Z2200,Z2200⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R Z7681 u21 21) u85 85),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨(R (R Z352 u67 67) u79 79),Z4478,(R (R Z352 u67 67) u79 79),(R (R Z352 u67 67) u79 79)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6717 u82 82),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2402 48),Z7368,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3495⟩,⟨⟨Z627,(R Z4768 u79 79),Z627,Z627⟩,⟨(R (R (R Z1733 u33 33) u36 36) u50 50),(R Z6829 u89 89),(R (R (R Z1733 u33 33) u36 36) u50 50),(R (R (R Z1733 u33 33) u36 36) u50 50)⟩,⟨(R Z2781 u114 114),Z7487,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3704⟩,⟨⟨Z998,Z5157,Z998,Z998⟩,⟨(R (R Z1975 u101 101) u110 110),Z7065,(R (R Z1975 u101 101) u110 110),(R (R Z1975 u101 101) u110 110)⟩,⟨(R u127 Z3026 127),(R Z7591 u83 83),(R u127 Z3026 127),(R u127 Z3026 127)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z4266,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨Z1375,Z6278,Z1375,Z1375⟩,⟨(R Z2236 u111 111),Z7301,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3337,(R Z7702 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z400,Z4538,Z400,Z400⟩,⟨(R u96 Z1547 96),Z6746,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R Z7405 u82 82),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128)⟩,Z3536⟩,⟨⟨Z671,Z4912,Z671,Z671⟩,⟨(R u100 Z1850 100),Z6895,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u127 Z2833 127),(R (R (R Z7506 u21 21) u82 82) u85 85),(R u127 Z2833 127),(R u127 Z2833 127)⟩,Z3767⟩,⟨⟨Z1137,(R Z5236 u79 79),Z1137,Z1137⟩,⟨(R (R Z2025 u101 101) u111 111),(R Z7091 u82 82),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨Z3086,(R Z7620 u83 83),Z3086,Z3086⟩,Z4028⟩⟩,⟨⟨⟨Z257,Z4338,Z257,Z257⟩,⟨(R u32 Z1424 32),(R Z6399 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 (R u100 Z2279 100) 112),(R Z7323 u83 83),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨Z3397,Z7755,Z3397,Z3397⟩⟩,⟨⟨Z522,Z4644,Z522,Z522⟩,⟨(R u96 Z1599 96),Z6787,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u100 Z2674 100),(R (R Z7428 u21 21) u85 85),(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3613⟩,⟨⟨Z740,(R Z5057 u79 79),Z740,Z740⟩,⟨(R u100 Z1869 100),(R Z6966 u83 83),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2891 u128 128),(R Z7538 u82 82),(R Z2891 u128 128),(R Z2891 u128 128)⟩,Z3825⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z5298 u79 79),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 (R u100 Z2073 100) 112),(R (R Z7108 u21 21) u85 85),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨(R u127 Z3132 127),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u127 Z3132 127),(R u127 Z3132 127)⟩,Z4094⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4402,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1463,(R (R Z6469 u21 21) u85 85),Z1463,Z1463⟩,⟨Z2340,(R (R Z7342 u21 21) u85 85),Z2340,Z2340⟩,⟨Z3451,Z7836,Z3451,Z3451⟩⟩,⟨⟨Z590,Z4714,Z590,Z590⟩,⟨(R u96 Z1643 96),(R Z6808 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2744,Z7450,Z2744,Z2744⟩,Z3645⟩,⟨⟨Z894,Z5094,Z894,Z894⟩,⟨Z1924,Z7003,Z1924,Z1924⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7573 u21 21) u83 83) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3860⟩,⟨⟨(R u96 Z1229 96),Z5745,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2139,(R Z7126 u89 89),Z2139,Z2139⟩,⟨Z3181,(R (R Z7658 u21 21) u85 85),Z3181,Z3181⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4226 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1325,(R (R Z6122 u21 21) u85 85),Z1325,Z1325⟩,⟨Z2205,Z7165,Z2205,Z2205⟩,⟨Z3317,(R (R Z7685 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z374,Z4490,Z374,Z374⟩,⟨Z1519,Z6726,Z1519,Z1519⟩,⟨(R u48 Z2408 48),Z7386,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3501⟩,⟨⟨Z634,(R Z4775 u79 79),Z634,Z634⟩,⟨(R u100 Z1749 100),Z6847,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2787,(R (R Z7492 u82 82) u83 83),Z2787,Z2787⟩,Z3716⟩,⟨⟨Z1015,Z5178,Z1015,Z1015⟩,⟨(R u37 Z1989 37),(R (R Z7070 u21 21) u85 85),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R u127 Z3044 127),(R Z7595 u83 83),(R u127 Z3044 127),(R u127 Z3044 127)⟩,Z3980⟩⟩,⟨⟨⟨Z194,Z4286,Z194,Z194⟩,⟨Z1383,(R (R Z6302 u21 21) u85 85),Z1383,Z1383⟩,⟨(R Z2241 u111 111),Z7306,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3355,(R Z7721 u89 89),Z3355,Z3355⟩⟩,⟨⟨(R u74 Z497 74),Z4594,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1557 96),Z6770,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u113 Z2517 113),(R Z7410 u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3555⟩,⟨⟨Z695,(R Z4924 u79 79),Z695,Z695⟩,⟨(R u100 Z1854 100),(R (R Z6920 u21 21) u85 85),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2853,(R (R (R Z7510 u21 21) u82 82) u85 85),Z2853,Z2853⟩,Z3774⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z5253 u79 79),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u48 Z2032 48),(R (R (R Z7095 u21 21) u83 83) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3093,(R Z7626 u83 83),Z3093,Z3093⟩,Z4038⟩⟩,⟨⟨⟨Z267,Z4352,Z267,Z267⟩,⟨(R u32 Z1431 32),(R Z6425 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 (R u100 Z2286 100) 112),(R Z7328 u83 83),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨Z3427,Z7762,Z3427,Z3427⟩⟩,⟨⟨(R Z535 u9 9),Z4662,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6792,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u49 Z2686 49),(R (R Z7432 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3617⟩,⟨⟨Z777,(R Z5062 u79 79),Z777,Z777⟩,⟨(R u37 Z1875 37),(R (R Z6973 u21 21) u85 85),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u113 Z2927 113),(R Z7555 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3831⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5368,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2084,(R (R Z7113 u21 21) u85 85),Z2084,Z2084⟩,⟨Z3141,(R (R Z7645 u21 21) u85 85),Z3141,Z3141⟩,Z4106⟩⟩,⟨⟨⟨Z302,Z4422,Z302,Z302⟩,⟨Z1476,(R (R Z6474 u21 21) u85 85),Z1476,Z1476⟩,⟨(R (R (R Z2345 u101 101) u110 110) u111 111),(R Z7349 u89 89),(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R (R Z2345 u101 101) u110 110) u111 111)⟩,⟨Z3456,Z7845,Z3456,Z3456⟩⟩,⟨⟨(R u74 Z595 74),(R Z4734 u79 79),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1648 96),(R Z6816 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2754,Z7460,Z2754,Z2754⟩,Z3661⟩,⟨⟨(R Z907 u50 50),Z5104,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u37 Z1932 37),Z7023,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨Z2985,(R (R (R Z7577 u21 21) u83 83) u85 85),Z2985,Z2985⟩,Z3864⟩,⟨⟨(R u96 Z1238 96),Z5951,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2164,Z7132,Z2164,Z2164⟩,⟨Z3191,(R (R Z7669 u21 21) u85 85),Z3191,Z3191⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z4236 u79 79),Z141,Z141⟩,⟨(R u74 Z1352 74),Z6158,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2217,Z7171,Z2217,Z2217⟩,⟨Z3322,(R Z7690 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z380,Z4502,Z380,Z380⟩,⟨(R u32 Z1523 32),(R Z6735 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2461 48),Z7395,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3509⟩,⟨⟨(R Z644 u9 9),Z4807,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51),Z6871,(R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51),(R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51)⟩,⟨(R Z2810 u51 51),(R (R Z7497 u82 82) u83 83),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3758⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z5193 u79 79),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1996,Z7078,Z1996,Z1996⟩,⟨Z3055,(R Z7602 u83 83),Z3055,Z3055⟩,Z3994⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4298,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1408 u83 83) u89 89),Z6333,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2249 48),(R Z7311 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3375,(R Z7729 u89 89),Z3375,Z3375⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4606,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1561 96),Z6777,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2628,(R Z7416 u83 83),Z2628,Z2628⟩,Z3561⟩,⟨⟨Z705,(R Z4935 u79 79),Z705,Z705⟩,⟨(R u100 Z1859 100),Z6941,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2867,(R (R Z7518 u82 82) u89 89),Z2867,Z2867⟩,Z3800⟩,⟨⟨Z1155,(R Z5262 u79 79),Z1155,Z1155⟩,⟨(R u48 Z2050 48),(R Z7100 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3103 u128 128),(R Z7631 u83 83),(R Z3103 u128 128),(R Z3103 u128 128)⟩,Z4058⟩⟩,⟨⟨⟨Z281,Z4370,Z281,Z281⟩,⟨(R u96 Z1445 96),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u37 Z2304 37),(R (R Z7333 u21 21) u85 85),(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨Z3433,Z7780,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z4682,(R (R (R Z559 u67 67) u73 73) u79 79),(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R u32 Z1629 32),(R Z6796 u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 (R u37 Z2698 37) 49),(R Z7437 u89 89),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,Z3632⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5067 u79 79),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u37 Z1885 37),(R (R Z6978 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2942 u89 89),(R Z7562 u82 82),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3848⟩,⟨⟨(R u32 Z1209 32),Z5603,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7117 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3158,(R (R Z7649 u21 21) u85 85),Z3158,Z3158⟩,(R Z4124 u79 79)⟩⟩,⟨⟨⟨Z320,Z4442,Z320,Z320⟩,⟨Z1485,(R (R Z6483 u21 21) u85 85),Z1485,Z1485⟩,⟨(R u48 Z2351 48),Z7353,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3463⟩,⟨⟨(R u74 Z606 74),Z4742,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1653 96),(R (R Z6820 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2764,Z7473,Z2764,Z2764⟩,Z3668⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5139,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1950,(R Z7055 u83 83),Z1950,Z1950⟩,⟨(R Z2994 u114 114),(R (R Z7582 u83 83) u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3870⟩,⟨⟨(R u96 Z1245 96),(R (R Z5982 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2172 74),Z7139,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7673 u21 21) u85 85),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩,Z4180⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4198 u79 79),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1279 u9 9) u57 57),(R (R Z6053 u21 21) u85 85),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R Z2183 u110 110),Z7156,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R Z7678 u21 21) u85 85),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩,⟨⟨(R (R Z348 u67 67) u79 79),Z4458,(R (R Z348 u67 67) u79 79),(R (R Z348 u67 67) u79 79)⟩,⟨Z1502,Z6542,Z1502,Z1502⟩,⟨(R u48 Z2362 48),Z7361,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3489⟩,⟨⟨Z621,Z4760,Z621,Z621⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6826 u21 21) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2775,Z7480,Z2775,Z2775⟩,Z3699⟩,⟨⟨Z992,Z5144,Z992,Z992⟩,⟨(R (R Z1971 u101 101) u110 110),Z7062,(R (R Z1971 u101 101) u110 110),(R (R Z1971 u101 101) u110 110)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R Z7587 u83 83) u89 89),(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z3021 u51 51) u57 57) u63 63)⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z4258,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z1369,(R (R Z6246 u21 21) u85 85),Z1369,Z1369⟩,⟨Z2230,(R Z7296 u89 89),Z2230,Z2230⟩,⟨Z3328,(R Z7696 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z391,Z4530,Z391,Z391⟩,⟨(R u32 Z1534 32),Z6742,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2481 112),(R Z7401 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3531⟩,⟨⟨(R (R Z667 u73 73) u79 79),Z4905,(R (R Z667 u73 73) u79 79),(R (R Z667 u73 73) u79 79)⟩,⟨(R u100 Z1846 100),(R Z6888 u83 83),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2823,(R (R (R Z7502 u21 21) u82 82) u85 85),Z2823,Z2823⟩,Z3763⟩,⟨⟨Z1095,(R Z5217 u79 79),Z1095,Z1095⟩,⟨Z2013,(R Z7085 u82 82),Z2013,Z2013⟩,⟨Z3080,(R Z7617 u83 83),Z3080,Z3080⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4322,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1418 32),(R (R (R Z6355 u21 21) u82 82) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 (R u100 Z2273 100) 112),(R Z7319 u82 82),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3393,Z7739,Z3393,Z3393⟩⟩,⟨⟨Z512,Z4634,Z512,Z512⟩,⟨(R u32 Z1577 32),Z6783,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u100 Z2671 100),(R (R Z7424 u21 21) u85 85),(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3591⟩,⟨⟨Z737,Z4996,Z737,Z737⟩,⟨(R u100 Z1866 100),(R Z6954 u82 82),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2878,(R Z7529 u82 82),Z2878,Z2878⟩,Z3821⟩,⟨⟨Z1173,(R Z5280 u79 79),Z1173,Z1173⟩,⟨(R u112 (R u100 Z2067 100) 112),(R Z7105 u83 83),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨(R (R Z3128 u57 57) u63 63),(R (R (R Z7637 u21 21) u85 85) u89 89),(R (R Z3128 u57 57) u63 63),(R (R Z3128 u57 57) u63 63)⟩,Z4078⟩⟩,⟨⟨⟨Z293,Z4392,Z293,Z293⟩,⟨(R u96 Z1456 96),(R (R Z6459 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u37 Z2313 37),(R (R Z7339 u21 21) u85 85),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3445,Z7794,Z3445,Z3445⟩⟩,⟨⟨Z565,Z4700,Z565,Z565⟩,⟨(R u32 Z1636 32),(R Z6805 u82 82),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2736,(R Z7442 u89 89),Z2736,Z2736⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5077,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u37 (R Z1894 u33 33) 37),(R Z6987 u89 89),(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨Z2965,(R (R (R Z7569 u21 21) u83 83) u85 85),Z2965,Z2965⟩,Z3856⟩,⟨⟨(R u32 Z1218 32),Z5738,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2135 u73 73),(R Z7123 u89 89),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3176,(R (R Z7655 u21 21) u85 85),Z3176,Z3176⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R Z4212 u79 79),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1311,Z6090,Z1311,Z1311⟩,⟨Z2202,Z7161,Z2202,Z2202⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7682 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z353,Z4482,Z353,Z353⟩,⟨(R Z1516 u85 85),(R Z6718 u83 83),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2403 48),Z7369,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3496⟩,⟨⟨Z628,(R Z4769 u79 79),Z628,Z628⟩,⟨(R (R (R Z1735 u33 33) u36 36) u50 50),(R Z6833 u89 89),(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R (R Z1735 u33 33) u36 36) u50 50)⟩,⟨(R Z2782 u114 114),(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3706⟩,⟨⟨Z999,Z5160,Z999,Z999⟩,⟨(R Z1976 u110 110),Z7066,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3029,(R Z7592 u83 83),Z3029,Z3029⟩,Z3974⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4270,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1376,Z6282,Z1376,Z1376⟩,⟨(R Z2237 u111 111),Z7303,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3339,(R Z7703 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z401,Z4542,Z401,Z401⟩,⟨(R u96 Z1548 96),(R Z6765 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z7406 u82 82),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3540⟩,⟨⟨Z679,Z4916,Z679,Z679⟩,⟨(R u100 Z1851 100),Z6896,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2836 u115 115),(R (R (R Z7507 u21 21) u82 82) u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3769⟩,⟨⟨Z1141,(R Z5242 u79 79),Z1141,Z1141⟩,⟨(R (R Z2027 u101 101) u111 111),(R Z7092 u82 82),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨Z3087,(R Z7621 u83 83),Z3087,Z3087⟩,Z4030⟩⟩,⟨⟨⟨Z261,Z4340,Z261,Z261⟩,⟨(R u32 Z1425 32),(R (R (R Z6401 u21 21) u83 83) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2280 112),(R Z7325 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3399,Z7757,Z3399,Z3399⟩⟩,⟨⟨Z531,Z4650,Z531,Z531⟩,⟨(R u96 Z1600 96),Z6788,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7429 u21 21) u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3614⟩,⟨⟨Z747,(R Z5058 u79 79),Z747,Z747⟩,⟨(R u100 Z1870 100),(R Z6968 u83 83),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R Z2892 u128 128),(R Z7550 u82 82),(R Z2892 u128 128),(R Z2892 u128 128)⟩,Z3827⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z5303 u79 79),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 (R u100 Z2074 100) 112),(R (R Z7109 u21 21) u85 85),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨(R u127 Z3133 127),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u127 Z3133 127),(R u127 Z3133 127)⟩,Z4098⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4406,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1466,(R (R Z6470 u21 21) u85 85),Z1466,Z1466⟩,⟨(R (R (R Z2342 u101 101) u110 110) u111 111),(R Z7343 u89 89),(R (R (R Z2342 u101 101) u110 110) u111 111),(R (R (R Z2342 u101 101) u110 110) u111 111)⟩,⟨Z3452,Z7837,Z3452,Z3452⟩⟩,⟨⟨(R Z591 u10 10),Z4722,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1644 96),(R Z6812 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2748,Z7452,Z2748,Z2748⟩,Z3647⟩,⟨⟨Z897,Z5097,Z897,Z897⟩,⟨(R u37 Z1925 37),Z7004,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2978,(R (R (R Z7574 u21 21) u83 83) u85 85),Z2978,Z2978⟩,Z3861⟩,⟨⟨(R u96 Z1232 96),Z5879,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2141,(R Z7127 u89 89),Z2141,Z2141⟩,⟨Z3182,(R (R Z7659 u21 21) u85 85),Z3182,Z3182⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4230 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1330 u10 10),(R (R Z6123 u21 21) u85 85),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2209,Z7167,Z2209,Z2209⟩,⟨Z3318,(R (R Z7686 u21 21) u85 85),Z3318,Z3318⟩⟩,⟨⟨Z377,Z4492,Z377,Z377⟩,⟨(R u32 Z1520 32),Z6729,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2410 48),Z7387,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3503⟩,⟨⟨Z638,(R Z4779 u79 79),Z638,Z638⟩,⟨(R (R Z1763 u66 66) u114 114),Z6853,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2791,(R (R Z7494 u82 82) u83 83),Z2791,Z2791⟩,Z3719⟩,⟨⟨Z1034,Z5183,Z1034,Z1034⟩,⟨(R u37 Z1990 37),Z7073,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R Z3049 u115 115),(R Z7596 u83 83),(R Z3049 u115 115),(R Z3049 u115 115)⟩,(R Z3982 u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4290,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1396,(R (R Z6303 u21 21) u85 85),Z1396,Z1396⟩,⟨Z2242,(R (R Z7307 u82 82) u83 83),Z2242,Z2242⟩,⟨Z3357,(R Z7722 u89 89),Z3357,Z3357⟩⟩,⟨⟨(R u74 Z498 74),Z4598,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1558 96),Z6772,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2518 113),(R (R (R Z7411 u21 21) u83 83) u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3557⟩,⟨⟨(R Z697 u10 10),(R Z4926 u79 79),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u100 Z1856 100),(R Z6933 u83 83),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2864,(R (R (R Z7511 u21 21) u82 82) u85 85),Z2864,Z2864⟩,Z3793⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z5259 u79 79),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u48 Z2039 48),(R (R Z7096 u83 83) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3094,(R Z7627 u83 83),Z3094,Z3094⟩,Z4052⟩⟩,⟨⟨⟨Z269,Z4354,Z269,Z269⟩,⟨(R u32 Z1432 32),(R Z6426 u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2287 112),(R Z7330 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3428,Z7763,Z3428,Z3428⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4666,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u127 (R u96 Z1607 96) 127),(R (R Z6793 u82 82) u83 83),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u49 (R u37 Z2687 37) 49),(R (R Z7433 u21 21) u85 85),(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩,Z3618⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5064 u79 79),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u37 Z1879 37),(R (R Z6975 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u113 Z2930 113),(R Z7556 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3832⟩,⟨⟨Z1201,Z5459,Z1201,Z1201⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7114 u21 21) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u127 Z3147 127),(R (R Z7646 u21 21) u85 85),(R u127 Z3147 127),(R u127 Z3147 127)⟩,Z4110⟩⟩,⟨⟨⟨Z308,Z4426,Z308,Z308⟩,⟨Z1478,(R (R Z6477 u21 21) u85 85),Z1478,Z1478⟩,⟨(R (R Z2347 u101 101) u111 111),(R Z7350 u89 89),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨Z3458,Z7847,Z3458,Z3458⟩⟩,⟨⟨Z599,Z4735,Z599,Z599⟩,⟨(R u96 Z1649 96),(R Z6817 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2757 u50 50),Z7468,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3663⟩,⟨⟨(R Z908 u50 50),Z5110,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u37 Z1933 37),Z7028,(R u37 Z1933 37),(R u37 Z1933 37)⟩,⟨Z2988,(R (R Z7578 u83 83) u89 89),Z2988,Z2988⟩,Z3866⟩,⟨⟨(R u96 Z1241 96),(R Z5973 u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2166 74),Z7133,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7670 u21 21) u85 85),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨Z152,(R Z4238 u79 79),Z152,Z152⟩,⟨(R (R Z1355 u82 82) u89 89),Z6159,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2219,Z7172,Z2219,Z2219⟩,⟨Z3323,(R Z7691 u89 89),Z3323,Z3323⟩⟩,⟨⟨Z383,Z4506,Z383,Z383⟩,⟨(R u32 Z1530 32),(R (R Z6736 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2462 48),Z7396,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3510⟩,⟨⟨Z652,Z4854,Z652,Z652⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6872,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2813 u51 51) u63 63),(R (R Z7498 u82 82) u83 83),(R (R Z2813 u51 51) u63 63),(R (R Z2813 u51 51) u63 63)⟩,Z3759⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R Z5197 u79 79),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1997,Z7081,Z1997,Z1997⟩,⟨Z3056,(R Z7603 u83 83),Z3056,Z3056⟩,Z3998⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4302,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z6349 u82 82) u83 83),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2254 48),(R Z7313 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3378,(R Z7730 u89 89),Z3378,Z3378⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4610,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1572,Z6778,Z1572,Z1572⟩,⟨Z2646,(R Z7417 u83 83),Z2646,Z2646⟩,Z3564⟩,⟨⟨(R u74 Z714 74),Z4937,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u100 Z1860 100),Z6943,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2869,(R (R Z7520 u82 82) u89 89),Z2869,Z2869⟩,Z3810⟩,⟨⟨Z1165,(R Z5263 u79 79),Z1165,Z1165⟩,⟨(R u112 Z2058 112),(R Z7101 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3104 u128 128),(R Z7632 u83 83),(R Z3104 u128 128),(R Z3104 u128 128)⟩,Z4062⟩⟩,⟨⟨⟨Z282,Z4374,Z282,Z282⟩,⟨(R u96 Z1446 96),(R (R (R Z6451 u21 21) u85 85) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2305,(R (R Z7334 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3434,Z7782,Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z4686,(R (R (R Z560 u67 67) u73 73) u79 79),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R u32 Z1631 32),(R Z6797 u82 82),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u113 Z2708 113),(R Z7438 u89 89),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3633⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5068 u79 79),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u37 Z1886 37),(R (R Z6979 u21 21) u85 85),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2946,(R Z7565 u82 82),Z2946,Z2946⟩,Z3849⟩,⟨⟨(R u32 Z1210 32),Z5658,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2110,(R Z7118 u89 89),Z2110,Z2110⟩,⟨Z3163,(R (R Z7650 u21 21) u85 85),Z3163,Z3163⟩,Z4126⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4446,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R Z1487 u21 21),(R (R Z6485 u21 21) u85 85),(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2352 48),Z7355,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3464⟩,⟨⟨Z611,Z4743,Z611,Z611⟩,⟨(R u96 Z1655 96),(R (R Z6822 u21 21) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2768,Z7474,Z2768,Z2768⟩,Z3670⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5140,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1962,(R (R Z7056 u21 21) u85 85),Z1962,Z1962⟩,⟨(R Z2996 u114 114),(R (R Z7583 u83 83) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3872⟩,⟨⟨(R u96 Z1247 96),(R (R Z5983 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2176,Z7140,Z2176,Z2176⟩,⟨(R u127 Z3248 127),(R (R Z7674 u21 21) u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R Z4202 u79 79),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R (R Z1280 u9 9) u57 57),(R (R Z6054 u21 21) u85 85),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2189,Z7158,Z2189,Z2189⟩,⟨(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R Z7679 u21 21) u85 85),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩,⟨⟨(R Z349 u67 67),Z4462,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1508,Z6574,Z1508,Z1508⟩,⟨(R u48 Z2363 48),Z7363,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3491⟩,⟨⟨Z622,Z4762,Z622,Z622⟩,⟨Z1712,(R (R Z6827 u21 21) u85 85),Z1712,Z1712⟩,⟨Z2776,Z7482,Z2776,Z2776⟩,Z3701⟩,⟨⟨Z993,Z5145,Z993,Z993⟩,⟨(R (R Z1972 u101 101) u110 110),Z7063,(R (R Z1972 u101 101) u110 110),(R (R Z1972 u101 101) u110 110)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7588 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z4260,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z1371,Z6270,Z1371,Z1371⟩,⟨Z2231,Z7297,Z2231,Z2231⟩,⟨Z3333,(R Z7698 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z392,Z4534,Z392,Z392⟩,⟨(R u32 Z1535 32),Z6743,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2483 112),(R Z7402 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3533⟩,⟨⟨(R Z669 u73 73),Z4906,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u100 Z1847 100),(R (R Z6889 u21 21) u85 85),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2827 127),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u127 Z2827 127),(R u127 Z2827 127)⟩,Z3764⟩,⟨⟨Z1114,(R Z5224 u79 79),Z1114,Z1114⟩,⟨Z2022,(R Z7089 u82 82),Z2022,Z2022⟩,⟨Z3081,(R Z7618 u83 83),Z3081,Z3081⟩,Z4022⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4334,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R u32 Z1419 32),(R Z6378 u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),(R (R (R Z7320 u21 21) u83 83) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3394,Z7752,Z3394,Z3394⟩⟩,⟨⟨Z518,Z4638,Z518,Z518⟩,⟨(R u32 Z1578 32),Z6784,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2672,(R (R Z7425 u21 21) u85 85),Z2672,Z2672⟩,Z3594⟩,⟨⟨Z738,Z4999,Z738,Z738⟩,⟨(R u100 Z1867 100),(R (R (R Z6959 u21 21) u83 83) u85 85),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2879,(R Z7530 u82 82),Z2879,Z2879⟩,Z3823⟩,⟨⟨Z1184,(R Z5287 u79 79),Z1184,Z1184⟩,⟨(R u112 Z2070 112),(R Z7106 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3130 u57 57),(R (R (R Z7638 u21 21) u85 85) u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4080⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4398,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1457 96),(R (R Z6465 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2314,(R (R Z7340 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3446,Z7795,Z3446,Z3446⟩⟩,⟨⟨(R Z586 u10 10),Z4702,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1640 32),(R (R (R Z6806 u21 21) u83 83) u85 85),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2742,(R Z7443 u89 89),Z2742,Z2742⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5083,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u37 (R Z1896 u33 33) 37),Z6996,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z7571 u21 21) u83 83) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3858⟩,⟨⟨(R u32 Z1219 32),Z5743,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2136,(R Z7124 u89 89),Z2136,Z2136⟩,⟨Z3179,(R (R Z7656 u21 21) u85 85),Z3179,Z3179⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4218 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1312,(R Z6115 u82 82),Z1312,Z1312⟩,⟨Z2203,Z7162,Z2203,Z2203⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7683 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z354,Z4484,Z354,Z354⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z6719 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2405 48),Z7377,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3498⟩,⟨⟨Z632,(R Z4772 u79 79),Z632,Z632⟩,⟨(R (R (R Z1736 u33 33) u36 36) u50 50),(R Z6837 u89 89),(R (R (R Z1736 u33 33) u36 36) u50 50),(R (R (R Z1736 u33 33) u36 36) u50 50)⟩,⟨(R Z2783 u114 114),(R (R (R Z7490 u82 82) u83 83) u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3708⟩,⟨⟨Z1005,Z5167,Z1005,Z1005⟩,⟨Z1977,Z7067,Z1977,Z1977⟩,⟨(R u127 Z3031 127),(R Z7593 u83 83),(R u127 Z3031 127),(R u127 Z3031 127)⟩,Z3976⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4278,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1378,Z6290,Z1378,Z1378⟩,⟨(R Z2238 u111 111),Z7304,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3351,(R Z7716 u89 89),Z3351,Z3351⟩⟩,⟨⟨Z403,Z4546,Z403,Z403⟩,⟨(R u96 Z1549 96),(R Z6766 u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u113 Z2515 113),(R Z7407 u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3542⟩,⟨⟨Z680,(R Z4921 u79 79),Z680,Z680⟩,⟨(R u100 Z1852 100),Z6899,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2840,(R (R (R Z7508 u21 21) u82 82) u85 85),Z2840,Z2840⟩,Z3771⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z5247 u79 79),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R Z2029 u101 101) u111 111),(R Z7093 u82 82),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨Z3088,(R Z7624 u83 83),Z3088,Z3088⟩,Z4032⟩⟩,⟨⟨⟨Z262,Z4342,Z262,Z262⟩,⟨(R u32 Z1426 32),(R (R (R Z6402 u21 21) u83 83) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2281 112),(R Z7326 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3422,Z7760,Z3422,Z3422⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4654,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6789,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨Z2681,(R (R Z7430 u21 21) u85 85),Z2681,Z2681⟩,Z3615⟩,⟨⟨Z748,(R Z5059 u79 79),Z748,Z748⟩,⟨(R u37 Z1873 37),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u113 Z2921 113),(R Z7551 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3829⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z5304 u79 79),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 Z2076 112),(R (R Z7111 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u127 Z3134 127),(R (R (R Z7642 u21 21) u85 85) u89 89),(R u127 Z3134 127),(R u127 Z3134 127)⟩,Z4102⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4410,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1472,(R (R Z6471 u21 21) u85 85),Z1472,Z1472⟩,⟨(R (R (R Z2343 u101 101) u110 110) u111 111),(R Z7344 u89 89),(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R (R Z2343 u101 101) u110 110) u111 111)⟩,⟨Z3454,Z7841,Z3454,Z3454⟩⟩,⟨⟨(R u74 Z593 74),Z4724,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1645 96),(R Z6814 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2749,Z7455,Z2749,Z2749⟩,Z3649⟩,⟨⟨(R Z905 u50 50),Z5100,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u37 Z1930 37),Z7006,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2979,(R (R (R Z7575 u21 21) u83 83) u85 85),Z2979,Z2979⟩,Z3862⟩,⟨⟨(R u96 Z1235 96),Z5883,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2144,Z7128,Z2144,Z2144⟩,⟨Z3184,(R (R Z7667 u21 21) u85 85),Z3184,Z3184⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4232 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1333 u10 10),(R Z6127 u89 89),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2212,Z7169,Z2212,Z2212⟩,⟨Z3319,(R (R Z7687 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z378,Z4494,Z378,Z378⟩,⟨(R u32 Z1521 32),Z6732,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2456 48),Z7391,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3505⟩,⟨⟨(R Z640 u9 9),Z4796,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1765,Z6866,Z1765,Z1765⟩,⟨Z2797,(R (R Z7495 u82 82) u83 83),Z2797,Z2797⟩,Z3724⟩,⟨⟨Z1035,Z5184,Z1035,Z1035⟩,⟨(R u37 Z1992 37),Z7076,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z3052,(R Z7598 u83 83),Z3052,Z3052⟩,Z3986⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4294,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1405,(R Z6305 u89 89),Z1405,Z1405⟩,⟨(R u48 Z2243 48),(R (R (R Z7308 u21 21) u82 82) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3359,(R Z7725 u89 89),Z3359,Z3359⟩⟩,⟨⟨(R u74 Z501 74),Z4602,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1559 96),Z6773,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u113 Z2519 113),(R (R Z7412 u83 83) u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3559⟩,⟨⟨(R u74 Z702 74),(R Z4929 u79 79),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u100 Z1857 100),(R (R Z6934 u21 21) u85 85),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2865,(R (R Z7512 u82 82) u89 89),Z2865,Z2865⟩,Z3794⟩,⟨⟨(R Z1147 u82 82),(R Z5260 u79 79),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u48 Z2044 48),(R Z7097 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3099 u128 128),(R Z7628 u83 83),(R Z3099 u128 128),(R Z3099 u128 128)⟩,(R Z4054 u79 79)⟩⟩,⟨⟨⟨Z272,Z4358,Z272,Z272⟩,⟨(R u96 Z1440 96),(R Z6446 u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2295,(R Z7331 u83 83),Z2295,Z2295⟩,⟨Z3430,Z7766,Z3430,Z3430⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4674,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1627 32),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u49 Z2692 49),(R Z7434 u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3619⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5065 u79 79),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u37 Z1880 37),(R (R Z6976 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u113 Z2933 113),(R Z7559 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3842⟩,⟨⟨(R u32 Z1203 32),Z5473,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7115 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3151,(R (R Z7647 u21 21) u85 85),Z3151,Z3151⟩,Z4116⟩⟩,⟨⟨⟨Z309,Z4434,Z309,Z309⟩,⟨Z1479,(R (R Z6478 u21 21) u85 85),Z1479,Z1479⟩,⟨(R u48 Z2349 48),(R Z7351 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3460,Z7848,Z3460,Z3460⟩⟩,⟨⟨Z600,Z4736,Z600,Z600⟩,⟨(R u96 Z1650 96),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2759 u50 50),Z7469,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3665⟩,⟨⟨Z941,Z5127,Z941,Z941⟩,⟨(R u37 Z1934 37),Z7053,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2991,(R (R Z7579 u83 83) u89 89),Z2991,Z2991⟩,Z3868⟩,⟨⟨(R u96 Z1242 96),(R Z5977 u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2170,Z7135,Z2170,Z2170⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7671 u21 21) u85 85),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨Z153,(R Z4242 u79 79),Z153,Z153⟩,⟨Z1360,Z6162,Z1360,Z1360⟩,⟨Z2224,(R Z7293 u82 82),Z2224,Z2224⟩,⟨Z3325,(R Z7692 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z385,Z4518,Z385,Z385⟩,⟨(R u32 Z1531 32),(R Z6737 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2466 48),Z7397,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3515⟩,⟨⟨Z653,Z4868,Z653,Z653⟩,⟨(R u100 Z1796 100),Z6877,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2815 127),(R (R Z7499 u82 82) u83 83),(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z3760⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R Z5203 u79 79),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z2002,(R (R Z7082 u82 82) u83 83),Z2002,Z2002⟩,⟨Z3075,(R Z7604 u83 83),Z3075,Z3075⟩,Z4002⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4306,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z6350 u82 82) u83 83),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2255 48),(R Z7314 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3384,(R Z7731 u89 89),Z3384,Z3384⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4614,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1573 32),(R Z6779 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7421 u83 83),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3566⟩,⟨⟨(R Z721 u110 110),Z4938,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u100 Z1863 100),(R (R Z6946 u82 82) u83 83),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2870,(R (R Z7521 u82 82) u89 89),Z2870,Z2870⟩,Z3813⟩,⟨⟨Z1166,(R Z5264 u79 79),Z1166,Z1166⟩,⟨(R u112 (R u100 Z2061 100) 112),(R Z7102 u83 83),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3105,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3105,Z3105⟩,Z4066⟩⟩,⟨⟨⟨Z283,Z4378,Z283,Z283⟩,⟨(R u96 Z1450 96),(R (R Z6453 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u37 Z2310 37),(R (R Z7336 u21 21) u85 85),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3437,Z7784,Z3437,Z3437⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4694,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1632 32),(R Z6799 u82 82),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2712 113),(R Z7439 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3635⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5069 u79 79),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u37 Z1887 37),(R (R Z6980 u21 21) u85 85),(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨Z2958,(R Z7566 u82 82),Z2958,Z2958⟩,Z3852⟩,⟨⟨(R u32 Z1212 32),Z5720,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2131 u73 73),(R Z7119 u89 89),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3165,(R (R Z7651 u21 21) u85 85),Z3165,Z3165⟩,Z4130⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4450,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1488 u21 21),(R (R Z6489 u21 21) u85 85),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2359 48),Z7356,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3465⟩,⟨⟨Z616,Z4744,Z616,Z616⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z6823 u21 21) u85 85),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2769,Z7476,Z2769,Z2769⟩,Z3672⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5141,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1963,(R Z7057 u89 89),Z1963,Z1963⟩,⟨(R Z2997 u114 114),(R (R Z7584 u83 83) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3874⟩,⟨⟨Z1250,Z6005,Z1250,Z1250⟩,⟨(R u74 Z2177 74),Z7142,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u127 Z3250 127),(R (R Z7675 u21 21) u85 85),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z4206 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1307,Z6066,Z1307,Z1307⟩,⟨Z2191,Z7159,Z2191,Z2191⟩,⟨(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R Z7680 u21 21) u85 85),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),Z4470,(R (R Z351 u67 67) u79 79),(R (R Z351 u67 67) u79 79)⟩,⟨(R (R Z1513 u85 85) u89 89),Z6686,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2364 48),Z7364,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3493⟩,⟨⟨Z626,Z4763,Z626,Z626⟩,⟨Z1730,(R (R Z6828 u21 21) u85 85),Z1730,Z1730⟩,⟨Z2780,Z7485,Z2780,Z2780⟩,Z3703⟩,⟨⟨Z996,Z5146,Z996,Z996⟩,⟨(R (R Z1974 u101 101) u110 110),Z7064,(R (R Z1974 u101 101) u110 110),(R (R Z1974 u101 101) u110 110)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),(R Z7590 u83 83),(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z4262,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨Z1374,Z6274,Z1374,Z1374⟩,⟨Z2235,Z7298,Z2235,Z2235⟩,⟨Z3335,(R Z7701 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z398,Z4536,Z398,Z398⟩,⟨(R u96 Z1546 96),Z6745,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2485 112),(R Z7404 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3534⟩,⟨⟨(R (R Z670 u73 73) u79 79),Z4910,(R (R Z670 u73 73) u79 79),(R (R Z670 u73 73) u79 79)⟩,⟨(R u100 Z1848 100),(R Z6890 u89 89),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2828 127),(R (R (R Z7505 u21 21) u82 82) u85 85),(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z3765⟩,⟨⟨(R Z1119 u21 21),(R Z5230 u79 79),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z2024 u101 101) u111 111),(R Z7090 u82 82),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨Z3082,(R Z7619 u83 83),Z3082,Z3082⟩,Z4026⟩⟩,⟨⟨⟨Z247,Z4336,Z247,Z247⟩,⟨(R u32 Z1420 32),(R Z6390 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2275 112),(R Z7322 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3395,Z7753,Z3395,Z3395⟩⟩,⟨⟨Z519,Z4642,Z519,Z519⟩,⟨(R u32 Z1580 32),Z6786,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u100 Z2673 100),(R (R Z7427 u21 21) u85 85),(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3595⟩,⟨⟨Z739,Z5007,Z739,Z739⟩,⟨(R u100 Z1868 100),(R Z6961 u83 83),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2890 u128 128),(R Z7537 u82 82),(R Z2890 u128 128),(R Z2890 u128 128)⟩,Z3824⟩,⟨⟨Z1194,(R Z5293 u79 79),Z1194,Z1194⟩,⟨(R u112 Z2071 112),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3131 u57 57) u63 63),(R (R (R Z7639 u21 21) u85 85) u89 89),(R (R Z3131 u57 57) u63 63),(R (R Z3131 u57 57) u63 63)⟩,Z4086⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4400,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1458 96),(R (R Z6466 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u37 Z2315 37),(R (R Z7341 u21 21) u85 85),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3447,Z7833,Z3447,Z3447⟩⟩,⟨⟨(R Z588 u10 10),Z4710,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1642 32),(R (R Z6807 u83 83) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2743,Z7447,Z2743,Z2743⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5091,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u37 (R Z1897 u33 33) 37),Z6999,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7572 u21 21) u83 83) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3859⟩,⟨⟨(R u32 Z1221 32),Z5744,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2138,(R Z7125 u89 89),Z2138,Z2138⟩,⟨Z3180,(R (R Z7657 u21 21) u85 85),Z3180,Z3180⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4222 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1316,(R (R Z6121 u21 21) u85 85),Z1316,Z1316⟩,⟨Z2204,Z7163,Z2204,Z2204⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7684 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z372,Z4486,Z372,Z372⟩,⟨(R (R Z1518 u85 85) u89 89),Z6721,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2406 48),Z7381,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3500⟩,⟨⟨Z633,(R Z4773 u79 79),Z633,Z633⟩,⟨(R (R Z1737 u33 33) u50 50),Z6846,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R Z2785 u114 114),(R (R Z7491 u82 82) u83 83),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3715⟩,⟨⟨Z1014,Z5173,Z1014,Z1014⟩,⟨(R u37 Z1988 37),(R Z7069 u83 83),(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u127 Z3032 127),(R Z7594 u83 83),(R u127 Z3032 127),(R u127 Z3032 127)⟩,Z3978⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4282,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1380,(R (R Z6301 u21 21) u85 85),Z1380,Z1380⟩,⟨(R Z2240 u111 111),Z7305,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3352,(R Z7719 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z404,Z4590,Z404,Z404⟩,⟨(R u96 Z1556 96),(R Z6768 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2516 113),(R Z7408 u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3553⟩,⟨⟨(R Z694 u10 10),(R Z4923 u79 79),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u100 Z1853 100),Z6917,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2841,(R (R (R Z7509 u21 21) u82 82) u85 85),Z2841,Z2841⟩,Z3773⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z5252 u79 79),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2030,(R Z7094 u82 82),Z2030,Z2030⟩,⟨Z3092,(R Z7625 u83 83),Z3092,Z3092⟩,Z4034⟩⟩,⟨⟨⟨Z263,Z4346,Z263,Z263⟩,⟨(R u32 Z1430 32),(R (R (R Z6403 u21 21) u83 83) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 (R u100 Z2285 100) 112),(R Z7327 u83 83),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3424,Z7761,Z3424,Z3424⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4656,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1603 96),Z6790,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u49 Z2682 49),(R (R Z7431 u21 21) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3616⟩,⟨⟨Z749,(R Z5060 u79 79),Z749,Z749⟩,⟨(R u37 Z1874 37),(R (R Z6972 u21 21) u85 85),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u113 Z2924 113),(R Z7553 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3830⟩,⟨⟨(R Z1198 u85 85),(R Z5305 u79 79),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2083,(R (R Z7112 u21 21) u85 85),Z2083,Z2083⟩,⟨(R u127 Z3135 127),(R (R Z7643 u21 21) u85 85),(R u127 Z3135 127),(R u127 Z3135 127)⟩,Z4104⟩⟩,⟨⟨⟨Z300,Z4414,Z300,Z300⟩,⟨Z1473,(R (R Z6473 u21 21) u85 85),Z1473,Z1473⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7346 u89 89),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3455,Z7842,Z3455,Z3455⟩⟩,⟨⟨(R u74 Z594 74),Z4733,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1646 96),(R Z6815 u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2750,Z7458,Z2750,Z2750⟩,Z3651⟩,⟨⟨(R Z906 u50 50),Z5103,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u37 Z1931 37),Z7022,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2984,(R (R (R Z7576 u21 21) u83 83) u85 85),Z2984,Z2984⟩,Z3863⟩,⟨⟨(R u96 Z1236 96),Z5943,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2162 u10 10),Z7131,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3189,(R (R Z7668 u21 21) u85 85),Z3189,Z3189⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4234 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u74 Z1349 74),Z6150,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2214,Z7170,Z2214,Z2214⟩,⟨Z3321,(R Z7688 u89 89),Z3321,Z3321⟩⟩,⟨⟨Z379,Z4498,Z379,Z379⟩,⟨(R u32 Z1522 32),(R Z6734 u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2458 48),Z7394,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3506⟩,⟨⟨(R Z643 u9 9),Z4805,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51),Z6870,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51)⟩,⟨Z2803,(R (R Z7496 u82 82) u83 83),Z2803,Z2803⟩,Z3756⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5185,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u37 Z1993 37),Z7077,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z3054,(R Z7601 u83 83),Z3054,Z3054⟩,Z3990⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4296,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6307 u89 89),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2248 48),(R (R Z7309 u82 82) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3372,(R Z7726 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R u74 Z504 74),Z4604,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1560 96),Z6775,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7414 u83 83),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3560⟩,⟨⟨(R u74 Z703 74),(R Z4932 u79 79),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u100 Z1858 100),Z6940,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2866,(R (R Z7516 u82 82) u89 89),Z2866,Z2866⟩,Z3799⟩,⟨⟨Z1148,(R Z5261 u79 79),Z1148,Z1148⟩,⟨(R u48 Z2045 48),(R Z7098 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3101 u128 128),(R Z7630 u83 83),(R Z3101 u128 128),(R Z3101 u128 128)⟩,(R Z4056 u79 79)⟩⟩,⟨⟨⟨Z275,Z4362,Z275,Z275⟩,⟨(R u96 Z1444 96),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2302,(R (R (R Z7332 u21 21) u85 85) u89 89),Z2302,Z2302⟩,⟨Z3432,Z7768,Z3432,Z3432⟩⟩,⟨⟨Z548,Z4678,Z548,Z548⟩,⟨(R u32 Z1628 32),(R (R Z6795 u82 82) u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u49 (R u37 Z2693 37) 49),(R Z7435 u89 89),(R u49 (R u37 Z2693 37) 49),(R u49 (R u37 Z2693 37) 49)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5066 u79 79),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u37 Z1881 37),(R (R Z6977 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u113 Z2936 113),(R Z7560 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3847⟩,⟨⟨(R u32 Z1206 32),Z5537,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7116 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3156,(R (R Z7648 u21 21) u85 85),Z3156,Z3156⟩,(R Z4122 u79 79)⟩⟩,⟨⟨⟨Z310,Z4438,Z310,Z310⟩,⟨Z1482,(R (R Z6481 u21 21) u85 85),Z1482,Z1482⟩,⟨(R u48 Z2350 48),(R Z7352 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3462,Z7850,Z3462,Z3462⟩⟩,⟨⟨(R u74 Z605 74),Z4737,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1652 96),(R (R Z6819 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2763,Z7471,Z2763,Z2763⟩,Z3666⟩,⟨⟨(R Z958 u51 51),Z5133,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1943,(R Z7054 u82 82),Z1943,Z1943⟩,⟨(R Z2993 u114 114),(R (R Z7581 u83 83) u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3869⟩,⟨⟨(R u96 Z1244 96),(R (R Z5981 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2171 74),Z7138,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7672 u21 21) u85 85),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4246 u79 79),Z158,Z158⟩,⟨Z1362,Z6166,Z1362,Z1362⟩,⟨Z2225,(R Z7294 u83 83),Z2225,Z2225⟩,⟨Z3326,(R Z7694 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z386,Z4522,Z386,Z386⟩,⟨(R u32 Z1532 32),Z6738,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2468 48),(R (R (R Z7399 u21 21) u82 82) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3528⟩,⟨⟨(R (R Z665 u73 73) u79 79),Z4870,(R (R Z665 u73 73) u79 79),(R (R Z665 u73 73) u79 79)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6882,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u127 Z2821 127),(R (R Z7500 u82 82) u83 83),(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z3761⟩,⟨⟨(R Z1040 u83 83),(R Z5211 u79 79),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z2009,(R (R (R Z7083 u21 21) u82 82) u85 85),Z2009,Z2009⟩,⟨Z3077,(R Z7613 u83 83),Z3077,Z3077⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4314,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1413,(R (R (R Z6353 u21 21) u82 82) u85 85),Z1413,Z1413⟩,⟨(R u48 Z2261 48),(R Z7316 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3385,(R Z7732 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4630,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1574 32),(R (R Z6781 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R Z7422 u83 83),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,Z3572⟩,⟨⟨Z735,Z4957,Z735,Z735⟩,⟨(R u100 Z1864 100),(R (R (R Z6947 u21 21) u82 82) u85 85),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2872,(R Z7522 u82 82),Z2872,Z2872⟩,Z3817⟩,⟨⟨Z1167,(R Z5265 u79 79),Z1167,Z1167⟩,⟨(R u112 Z2064 112),(R Z7103 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3115,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3115,Z3115⟩,Z4070⟩⟩,⟨⟨⟨Z287,Z4386,Z287,Z287⟩,⟨(R u96 Z1451 96),(R (R Z6454 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2311,(R (R Z7337 u21 21) u85 85),Z2311,Z2311⟩,⟨Z3439,Z7785,Z3439,Z3439⟩⟩,⟨⟨(R (R Z563 u67 67) u79 79),Z4696,(R (R Z563 u67 67) u79 79),(R (R Z563 u67 67) u79 79)⟩,⟨(R u32 Z1633 32),(R Z6800 u82 82),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2718 113),(R Z7440 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3637⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5070 u79 79),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u37 Z1891 37),(R (R Z6981 u21 21) u85 85),(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨Z2959,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z2959,Z2959⟩,Z3854⟩,⟨⟨(R u32 Z1215 32),Z5727,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2133 u73 73),(R Z7121 u89 89),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3166,(R (R Z7653 u21 21) u85 85),Z3166,Z3166⟩,Z4134⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4452,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1489,(R (R Z6490 u21 21) u85 85),Z1489,Z1489⟩,⟨(R u48 Z2360 48),Z7358,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3467⟩,⟨⟨Z618,(R Z4751 u79 79),Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6824 u21 21) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2770,Z7478,Z2770,Z2770⟩,Z3680⟩,⟨⟨Z989,Z5142,Z989,Z989⟩,⟨Z1966,Z7058,Z1966,Z1966⟩,⟨Z2999,(R (R Z7585 u83 83) u89 89),Z2999,Z2999⟩,Z3875⟩,⟨⟨Z1255,Z6030,Z1255,Z1255⟩,⟨(R u74 Z2178 74),Z7143,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u127 Z3252 127),(R (R Z7676 u21 21) u85 85),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4190 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30373 ok30373)
