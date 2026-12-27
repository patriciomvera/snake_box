import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31086 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 981880387217866798) (lf 548875) (lf 548875)) (node (lf 33538661834773) (lf 1157560354231730198) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973401685) (lf 10334978068) (lf 5973401685) (lf 5973401685)) (node (lf 3178773) (lf 16375513138) (lf 3178773) (lf 3178773))) (node (node (lf 10403111059) (lf 954876381639639118) (lf 10403111059) (lf 10403111059)) (node (lf 4094124085) (lf 639585916427550728) (lf 4094124085) (lf 4094124085)) (node (lf 1908841) (lf 135247849947156) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 9076870056433054236754) (lf 3178821) (lf 3178821))) (node (node (lf 8043618172539944263818) (lf 783718702192640040) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 680003) (lf 639588120148426764) (lf 680003) (lf 680003)) (node (lf 1153054011328954544) (lf 9224443976037650251798) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3424633)) (node (node (lf 3959808011) (lf 8855392020763685584954) (lf 3959808011) (lf 3959808011)) (node (lf 1712333) (lf 7231799294908138962958) (lf 1712333) (lf 1712333)) (node (lf 2072701) (lf 127550597431332) (lf 2072701) (lf 2072701)) (lf 774708756708950046))) (node (node (node (lf 1812045835) (lf 963877534721294388) (lf 1812045835) (lf 1812045835)) (node (lf 34638307680279) (lf 141303619682342) (lf 34638307680279) (lf 34638307680279)) (node (lf 67626341195859) (lf 3355754516) (lf 67626341195859) (lf 67626341195859)) (node (lf 3440925) (lf 9076689904751377694788) (lf 3440925) (lf 3440925))) (node (node (lf 1252047979033067543) (lf 1080981569252753494) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091061) (lf 7305586267904576503816) (lf 16980091061) (lf 16980091061)) (node (lf 8255299691) (lf 945838390623109142) (lf 8255299691) (lf 8255299691)) (lf 3277139)) (node (node (lf 17044242358287) (lf 6862999537914772619308) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762355195970) (lf 693631315676971020) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 138554908754132) (lf 9076680874462378754074) (lf 138554908754132) (lf 138554908754132)) (lf 3473791)) (node (node (lf 7315234829) (lf 1080976068808933452) (lf 7315234829) (lf 7315234829)) (node (lf 8929206034056095482002) (lf 882783596853903374) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69827243728991) (lf 130849266090022) (lf 69827243728991) (lf 69827243728991)) (lf 89620801847326))) (node (node (node (lf 11611119757) (lf 1135007172595253302) (lf 11611119757) (lf 11611119757)) (node (lf 3825655833) (lf 1044943972181000225) (lf 3825655833) (lf 3825655833)) (node (lf 6241820701) (lf 134148203626516) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 130855172161606) (lf 3162407) (lf 3162407))) (node (node (lf 13745439023113) (lf 139648916504696) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325111) (lf 882780298319020040) (lf 12819325111) (lf 12819325111)) (node (lf 1957999) (lf 945838390623223830) (lf 1957999) (lf 1957999)) (lf 3473761)) (node (node (lf 270365) (lf 8043708252224643252268) (lf 270365) (lf 270365)) (node (lf 59928820162629) (lf 107761535320076) (lf 59928820162629) (lf 59928820162629)) (node (lf 139654554370230) (lf 130849265991716) (lf 139654554370230) (lf 139654554370230)) (lf 837759151089598488)) (node (node (lf 91277957943850287122137102) (lf 1144034160576233562) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098997070630109380) (lf 8781532962685419290638) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1056895) (lf 16509747238) (lf 1056895) (lf 1056895)) (lf 92369916461096))) (node (node (node (lf 927837191354310794) (lf 117658683621448) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4228341811) (lf 1157559260223012968) (lf 4228341811) (lf 4228341811)) (node (lf 761937) (lf 884756) (lf 761937) (lf 761937)) (node (lf 3227955) (lf 135254024044626) (lf 3227955) (lf 3227955))) (node (node (lf 118759605084296) (lf 8855419025868775440412) (lf 118759605084296) (lf 118759605084296)) (node (lf 466993) (lf 8560181037701221892104) (lf 466993) (lf 466993)) (node (lf 1144046262788374734) (lf 9224263832052555104278) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3309935)) (node (node (lf 57727649128457) (lf 1080959576134516782) (lf 57727649128457) (lf 57727649128457)) (node (lf 130855844044998) (lf 9224470992137856385036) (lf 130855844044998) (lf 130855844044998)) (node (lf 140204713140467) (lf 13288128548) (lf 140204713140467) (lf 140204713140467)) (lf 783715955829489692)) (node (node (lf 11879702697) (lf 9530515470) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748167) (lf 9076842997451894620174) (lf 119311441748167) (lf 119311441748167)) (node (lf 3318163) (lf 13153894450) (lf 3318163) (lf 3318163)) (lf 94568939716652)))) (node (node (node (node (lf 1597579) (lf 95665565229102) (lf 1597579) (lf 1597579)) (node (lf 64324987412501) (lf 17247289380) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385289) (lf 1098962979258581012) (lf 5973385289) (lf 5973385289)) (node (lf 3211543) (lf 1098993765584617522) (lf 3211543) (lf 3211543))) (node (node (lf 29139004497941) (lf 1080977171206242382) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074925) (lf 9224011622776840503304) (lf 4094074925) (lf 4094074925)) (node (lf 66527500509225) (lf 1126034055449444372) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162439) (lf 1126034055449444460) (lf 3162439) (lf 3162439))) (node (node (lf 15944730714125) (lf 927833887450136616) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 76968364245004) (lf 1613893) (lf 1613893)) (node (lf 16846348531) (lf 10335059994) (lf 16846348531) (lf 16846348531)) (lf 3539321)) (node (node (lf 1342104577880981514) (lf 981886981401952314) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 12470404365078758056002) (lf 9076473702282449567758) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 114852675792889672658419772) (lf 134148204101668) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 837759151492251678))) (node (node (node (lf 221195) (lf 1135006073083625524) (lf 221195) (lf 221195)) (node (lf 65424633159703) (lf 141303619682354) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696389844770185242) (lf 127550328455188) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3359007) (lf 13154222148) (lf 3359007) (lf 3359007))) (node (node (lf 118207768879251) (lf 1080983768276009050) (lf 118207768879251) (lf 118207768879251)) (node (lf 9298010295745849426076) (lf 9224047651573859532808) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16779165931) (lf 1107967979624366102) (lf 16779165931) (lf 16779165931)) (lf 3424597)) (node (node (lf 86441664369572614550798350) (lf 7822230229749414133804) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14362927298) (lf 76973061996556) (lf 14362927298) (lf 14362927298)) (node (lf 138554908508340) (lf 127553684439066) (lf 138554908508340) (lf 138554908508340)) (lf 95668450910254)) (node (node (lf 11812577420) (lf 1080977168320561230) (lf 11812577420) (lf 11812577420)) (node (lf 64327135158341) (lf 78072573640718) (lf 64327135158341) (lf 64327135158341)) (node (lf 115457138711704186634616894) (lf 945863679390810150) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 783718705078321192))) (node (node (node (lf 918828892453707914) (lf 927843788759089210) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639541) (lf 17248698450) (lf 8120639541) (lf 8120639541)) (node (lf 6376087639) (lf 13153894420) (lf 6376087639) (lf 6376087639)) (node (lf 3309863) (lf 8560235114981610897478) (lf 3309863) (lf 3309863))) (node (node (lf 84628054144109948558278664) (lf 7822176175558769311768) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12819292335) (lf 1071931485487153160) (lf 12819292335) (lf 12819292335)) (node (lf 69826438094895) (lf 7305793441184017317910) (lf 69826438094895) (lf 69826438094895)) (lf 3162467)) (node (node (lf 160532187643941) (lf 9372026947921477763116) (lf 160532187643941) (lf 160532187643941)) (node (lf 13960323268) (lf 891789699281633292) (lf 13960323268) (lf 13960323268)) (node (lf 113643749955258445950943320) (lf 108856349179940) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 927831143637172248)) (node (node (lf 130854635831471) (lf 1144052852273938552) (lf 130854635831471) (lf 130854635831471)) (node (lf 134154915848388) (lf 8781541969884674048014) (lf 134154915848388) (lf 134154915848388)) (node (lf 2105599) (lf 127550597431334) (lf 2105599) (lf 2105599)) (lf 810742501865848876))) (node (node (node (lf 11879440521) (lf 138549404860488) (lf 11879440521) (lf 11879440521)) (node (lf 67623924949019) (lf 141303753916524) (lf 67623924949019) (lf 67623924949019)) (node (lf 2105561) (lf 16778215444) (lf 2105561) (lf 2105561)) (node (lf 3424565) (lf 135255500439656) (lf 3424565) (lf 3424565))) (node (node (lf 50031738724379) (lf 6420241643651337650206) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564857) (lf 127552476479496) (lf 1564857) (lf 1564857)) (node (lf 1144045712696787118) (lf 130851950936086) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3482023)) (node (node (lf 128105521160329) (lf 9297996781644673400884) (lf 128105521160329) (lf 128105521160329)) (node (lf 130855776862350) (lf 78068681179150) (lf 130855776862350) (lf 130855776862350)) (node (lf 139105067229403) (lf 1098987168514752548) (lf 139105067229403) (lf 139105067229403)) (lf 837755297094647836)) (node (node (lf 1450157) (lf 115454224113684) (lf 1450157) (lf 1450157)) (node (lf 119311441649815) (lf 693636807732150292) (lf 119311441649815) (lf 119311441649815)) (node (lf 3449251) (lf 1107993268392067122) (lf 3449251) (lf 3449251)) (lf 819750800632234030)))) (node (node (node (node (lf 1122313) (lf 819754099167117364) (lf 1122313) (lf 1122313)) (node (lf 134153036562613) (lf 17247862820) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973286937) (lf 108856349065236) (lf 5973286937) (lf 5973286937)) (node (lf 3375385) (lf 1108013059601662002) (lf 3375385) (lf 3375385))) (node (node (lf 1243039680132481045) (lf 963886879429279828) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107757) (lf 882780298318872584) (lf 8389107757) (lf 8389107757)) (node (lf 1966313) (lf 84672461881366) (lf 1966313) (lf 1966313)) (node (lf 3424585) (lf 9224480056511715786868) (lf 3424585) (lf 3424585))) (node (node (lf 85837127663781805736280076) (lf 9372026945722454507560) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459212463588810818) (lf 76973061865484) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 68727597867093) (lf 10335076378) (lf 68727597867093) (lf 68727597867093)) (lf 3375485)) (node (node (lf 1342130966965370890) (lf 1135009369001230394) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 120410953392339) (lf 78067876003854) (lf 120410953392339) (lf 120410953392339)) (node (lf 139105067245757) (lf 1108016358136594468) (lf 139105067245757) (lf 139105067245757)) (lf 927831144039825438))) (node (node (node (lf 84671925944459) (lf 918834390481076278) (lf 84671925944459) (lf 84671925944459)) (node (lf 104465954168982) (lf 945863679390810145) (lf 104465954168982) (lf 104465954168982)) (node (lf 137453652033690) (lf 137447141064724) (lf 137453652033690) (lf 137453652033690)) (node (lf 3490079) (lf 137452107808836) (lf 3490079) (lf 3490079))) (node (node (lf 100615985488019) (lf 131949449314371) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228341791) (lf 882780298319003656) (lf 4228341791) (lf 4228341791)) (node (lf 68727060930637) (lf 945838390623125526) (lf 68727060930637) (lf 68727060930637)) (lf 3539287)) (node (node (lf 105014032031887) (lf 810742498980167724) (lf 105014032031887) (lf 105014032031887)) (node (lf 40136939708425) (lf 9395552268) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528440148023) (lf 135250265948186) (lf 66528440148023) (lf 66528440148023)) (lf 734173610880778264)) (node (node (lf 1433647) (lf 1135023662652391508) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 1125977980355788814) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204578889919) (lf 1107993268392067110) (lf 140204578889919) (lf 140204578889919)) (lf 837761900606865448))) (node (node (node (lf 43433863536651) (lf 1080966176089964602) (lf 43433863536651) (lf 43433863536651)) (node (lf 12416639157) (lf 17248927854) (lf 12416639157) (lf 12416639157)) (node (lf 6376054863) (lf 1107993268392067092) (lf 6376054863) (lf 6376054863)) (node (lf 3195179) (lf 9003056051943247773766) (lf 3195179) (lf 3195179))) (node (node (lf 101715094462601) (lf 1143997876692516888) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325167) (lf 1044909887320375304) (lf 17114325167) (lf 17114325167)) (node (lf 140203907735787) (lf 9002893895968383074326) (lf 140203907735787) (lf 140203907735787)) (lf 3309923)) (node (node (lf 161631833489447) (lf 7600878309163263246382) (lf 161631833489447) (lf 161631833489447)) (node (lf 1695823) (lf 134149814779916) (lf 1695823) (lf 1695823)) (node (lf 2056315) (lf 7248166948) (lf 2056315) (lf 2056315)) (lf 1080953530968047640)) (node (node (lf 1450033) (lf 9127862280) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 9530343438) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 135247849947174) (lf 3187075) (lf 3187075)) (lf 837764099630121004))) (node (node (node (lf 14026907785) (lf 954875284275494988) (lf 14026907785) (lf 14026907785)) (node (lf 138001528610971) (lf 1157562559697469558) (lf 138001528610971) (lf 138001528610971)) (node (lf 23757406274) (lf 1108000964973576212) (lf 23757406274) (lf 23757406274)) (node (lf 3350935) (lf 16778215532) (lf 3350935) (lf 3350935))) (node (node (lf 102815008792731) (lf 8043555122140730982430) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548465) (lf 8781695088973470040072) (lf 1548465) (lf 1548465)) (node (lf 111225898279995991998988336) (lf 8560235088593331830806) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3277173)) (node (node (lf 127555698237576) (lf 9372026952319524274228) (lf 127555698237576) (lf 127555698237576)) (node (lf 7583965263) (lf 1071934784021889038) (lf 7583965263) (lf 7583965263)) (node (lf 140204578791611) (lf 15570108452) (lf 140204578791611) (lf 140204578791611)) (lf 954852741669879836)) (node (node (lf 1974449) (lf 134149076582420) (lf 1974449) (lf 1974449)) (node (lf 135804116164759) (lf 882787994900283412) (lf 135804116164759) (lf 135804116164759)) (node (lf 3383707) (lf 1071965570347876402) (lf 3383707) (lf 3383707)) (lf 95668450951214)))) (node (node (node (node (lf 11342651529) (lf 927840490224205876) (lf 11342651529) (lf 11342651529)) (node (lf 134153036562613) (lf 3355754529) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564368537) (lf 7248052244) (lf 14564368537) (lf 14564368537)) (node (lf 3522841) (lf 1108019656671526962) (lf 3522841) (lf 3522841))) (node (node (lf 47830836387863) (lf 116559172272212) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107357) (lf 1125974681820758024) (lf 12685107357) (lf 12685107357)) (node (lf 1925227) (lf 82465922514966) (lf 1925227) (lf 1925227)) (lf 3359055)) (node (node (lf 12617752730) (lf 7600842279266732589100) (lf 12617752730) (lf 12617752730)) (node (lf 14228693186) (lf 82472767504396) (lf 14228693186) (lf 14228693186)) (node (lf 1675405039931916340) (lf 10335174682) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3539325)) (node (node (lf 4094009381) (lf 1144052852273938504) (lf 4094009381) (lf 4094009381)) (node (lf 133605361377491) (lf 78072573624334) (lf 133605361377491) (lf 133605361377491)) (node (lf 140754468946108) (lf 108856349179942) (lf 140754468946108) (lf 140754468946108)) (lf 963877533244899358))) (node (node (node (lf 42334217805837) (lf 981884785264377910) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974287310998) (lf 1157562556342026308) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8389369947) (lf 115454224252948) (lf 8389369947) (lf 8389369947)) (node (lf 3227941) (lf 9224480030123436720196) (lf 3227941) (lf 3227941))) (node (node (lf 963857191877664914) (lf 1144046257687216240) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8523341879) (lf 1071931485487136776) (lf 8523341879) (lf 8523341879)) (node (lf 13429788193594314408012) (lf 1107967979624382486) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3318163)) (node (node (lf 104464276209814) (lf 8855274919476792344620) (lf 104464276209814) (lf 104464276209814)) (node (lf 57729796874249) (lf 9395650572) (lf 57729796874249) (lf 57729796874249)) (node (lf 140204310192311) (lf 107756703236132) (lf 140204310192311) (lf 140204310192311)) (lf 783715955561054232)) (node (node (lf 7449468967) (lf 1080983765390327898) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 1071934784022134798) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153061709118619838) (lf 1107994367903711270) (lf 1153061709118619838) (lf 1153061709118619838)) (lf 954855490918711336))) (node (node (node (lf 11745353871) (lf 112161125400648) (lf 11745353871) (lf 11745353871)) (node (lf 12416622745) (lf 1044950569250865185) (lf 12416622745) (lf 12416622745)) (node (lf 6375989279) (lf 1107994367903711252) (lf 6375989279) (lf 6375989279)) (node (lf 3326251) (lf 9224480031222948347974) (lf 3326251) (lf 3326251))) (node (node (lf 101165338640520) (lf 9371756723147742019612) (lf 101165338640520) (lf 101165338640520)) (node (lf 516153) (lf 107761266884616) (lf 516153) (lf 516153)) (node (lf 140203773485263) (lf 7748524306153106620438) (lf 140203773485263) (lf 140203773485263)) (lf 3178861)) (node (node (lf 22542605918217) (lf 9298077843139431333934) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967751) (lf 9076842996352382992396) (lf 131405666967751) (lf 131405666967751)) (node (lf 69827243630683) (lf 13153894436) (lf 69827243630683) (lf 69827243630683)) (lf 734173611149213724)) (node (node (lf 3288703017) (lf 76973061971980) (lf 3288703017) (lf 3288703017)) (node (lf 103366625961301253300994070) (lf 137448483930126) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3252619) (lf 1108019656671526950) (lf 3252619) (lf 3252619)) (lf 954857689941966892))) (node (node (node (lf 114358739894408) (lf 1080976068271767619) (lf 114358739894408) (lf 114358739894408)) (node (lf 1126004373065261210) (lf 76974940848136) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1990851) (lf 1108013059601661972) (lf 1990851) (lf 1990851)) (node (lf 3473729) (lf 135256305746036) (lf 3473729) (lf 3473729))) (node (node (lf 120409073901723) (lf 6641602578033813061672) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105521) (lf 1125974681821478920) (lf 2105521) (lf 2105521)) (node (lf 132506789224625) (lf 9076843001849941131286) (lf 132506789224625) (lf 132506789224625)) (lf 3252619)) (node (node (lf 7181033517) (lf 9371900852629469298742) (lf 7181033517) (lf 7181033517)) (node (lf 14027448525) (lf 5682272792713718054926) (lf 14027448525) (lf 14027448525)) (node (lf 9372081034555501002938) (lf 16778215460) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 1080953531236483100)) (node (node (lf 168229171806259) (lf 1157552657650221078) (lf 168229171806259) (lf 168229171806259)) (node (lf 1108004270019068054) (lf 82470620020756) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326221) (lf 14093533234) (lf 3326221) (lf 3326221)) (lf 954858789453594670))))) (node (node (node (node (node (lf 17314627594) (lf 1080959579020197934) (lf 17314627594) (lf 17314627594)) (node (lf 64325524299827) (lf 17248239642) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973401673) (lf 945840589646282772) (lf 5973401673) (lf 5973401673)) (node (lf 3277077) (lf 16509747250) (lf 3277077) (lf 3277077))) (node (node (lf 14161207443) (lf 963883580894396494) (lf 14161207443) (lf 14161207443)) (node (lf 4094124077) (lf 78074452492296) (lf 4094124077) (lf 4094124077)) (node (lf 66528037642313) (lf 1099009158747635732) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260741) (lf 1071984262045859944) (lf 3260741) (lf 3260741))) (node (node (lf 8043618171440365453450) (lf 8043618178033072422952) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 8781289767206029213708) (lf 1614019) (lf 1614019)) (node (lf 16577896691) (lf 9076897045045469675542) (lf 16577896691) (lf 16577896691)) (lf 3449251)) (node (node (lf 7181131823) (lf 9371900854828492554298) (lf 7181131823) (lf 7181131823)) (node (lf 1974481) (lf 7305586271203111387150) (lf 1974481) (lf 1974481)) (node (lf 68727732084845) (lf 1071984262045827108) (lf 68727732084845) (lf 68727732084845)) (lf 783715955963707422))) (node (node (node (lf 106507) (lf 981883685752750132) (lf 106507) (lf 106507)) (node (lf 30239992635415) (lf 141303753916454) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694811) (lf 107756703236116) (lf 67626072694811) (lf 67626072694811)) (node (lf 3473693) (lf 9224263857341322543172) (lf 3473693) (lf 3473693))) (node (node (lf 1252047979033116695) (lf 117658683899990) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12684992669) (lf 82472499068936) (lf 12684992669) (lf 12684992669)) (node (lf 909419) (lf 1044917583901655062) (lf 909419) (lf 909419)) (lf 3293523)) (node (node (lf 86440483642843358226989070) (lf 810742495758942252) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1468220762757849154) (lf 76969169682444) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 138554908754100) (lf 108861986488346) (lf 138554908754100) (lf 138554908754100)) (lf 3506559)) (node (node (lf 59926403915789) (lf 9372026965513663807564) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 891790796242862094) (lf 1744981) (lf 1744981)) (node (lf 69827243728959) (lf 134148203626534) (lf 69827243728959) (lf 69827243728959)) (lf 1134996726899245086))) (node (node (node (lf 13758603405) (lf 1144014371850010678) (lf 13758603405) (lf 13758603405)) (node (lf 8120639543) (lf 1157562556476244038) (lf 8120639543) (lf 8120639543)) (node (lf 8389369933) (lf 135247849472020) (lf 8389369933) (lf 8389369933)) (node (lf 3211559) (lf 134153707094086) (lf 3211559) (lf 3211559))) (node (node (lf 31337759301653) (lf 1144052854756982908) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819325103) (lf 891787497707978760) (lf 12819325103) (lf 12819325103)) (node (lf 69826572574799) (lf 1044917583901769750) (lf 69826572574799) (lf 69826572574799)) (lf 3490145)) (node (node (lf 270361) (lf 9298113870836938735660) (lf 270361) (lf 270361)) (node (lf 59928551661581) (lf 882782500026875916) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144050111280234678) (lf 134148203528228) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 878304192119652376)) (node (node (lf 131403519221903) (lf 1135039055815180400) (lf 131403519221903) (lf 131403519221903)) (node (lf 118761551708356) (lf 9076680867865308987406) (lf 118761551708356) (lf 118761551708356)) (node (lf 1056893) (lf 16778215462) (lf 1056893) (lf 1056893)) (lf 1134999476013858856))) (node (node (node (lf 9597722761) (lf 119857706909768) (lf 9597722761) (lf 9597722761)) (node (lf 34638576115739) (lf 1157562558757945448) (lf 34638576115739) (lf 34638576115739)) (node (lf 1056861) (lf 15972810772) (lf 1056861) (lf 1056861)) (node (lf 3277107) (lf 137453047332946) (lf 3277107) (lf 3277107))) (node (node (lf 1269787) (lf 9372026939125384740892) (lf 1269787) (lf 1269787)) (node (lf 1056825) (lf 9002902895471056437256) (lf 1056825) (lf 1056825)) (node (lf 1144046262788374702) (lf 115458787917846) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3375473)) (node (node (lf 89464347826477860678582280) (lf 9298239972726016966702) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114363102445710) (lf 675618010907705358) (lf 114363102445710) (lf 114363102445710)) (node (lf 140204713140459) (lf 945864778902454308) (lf 140204713140459) (lf 140204713140459)) (lf 810737553593761820)) (node (node (lf 1450159) (lf 17248141326) (lf 1450159) (lf 1450159)) (node (lf 135804250415315) (lf 1071934784022609934) (lf 135804250415315) (lf 135804250415315)) (node (lf 3326211) (lf 1044942872669356082) (lf 3326211) (lf 3326211)) (lf 1135001675037114412)))) (node (node (node (node (lf 1335443) (lf 1135002774548742190) (lf 1335443) (lf 1335443)) (node (lf 64324987297813) (lf 2105380) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901717) (lf 2550431764) (lf 8120901717) (lf 8120901717)) (node (lf 3277079) (lf 1108000964973576242) (lf 3277079) (lf 3277079))) (node (node (lf 46731190542357) (lf 113260637388878) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074909) (lf 74769206771720) (lf 4094074909) (lf 4094074909)) (node (lf 1621361844068098120) (lf 1126035154961088532) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3211591) (lf 1126035154961088620) (lf 3211591) (lf 3211591))) (node (node (lf 85835946946058649289785356) (lf 963862685005971496) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 46734412161093) (lf 76969169551372) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577880275) (lf 84669643391002) (lf 16577880275) (lf 16577880275)) (lf 3187075)) (node (node (lf 1342130966965370924) (lf 1080966173204283450) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1522263958689046594) (lf 84671925010446) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 114852675792889672658288700) (lf 135247849947172) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 878304192522305566))) (node (node (node (lf 9597722763) (lf 1144013272338382900) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407757334) (lf 135247849472033) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855771) (lf 130849265991700) (lf 138003407855771) (lf 138003407855771)) (node (lf 3408159) (lf 130855037943876) (lf 3408159) (lf 3408159))) (node (node (lf 100615985504407) (lf 119857707155546) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564735) (lf 84671522357256) (lf 1564735) (lf 1564735)) (node (lf 68726792478797) (lf 82466727837718) (lf 68726792478797) (lf 68726792478797)) (lf 3359063)) (node (node (lf 86441664369572614550765582) (lf 7896017206044386557996) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 44535120453701) (lf 1071933684510392332) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023543) (lf 10335649818) (lf 2023543) (lf 2023543)) (lf 100066497421366)) (node (node (lf 103365905588364) (lf 1144027563506466894) (lf 103365905588364) (lf 103365905588364)) (node (lf 46734814781461) (lf 1071934784022036494) (lf 46734814781461) (lf 46734814781461)) (node (lf 115457138711704186097745982) (lf 1044942872669356070) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 878297596123529256))) (node (node (node (lf 1171471) (lf 954865386523361338) (lf 1171471) (lf 1171471)) (node (lf 3825541145) (lf 17248878696) (lf 3825541145) (lf 3825541145)) (node (lf 6376087631) (lf 1044942872669356052) (lf 6376087631) (lf 6376087631)) (node (lf 3326247) (lf 9076743949046417866822) (lf 3326247) (lf 3326247))) (node (node (lf 84628054252200188107210772) (lf 6641602569237720039448) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292319) (lf 1107960283042988040) (lf 12819292319) (lf 12819292319)) (node (lf 13503521126143666798638) (lf 107762206408726) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3195235)) (node (node (lf 160532187676709) (lf 1135001672419835948) (lf 160532187676709) (lf 160532187676709)) (node (lf 114362968211596) (lf 115458116829196) (lf 114362968211596) (lf 114362968211596)) (node (lf 113643749955258445950812216) (lf 409636) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 954852741401444376)) (node (node (lf 130853696299150) (lf 2105377) (lf 130853696299150) (lf 130853696299150)) (node (lf 1761367) (lf 9224263827654508593166) (lf 1761367) (lf 1761367)) (node (lf 2105597) (lf 1071984262045827110) (lf 2105597) (lf 2105597)) (lf 810742495423397932))) (node (node (node (lf 14026924169) (lf 139648916504648) (lf 14026924169) (lf 14026924169)) (node (lf 8254873627) (lf 141304022384748) (lf 8254873627) (lf 8254873627)) (node (lf 2105553) (lf 115455969345556) (lf 2105553) (lf 2105553)) (node (lf 3359031) (lf 15972810860) (lf 3359031) (lf 3359031))) (node (node (lf 50031738740763) (lf 6641602572536254922782) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564849) (lf 9127690248) (lf 1564849) (lf 1564849)) (node (lf 1974385) (lf 134150485868566) (lf 1974385) (lf 1974385)) (lf 3506545)) (node (node (lf 101166882300040) (lf 9371864822732938641460) (lf 101166882300040) (lf 101166882300040)) (node (lf 1712209) (lf 891790796242714638) (lf 1712209) (lf 1712209)) (node (lf 139105067163867) (lf 1107994367903711268) (lf 139105067163867) (lf 139105067163867)) (lf 89620667236380)) (node (node (lf 16174686381) (lf 141302814277652) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415255) (lf 82465788182548) (lf 135804250415255) (lf 135804250415255)) (node (lf 3482023) (lf 13288128562) (lf 3482023) (lf 3482023)) (lf 819750794189783086)))) (node (node (node (node (lf 40134926082057) (lf 837768497676632116) (lf 40134926082057) (lf 40134926082057)) (node (lf 134153036562613) (lf 141303216980004) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901657) (lf 294932) (lf 8120901657) (lf 8120901657)) (node (lf 3408153) (lf 134148204101682) (lf 3408153) (lf 3408153))) (node (node (lf 1243039680132513813) (lf 981901277938794580) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8389107741) (lf 9126969352) (lf 8389107741) (lf 8389107741)) (node (lf 16108036264) (lf 8781343815899115896854) (lf 16108036264) (lf 16108036264)) (lf 3457353)) (node (node (lf 85837127663781805736230924) (lf 1144006672785539112) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459212463857246274) (lf 1071933684510261260) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 68727597867061) (lf 1107970178647638042) (lf 68727597867061) (lf 68727597867061)) (lf 3391869)) (node (node (lf 1417261) (lf 1144016568390189114) (lf 1417261) (lf 1417261)) (node (lf 118211795902611) (lf 78068681310222) (lf 118211795902611) (lf 118211795902611)) (node (lf 140754468946164) (lf 1126034055449444388) (lf 140754468946164) (lf 140754468946164)) (lf 954852741804097566))) (node (node (node (lf 1155085) (lf 927841589735833654) (lf 1155085) (lf 1155085)) (node (lf 135252682408119) (lf 1098986069003108385) (lf 135252682408119) (lf 135252682408119)) (node (lf 16779010202) (lf 107756703334420) (lf 16779010202) (lf 16779010202)) (node (lf 3522847) (lf 9076743947946906239044) (lf 3522847) (lf 3522847))) (node (node (lf 118208171532435) (lf 1135039058432458864) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341883) (lf 891787497707962376) (lf 8523341883) (lf 8523341883)) (node (lf 68727060930605) (lf 1044917583901671446) (lf 68727060930605) (lf 68727060930605)) (lf 3359067)) (node (node (lf 105014031999119) (lf 9297969755648862617644) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729796874311) (lf 76973062012940) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826975031351) (lf 137449289236506) (lf 69826975031351) (lf 69826975031351)) (lf 756694357796782104)) (node (node (lf 3288719399) (lf 8855419057754612645974) (lf 3288719399) (lf 3288719399)) (node (lf 102762089264516544363790356) (lf 9529868302) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204578824383) (lf 13288128550) (lf 140204578824383) (lf 140204578824383)) (lf 92369916067880))) (node (node (node (lf 43433863667727) (lf 102265521111098) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639145) (lf 17248977012) (lf 12416639145) (lf 12416639145)) (node (lf 8523604055) (lf 13288128532) (lf 8523604055) (lf 8523604055)) (node (lf 3244331) (lf 1107994367904022598) (lf 3244331) (lf 3244331))) (node (node (lf 119307280507017) (lf 9372080980121890029592) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325151) (lf 1071931485487251464) (lf 17114325151) (lf 17114325151)) (node (lf 140203907735759) (lf 9076680872263355498518) (lf 140203907735759) (lf 140203907735759)) (lf 3342691)) (node (node (lf 161631833538599) (lf 8855256906177794457646) (lf 161631833538599) (lf 161631833538599)) (node (lf 61028197523471) (lf 135249326424076) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827377979483) (lf 134148203626532) (lf 69827377979483) (lf 69827377979483)) (lf 89620399194136)) (node (node (lf 3288719405) (lf 1044909887320236040) (lf 3288719405) (lf 3288719405)) (node (lf 65426781003799) (lf 130851414065166) (lf 65426781003799) (lf 65426781003799)) (node (lf 3195139) (lf 1099009158747635750) (lf 3195139) (lf 3195139)) (lf 94568939323436))) (node (node (node (lf 14027202701) (lf 963882481382768716) (lf 14027202701) (lf 14027202701)) (node (lf 104466222637210) (lf 630578717038575624) (lf 104466222637210) (lf 104466222637210)) (node (lf 1990891) (lf 1126015363751493652) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 134156391448686) (lf 3375425) (lf 3375425))) (node (node (lf 120407194837147) (lf 8855419026968287068190) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105533) (lf 9003056017858387312648) (lf 2105533) (lf 2105533)) (node (lf 111225898279995991730552880) (lf 9002956946363166375958) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3309941)) (node (node (lf 1044936280432255112) (lf 9372080995515052818484) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 5436448841) (lf 1098956382188765198) (lf 5436448841) (lf 5436448841)) (node (lf 140204578660539) (lf 884772) (lf 140204578660539) (lf 140204578660539)) (lf 954870333855924252)) (node (node (lf 32439284441139) (lf 141303619682324) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116066455) (lf 891795194289242132) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 1098987168514752562) (lf 3178761) (lf 3178761)) (lf 918829992434565166)))) (node (node (node (node (lf 11275534473) (lf 954862087988478004) (lf 11275534473) (lf 11275534473)) (node (lf 1499191) (lf 2105382) (lf 1499191) (lf 1499191)) (node (lf 119311374647448) (lf 130849265975316) (lf 119311374647448) (lf 119311374647448)) (node (lf 3277083) (lf 1126034055449444402) (lf 3277083) (lf 3277083))) (node (node (lf 47832447000599) (lf 1135023665269669972) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091067) (lf 675614713312362504) (lf 16980091067) (lf 16980091067)) (node (lf 7449976939) (lf 82466727821334) (lf 7449976939) (lf 7449976939)) (lf 3457359)) (node (node (lf 103364630364300) (lf 8855220876281263800364) (lf 103364630364300) (lf 103364630364300)) (node (lf 1630279) (lf 675616917167456268) (lf 1630279) (lf 1630279)) (node (lf 1675407238955171892) (lf 1098962979258777626) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3359103)) (node (node (lf 3020201997) (lf 9298113888429124780108) (lf 3020201997) (lf 3020201997)) (node (lf 8043744303020015894674) (lf 1071934784022020110) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140754468896956) (lf 409638) (lf 140754468896956) (lf 140754468896956)) (lf 981874339568369694))) (node (node (node (lf 9887797121271134789642) (lf 1080963977066709046) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 135252682399894) (lf 13288128545) (lf 135252682399894) (lf 135252682399894)) (node (lf 6241869853) (lf 127550328553492) (lf 6241869853) (lf 6241869853)) (node (lf 3260709) (lf 115462009143366) (lf 3260709) (lf 3260709))) (node (node (lf 963870386017198226) (lf 1144046259834699888) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228243487) (lf 1098953083654012936) (lf 4228243487) (lf 4228243487)) (node (lf 13429788193594314407980) (lf 1125982378402299926) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375457)) (node (node (lf 104464276209806) (lf 981879282807144492) (lf 104464276209806) (lf 104464276209806)) (node (lf 99135754527527676485877768) (lf 76973062111244) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139654554599638) (lf 311332) (lf 139654554599638) (lf 139654554599638)) (lf 878297595049787416)) (node (node (lf 7449600047) (lf 9298239996915272777818) (lf 7449600047) (lf 7449600047)) (node (lf 134704738771155) (lf 1098956382189010958) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153061709118554302) (lf 14093533222) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 963862690173468712))) (node (node (node (lf 13892837519) (lf 112163272884296) (lf 13892837519) (lf 13892837519)) (node (lf 12416524441) (lf 1098993765584617505) (lf 12416524441) (lf 12416524441)) (node (lf 8523603999) (lf 1126008766681628692) (lf 8523603999) (lf 8523603999)) (node (lf 3457327) (lf 127557442535506) (lf 3457327) (lf 3457327))) (node (node (lf 118757524684936) (lf 7822338307344378200092) (lf 118757524684936) (lf 118757524684936)) (node (lf 516145) (lf 8560172030501967134728) (lf 516145) (lf 516145)) (node (lf 140203773485231) (lf 8560181045397803286550) (lf 140203773485231) (lf 140203773485231)) (lf 3244397)) (node (node (lf 57727112241189) (lf 8855364992568851546158) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858267791) (lf 1071933684510982156) (lf 114912858267791) (lf 114912858267791)) (node (lf 69827243499579) (lf 945863679390810148) (lf 69827243499579) (lf 69827243499579)) (lf 711654507528044572)) (node (node (lf 7583703085) (lf 141296640294924) (lf 7583703085) (lf 7583703085)) (node (lf 103367511432038939215151126) (lf 1044913186124136462) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 1126034055449444390) (lf 3260675) (lf 3260675)) (lf 963864889196724268))) (node (node (node (lf 114361021612172) (lf 112161125761100) (lf 114361021612172) (lf 114361021612172)) (node (lf 137451571470490) (lf 8559919828922833928200) (lf 137451571470490) (lf 137451571470490)) (node (lf 1990819) (lf 1126027458379579412) (lf 1990819) (lf 1990819)) (node (lf 3506497) (lf 137455463252086) (lf 3506497) (lf 3506497))) (node (node (lf 6862900449933387776138) (lf 8855211866882985787432) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1153025970829459632) (lf 9076870015751124008968) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 1153054011731804368) (lf 1107967979624955926) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3277175)) (node (node (lf 3959791627) (lf 9372026953419035902006) (lf 3959791627) (lf 3959791627)) (node (lf 16174948559) (lf 675618011847245838) (lf 16174948559) (lf 16174948559)) (node (lf 9372081034554964132026) (lf 1098993765584617508) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 89620667629596)) (node (node (lf 1482805) (lf 1157559254720086038) (lf 1482805) (lf 1482805)) (node (lf 1108004270018969750) (lf 1071939182068416532) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211535) (lf 15570108466) (lf 3211535) (lf 3211535)) (lf 963865988708352046))))) (node (node (node (node (node (lf 1204363) (lf 1080959575597277230) (lf 1204363) (lf 1204363)) (node (lf 29140480991253) (lf 1157555956453589018) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901719) (lf 84669643309076) (lf 8120901719) (lf 8120901719)) (node (lf 3293461) (lf 16778215474) (lf 3293461) (lf 3293461))) (node (node (lf 14161240211) (lf 963883583041880142) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 8559928836122088685576) (lf 4094124061) (lf 4094124061)) (node (lf 66528037642281) (lf 1108016358136594452) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293509) (lf 9003083092232709718120) (lf 3293509) (lf 3293509))) (node (node (lf 8043618172539877081226) (lf 9297996775047603634216) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1630403) (lf 9224011624975863758860) (lf 1630403) (lf 1630403)) (node (lf 16846332147) (lf 9224470997635414523926) (lf 16846332147) (lf 16846332147)) (lf 3473785)) (node (node (lf 7181033483) (lf 8855401027962940342330) (lf 7181033483) (lf 7181033483)) (node (lf 1728595) (lf 82472901722126) (lf 1728595) (lf 1728595)) (node (lf 68727732019293) (lf 1099005860212703268) (lf 68727732019293) (lf 68727732019293)) (lf 810737553727979550))) (node (node (node (lf 1812062219) (lf 1080962877555081268) (lf 1812062219) (lf 1812062219)) (node (lf 65424633258023) (lf 2105394) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765570287955625000986) (lf 311316) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3490077) (lf 115461874925636) (lf 3490077) (lf 3490077))) (node (node (lf 87421443301523) (lf 1135024764781297750) (lf 87421443301523) (lf 87421443301523)) (node (lf 16980091053) (lf 8559964864919107715080) (lf 16980091053) (lf 16980091053)) (node (lf 1007723) (lf 1071939182068531222) (lf 1007723) (lf 1007723)) (lf 3342675)) (node (node (lf 86441664234464075638292494) (lf 7527082324569524437036) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 117661570228418) (lf 891789696731217932) (lf 117661570228418) (lf 117661570228418)) (node (lf 134706416484532) (lf 9076689881661633511450) (lf 134706416484532) (lf 134706416484532)) (lf 3539327)) (node (node (lf 103365905588364) (lf 1135019264605880396) (lf 103365905588364) (lf 103365905588364)) (node (lf 48933972369477) (lf 9529769998) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826975227967) (lf 135247849472038) (lf 69826975227967) (lf 69826975227967)) (lf 1144003926154002462))) (node (node (node (lf 13758734477) (lf 102265520717882) (lf 13758734477) (lf 13758734477)) (node (lf 3825639465) (lf 14093533217) (lf 3825639465) (lf 3825639465)) (node (lf 6241755165) (lf 137447141163028) (lf 6241755165) (lf 6241755165)) (node (lf 3227943) (lf 135253218738246) (lf 3227943) (lf 3227943))) (node (node (lf 48929945346069) (lf 1144052856904466556) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325087) (lf 9127116808) (lf 12819325087) (lf 12819325087)) (node (lf 69826572574767) (lf 1098960780235522070) (lf 69826572574767) (lf 69826572574767)) (lf 3514795)) (node (node (lf 29140078370853) (lf 8855419034664868462636) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249124504285802504204) (lf 9224254819355742208012) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 66528440393833) (lf 135247849373732) (lf 66528440393833) (lf 66528440393833)) (lf 89620398800920)) (node (node (lf 131404458745999) (lf 1144046255204139120) (lf 131404458745999) (lf 131404458745999)) (node (lf 134154915848402) (lf 9224254820455253835790) (lf 134154915848402) (lf 134154915848402)) (node (lf 1056889) (lf 1098993765584617510) (lf 1056889) (lf 1056889)) (lf 1144006675268616232))) (node (node (node (lf 11879440525) (lf 131952334995528) (lf 11879440525) (lf 11879440525)) (node (lf 3959840795) (lf 141303216980076) (lf 3959840795) (lf 3959840795)) (node (lf 106390194915959185433296928) (lf 16375513108) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309875) (lf 15570141288) (lf 3309875) (lf 3309875))) (node (node (lf 32437673631771) (lf 1144000075715772444) (lf 32437673631771) (lf 32437673631771)) (node (lf 96718788214909369626001440) (lf 9076689871766028861448) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1080995317913600174) (lf 127553416003606) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3441009)) (node (node (lf 89464347826477860678565896) (lf 9372026949020989390894) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 130855844044942) (lf 78067741655054) (lf 130855844044942) (lf 130855844044942)) (node (lf 140204713140443) (lf 1044943972181000228) (lf 140204713140443) (lf 140204713140443)) (lf 819744752848519196)) (node (node (lf 16174686383) (lf 1157562552718147598) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748119) (lf 9003083042754686468110) (lf 119311441748119) (lf 119311441748119)) (node (lf 3350935) (lf 1071964470836232242) (lf 3350935) (lf 3350935)) (lf 1144008874291871788)))) (node (node (node (node (lf 1597587) (lf 1144009973803499566) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593222676) (lf 141302814277668) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385241) (lf 3355738132) (lf 5973385241) (lf 5973385241)) (node (lf 3293463) (lf 127550597431346) (lf 3293463) (lf 3293463))) (node (node (lf 46732801155093) (lf 1135020366734786638) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107765) (lf 74769340989448) (lf 8389107765) (lf 8389107765)) (node (lf 1621361844068098088) (lf 693636808537489430) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3293511) (lf 9224471046013926146158) (lf 3293511) (lf 3293511))) (node (node (lf 85837127537679366701088780) (lf 9298140890235679752232) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953868503918762827842) (lf 882782497342128140) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 16846315731) (lf 1098962979258662938) (lf 16846315731) (lf 16846315731)) (lf 3219847)) (node (node (lf 1342130966160048138) (lf 9298239979323086733370) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 1522266157712302146) (lf 8781343811501069385742) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 114852675792889672121417788) (lf 137447141638180) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 89620801454110))) (node (node (node (lf 10403029131) (lf 837769597188259894) (lf 10403029131) (lf 10403029131)) (node (lf 135802102669463) (lf 141303753916466) (lf 135802102669463) (lf 135802102669463)) (node (lf 16779010258) (lf 134148203528212) (lf 16779010258) (lf 16779010258)) (node (lf 3440927) (lf 134153572876356) (lf 3440927) (lf 3440927))) (node (node (lf 118208171548823) (lf 1135026963804553306) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341815) (lf 8559982879317617229832) (lf 4228341815) (lf 4228341815)) (node (lf 68726792478765) (lf 891795194289373206) (lf 68726792478765) (lf 68726792478765)) (lf 3424599)) (node (node (lf 87421577519247) (lf 8043591158634331406380) (lf 87421577519247) (lf 87421577519247)) (node (lf 48933166964805) (lf 1098955282677268492) (lf 48933166964805) (lf 48933166964805)) (node (lf 69827109511255) (lf 130852219371546) (lf 69827109511255) (lf 69827109511255)) (lf 102265520676922)) (node (node (lf 12617883788) (lf 9298239993616737894484) (lf 12617883788) (lf 12617883788)) (node (lf 64327135158293) (lf 1098956382188912654) (lf 64327135158293) (lf 64327135158293)) (node (lf 115457138711701987074490430) (lf 1071964470836232230) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 810740302842593320))) (node (node (node (lf 25840603750411) (lf 963872585778118714) (lf 25840603750411) (lf 25840603750411)) (node (lf 8120639529) (lf 2105452) (lf 8120639529) (lf 8120639529)) (node (lf 8523604059) (lf 1071964470836232212) (lf 8523604059) (lf 8523604059)) (node (lf 3522857) (lf 1044943972449714246) (lf 3522857) (lf 3522857))) (node (node (lf 84628054252200188107210760) (lf 7822194189957278826520) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325175) (lf 1125974681820905480) (lf 17114325175) (lf 17114325175)) (node (lf 13503584177088541343790) (lf 7748515298953851863062) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3228003)) (node (node (lf 30239724216359) (lf 1144008871808794668) (lf 30239724216359) (lf 30239724216359)) (node (lf 13960323212) (lf 127552744914956) (lf 13960323212) (lf 13960323212)) (node (lf 113643749955258445145505848) (lf 115454224252964) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 954870333587488792)) (node (node (lf 1071961176731410574) (lf 74769341095944) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232641470487) (lf 115458251046926) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105585) (lf 1108013059601661990) (lf 2105585) (lf 2105585)) (lf 878300894926897196))) (node (node (node (lf 14027202703) (lf 927853684363739212) (lf 14027202703) (lf 14027202703)) (node (lf 94905178124558541550665754) (lf 1157560360539963508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17181638864) (lf 1071972167417741332) (lf 17181638864) (lf 17181638864)) (node (lf 3522871) (lf 16375513196) (lf 3522871) (lf 3522871))) (node (node (lf 10404369013426501148682) (lf 6862963501421172195358) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105535) (lf 134149546344456) (lf 2105535) (lf 2105535)) (node (lf 62129856946281) (lf 135249997512726) (lf 62129856946281) (lf 62129856946281)) (lf 3539313)) (node (node (lf 127555698294953) (lf 9298113875234985246772) (lf 127555698294953) (lf 127555698294953)) (node (lf 5436465229) (lf 9529622542) (lf 5436465229) (lf 5436465229)) (node (lf 139105067032763) (lf 1126008766681628708) (lf 139105067032763) (lf 139105067032763)) (lf 918823944650850332)) (node (node (lf 1450153) (lf 17247862804) (lf 1450153) (lf 1450153)) (node (lf 135804116164807) (lf 82465922400276) (lf 135804116164807) (lf 135804116164807)) (node (lf 3514795) (lf 945864778902454322) (lf 3514795) (lf 3514795)) (lf 837765199141748782)))) (node (node (node (node (lf 145140367032329) (lf 98966985834548) (lf 145140367032329) (lf 145140367032329)) (node (lf 16376070325) (lf 135247849357345) (lf 16376070325) (lf 16376070325)) (node (lf 14564384981) (lf 115454224138260) (lf 14564384981) (lf 14564384981)) (node (lf 3424537) (lf 1099009158747635762) (lf 3424537) (lf 3424537))) (node (node (lf 1237015) (lf 981901280086278228) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 1044909887320129544) (lf 12685107381) (lf 12685107381)) (node (lf 16108036264) (lf 9076491721079005593622) (lf 16108036264) (lf 16108036264)) (lf 3539273)) (node (node (lf 103914386186381) (lf 6641611587432091074604) (lf 103914386186381) (lf 103914386186381)) (node (lf 116561924366530) (lf 1098955282677137420) (lf 116561924366530) (lf 116561924366530)) (node (lf 66528305913909) (lf 1125984577425555482) (lf 66528305913909) (lf 66528305913909)) (lf 3416479)) (node (node (lf 3288703013) (lf 1135026961187029064) (lf 3288703013) (lf 3288703013)) (node (lf 133605361361107) (lf 9529753614) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153060609606975676) (lf 1126035154961088548) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 954870333990141982))) (node (node (node (lf 24740957888523) (lf 954863187500105782) (lf 24740957888523) (lf 24740957888523)) (node (lf 1107989974287310998) (lf 1157559257807093828) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 137453652033690) (lf 108856349179924) (lf 137453652033690) (lf 137453652033690)) (node (lf 3178789) (lf 8781695121958818873412) (lf 3178789) (lf 3178789))) (node (node (lf 118209782210711) (lf 1135039055815114819) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 9127100424) (lf 4228309039) (lf 4228309039)) (node (lf 62129722466349) (lf 1071939182068547606) (lf 62129722466349) (lf 62129722466349)) (lf 3391835)) (node (node (lf 855771350710796430) (lf 9371756731943835041836) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729259986953) (lf 1071933684510408716) (lf 57729259986953) (lf 57729259986953)) (node (lf 1684412239320891446) (lf 8781695098869074690074) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 774708756306296856)) (node (node (lf 3288719375) (lf 9372026971011221946454) (lf 3288719375) (lf 3288719375)) (node (lf 102762974726248130400632852) (lf 1044913185855258638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310388927) (lf 945864778902454310) (lf 140204310388927) (lf 140204310388927)) (lf 918826693899681832))) (node (node (node (lf 1216014783430647818) (lf 1135009371618508858) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 12416639129) (lf 17248993398) (lf 12416639129) (lf 12416639129)) (node (lf 6376054815) (lf 1071965570347876372) (lf 6376054815) (lf 6376054815)) (node (lf 3260715) (lf 1126008766681940038) (lf 3260715) (lf 3260715))) (node (node (lf 119309428007063) (lf 6346391615862070296604) (lf 119309428007063) (lf 119309428007063)) (node (lf 9371806279240076607646) (lf 1098953083654127624) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140203907735727) (lf 9224254824853300346902) (lf 140203907735727) (lf 140203907735727)) (lf 3211625)) (node (node (lf 1384489) (lf 1080959575597318190) (lf 1384489) (lf 1384489)) (node (lf 12322920488879407095822) (lf 137448349712396) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 69827377979451) (lf 135247849472036) (lf 69827377979451) (lf 69827377979451)) (lf 1134996726496591896)) (node (node (lf 3288719401) (lf 1157552656710696968) (lf 3288719401) (lf 3288719401)) (node (lf 65427317907527) (lf 134149948997646) (lf 65427317907527) (lf 65427317907527)) (node (lf 3219847) (lf 1108016358136594470) (lf 3219847) (lf 3219847)) (lf 918828892922937388))) (node (node (node (lf 14027202697) (lf 981896879892283468) (lf 14027202697) (lf 14027202697)) (node (lf 137451705696443) (lf 630578717172793352) (lf 137451705696443) (lf 137451705696443)) (node (lf 1925315) (lf 1071984262045827092) (lf 1925315) (lf 1925315)) (node (lf 3408193) (lf 135255903092846) (lf 3408193) (lf 3408193))) (node (node (lf 102814874558603) (lf 9372026940224896368670) (lf 102814874558603) (lf 102814874558603)) (node (lf 1515697) (lf 9076842994153359736840) (lf 1515697) (lf 1515697)) (node (lf 111225898279994892218925104) (lf 9076743922658138800150) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3342709)) (node (node (lf 3959808045) (lf 7822257256844736544822) (lf 3959808045) (lf 3959808045)) (node (lf 7583965261) (lf 1107963581577723918) (lf 7583965261) (lf 7583965261)) (node (lf 9372081034555501134042) (lf 15972810788) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 963859940924637212)) (node (node (lf 168228903354419) (lf 17248206870) (lf 168228903354419) (lf 168228903354419)) (node (lf 1108004270019068102) (lf 10066509844) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3326217) (lf 1107994367903711282) (lf 3326217) (lf 3326217)) (lf 927837191689322542)))) (node (node (node (node (lf 1138699) (lf 954870335466537012) (lf 1138699) (lf 1138699)) (node (lf 31339772796967) (lf 127550328455201) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 134148203511828) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 1126035154961088562) (lf 3375389) (lf 3375389))) (node (node (lf 47832447049751) (lf 1144030864524427348) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 675614713446580232) (lf 12685058221) (lf 12685058221)) (node (lf 8255283307) (lf 891795194289356822) (lf 8255283307) (lf 8255283307)) (lf 3162451)) (node (node (lf 12617752716) (lf 9297942734051098345516) (lf 12617752716) (lf 12617752716)) (node (lf 47834058006599) (lf 9076473701182937939980) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104664576213) (lf 1107970178647736346) (lf 139104664576213) (lf 139104664576213)) (lf 3383707)) (node (node (lf 7315234853) (lf 8855401037858544992332) (lf 7315234853) (lf 7315234853)) (node (lf 8929188018558074372242) (lf 1107963581577854990) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2089087) (lf 115454224252966) (lf 2089087) (lf 2089087)) (lf 981891931754414110))) (node (node (node (lf 11610988683) (lf 1080963973643788342) (lf 11610988683) (lf 11610988683)) (node (lf 1515577) (lf 13288611910) (lf 1515577) (lf 1515577)) (node (lf 6241820749) (lf 7248166932) (lf 6241820749) (lf 6241820749)) (node (lf 3309861) (lf 127556637229126) (lf 3309861) (lf 3309861))) (node (node (lf 963870386419851410) (lf 138549404860536) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341871) (lf 1125974681820889096) (lf 8523341871) (lf 8523341871)) (node (lf 13429734148749316948012) (lf 891795194289471510) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3408225)) (node (node (lf 104464276177038) (lf 918828890037256236) (lf 104464276177038) (lf 104464276177038)) (node (lf 99135754527527676485861384) (lf 1098955282677383180) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139654554599606) (lf 127550328455204) (lf 139654554599606) (lf 139654554599606)) (lf 810737553325326360)) (node (node (lf 7449468943) (lf 9372026973210245202010) (lf 7449468943) (lf 7449468943)) (node (lf 134704470319301) (lf 7305793436785970806798) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153061708850118846) (lf 884774) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 981877088682983464))) (node (node (node (lf 13892968591) (lf 113260637044808) (lf 13892968591) (lf 13892968591)) (node (lf 833265998702641304) (lf 1157560358258262098) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 778333) (lf 14093533204) (lf 778333) (lf 778333)) (node (lf 3162419) (lf 14093746258) (lf 3162419) (lf 3162419))) (node (node (lf 118759605084310) (lf 9298077833243826683932) (lf 118759605084310) (lf 118759605084310)) (node (lf 1056831) (lf 9224254817156718952456) (lf 1056831) (lf 1056831)) (node (lf 131407411798191) (lf 9002902903167637831702) (lf 131407411798191) (lf 131407411798191)) (lf 3244399)) (node (node (lf 57727112241161) (lf 927837188803641390) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967695) (lf 1098955282677858316) (lf 131405666967695) (lf 131405666967695)) (node (lf 13946306041455445884986) (lf 1044942872669356068) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 756694358065217564)) (node (node (lf 7583703081) (lf 141296773939214) (lf 7583703081) (lf 7583703081)) (node (lf 103367511405016791359471638) (lf 8781695092272004923406) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3285391) (lf 1126035154961088550) (lf 3285391) (lf 3285391)) (lf 981879287706239020))) (node (node (node (lf 114361021612168) (lf 1135019267223158860) (lf 114361021612168) (lf 114361021612168)) (node (lf 137451705688218) (lf 630578721870413832) (lf 137451705688218) (lf 137451705688218)) (node (lf 1597603) (lf 130849266565140) (lf 1597603) (lf 1597603)) (node (lf 3522881) (lf 8781695129655400267858) (lf 3522881) (lf 3522881))) (node (node (lf 8043492070650799079562) (lf 783718698971414568) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 565315) (lf 9224470989938833129480) (lf 565315) (lf 565315)) (node (lf 1153054011731607728) (lf 9003083047152732979222) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3375481)) (node (node (lf 7181131821) (lf 1144014369366933558) (lf 7181131821) (lf 7181131821)) (node (lf 1712335) (lf 675618011981463566) (lf 1712335) (lf 1712335)) (node (lf 9298289549712696230074) (lf 1108000964973576228) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1134996726765027356)) (node (node (lf 31339638579237) (lf 1107967979624341526) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108003719927611542) (lf 1098960780235292692) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244303) (lf 884786) (lf 3244303) (lf 3244303)) (lf 963865983540813870))))) (node (node (node (node (node (lf 1335435) (lf 95668451344430) (lf 1335435) (lf 1335435)) (node (lf 64324987412517) (lf 1157560354500165658) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401625) (lf 1071941381091704852) (lf 5973401625) (lf 5973401625)) (node (lf 3326229) (lf 115455969345586) (lf 3326229) (lf 3326229))) (node (node (lf 115459056910483) (lf 981897979403911246) (lf 115459056910483) (lf 115459056910483)) (node (lf 8389107771) (lf 8781289765007005958152) (lf 8389107771) (lf 8389107771)) (node (lf 62129453998121) (lf 1108019656671526932) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342661) (lf 9076870068527682142312) (lf 3342661) (lf 3342661))) (node (node (lf 1286173) (lf 9371783751342576058408) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 76968230027276) (lf 1728707) (lf 1728707)) (node (lf 16443662547) (lf 9224480004834669281302) (lf 16443662547) (lf 16443662547)) (lf 3506553)) (node (node (lf 7181131787) (lf 8855419042361449857082) (lf 7181131787) (lf 7181131787)) (node (lf 50033618231379) (lf 8781325797102559870990) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727732019261) (lf 1108013059601661988) (lf 68727732019261) (lf 68727732019261)) (lf 819744752982736926))) (node (node (node (lf 122891) (lf 98966986227764) (lf 122891) (lf 122891)) (node (lf 65424633258007) (lf 17247862834) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357961242) (lf 115454224154644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522845) (lf 127556503011396) (lf 3522845) (lf 3522845))) (node (node (lf 100615582834835) (lf 1144031964036055126) (lf 100615582834835) (lf 100615582834835)) (node (lf 16980091037) (lf 9076473698983914684424) (lf 16980091037) (lf 16980091037)) (node (lf 16846282987) (lf 1098960780235407382) (lf 16846282987) (lf 16846282987)) (lf 3391829)) (node (node (lf 86441664369572614550798358) (lf 7600869300864496861228) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 13826056386) (lf 9395535884) (lf 13826056386) (lf 13826056386)) (node (lf 1135041812513849524) (lf 115459056353306) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 92369916026920)) (node (node (lf 12617908397) (lf 9372081008709192351820) (lf 12617908397) (lf 12617908397)) (node (lf 51132995625029) (lf 1044913185855160334) (lf 51132995625029) (lf 51132995625029)) (node (lf 115457138711704186634747966) (lf 13153894438) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 774711505823563816))) (node (node (node (lf 112711552966797) (lf 918836589504331834) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639449) (lf 14093918290) (lf 3825639449) (lf 3825639449)) (node (lf 8389369885) (lf 891820483057057812) (lf 8389369885) (lf 8389369885)) (node (lf 3260711) (lf 137452242026566) (lf 3260711) (lf 3260711))) (node (node (lf 84626873552489231146975240) (lf 7822131139562495524888) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 17114325179) (lf 1044909887320277000) (lf 17114325179) (lf 17114325179)) (node (lf 62129856700463) (lf 1107967979624480790) (lf 62129856700463) (lf 62129856700463)) (lf 3539297)) (node (node (lf 160531650773029) (lf 1080958476622889004) (lf 160531650773029) (lf 160531650773029)) (node (lf 114912724033677) (lf 108861046964236) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528440295481) (lf 107756703334436) (lf 66528440295481) (lf 66528440295481)) (lf 918823944382414872)) (node (node (lf 104465417232526) (lf 9372081028500401651824) (lf 104465417232526) (lf 104465417232526)) (node (lf 134154714497220) (lf 108861181181966) (lf 134154714497220) (lf 134154714497220)) (node (lf 1056881) (lf 1108000964973576230) (lf 1056881) (lf 1056881)) (lf 783720904101576748))) (node (node (node (lf 14026924173) (lf 10939727944) (lf 14026924173) (lf 14026924173)) (node (lf 8254873651) (lf 141303619682412) (lf 8254873651) (lf 8254873651)) (node (lf 1777873) (lf 16509747220) (lf 1777873) (lf 1777873)) (node (lf 3326259) (lf 130857453863016) (lf 3326259) (lf 3326259))) (node (node (lf 50029859676187) (lf 9372080982320913285148) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564861) (lf 115457848393736) (lf 1564861) (lf 1564861)) (node (lf 1144046262788145326) (lf 10067214358) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3457393)) (node (node (lf 128104984289417) (lf 1144009971320422446) (lf 128104984289417) (lf 128104984289417)) (node (lf 1071971074416623758) (lf 78067875872782) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140204713140411) (lf 108858899480612) (lf 140204713140411) (lf 140204713140411)) (lf 837759151358033948)) (node (node (lf 11879686313) (lf 107756703195156) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415303) (lf 9076870019049658892302) (lf 135804250415303) (lf 135804250415303)) (node (lf 3416479) (lf 1098986069003108402) (lf 3416479) (lf 3416479)) (lf 810743601377476654)))) (node (node (node (node (lf 106663500726410) (lf 1144009971319988270) (lf 106663500726410) (lf 106663500726410)) (node (lf 12617973941) (lf 7248052257) (lf 12617973941) (lf 12617973941)) (node (lf 8120901705) (lf 107756703219732) (lf 8120901705) (lf 8120901705)) (node (lf 3326231) (lf 1099005860212703282) (lf 3326231) (lf 3326231))) (node (node (lf 46732801187861) (lf 1144027565989544014) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 74770146295816) (lf 4094009373) (lf 4094009373)) (node (lf 1621357445551554600) (lf 693636809342795798) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3342663) (lf 9224480053213180903534) (lf 3342663) (lf 3342663))) (node (node (lf 85837127663781805736280084) (lf 9371927866530652176424) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459208065542299714) (lf 9395404812) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 2007157) (lf 84665751093274) (lf 2007157) (lf 2007157)) (lf 3244411)) (node (node (lf 1342130966965354506) (lf 9372026955618059157562) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 1522266157846519874) (lf 9224065669270903930894) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 114852675792886373586534460) (lf 1099009158747635748) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 918823944785068062))) (node (node (node (lf 10403045515) (lf 100066497462326) (lf 10403045515) (lf 10403045515)) (node (lf 135802505322647) (lf 17248583748) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698561690) (lf 135247849373716) (lf 14698561690) (lf 14698561690)) (node (lf 3473695) (lf 135253084520516) (lf 3473695) (lf 3473695))) (node (node (lf 118209782161559) (lf 131952335061104) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341807) (lf 74770146426888) (lf 4228341807) (lf 4228341807)) (node (lf 59930564993069) (lf 10066640918) (lf 59930564993069) (lf 59930564993069)) (lf 3473751)) (node (node (lf 105014032031895) (lf 8855247897879028072492) (lf 105014032031895) (lf 105014032031895)) (node (lf 57729259987013) (lf 1125976880844144652) (lf 57729259987013) (lf 57729259987013)) (node (lf 69827109511223) (lf 134150754304026) (lf 69827109511223) (lf 69827109511223)) (lf 734172511369134104)) (node (node (lf 103365905588364) (lf 9372026969911710318676) (lf 103365905588364) (lf 103365905588364)) (node (lf 48933972254741) (lf 1107963581577871374) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204578889967) (lf 1098986069003108390) (lf 140204578889967) (lf 140204578889967)) (lf 819747502097350696))) (node (node (node (lf 43432789794827) (lf 981886984287633466) (lf 43432789794827) (lf 43432789794827)) (node (lf 8120639513) (lf 15972810785) (lf 8120639513) (lf 8120639513)) (node (lf 6376087583) (lf 1098986069003108372) (lf 6376087583) (lf 6376087583)) (node (lf 3162411) (lf 8781695123058330501190) (lf 3162411) (lf 3162411))) (node (node (lf 84628054252200188107194376) (lf 9372026936926361485336) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819226783) (lf 9127215112) (lf 12819226783) (lf 12819226783)) (node (lf 13503584176538449985582) (lf 8560172038198548529174) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3260771)) (node (node (lf 161631296618535) (lf 9372080991117006307372) (lf 161631296618535) (lf 161631296618535)) (node (lf 114362968211596) (lf 9396125708) (lf 114362968211596) (lf 114362968211596)) (node (lf 113643749955257345633878072) (lf 127550328553508) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 963859940656201752)) (node (node (lf 130854635823246) (lf 9127075848) (lf 130854635823246) (lf 130854635823246)) (node (lf 65426781003847) (lf 127552879132686) (lf 65426781003847) (lf 65426781003847)) (node (lf 3162371) (lf 130849266565158) (lf 3162371) (lf 3162371)) (lf 819749701120606252))) (node (node (node (lf 11879424137) (lf 954875282128011340) (lf 11879424137) (lf 11879424137)) (node (lf 138001394393243) (lf 1157562559563251828) (lf 138001394393243) (lf 138001394393243)) (node (lf 876611) (lf 1098993765584617492) (lf 876611) (lf 876611)) (node (lf 3391803) (lf 16509747308) (lf 3391803) (lf 3391803))) (node (node (lf 87421711769747) (lf 7600833264370896437278) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548473) (lf 1044909887589253128) (lf 1548473) (lf 1548473)) (node (lf 62129722695729) (lf 137449020801046) (lf 62129722695729) (lf 62129722695729)) (lf 3178869)) (node (node (lf 127555161366664) (lf 8855419039062914973748) (lf 127555161366664) (lf 127555161366664)) (node (lf 5436465225) (lf 1044913185855012878) (lf 5436465225) (lf 5436465225)) (node (lf 140204578791643) (lf 14093533220) (lf 140204578791643) (lf 140204578791643)) (lf 927831143905607708)) (node (node (lf 16174686377) (lf 134148203487252) (lf 16174686377) (lf 16174686377)) (node (lf 118211661586583) (lf 82466727706644) (lf 118211661586583) (lf 118211661586583)) (node (lf 3547567) (lf 1044943972181000242) (lf 3547567) (lf 3547567)) (lf 837765192699297838)))) (node (node (node (node (lf 1188989886728962057) (lf 918833290969448500) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16376103093) (lf 141304022384676) (lf 16376103093) (lf 16376103093)) (node (lf 14564384921) (lf 127550328438804) (lf 14564384921) (lf 14564384921)) (node (lf 3490073) (lf 1108016358136594482) (lf 3490073) (lf 3490073))) (node (node (lf 30238650343447) (lf 1080980469741125716) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107373) (lf 1098953083653881864) (lf 12685107373) (lf 12685107373)) (node (lf 1908904) (lf 9224065673668950442006) (lf 1908904) (lf 1908904)) (lf 3490125)) (node (node (lf 10537353356) (lf 783720897994670124) (lf 10537353356) (lf 10537353356)) (node (lf 13691822274) (lf 1125976880844013580) (lf 13691822274) (lf 13691822274)) (node (lf 68727329169461) (lf 891797393312727066) (lf 68727329169461) (lf 68727329169461)) (lf 3506557)) (node (node (lf 7315267629) (lf 1144034160575987784) (lf 7315267629) (lf 7315267629)) (node (lf 120410819158163) (lf 1044913185855143950) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153060609606975676) (lf 107756703334438) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 963859941058854942))) (node (node (node (lf 42334217674763) (lf 963870386754863158) (lf 42334217674763) (lf 42334217674763)) (node (lf 135252279746710) (lf 1157560357318737988) (lf 135252279746710) (lf 135252279746710)) (node (lf 6241869901) (lf 409620) (lf 6241869901) (lf 6241869901)) (node (lf 3195173) (lf 9076870048736472842308) (lf 3195173) (lf 3195173))) (node (node (lf 819742003801809042) (lf 1135039060579942512) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228309023) (lf 1044909887320260616) (lf 4228309023) (lf 4228309023)) (node (lf 68726792233005) (lf 1098960780235423766) (lf 68726792233005) (lf 68726792233005)) (lf 3539291)) (node (node (lf 87421510402190) (lf 8043618180232095678508) (lf 87421510402190) (lf 87421510402190)) (node (lf 57729259970569) (lf 882782497342373900) (lf 57729259970569) (lf 57729259970569)) (node (lf 1684415537855774774) (lf 3355754532) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 878296495538143256)) (node (node (lf 3154436111) (lf 9372081014206750490710) (lf 3154436111) (lf 3154436111)) (node (lf 102762974726248130400518164) (lf 78072573739022) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153061709118619886) (lf 1044943972181000230) (lf 1153061709118619886) (lf 1153061709118619886)) (lf 927833893154439208))) (node (node (node (lf 9961593105864873598986) (lf 1144016570873266234) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416622761) (lf 17249026170) (lf 12416622761) (lf 12416622761)) (node (lf 8523604047) (lf 1098987168514752532) (lf 8523604047) (lf 8523604047)) (node (lf 3309867) (lf 9076870049835984470086) (lf 3309867) (lf 3309867))) (node (node (lf 119309428007049) (lf 6641602571436743295004) (lf 119309428007049) (lf 119309428007049)) (node (lf 516157) (lf 1107960283043086344) (lf 516157) (lf 516157)) (node (lf 132507191861423) (lf 108861718052886) (lf 132507191861423) (lf 132507191861423)) (lf 3309929)) (node (node (lf 26940786663461) (lf 95665565270062) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929432590) (lf 1044912086612508684) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727731871803) (lf 891820483057057828) (lf 68727731871803) (lf 68727731871803)) (lf 1144003925751349272)) (node (node (lf 7583703087) (lf 76968230133772) (lf 7583703087) (lf 7583703087)) (node (lf 65426780905495) (lf 135249460641806) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227907) (lf 1126030756914511910) (lf 3227907) (lf 3227907)) (lf 927836092177694764))) (node (node (node (lf 96766553849992) (lf 1080976071694614604) (lf 96766553849992) (lf 96766553849992)) (node (lf 1126004373065261210) (lf 630578717978099720) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1925283) (lf 1099005860212703252) (lf 1925283) (lf 1925283)) (node (lf 3440961) (lf 137454926381166) (lf 3440961) (lf 3440961))) (node (node (lf 120409073885339) (lf 9372080983420424912926) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105529) (lf 9224416946743304585224) (lf 2105529) (lf 2105529)) (node (lf 132507192074449) (lf 8781695096670051434518) (lf 132507192074449) (lf 132507192074449)) (lf 3211639)) (node (node (lf 3154485259) (lf 1144014369366540342) (lf 3154485259) (lf 3154485259)) (node (lf 7583965257) (lf 1125977980355641358) (lf 7583965257) (lf 7583965257)) (node (lf 9372081034555501134010) (lf 16509747236) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 981870486714081308)) (node (node (lf 168229171789875) (lf 1044917583901630486) (lf 168229171789875) (lf 168229171789875)) (node (lf 972895731106496662) (lf 945838390622994452) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3293453) (lf 1126008766681628722) (lf 3293453) (lf 3293453)) (lf 927848737299611694)))) (node (node (node (node (lf 1006739467) (lf 963869287243235380) (lf 1006739467) (lf 1006739467)) (node (lf 34638307680295) (lf 17247862822) (lf 34638307680295) (lf 34638307680295)) (node (lf 51133398278171) (lf 135247849357332) (lf 51133398278171) (lf 51133398278171)) (node (lf 3391773) (lf 108864805060676) (lf 3391773) (lf 3391773))) (node (node (lf 1252047977422454807) (lf 981902377450422358) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685058205) (lf 675614714251886600) (lf 12685058205) (lf 12685058205)) (node (lf 893035) (lf 10066624534) (lf 893035) (lf 893035)) (lf 3195219)) (node (node (lf 1302559) (lf 6715425585324827770924) (lf 1302559) (lf 1302559)) (node (lf 1468216364308684866) (lf 693631310845132812) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 139104664330421) (lf 107762474844186) (lf 139104664330421) (lf 139104664330421)) (lf 3441023)) (node (node (lf 7315365933) (lf 8855419052257054507084) (lf 7315365933) (lf 7315365933)) (node (lf 8929206032956583854226) (lf 78068681326606) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827243729007) (lf 127550328553510) (lf 69827243729007) (lf 69827243729007)) (lf 1080953531370700830))) (node (node (node (lf 13758472331) (lf 100066497855542) (lf 13758472331) (lf 13758472331)) (node (lf 3825655861) (lf 17248600134) (lf 3825655861) (lf 3825655861)) (node (lf 8389369941) (lf 130849266090004) (lf 8389369941) (lf 8389369941)) (node (lf 3326245) (lf 13288439878) (lf 3326245) (lf 3326245))) (node (node (lf 1253401) (lf 138546787582019) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 74770146443272) (lf 8523341855) (lf 8523341855)) (node (lf 13429788191944845393964) (lf 10066739222) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3440993)) (node (node (lf 270367) (lf 9371864818334892130348) (lf 270367) (lf 270367)) (node (lf 1679437) (lf 1107962482066341900) (lf 1679437) (lf 1679437)) (node (lf 135805928128694) (lf 7248068644) (lf 135805928128694) (lf 135805928128694)) (lf 819744752580083736)) (node (node (lf 61026049777679) (lf 1135026961187274842) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771141) (lf 107761669537806) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105473) (lf 15972810790) (lf 2105473) (lf 2105473)) (lf 1080956280485314600))) (node (node (node (lf 113811198828687) (lf 116559171977288) (lf 113811198828687) (lf 113811198828687)) (node (lf 1531963) (lf 1157562557281550418) (lf 1531963) (lf 1531963)) (node (lf 761945) (lf 15570108436) (lf 761945) (lf 761945)) (node (lf 3195187) (lf 130855977467986) (lf 3195187) (lf 3195187))) (node (node (lf 972878684850667656) (lf 9298113862040845713436) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499745) (lf 108860778528776) (lf 499745) (lf 499745)) (node (lf 140203773255855) (lf 9076689879462610255894) (lf 140203773255855) (lf 140203773255855)) (lf 3285391)) (node (node (lf 57727112224777) (lf 9371873826633658515502) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532684431) (lf 1125976880844734476) (lf 131405532684431) (lf 131405532684431)) (node (lf 13946297033705294348346) (lf 1098986069003108388) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 774708756574732316)) (node (node (lf 11879702701) (lf 9529729038) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215052822) (lf 9003056021156922195982) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293443) (lf 891820483057057842) (lf 3293443) (lf 3293443)) (lf 1080958479508570156))) (node (node (node (lf 114361021595784) (lf 1144026466477916236) (lf 114361021595784) (lf 114361021595784)) (node (lf 1548349) (lf 9224002615577585745928) (lf 1548349) (lf 1548349)) (node (lf 133056612024482) (lf 134148204101652) (lf 133056612024482) (lf 133056612024482)) (node (lf 3547567) (lf 9003056058540317540434) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539944263826) (lf 8855220874082240544808) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 581699) (lf 78074720927756) (lf 581699) (lf 581699)) (node (lf 9445818464106941382832) (lf 9076870023447705403414) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3408249)) (node (node (lf 7181017099) (lf 981886979388538938) (lf 7181017099) (lf 7181017099)) (node (lf 16174948557) (lf 675618012786769934) (lf 16174948557) (lf 16174948557)) (node (lf 9372076526007534436538) (lf 1126015363751493668) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 756694358199435294)) (node (node (lf 33538661834789) (lf 1107967980363235350) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777753) (lf 1107967979624251412) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 15972810802) (lf 3293455) (lf 3293455)) (lf 963877534318641198))))))
set_option maxRecDepth 524288 in
private def p31086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bc4da84551efe172c2e485cd138e0a4c22381410b7e0bcc17681110c3a18942f885ed0c521c5c093858b0562154413c898e9f03172c2e485cd138e0a4c22381410b7e0adc7c081110c3a18942f885ed0c521c5c093858b089e154421989bc9f0317242e682f305da3dfe0728273131d19ae38e866a9efb17242e685cb138e271417b82f30a1e144c10989709ef70bcc7bc808102313da61798f689ef30bdc23480dc9e473c8c0884f77849e152c0678f758e0e185e36286169eb702bc06f4f4d856e0b92510c5131eb527ee5148a2105ee0bb44fd82311e993dce50886ba944f185438186be8dc71b8c508c71d0c5127b606786e702251bde38686f6934f3b9c0fa49a38b920fcc29d496b892205b24a7c5cd0b9617244b589c7096a253a4b5c5cd0b9212c425b8948927f17242e689a30b96269c4b584b31ec624fa4b5ca27142217247b8896b040a27b27b8c2f705e6083a7b7cf5502913d361118976835f0be42e485cb134e17344d182f3035e24fc2598f4c9edb3acc2384f6b8b9611a429185290a0e0f0a7b4c02d02313d9e34083129ecb1b2423846e78c3e1c5430945eb8bd61b9a7b1c2f905e6069a7b0c085001d25f62a7833d12f71c14349c6e90d252366046808b11b119362f7864c92ef173424885c90b9a25ec4be89770906292a7afc081001d3d7648e86889eb70a342c74f598526111c2a7858f1eaf1bfc353c7150e250ed6288840b087e153c1da86a70dfd3d5631e86858d721a127a9c4c103993d462f786188d0311c43408f4f8e161b227a6c9db0336284213bc2f305da194c13b4a6594ca06e450f4f4b84ce3ba2350c02f0209176e00186a10dbe176a2f9c70b0be51a2e32181528c97192c34583209e93088c3664f4787de0c927a2c085005e003a7a1c20b02953d062e4846c9e7f0ad411f82e49e7b10ec2248f369e770b942a68f398bd219da79bcf2302253c86176813a876f119479083b69e6b1194785871b0d753cce18383f69e630a6416082fa87370e6c2174f2f85ea0ba40e341018a0a11fa07fc101000a03fa280c5cd0a013cb6284853c9e5719d41724ea588e23a940c644cb89da132a1cdc39b073a1434219431986060c6278ecf1d05c93ca6254847e9e4f088c6174f258a1214ea468c5c10b8a2342489c5ef0d8d1c062e085c5122517a62f487009e47119430f87150d793c8635e86a78e2a1a9a361c5ed0d86119278fcd6b07a235f234bc6c50d2d3c76339871b8e3a1c6a304c70d0c11285e1c280868cd3285c17d420d841a188438186689e37142423f4f19853a084278bc29d03ce0bea78ac2c104e5195636f86549e27127c6b946458c8a3c4637c85fc9e1f16bc2a14f0d894e11fa192c305064916b62e084570b593c2e2e085ac9e131c5430f4f078b8e13cc33cc2e50dce1ba433c4f058df21c3a355c71d0d551a6638e86988db31c2c36c4f038c86053a365c6cb08e12566323860b8dbe182a3f5c5cb0fd62562346c6b90d193c0601381b703213bfe76986408cb3282c0ce8a4c8bcb179432c4efd8bbe195a775c5e50c953b8632583230d17179434745d58baa0bfc34583228bf71c342fd46cd9dc2054a329c2ed0d9a129c2e585c905e63bac3294efb8b9a124277cc68d0d72192277bc5050a41177633185dd1deb176c0014eeb85da1b3425385cb0b920bcc217850d1dd53a5e345870d0d3d1b362e585c905e60bb43668e970ca709cc2bd45d186261a042e885cf8b9e000a2ecc653028e176431c463f8bca18fa779c4a31d5d0e36180838c8c9f052c769864e9de3247434e4ec380423b0a762c0031d8a052a300c70b0c013bbe18085130a2207dc773838c8d471ae435146cf88e21b3c776c6df0d413a5e74b842e8c8711c4321870d0d953bae13985769dd30c041c781f91dcf1a8c35c86649dcb06fc0a94e978d9a172c2e4850d1d2e15da771c2251d7b11c475e81f89dc3190c2ea865f03f13b7e74d865e9dbb197c76dc5d50c86054276cc22503f13b5e36784709dab1974769c70b0c693b467668ebd08e13b3e17b82f3041e148a766c20703ed3b2e104847103ee3af63678eb78dbe198a2ebc6f90bad246e753818e8fd717342e587eb12353a5e17982ed04e52816505815b1495258e2eb80028d9b172c2e48473140a1b342bc491d8e161a02407c5c907da14ea3f5c5cd0b9612d425b89628d9b10bc17682f90392126423985c91406294401481b90d9a1fac29d853d07da086c74a880982a61ff675b86428fd7172417b82ed14aa11c474a880f10121fac296823907de1ff2366c6cd0bb2194c75e82651449246e48e84b11235281617682f90392126423985c904be281429e8a0314a229540dc8e970ca6176436684710fd717243f5880f0a5e20222f0c4710da2177e2f085df00053b260a48ec780063b1631a870b0b9d3b0e084803a9d8311dc23a8ebf8056003a75ec02903213aee1918eb98d163ade2ea85d38ba6000a502cea914093ad623883231d671b2c758c70d0d15281624c8a049d5f11c475281909d431be43294a058436097c7508a0500523a7c0c84ea18436097c7508a029d5b1764755c6cd08e13aa60dc8a509d4f11c4752c6531d471be43664ea183723a5c74fc1531d3b194474dc70d0c853a6601481b90946064274bc0290372064274ac2ff147d0e2618083889d270ddc0ee848709e5) (ReplayFast.packedGroup 6 0x1a6e374869a8cb71ba432d46ad8e061ab2354c7030d511a4638186908d6b1c5435a466f8e2a19ba359c71d0d651b4636f86f08c371b7c30d46038dbe180a363c6f90db51b0638686d48d7f1c2c37744718da211c2232c6c708c91af636084648d771afc232467b8d7a11922f1c6bb08c90b9633d82e48007178c0014a1f8b9a1724270438b86020e2a1c7c301071d281e1818ebe824b04fc0924127827e049a094c13f0251048e09f812286470bfc191412b827e04aa27ac37709e9165e2e5859692e7172c4b948f7887623da27fc5cd09fd13f62e684fc89f7173427d439d860e0e72500c5c71d250c56181831486530c141944327860a0c9a1cfc307073d0e8618383a08b37172c2cd45bd8b9216f22ddc5c90b7516e62e485b88b6f17242db45998b9616622cac5cb0b29164e2e58592862f0c0c18b491383f219540c7467d85ca1194489867c8d9311c44d586c88ce719cc17249fb85ca19fc33e466383f2064432ac6550cc526d61af83248dbb00bc4da41cf88e23a8c36e41cb83960bac0e749f9837e0d4c2eb44cf8942133a4f9c2ff0c9527b6758863692ab25544f148c58b961724462495f8722148218fceb9063d25762e4853d0a76086c1e589ae8bff1ae42ff45d7804a175a4abc5450a691abe34d86e90d5d25464a885c912be14bc4ae46fb8dbe1bea4aac9eb14a124067538f0091fb25544ab8901090623f2328c2ff06463ac432849eb86a628fa4f2c2ff063d27760a5863588e23d3c31a490f8b9200f44e08485121d276e21980850859261e2e685cb007a26ec2aa8986935f0bfc4d749d58df21b724d5c70b0c6a051a387cead0e1d25562e68954935326ac4ae84c5135127261e18520938f0c043454957890a121c4ab495592c223fc2448954938b020409680bc937b0bfc75d49b78c860542267c59f099d26d60968060935f3b840a9499994da297413b8a368da71b4c23845578ab6155c05246958992131c01e45fd88e23acc18f45d78242015c00185d70bf91866067833b0d2a18624c9c51d08fd13d62e381dd090e13d24c7c1e900f525f61c181f100f925ce153859892e30de41b144f38b8e13ca4b2c0ad027913c60eb84f08b2f147c2cb41ab83d206aa4a7c2930b1925265088610922302bc12a88ce920f04fc1b680530c6711947b9812a8b1f0a342e181d3096e3cfc319858e91ef050414280e9021d23d620380990195239e1788381008601fa2c7c5c3087e145c2c748e3840e082c61a48d388ca289c06548cf882e0372462c5090aed192e3258150814b172c2e489c9007a26642418efb014a298450685cb0b920bdc17988c482cb09340b2480f8a16203a34ac67f0d29150604584410a8123164f58219041625ca45dc5030a75029677d85cb0b92272446188c5007a11a417b82f3119e046408e802d014a03844698999090627ac4ea80c11ebe27e2052c2f3119e047408c802d0a1e172c2e489c91186231401e85bf08d20bdc008800f010a029404088f701ba22ec4698503049e14841e1830911c5233e2e485cb119e3dc44b948cf8b961724473850f139200f42df846905ee07ec1248f6b0612233c46980e10022238e4cc83770906103c4be48cf8b9617244e4803d0112233c4f548d9805a3d82467c483133122ee2e585c9139211a417b82ed07f208d44db89770a62027450047138286093c20980cb1eea153a33cc7170c4b1b1431246758a0611fa319c6a70ce917be2f786328c2b1214126867909e906be01e85c913261214483403d8b9a1724179803d035e047447141af807a11ac30a834d035d194e0a086528cef102c0a0824f0116194e06786e7021d187e14984470b163d5c2a54615807a0be417986150c3e276a30ac03d0b9a172417c82f30072185230fc1ab129d18560d589488be300bc7af45e7849205042098089019515060a189ec84ef172c1de82398a0e14820b9c08101df00b400740b385ca033433b80b18e061852054c67705c9029617980ef023100f62e685c9117222ec4e280a9007a003c04080a511ea02c40598977136a15042988a07144628b4329827714e209a44c740a58b9617242e689c705e602a445d88b9007a003c040811911c60a4c05288cf0472143c04a89c5049e104c0a185bf05f20bdc17685f10bce184c33a86ff019a153c2a58011090214ac0b98233122225dc0b08f4c8be3172c2e485cd138e0bcc05488bb117200f400780810232238c1498447014a233c11c850f0106050c01985bf0c3e1c4c088858b01ce154421889bc807b259401f803d127e253c2f88a1e8473172c2e485cd138e271423482f705e6020c0408213078a04644b889af11b2144c4f940a98b9217342e589c7138a3dc44b8851313f602944fa85c90b9a233c7b885cb0a4617342e4846905ee0bb4281850704720fe405449658b9617242e689c705e60bb4015802d13ba194c13c843313ca263c2ab89bc8cdb0d7c27345f18b9a172417c82ed009617c2314cf3905c917c60e381b712c917b62e685c908d60d8c27340a9936a026c4bb40a59ef217b404a85cd0b92172c4e389c50b7e02947bd80a9014e020c04088f511c626d44bb8541080a14c412182b7140e297451680e701ca3bbc4c7854b04ee1c2411585ef0cd917b67bc8095006617342e488b911760bcc176800f005600b47b48f2111c623d47be8f8112ee)) (q (ReplayFast.packedGroup 6 0x238418b8111068628ba07aca4d0952161420785bf06e6178c50886c30b06011c01e85530aaa15442e6846905b203d4216898701e2295447985a30a5a049c4d9809507f103d62548047007a154c2e68307010a0e6407a80f71152003a1ccc33f149a12a42c18047007a154c2aa85510b9a172c4c3831714aa14b44c283991dfe14844c0830b14690b663838723007a15442e6852b0a960b641248f0b098212ec21680f7060e142c4288f288977173417b82f3041e25ba254c0470aa217342e582f305da12a421689bb0aae12ea32cc141051e00e479145ed824e17bc23244a98b96173402389c3116e22cc2408659095211fc28384dd92062952254c4730b961734023855105e60bb425484bb84ea2632254c5cb0b9a011c45b88b308fe15442548a4d116a12742ab8f6513761b6421984b9097617b40c9833f064e13740ba87ea8bdb17342e588b31e8a0be417681c70bd919662e585cd0aa21724407850b0a7626544c6855713763bfc18c8a42808f120c2a884810b9611ac17982ed008e290c5178349065219644d2830b13623bfc4df855704ea264232cca4d096612c47b1893c808f293424e89cb09060ddc2a885c90b7e11ac32c84b30b0a161c2c184b11f12243c529894d127e09dc76b8319069a29242168eed074600cc02389c111ca108c210811107163c24201867a8cb3293424e84830b9622fc7b286d9062e0cfc32c84be9f13293424e85530b06243c529827714923b5c7768f8906313bf60ad814e94273bf45094ff1841605227f7ceed07193bfe1c8842c9d4b3a940fb499782b6051c4c4ceff029d243e1808a49121b09dc52949058602292452a82771207151452941af920606bc2ab890e920717342e589030aae154c4c68991090a2412481c5cb130e2624242890d0aaa240a4c4c5cb137e15544c4499585e60bb413a497f8b9617244bf89970aaa26527f6c4a314253fae0bc863d028d3fa601285de9fcf0ea41c446818d020c427f2c7bf0f8a13143d44fe3901a130c4014f918372053a2ecc5d9031d26a6353867a8d2b1a542e685c913513b6e0dc81528c3f154c30f4ea59dce0e32531cedb0c6d17d62fa868e92cf06e47524961883a097c2bc46958d2a17342e489610986259a521ca4b147e0cbc5174a39948628e41978a629427008c0c646c983361b22504c32f141128367ae89e4941327947c8868891fb28245068a13037223f27f0c4df0b793f7e20c841707353f76167813a9fb70efc18c4fd98a1a10ac042839e9d3f3a7c74c4fd785923f5612a82329fa7078c03f4f7984ca3de27e8c6a71e553f3e11281509f9b0b141394fcb87960e8c1ce4fc9885602147c94fc784522dfa7e2c2f105ea084a7e1c29504e53f0611381f891b30c1c46c4f45860e3d127dfc3a90a353ef611281f49f770dfc2804fb9875230b27dbc41901b93ed637d86469f0f0f4c7c34fb3879e0c8278ecf1d0b553ec60f884e49f5f0e2c7d6c3cb06513eae1e583229f530fbc1944fa786f20c527d2c50d073a0f842364fa39d8e051a7d0c577059a16f27cfcf55028d3e7631c8ea1031d08ee41b823784760ba411b4f9b84ca3b627ccc3cb06413e5e1de8318953f089454f4f959da63e0a7c9c50d07413e4648e830e9f1f0dec27e4f8d82aa3e324a7c4a7129d3e36276848e8bff17fc32b4f8b844e3d627c4c3a307193e1e11480a28bf317e43434f8583c607222bdc24f0cf915e62bd84730af13e0e0ac81469f0306f47524f7f86f20c5a7bec22902a53dee30480a29ef308943314f778c620b927b9c5e90e3d3dc60db81529ed71a6c35e4f69863210542364f618cde3caa7afc30308fd3d6610381f49e9f069c3f24f4d84663cfe12a80b89e7b0bbc0d34f3987460c6279bc1591e053c8629a848902a13ae675c83189e2f06dc0c64ef1833a052a777c32f06413b8619a83209dab151428c4eb39d4e3aca38ac71508e13a5e74b838a9d77177c33281f49d730e8c1c54ea784de3a9a759c505094e15fc2be85b30b220bea756c38100f93a9e13882fa9d470a9c08e4e938dfe1a9c2c546bf8d7e19726afc331064130d61e783d3193929b61d483ad181d29866af83ab183929760af8146945b08145104a27875a08244d3c9a70715288e1a883268e270eac3894a2183ea255676a814a92270994489402d805a0c0c007494f86060402277c4ef032e12f2483c2bb120d23d636187228e3b0c0400147158d460e2a389c38b1de20c4a386c30502e51c2e18085e08e0707cc0a546198822186230ac1dd0c291be60a08f368de3050479e461f8b86187a377c5c31eb11ba62e28f768dbf13044aa4541881a150233bc4410ced0ed62e183b489e3171c27846db8b8a1c4a36ac14311e91b162e1894e8d731714510467f84ae3c5a338c25304610c4e17e83128a9f17142a7454d8b8a15322a4c5c50a9104460a08110821f0504087410b8282042a086c1410219044e0a081128b5317042d445ab8b8216aa2d3c5c10b4d0c3617e830c86230bf4188430f85fa0c3a2a5c5c50a9516262e1858886430bfc19040cf8286033a064c1430191032e0a180ca818f050c06340cd828603322c5c5c30b1516362e1858c8c4f19fc31346318d8a18c2001c6710005199e33886668c1f19c430746078ce2181a2fcc6710bf117d633885f48c1b1ae430646058d7218122fbc6b90bed) (ReplayFast.packedGroup 6 0x9f210ac21705de08522abc01f0bbd151e387855e89df199c0fb44e79ede0c4226ec2fd0bc1133e3e187bf09661e9a265c2bf0b5512ee104830c8973021421580fc8953235447880e911d912361c8842e891711dc23d857501f215da239c24f08261534234c4f30bd61c121fcc19d028d0be61eb82290c950bce11181f485db17940c741cf9d8e3e0a07ac54509da22c2016c02d05f20bb40e483f9005a0bcc1af83250796287c24c81b11436073c52a84691e8e27d411481530c8e3a6c37d86cb1df614d407a8a4a88d30fe401682f306be287c24c81b11436173452483011e0605542498a04839f0fe401682f306be287c23984990362286c2e4880f0a7a292410d89c6805b17340e7802c85ef0bf436941cf85e6073c50d8ea90b9a172433641cf8b9a073c016c02d0922292a0e7ca4d093e0c9c2348a51039e0bda235c2fd1e05073e1a88a4d0b9a13b42658805039d11a617985cd0b92139c1af83f9805a0bde77d8a4a85e7286c52682f905e60bb44f181c7093e06dc17b8a5704ea289413387ef12010bde2348a251436278c0db82f905da071c23582f708e6129c528836507f208cc11889a3147e27ac4ae4469944a278c0138a1b036e293424f82f905da071c2e685c908d60bdc2718a5106ca0fe410d82330cc6097c46243f98b920fe47968a5487f31734112895112ee130c4a9439987de0e821cac63502910e262f486ba8667073c267430d9dae0c2675b81f485b33e7c1884279804e015213bc11f036201820d7c6431dc9029617f85e0807b17fc02b402d9d2a293424f8a3f04f20d440d78a550b960be417986cb1d621b041848a51143e129c52b802d14a6160c2a281a7141606744a5402d805a28fc0d78a55149a127c74a86cb1d623a6c360827906a20b641848a510b9a1724273803d143e129c52b81b108e21a147558ea10b9614841d18333014a12c4259830d031628bc12f855704ee10b44bf43338362295451f8a1b02a614cc1904309949a00b4276803d807a122c296832085b329342e685c908e613843658a510d8213b4245803d0a8a167c529850514ad06be13c8351147e293424f8e95005a17342e482f305da0b6418484730a12142c27086cb14ae09d42168a510d823e340d743098b923e6429d42d9949a127c74a8f6c84f300b4526849f147e3a542fe404784ce3af2016c5cd0b9211ac0168279008e129c27184e100ba0d8a023c02d05f20bb4023846b06c229440e48694805b00b452b83330b9a172425384e306520f2c50f835f03620b64526849f1492278c180802706110cce52882d914920c045118a4d06663aac4ea84cb0372286a199c49b14a10b66526849f05b22934023833314a217342768a2311623aac36589d50d821bdc19484cb091a0f2c29a814d14350cce4078a548613172c2e486d31dae1794776819112c20e3a16cc5cd0b92129c16c84e081eb0c0417e8a49145e203c4824047808e0c9c016848309020be417b816d0912173417981a711f603d402382ed05b2072447f88fd033a299216cc5cd0b920be4176835f094e071c27140f585f20bdc17982ed14d6067433440478b9603d413c85091d9e12042348047148607361e28318808f172407a82790a1214f42e58047083a15e417981cd1fb23c520e6c0f50b9209e4284853b072611ac13c85c90b96011c20e80f50a1215d42538361090612042e682f905da294416c834d1d82278c0e686df037a256a13cc02d14ad03d674a8483007a00b424080f514d628e4538849f0632151429683a31dae29bc77682770716297a07ace95008e1074241803d0b9617242bc825f04f2141407a849f14aa15142978ebd145109e62e58047083a17242ba8a3f094e295424c83330906151c0238e95081e12047b286d904f20b6618b8a4284f300f422685bf067e29344e58a51097213bc25e85a508720a4433e42398dfa1c6c2d44213823a03ea023c047149903d6282850914ce15145344047890600b42e685cb093e03d445a8ed71eca3bb436c84b914ae120419f83170b9a172c4dd8a43145e0c2c4d6832907960e440238a4881eb127c24480f5067e12dc18b8a2f05fa1b4c31f8147141503d60168a57090611ac07a834906320e8c1098a53121e09dc76b8fef1491084e1d185c90a1e15142898a550a1214ec1e5821314920c0436783888427173417b82f30722084c4b740f5805a295c24184810b9a172c43c899f1dae0c5c7768a43145e0ca41e580471492143440783910a421372023c5cb07123f9c1d18ef714a500b62e685cb08d61544023803d149a127425485530b0603d401682790692267c21682d90472294a16cc5cd08d60d2443c8f65123a267c216803d0b920e8c1ca8eff0a7626742968313146d09e618c827914a6243c76b8eed07460c2413b82d907960e2452442d9807a17342e489b30a5a22ec1c6899884f31544486842c805b173423589b9115e26844ed8433069a00b41a440f58952011c01e85550aa2173407a8995131503d62548047007a154c2a882f305da03d4071843304f2261a07aca4d0902011c19f84a9062e00f407a85a114aa160c2e584691486294c4078503139103d6526833f09520c5c50189cb081e0dcc2c285bf0cf603d47848551008e293401e84a90aa616142c382d9085a160c24085cb1486294c28385211dfe0ca216cc33f0b9a))) (q (q (ReplayFast.packedGroup 6 0x3eaa80fcff702b6190480eced3200d406e80d8c329c27082c709501b83363d0a7c4c2ff1f11406601180a4a02f180432e49f583da27d280ac2650336254258ac2051629404e1798edf1fed404633281f6a01f05ec0014f49836e3d220c7c49f031d40360ac8a6394c6401a4fcc2ff13f1402e31f9006a01306f42eb5007840a0522802c1592007298c0a4500184a2083a7ffc0270bc13ff63328e948c0700a43014fe985fe3fa277bc49f033a3bda4c8c265040a26427fdc205146d3bc61028ef09fef056c7fb4f7b9ef6197a7fcc265031d3fde1118150813f027c0518241019d3fd611289f29fe70fac33f4fef980a02045fc4fe7817e02427f0c32f156d1b1e6a7815d1a6d12f636384bc9e2f127c1028f169f6b082c1d68fb492df25bc04846038006180c352838c9f6b02444b78ff08db30cc436c4fa58c7e3fc27aec3ab1eb93e7e19889e49f33078c13d4f9587a20c8a51fc029147d17561e885d511f53e362c085749f13176c47d4f7987560cbc7aec3111eba3db61e883209ed326343694f6783d2069a7b1c41507853ab675680489e770a740d34f31833a00a47624f2d84b2105c06f4f2b833a2f42794c381069112fe0a584bf0d8f1b1c31c4f23865e1a0617e86809e2f3d947698ef09e2b27b44f24ee79dce0e2a787c98d1df7128c3694a238052288a77bc02904ca246a767c26513213b0614d82729d670d240244ea9858209ea753c2e902793a5e14c81189d2b09940fb4def83ea378e04d809096ff119c1e44b79859e13a25b4c31d170529c62ee81f694df2dfc1328b7894db0f241ce4a6b859e04f2534c1e300f9297e52f8b73040a2eea533c14906130c2431d4a6585a216ea530c94b0da317bc38445198da2146252fc20704162da235fc6bf0a35295e2d7853c9497128c5254a5587c20ca2529c33106211a0e341832894a30f3c38a4a4d87d20ca2525c49f17c5255e0ad822902a23ed44ab4a49840e3ef2521c3e50739283650683109473127c5e8496186223d74190468387961c52179c20705e512be1f98328895b088c18644ab92c212ac18986870d0618fc36884ad029512ae25784ab029628e428d496185fa3b5c36989610da218fc28d84b7029528fe50e86d294731b4431d4a3784ce264251ac02904ca28be2ee8ecc89cf056c19784e69453086c29f4a25866205642734a23894a178250fc1e5038d15ee0a1857a9373050c4dc471586021c52059c143016527060a189c0807b009c01e4659888a196230cc1430c3118562e286148713050c1c449b3805226ca4ccc36f133117fe14085fe8dd3050c37449cd83ae273250ec2ff000527262538f1a8c6b091c31a45fd852217f20b8c413139105be0b882f502dd2576253895c921b104c486439981060e622e6c2550b99286e2848f0e8cff142433f46c5888e1b12338c2c90ce12676165899c942b0b4c2dc4a0b85a604f2482c2ff120916961c185a491ab0b1c46a4a059f660f3c74b4a03866e0c424fac37d00f5086614a821893d70bac17a823093c7103c241854c93b70a842ca49d583be071a4e9c1d709e5273626384f293970b240e3466b85ea0bc4107422b819a08ac33586109393093c2a649c781620332059c413049e02ca4b3c4a312cd26967558ea11349270e28583ed074115ee209857a8b3f167c29b4541848e15024e0c24f08263cea265c45b099526fe749854e93771aec35683da871317141278413071215324dcc09704823ddc09549b383723de24d8ca6d14c126b60cd8146934b009c78b49a3828604fc1e8809e934326844e9815b139926860ac815f1439267e51582071429267605a81389333100c2288464932b006c03e43bf877e09f24c8c19d12a1263601480028c9f193c0c7498b9e86082c23884ad895a146a4c3c29d041d00f601e8190930b0dec27f46039dea180c75b809301d207da4c0c1a90fa925fe1bc850d1f261a541cf497787720c624b7c6030c75258617e8f668bab175434f495d8b5e13824adc3d10446289a4a9c155092d25464aa81f6929b02c4054494b88b60afc094493f8bba07e248ec91d1da60c44046814891c30df447042f985fa0cc417c41ad805e04b40408212835306a417881ac927b11e429085250542095c13d490f859e13542de490d849e152a482c2fd1c3d240e20a832891ff0b3429c85bc8b2f0a842cb48fd870613fa47dc3d1071523ce5d98dff06a637aa476c2d3027523962898cc491c3078c02e807a91ab15cc2dc48c585a23f8245fc2cd0b7122de27084e9116b079428048b19bde0cc46f1487987e602ea407c37906c9201614f80488fdf006407040ff823a03fa3f5c29901ee0462387c2cb016a04f236fc1e7052e09ea36cc3b106211b5e352838a8d9f009c00146c182b2053c7ca8640891f0cbc24789e50d1a1b5a307c0a30646183c3474695882a09f2023c4a5008d19fe2d7853a8cf302fc10d80ba8cdb0b1407c81388cd3138402e84e28c97129c080464781060fc4285839c8c6b022420380ca8bff0ab411f8f2a8bfb111c01c84b7022219e42c645cd815603722e5c2490a26152a2e4c2cd0a7216e22dfc2a50b3116960f8807e8b470fcc19245a185a213822c3c04903d201f2016c02d1d6516160168f688b0700b47d2455f805a3a9a236c02d0cfd0bee0168f3084fb00b4236427b805a0bea10bc27b05ce) (ReplayFast.packedGroup 6 0x10841108a3f05ee199c0fb860d840a40ba2aed07519ad108611083ab08420f442ae8d688843413c6b482210c1a1082330c4150a7d18361d583d10abb126438a44219b1635846b4849904420eac51f82050e26099c0fb8ea50cca197433084210c0a1a147698f050122024c188814b0aba18326b4cd69044212941d5904f07a21c52827cd8b1bd535a611083ab1ad20f44765c4a50e2935a611083ab147e362c133906d1ad2413c7224d6984ce12946c5800d00160bf433a8ecb1ad141b61d58d8b040a1c4c0fb8ea50cca197421086050d0a3b4c0488093062228f40a5860d818a0dcc32c4221947e17e41108c3686570dfc6fb42219d9e0f442528a3f05fa099c02384711d561b4c38a82210d1a18343518f050d9e0e9c1d28f6d13460e3c198832b084215742328f510bde04a404f455d8b82170c2ae4ecf9b16314a6fbc1ef09f928fe6fb82fd147e39c624f8e709cab0f3c1c54df7a0da362c6fb8c5b1ada08147678e54a0db00a47f7c4a509b93ebe2528e469eef108c7234d8b870a126c0438dfc9a7f061c0c286cc810f021c8554c7d82aa1252050cced010234c2043cc7d075634fc85082fd1f5e0254111808701c602848528d8a8143088c1e9838b0d3e1a943048e9b0dee199c0018f8701423df40a885371f7a3f0409f82b1018601340ea85c1129608047bb4faf85fa41b46c5902f20ce199c7cd4d8b8936362a7c5c2fd20c13da612982329dcf0b4c2de4c7d85fa126c69f90b91ed242047738223008e3ebc7c58c7c9f5f31a485d8c649ed342e469f9081044a3fbc17e800d00163da423f8265008e3ebc83b5081a142319a7c5c4a321013b9e1e983a91dce3e2a84ec01b03da05b269fd09d09360bf48368d3ea1770034005864a8b3f12842cf50b98936306285bceb709463b5a341c4a30d05174601185d0a167099485949b3894626ca772c2251dc942d63fe8ee4a16708948254fef89363fba858c4a318c542be67380811a5542b66888081195d428685090ab89363972854c50321094286006800b2142126423f8509093639c2853c223214b08140fa866720cd428e0118afea1431a0c84e509f894a398a738c4a51ce13ebe1d48ecd0cce3eba0c8c1bd0321426e111909aa13b126c630509b84ce412283ec6ab07bd41b61029067201f18fc333814b201e07da480c4a5120113be2779066a0d706e4757490184ce2402819c66704ce07da816ccef094233a279dc1e91e753c5e0aa9006897b12f40a34bb18c52152a4b7c96f0291126e24f906d093506360dc819d00520632381c1bd1761126e24d83851e2e40e2256c22720f9126e8358df920d6426c381902d05fa081484e9033093612b46dd43098612401a84ec703213640b4835800d001608140ce8a37145a398c11389c91cc141ae8358702a13740f478bc703205a0bf478b50998c7e3bc2381c703186d31c6638808317fd1bee01281210df63bd284bc49f033a00a4489507798ca14146344703a0ee1c0c17e8c250bf2127c77186d30bc23bac0c08f7c8e071c0c633902d0016003423f85030a1231a46329095840e28da381cc25093240b417e819d0e060c9c4d28c6306be2db2381c1b91d561b2c7b28ea11d363b4c0c5870302a503b6012812101da3bd283bd0772059424e29082a1041d1bee30580a28b3f3b5c37d859e957b099c55e509199d20204696508d99ca0204694504f87a63b9c7e0502d9826413c81682fd1aea0c9c1af908d1729423e2818524a09f413c609508d8d9e419a845c12b211317bc3925087801a002c70189c91bfd413e827902c8b7f16fc291508587861492816c49f2059420e1af8326a1031b2c1148e9b1db534561338d14a05b41b481650458a7e411429d507f858e16f27b4c4991ed141f664a82231a253a7e132822303723a7a83dc223101141e61f983ed010d41de17e8ef6a0eb02046915073841235a2501c3f313691c761d58a030e3a1a1a838d0670cce07dc31f814b02fa1a0a837c2d109be16ea836c2fd1ed141ae24f8682a0d331b40418bfaa0cf0eac7d7506584463aea831c229188541860148265127f088c49f45d7836e175a82fc4a31cd500f60908265037a128c01e497b8a9a25ec19d505d833a06326f7c49f1bdd416e5468063161141660608090a03b055480e5047893e411a82bc35b04f9415617581a68c87190c7b84f81885e15f2266c59d09990cce25083328077008c59c4021834600841a1810900760c4a6f7c19d1f01186e2dd853c81db186c076405786a2015a389c71306261a1c30386671bdd3a661328e989f5f1a947d750538d463eba828ca3d0cb1413e24d868387561a0a826c2231dc9412e0db86cca09306e43665047833a3fe2822c2cd0b75410e17e8ffea08310bc2bf503f997e020c6fc503d997e020468c503b858a04e27d1c15b1f4540e66fc80851a3140de2338eb2a06b1a641aa4655893e1952805d00b0da540ce72f80851a5919560ce8654942f038c04a8a16a063166c2bb465584ca3fe432a8ecca05f327c0408d08a05b35bc0428d08a05700a4052502987561c52813c45113753fe60148ff8a04b05c47ba80cca04731740428c0098d7052c0be81f697f331ac0418bf8980717a40b84be9a046300c0418be8a047038c0428c028bf330040408bf4807717e401d50218046066c7624c0397ee02046014fab86a2)) (q (ReplayFast.packedGroup 6 0x24dc23285c705c624e40748652926f189c7a888f7019e091c49044a987fe050c49b892d1276251412385c70ca6033c07180e51ea212a44cc813b1283016c4a043d587fe050c2e2824f218a033c30b80b10e0e1aec224893b128a120c4f183d50c3143162e283ff08ce004486180330df21bc422a845111e2250402d807ca187004403f50c19efe09f2840c0b9017a106484050bf825a02e285ec0fd053209d24acc15312b2028a0d7c4a1035d3ae61e786650d463ae2576c2a702312aee5478aaf157608245454a9795562bac55a8aed0caa2b3a547ca9715aa082c5474a97840e081454b4af395e62adc1038ad0a1730c5c1bc8584a16310cc1d050af882a0fd239bc7370e861b6c42947379f0e1cdc0ba86db0fc13e1e39c86db100d3be60a7885b9df20c8a42cc85910b611fa13bcf8704ee3df2856c3ed0651428605c908184aa038283bc3ed1f91417e24f905ea0eb166c2ba4f9d8046066c7ce89aca0db06dc3e349499292048a533c20714cd41461a889bc829305640a4432182a63be41904f7185fe1ff63fe814e9e03014c4de491b9ee23c02322c19b12350c26102830880ab0154322814ea09f03ec217502f89a212427b8ce9d1ee140a617e89a4a00307cc0a94ff5836e053a7e0c25b119d258619789609f7f03747dcc41708320e724a6c1ed00fd031e09f8097048225340634a0d941a04ea7d9c2e91f5f0b9c1074f99859602ec09b4f95817604e27bcc53f0b713dde2b38a149eb7096406e43c3862e0f0a7abcd231eee38ea776c4370d6b19ec214c6b50851283e18e833a93b309541184357863a0d5a39dc7430e6f1cdc39d800e82c7058c326c64d0e11275e4eb8a0f0336276252dc255015608c239dc73502ea1ce239bc73702ea1cea3a1c7410e86003a52cc2a30355290615181a494670b247cc4a3187020d3a213c387084d1e563ca8793001d275e0ce81a113ad283617381188f171e243c5800e94130a6413949f78546010408d49ef83c6071a4c7c041131d27a67ab854e93cf0e04021834c93cb0e0c77640a7814e003a34bc697146227a41d88a5a8d2f1a5c4f383ad14651a5e1d483ab13dd13c652089f707a22962247c29f041d0dd615181e904f50d1612a8f78863f09547ad403782b60cbc504848f1f2a2794506868f087a3bac0a7831f006e0dd41a286970dd606e42784f95941212d42474f8b857604a2754c2511d513e2618085de9e431bdc74d8eb1079e08947908fb29ef70f3c7fa45d1868617427bcc4171eb526260ac89890291371668f8e25084638c26bccd091af2108c6b74daf9e3e32a26d4cdbb1b86108c6884c27984e36a46d783ad1845309e6e28fb9184d37161d883ab1b893dbe19383fc9ebb144c3774f05850209143394eed83e201ea48ec5f302b2247400b4ecf8a0e0e7a6f1c2c903ca09ea6c5c0e1016d35b628383bd073931f643e8981096621da62dc497177312440f7816a94c30b2c1194a278a4614fc14f9000942f094429149f3842e09d416280fc939b0a5410749b984a605aa4d1c257092d262e40a8819063a207a187cf6f061d241e40187c70966202a47dc19d132d1e7600f90b48e2706e45dc458d85fa0246111858d1a7e024236bc33102b227ca35bc2b713711a3622c8906831b127c0c6468b85fe177a18fc2ff063d18361b889cc8c071bcc4c546018372128c34545dd84b208422eac1b7004e41ea2c6c5e1127e060c83d4535860a3afa210c2270c010f360d88eae874f0bf47c580290bc20e9624f8dbc85bb0a5c139422182421e72080c5030a45000e0808003207a0e94001810105ba08841d580a1215a0f3c1c586a50cce18347de43a58202000c2fc4221801a002c1108f1b000604042fc849905ee18fc8578ef1205d0b766c5810100061572080c10105ba0eac61b42dd85ba00a4080822109ba128c8438a1d079e1b5a16ecd8b1bd6040608080291e261372080c101040a0eac17e860282030bf46098ef718c1031601485dd1f35027e74d8c7d029d00d617e8f0e80070b741d5809f006a0314110849911f61a8c35281010006352a16ecc37018b00d41e88a1705ba0e941d58f791eba175447d8f89065a1a7c34e86a51dda182437b8ed30cce35b46bb8227144e03121d2cc25006a027c11083a5075200340058c650c9642c21d2c2231a7e3e2216ec00b001a088404f84991e35027e01a83d12052027a062c2270a6e14d40fa80a30492013c530854e813f00d41e88a170442154417e87151dae11c42f083a7074a182c776868d13460e3c7ca8f6d08960dbc19884290d6e1acc7a885ef0bc6027c16e804f0251024611186cb0bc23af474d818102a500d66c58deb1b1635847678091040a00d4049c63d0cca31aa048c0911b163582048cecf07560bf41028420806b0eac1028713142e362c30286850d4602440498311071603141b983cd0136414451640038de618fc30383ab142e08842a882fd1e86082c4c58fbf01260a44223858d0e2e18940888035000528fe0b4825c8203002c00681011c0118067bd8fc0844328fc110860119de02046994601844238143008c5b07563e2447d8eed0d3a3b4c6b682211af135b617e82051dae05fc0a54d69865e056c4f94c5b844231a2300cd8b044235b417e8d8b0442316c1d582051f5e10867b28715061a18046f14221947e108481e8267094a) (ReplayFast.packedGroup 6 0xfc152829b0542248415388d701ca18ac7848111006617bc06185c50282103c2328373069a249201fc2a50542030c14d892105620a9c46b80e50f921f34178845f0882111421d8929124a24b434a827d125610644658099049e049c31680b122a6004403f803f001e0e5c216856b0ad211fa061c2a505420a9c46b80c3088a0e0449240c386d60a9414d82a1054e235c2e281410b02030c50880d90bc5030e1b585c50282030c784867b01b3103c49140c392420ac40728129024e0dac20583a30b8a1f2c13f8111021e007c06c85df11961bcc20980c322b61c1c1c1892f1246120c28d854e8817248407285c5028209fc494840b0cf6119478485ef021e036446649998a5a16a2312c0e5027623aa06cc9210562039409f82ef04fe0bc40938129012a012c06e80d9119e119c1ff89311256248c2e2801900f623e4019824d0912044431086250c4e17a417289990a9a0754493852b0a5a24544628934919b2334465808b12512336047808911992c7e5908b1ea2d3025c12080cca217102c8855167870e11244dd516588b218ca8b1c11d05e201fa294c1fb07461454294830b011e313a8b0c2c50279457e0558138a2bb14cc2d4435788a20d5a8adc14308261b0a8accb491ace06845924b49833a066c5a45157882e09f28aac3790699454e04c80cca2a30ee413e494d86fa2532793c2271e4d453e896912a9ba7374c1038da0a29b0bd42804ad79576204254fcad7153e2a9a8a5c1dd03b21f7a8a4c7f511121314447473b8016001c39d4ad7a25a08a456b5115a22a1cfa8a3c281051a21528a2c4d503911b8e371812aa28713dc24a514180261fc41c184c710c944fe3a4801310b944f66e5815f1a8144ee88e873ea27311dc27b84e0a26f33ac64f8207197d44d61129133997a0f3c6604ccf86620cd46675131998e32a41038d02a25f081455b512d844e088c5654a9b95362a92378d12d0de22a6e54d815b153944b6363912d193232ce0af8cb2a25b05640ae82251b0d1b1e363815902be367a60bcc0b02ba305a597c7d5165e21f27f0c839104607cc4274ac382b62ad2560c15b15820cbc5614a8d82b62a32559cab31fc22ac2895d125155d44a63db87b3063a1eea893d12711624492085c28b0215377e206841110bd2b361338acc916322c419a83371bbd449e5578d49066a353a892cabf02b62b4255ecabd155d448e0728c8ea2431ea40a287c6a23f088c1128bfea23b1ebc009882e99b7336c41b80970f2d336e04c809b0f0d2a866648cdb066e2a8288dc76b0eea0c743b75119811a02243b8511780ba3cba658ccad19720f3c65851158e66053439c51138f8e01043b0511184c2116c88850fb84a643ea888c26504ce422609390890b51443e2e381dd0ce5443622a845b114d442e28a82490a9544261608fd4a20f0f4474051058016001c10b82c32179440e11187e8943f287c2705101a1123c2a87fc32907d2415a7d9c66b1f66072287ec25521f70b3411950f9882a0f947ec8138a1ef20dc18e882ea1eb07840e34359864e0d6413e4fd7801602e47eb80bca1e705647b84a138336284a878c16f0f5943be047808d0e5d435e86b87c8a1db22f444d85151051424e23d821504b2424a875c00b000e213c073878aa1d30dfc24850e7981a302c607858d17d52ee60b7825b177143966058c0f1516305c19b815d0f65438e87090e515622acc19790e2a1cb43840ae8d39066e438e433848510c943863df87c109061eca86fc1e702d54376445831d10cd3e667cc813a9b130a6c13a4c199aa236241048c189a17215c26487ec963f342c58f4d5b9832068458349b19362356c6bd83b11829436e13282671a65436626985baa1af1f64047875ea1ab31941028e00a1a70a5c0d24e0f840a318263bc01902d527a64f482050416383a4f4cc77040e30ea35cc2490d72144c4f450d1854a384e0f581a6987b30f41028e12987b30f41038c7e9ecf0a5c7b3435586da0d520efc1df0391149e23d8527185942de85b81f6a19f1f0c25987bea19b06dc4834d0b8066068468549f38016001c14a89f2a197067459350c5926e2d3a597c84710fe155486281a1165d4316862819b1b1943268638fc3126e2d72863c855096e211a597c19d165d43165af82671675342e5908d0a9f872154429851110953cee3b8830b0ed92c860cd819d1641251e3ec803910dd251600880cc9283112c1b68eec9277001c79d804892730efc10a4937833635ca48cc2c51f8523be5fe8c2d04463102474c47b12061f64194841707d20f9c3f083270fa61cd411b88ef0f9e23a400d81ed02da0ba412b813d0f9214943c08515011a025c5fe48f182de1e9c39a87e10fb211ec3e485250a2a023455d8c1d02be31da477c35b04fa240c18c87d906be105c1f483e70fa61f8439a82370f9e23a400d806303da016c1a584ff0f021f543ef80970616120c66748e982de1e9c24480130de32b1c57a822515a112a612684850a990f5603e83d500b6017447443d591de016448c42e387fe119c0a182e3011224b44908923125e112407485c708ca1aec49886271ea217a4348824f090604444f18033218603341eb833a85c70ffc23383d505c6004425489450b8e01f403f80330df21154228894111e112a600883ff08ce12a4378803300fd12a62e3894685c70ffc0a184a90892)))) (q (q (q (ReplayFast.packedGroup 6 0x249c49285c7061608d446680dd01c2036400880190d7a23e43498487067908d615282a1007e248c0538929070224941858383125e171c13f829b12420a9c46b80c308820dac0a0823508ca1aec31386a9021e23dc1d980e3125a0e142174235854a0a8401f837d124e248c1c1892f054e235c053892908820dac0a0829b124209fc173845708a2112c22c8935125624b447585650b9216ec2dc8931123e1304295824309060ab44f18f070dfe075c7848915021e016422f40d988a2116449580ad11d5030e49484091245029e15282a1007e029c1c1892e814f00fc1c082a50542029c496803f0186112c1be892681870a94150892512620b9c15082a50536248415388d7007e0dac23385c7014e24b4061893501d210ec0a087c90f9a0df44918927081e120c36185e312821bac35985510c1a10942dd8915070a136c4c983c481870a9415080a7125a24c422682a505360a84490855b05660a9c46b843b0b8e00fc1b5814105de030c47580d90e461b0c8ad84051196146c49540d98b5216ac296852f09861314495891f124e245402f870e814f00fc23382a7054a0a8446b893101b216442b289350702249422280a712560e441e240d9807e0e0415282a1054e235c49284450b26147477f82a5054224c42e3803f08ce0dac3e4829b12421f3413f82e71256029c49a85bb1ef216e433a84d909b6249c48a8451055e075c061857b11d6173446540a7880a171c01f836b054e0a9415088d702820a6c49082b30ac2120c491403f85420a9449882a505360a8449080d9126a0acc15388d7014e1104494869512561114492846308ba09fc17882e7007e14b4475827d0832232c171892f1f7608d42408551047205c2171c24f124624ac29689210566120c4f189c10dfa075c38d89151e1601647a942358b260efc1a440d9854a0a8415388d7014e10ec496844112521f243e682e704fa159420c85bb124624c446580d9125e134419d40d985ce0a9415082a711ae10ec49685650b7616e429584c1088224a423087c90f9a120c23981d7122a136c4c98592814f09f415282a101b224a41ff83d5126a08d449180a7125e0ddc2b482a711ae0504173893109060b8c36184650bc61c1c37586270d66102c49584270b7616e4260852b09e60b842a64427854e0a9415088d7053624842a88565125a03a4213440b854e0a9415088d70536248413f82e7082e232c46688f70a92159449642e3854a0a841ea893505ce0b8c26085bb0b7a15944968449089624ac2b5892685c70a941508923014e24bc498848301b20f5449a82350ad20a9c46b829b124209fc17882e7081624ac20b88cb119a15242b2892d08960b8a2a4c5b918f614ac0b886ff18763c24134810e88170a9415089231262120c1ff837705ce11242288455125a249c4758565142a16ec29584df122a274c37285e90816152206cc2a505420f5449a8923014e24bc1bb82e70d2a036420c892b1262159446584830b7616e4260852b08e60e240eb8451122a137c49343d5854a0a8449180a7125e24c424183d48ad70f9c1b043d584fa0a9415083d5053624841598923081e029c49783770ad20a9c46b814104fe0bc417385611256105c46588cd0ad6115c22d892711d61bcc48f852f138205c40eb86ff122a3c2402e845f021d15ae12781410d761be405880332186033a2b0c4530a5a1b0c39187070b5215242a8840b8a1e164a1eac2a50542248c053892f06ee1a5413e892b0832114c296838911950b8e49483ff1242235c49680e9124624bc1bb81411196233447b86231e1217ac33d893113a6113c33b801107a9036615282a11246029c4978377054e235c14d827f05e20b9c34a80d8846b029c24840d99256106417188ca814f15a415282a112460a9c46b81410f920a6c49087cd05de0bc41738931081e029c49a862509821344269892706de03642808481046a24ac19d892d0896102c23288eb0c4e23dc466851b815a233a19dc5650b7219d42c9423586de0c7422886bb0bc61a4434c833b16420d5a06cc2a50542029c49a8625054a0a843e487cd09a2264c2c9856108fd029e15282a112620a6c49082f1056609f428084fd090213040538695083224ac46584530a5a3c2c7b98170814f0bc415282a10ad6249427e84c10a02120413e851b0536248415989231262103c2b482a711ae05043e487cd05de0b9c06c892b0836114c2968f351e160dbc38f89270bd21534121824d123e23e400c894d00fa08d401580a681b30a9415089290536248415982a711ae0bbc13f82e7082e232c46685ad0a5e247c3e588eb01ca116c06c867702522c86008804b12f91f2e05a82348b5b0acc0b886fd0dfe1c6c78485ad0226249c01991548ad709f428d82a5054224c449182a711ae0cfc2b5845b08ae114c475892712561a5420b8929119a0c2c379891f0a5e0c5462846f380b61c3a2b5c2a50542248c1b9827d053624841598931081e15a415388d7028209fc23285e30c4e1c6c31284c11e1614b4297892b123e1a5420b840b119a23ac08780e31339146e13e859d0542146c312856b211e140c34a853a8c4b0bc427e456b890214ac152829b05422484159859d126213042c985511e4a169c20b871f1806232a2b4c2a1054a1714498451b85e2140222fc0e30c490e5e158812881b30a94150892304fe) (ReplayFast.packedGroup 6 0x235c38f85e90d2232e46548c190ada08748888577109a160458388530d3310142a54691812e0274111874f1a8a266c515881e8adb443446b87230c620adc65c8ca9183204ac071804b036e0ecc2298a2b0fcd114e16185ad04e50ece14a827305d2083a159cf250aa21e5c3d28453046e1e1c15c853308961c7c05883b30ada0acc3988cdb080e090434c80cd197232a40ac82050efe1e1412b89cc85673c943d282b30f26114c1d9856d0f2e154411b87870572112c39285330b82266c3c28c51046e1e1c11f89fd197232a40ff89fb036606540ab87830f021dfc12d869098a31e5c11b87870a66088c6a28a2b840a0cea2b6c797046e1e1c2998e0287671e5c2a887a51e4a114c11b87870572112c392853305661e4c2e0847b0016001c23b85770f1615b466d873113361e14140823f03e628ac6d28d5513f607440ab877f00320eca2b6c00b000e1e2c11b8787198e07cc3c2845f8a3e0852229c2b30f4a17043cb84531e4a11ec005800708ee154404a8fd7017a02e43c1821b04aa0af41d385770afe1e2c20e87a10a5a101422f871f0e4a17a435683db0ada36940dc81751c2e1e044cfd0d109c515b61c686a50cce07d412482810a96267c10389fb03663512159c7a50f2e3c9423d800b08ee0e8c1ce856d056615fc3cd838718a208dc63dcf3f074d31463cb800b017a1e1c2998e0b1b8e088c67a456d8f4a3c9423d84770aee1e8c1d1879708f6002c29087a10a2214b42b68c51221202f2628ce191bb208dc68182230f0d15b600580b90e6208dc66d8d028567002c23d83a3073a1e5c20087a51e4a001c2a8856d0f160acc3d0852d08be1c7c2f480b122161e1462880b90e6208dc66d890d049e33d41d680ca98a30e8c8494b7f862e2dfa61ec7e70f5230f40ee81d9100643443e34c3d8fda3c143d44c3982ea2032504c0f7141130a6201831d06de41f42f14c19a21a0afc84444b7896a12dc4594c17987a3062534c7bf10ca1f7c5348824917345247f184c9098e22e25fbc4f717ed30565f18b0306862f02601c26f085d2fde212895d038e0d7413e40e9a1d603a4072879a97e7171c2e288ae97e3424c2924ac192622b040af81591b552b064c18ada95670b44161857693072b0455944f5829a131c5d543a7858208ca125c0130496121c27a8aad15a22b6c37583a70c2e0332497c2d300c11de64978983182d1dbe3bc911b0ed61d843b784c7090e393a08fc11f0796336c04e873e97d7116c84585a6967b116c0614b2d87a608a441b4b2182e2104c7ba80ca962b0d4c2508eb492ab25547664b0784ca1afe10386bf1d9923e647c8209040e2c1a558c50b0741266e12c8fb68db31b647aa8ff08a933e4474e85488be7009c82e401582ba0cd47b686890be600524c1c15902be30a24bccd7b041235324bacbf312ea2ffa4a1c94317fa33441d58cf29287250c5fb83b1199925b60af89e892d3329c64d820917d5250e1d683a917e124ce35586109253016c09e4921924224cc141896892430a44146828712410a2e1458943051225b2145c291051a24a2106c31d1541043e123828b011208340874975879e2fda46fc8df055a0acc4bc48df93060ae44ba48dd8516091c32948db91be236c21f844111b9236e46f88db088e266a46fc43d0886111446f48c7827e050c34b88c6952b09bc2bb4a8d80b23f72545c2050416331253dc6a9157529d62e08f3494e704fc0614a69828a24c252ec237125e44ac54d808d225a20424e9c31900261aa442f49a98112022c40d499983de05b24c9d11f17dd24d623b88b709f524c64988ab3066e0cc46b2491783b2075448b4931956235740ae8d38925f2a545468a8a925b29cc53d815b14e924ae18c834881870dcc21e80c29193170478e4409881210444644927924a44f4564492582b2056c578490991e622c4363890892473a1463a83ad1cf9247e61c8c41075230ca48acc1518de081c61c48f9965a2c5459e48eba1962d3a46bc2bf0b51234e4ae837f04f91bd61058ed502b63e9437a48cd82b6400a465c53d0f9b0b1c2dd47cb8cd619ea379c0051e520122326c31909220dfc1df4561883209f20b2c37d0ac1029e244840f014e19340b246e587c209f2371c22912b11b1636e8fab13891af628683071e191ace23383628cdf081470483ab1bcd17fe14081f30bfe19bc13646a9984e05644d842e583b20a2417246998482026c065469185861b7a33dc2951d51189e2b28f248c4b0ca418c8327082a4302311c30508fd176e2ed838a8beb07d480b90588b5b0b9c17881c68323009c0c8457b820a03f414c811c8ad3240c18c456180ba29a22a4c1b91fd91476128823305ce084228dc3351e2a297226dc22d0a7d005e2fa801689a303f48b08102861f0cc40ac830e88c7118c67683ef1c89118e1f683f119ad1186169813888bf114c4cc444b88a6457221dc6d50562115404c86111422049a213c1ef04a609ea212c5af094e138a1abc36f06ad102e0a184410116234a1eac515014d0ede02d8a0a82c712140b184a88767096c0b5433d8c1a014c15d86e28223111c14981108677447c7938bec85c70b442dc4239840a08246864235844a298a06cc141088e26a436240c388120c2c1db40a78492153a01fc2a505420a9c17788d7028200fc1b58467014e24a422080c307060df41c0892f1246)) (q (ReplayFast.packedGroup 6 0x1c4611b8837109a1e5c0058007113e041415980eb0de332341128c94850b1e5c0da884d056204fc0ca847b05d20bd4177823d11461c443a788d7103e094412b883719b614fc3dd88e50de20a1414187750fb6069602081a491cb07540ee87fb228a2282378c4130b8a27ec059870900221bc424082150a1e153a46bc7110e9e228c2e282f505d21e5c0da884d0562065414088d7046e094c29585af0f7607243fd81d51382122443048d783f61c443a788a3036a21340ca847b106e336c29f81f30566159445287198a462392388c8a3036a21340ca847b04aa096441b853f103e07cc1598565114a148c2898cc50853368c1148e18856721343cb800b000e227c08280eb1a3a323c1148d0e836b06542b388a5056606d446b8cdb0e9e1c4412c84288e230acc0ca8567114a06d446b8cdb0e9e143c10c881f0a2e3edc44841b591460acc3cb8195058e15cc44f8699089e159c45284390aa227f441b8cdb056e090c3a789ff034209fc146820f103d06862e1813f0b161c4438c8a1113f604a40e8804b036a06824ffc5c3027e096412d881f0f760a342c587110e3228444fd812903aa076402587fb13aa1f6a4fec567114a170c163813f046e27ac11882530a5616bc33d81c9047a09543dd881f0ff61d3c14682bb03aa18a448648d793d619ec214c8a30a26207a159c797032a0b1c2b9889f0d32159c4528429056620da34cc0e301ce09cc14c877485670adc22784390aa20aca315ca8b17dd10a62b9889f0ace229421c82c7027e11ec2a8823713d608c42d7867b039208f4451881f0a461fec289828d057632dc2e1858b19fa1c640dc89fb0ff607440e442b3824e10a431541a184f616b43fd41959e4a065446b88a70d320acc46b88a7057e06848868f2508f6002c23b8551012a3f5c05e80b90ff609541d38577109a09940ba81270fb618c48688723114213142d5499f90ae14b442948d7832a3c9446b82371186230246bc1951e4a002c7eb80bd017209541d3823305ce0bac0d3899f11ae14b461c885691af214c0ba88068d9b1b34102820718ad1b368398c10847724544bc820512290686792819504761b3446b800b017202f412a823305ce0bac1e781a7133e002c05c847b03423544703819b073a3ee413e89fd1675068600580b908f606740d08d4d16460e747dc827d13fb01c4840499f8fca14b43f048d787ae32fa461c52d0a62210a460c8c10a6620fa366c3291bd508ee0ca8f2508f6002c23b823b0d9a3f5c05e80b90ff609541d38577109a0ca46cc817503721f6c4cf8df08d9b08dc41b83290d7f32f41148d9888a711ec0058453017108ee45381951e4a11ec005823b0d3202e47dc84538832034c849889106322ee440f852514f61eea1d9cfc7173d08ee11d8f251fae32fc792823b1fae08dc41b83b31e5e0acc04b80dd0e9d08ee1d988a7032a0acc8868f250aa21fec11d804d08a508ee15f8b9f0372132c391863102560254114823a88a70acc78087fa87670ecc45381951e4a00a42298fd70d3308dc41b852f1145114e15988a7057e44342a8804b129618c439185ab0982001c03087fb098a22840f88f8e8767001c1d9905100c10ece0ca8f251fae08dc41b8d9b045232fa148c257043107f61c184e0832b06547928e02832b0acc792800b032a07f434c83b304be002c23d839d221a154411b8291108620dc46b87230c62114c4a586bf07a20ca48258db88d7f412c6e34453a21a154411b8843057e0a4412f800b08f60e7409f847d01c61afc6e38d7d1d3e1b340d9845310220e6c14a81191072039c3b246bf8052097c0fc8f890cc91a66792800b043602f467682231b8115b604e8265109907f6792800b032a0acc0fe821b017a15b4426809d19d915b60f98ced012e02743a79093103d07f679281fd1cde35dc0ce8a2083fb3c946bb820518cd0656159910d08f6002c23b8551032a07f42bb856d017a210c41b88d70e461c9438d8631105a444408f899b10220a0415f85c1027e09944a5804b1f6e08f412d8f2f13f606d461e4691840e152a2b6c47708f607f42bf841d032a0e8c1598f250016154411b80951fae02e412a823305560b9c175856d0d22099442b87ed037206dc5f546919a8a09946e881a7033a1f422b6d10d027e306409388a7101a215c460862d1422171420285e90d5a0f6c1c686a50cce07d414082490ce6152c0d982071a8907f6792800b03fa0ece63d80bc83fb097c0ca82b3221a04fc7928551046e210c41b85c1057e235c39187250c620a4408f899b10220ecc4a5904b0096351468981fd03fe09c44fd81d1036a071c3f443b3832a3c9411b82b3106e047c4cd88110766117e6a28205185d0ece79280290765114e0fe81ff11910ece11b872b127d0a4688682371086235c3918631057e32e460c812b01c6012c0db84530fd10656159813f1e4a002c10d82b7017a15b4453809d1972087422f869101c61afc3f2819522620ecc4154195995206740ca89ff0aa2143c34c88c305223f442c446bf99720a5c16e82e905d60b0c0d2880d029a06dc3e28b8900c605aa34ccca9053609cc67d82eb033a3d3a348c25f114e0e8c8868c95024e3f243168cf50bd21a44287869911811a46654847b08ee340c8988ea50d7e10747c6445f88f611dc2bb885703e6117c415456d8746443423d84770aa2) (ReplayFast.packedGroup 6 0x111c4dd845106fa1e421d4c1410f12214c42a84550b8a101422389ba850b0654005852b050a02f487e80b8850b14ac10f83290342065423d800b046e0a141c28fc91f260e742b983a9023e0f5c1ec89750d7e345c3c3882d01ca1d924bac2270f0e20b43b280e51a450f6608c82ef1f6d0ea629583a9195e089465f43a9846e20b41d4878705620f64537805313fd0f663c38455009604ac417862d08060c7435683d8850b14ac11b821f065206840ca869113420a144ba83cf1456019c8ac81a90f9d28ae5c181b713ff1fa44e3c2d113dd25d611b8cd9105e0c741d4c37d10650a1639583290752068210fc1a1032a11ec0058285017a087c194827d1f7214fc348858d13421cac1c383a9965a0f5c0488dec870f11ec0058fb90d2226844178419063244cc1c38ca119b233341978cf1092e25d40aa8a62870f20d423d83cf070e332441c83a90aca148466e458d88f614fc0058fb906521a4420c83190b1a331c6548cf5138e334a4fec3310f65271e4ba90930756081440d458d88320c644e38e210b1a37d24e3c47b00163ee417f83d10122382a348ccb10d220f4c1eb8db48d231a4473049a1844a08a4899469187a236e22a2ccb1226a33b210fc329050a15142a584810342047c00580bd092e12440f789a10d22101410f4691934215142488195050a152c0d0811f001602f44fe8691138e32b24fec5450922065414281a1023e002c05e8cbd138f437426983608d23089466f90dd118a134c40381b919fd087e0aa85310486331c65c8ca919be153410f86fd14221a44398874508aa0c740958055804e06dc02a46918a9a1c1c30b86fd1642033410280110d2205ac12b878493430a1439f883f049e0684203878708aa20bc2a28497092207bc0aa81950a96120408f800b017a268441988c509a61fa42de836705760ba4025816b025600444e3862c93430c7465e8c9d14ce0c2436d48d78a2226fa389c1ed02d51bd60dc8b868a9711ec29f454583420a1408f800b017a11ec29f87130a8a05bc3d7877f0f821ccc15b84050a62090c5538cc7197232a434886110dfa032c2a582050a1e08543d6469188aa2844355812b07be009c0db90f28a8b0a140d0811f001602f465780110e2611ec142853f0342047c00580bd0a8a1bd4663801b03da05b4174823d04ae268420380cd0c2e1c1c4fe88d7107e1a4440849fd8f421a443c249a1998e1cf41028bfe91af115410f840722a61844508812b009606dc46b81c7100d235e10e821f0c22185c50887070256049c2a581b704ca081c0a78edf03ed1bd614287130a8a068408f800b017a065423d8329003607b40b6825711ae32f466183cf19823e4c1ce85650746148c66286f517dd235e00382250f0e1cfc41f882f1022081410386db090620ec47e84d509a61fa4030883300a62da22a2c47b0a7e068408f800b017a06546548c9b1946089441f87af0a8a329c0f6816d0652095c61a8523194215947c94713850a068408f800b017a0554388c01b08a72a6c46b8710823f047c66d8730850b06840ca800b059a0a1417a823d04a6094412a80b9046e14ac2d7827d0392125c1ff84ff08a6006c0ddc713124e06ec54d88d782b232ca0ddc9a117e6235c0ea81b9037627f404c87a10f0a1e7c2428d9f03fe27024fecbf30e7a1d4c3a884850952367c38481ff13f5235e3c180990e711c4e388871901321e843c187130f3d1c663a987510e721c4e2428d83037234f2388ca9b1932057465144538efe1ccc3d4809908a632940dc8c9888a71ccc3d687c121c2330c1028b20850b0654166847b001608c405c827d1f721064069832921260c645dc8525092e06d43e087ad0f721ecc55d89b10a2a27a43378337189d06d623d8525063206d44d8893110bd06d63bc847b0a4a0c640da881512da2aea0dac47b0a4a449c56082051036209c1d883ab091239fa0d0c47b001606d405c81a104fa3ee422941a1832a002c0da80bd059a02e412a82330b5e06843cb82cd046614ac4518f850ff60aec2e2813f050a09ec0b5827f0f76093447289fb0e12125c47e88a113c62182142c7fb050a07b43dd806d0e2213e42494711885206dc0de913c885310a40ae815f17211a660db81bd1b9510a65cb8159174d0a161788285084e0ace248816e850b1fec1948797000e1eec14284f906f60dfc430888300c20c5c4c1805315090a163dd88a31142124c2428af103722b1a0d0c195001606d405e82cd0172095411985af050a1fec0d0806b047308e43898b9e847306dc0de8da083431e5c0ca800b036a02f416680b904aa08cc2d782850ff60aec4518551047221342b385730f96229444f881f08720a34289844f0d3209240d0423984be09940ba87db130e08e4151c07504f508e640f88a308f6002c00382a50546229429180fb0a2608e4604428580ea07220dac19508f60a140da85b1046214fa0dac8a3046e20dc14281b5109a1e5c0ca800b000e1c442148565113e041415980eb095910a611b8837109a11ec4528719103e148c0f9851308511c664528797046e20dc04b874f109a11ec00580071336123c448852101f61dd428880e5095a346a388c285036a21343cb81950016001c388856511ae1c6424780fb22461dd238cc8a508f61c6440f48d7846e20dc42687970016001c0f9881f091e03ec3ba80e50de1))) (q (q (ReplayFast.packedGroup 6 0x21643b585fd10d117be24489310bdb067457744f18f761e9c3db841f0f651196078857c88771f7c25887e287b30e0c1ec441f863a4562200c4690a9d0f6623b837d05460e2602c84e486ab002c0038f770aca040a156c829102e1f242fe8762851b0ab42ff428587060274142828d1dcd0cf62448dcc854711dc1be89ef09c90a3623b828d06fa1392146c09d05a627ba142c09d1dce0164130426d86aa10dc7b5426186ba087e23b820d870613920eac09d1f92038c16982330aa20bc413f826f02da055c41b884d11461eec12182ad0b8a23940d08229044e09b450c8f60834337041118d5502b638420abc0950d22068478f81bb044620fc41687af0b8a1014126826102b6055c2a684f10c5106ee6fa83d11c15068604a8b2d07ae26846b18e4902b61eba0cac4f70921060e37a8b7c824b1ecc10687b6820f2e940ad8b9a813b041c142821f0342065423d8125051a02742d885af0a7e072c1188253047a094412a8497003606ec04c840703061dfa0ddc01b092e1ccc3a9840503070e0c0dd409d851a04940838285043e119c0d08195046e047c04e825b0032037a0b1c31d12f5027611b849703060cf4008809d0f0e1e8420281630f0605346e684890f19058e12182d10396071c26a81d10f3e12140b182231c21027624b809d107e10141c489ff049a00440ea83d904fe0a8c2de82eb11fa20ec2428163036e2f82151c5b305450f660ea82bb049a171409f89fb0e1212a41c1883a87130bd417782591e5e0e2219ec2370306125c23380df05ea0bbc12c8f2f067a02741c4c7e91022069c3e781451a8a06dc5ce433d8f0e1e0c8a7814d056335140af8dcc851b0494083821f0652119c0d0819505ae0b4419e867f06ba070c26a82370922047c035838100ce037c0b7831705de069c0c182b1013a1e343c8828d0f010ac6419882f0f9e0a3618e8b491261060e3d7809d0efd04960838285043e065409282d705a20cf433f84d5092201ac67c845302de4382092c195138e04940838285043e0ca423381a1030608dc6638ca919be32e45c48389004e1fa43f68783100e0adc12181f304ca115420290f30fce049c3168f5b0162033439c4183824a041c0d0819508f616c42d7853f0462094c11e825104aa125c00d84530efe1ccc3d887ad0f521c9c11c818302ea099421d8205193226945bd4125820e0a140ca847b058e0a3409282b1100e0e2429f823104a6095424b87110f810e2665c81b717110ac61468107050a0ac2146c21f032a0b1c083828505ae0a3419ec47b0b7a07244f5853e85af001c1be8060824b041c142812505630a340e54125834210140928449043e11dc0ca847b058e159c083828506520dac15882d706f20dfc87484e50d7216f421c853f13d608c4129867b047a095400d81bb0e6643841c442d7880a1714224887d0f1e33b43f98439027e16bc15d83690c66014c43642b1834210142e28125032a11ec1638107050a0ca421b8ced0b5e14fc1b4823104a6095424b801b08a61dfc3db868d0f5104960ca8573058e159c142821f06d6068400580070f3622ac456813f08aa171420282b110ea110c23286bb0bde17a42e58823052a09cc07180fd024e049424782bb056e012c1288f2f0fd10ac60d081950ae61e6c22a88ab043e0b1c083828506f20dfc19e8f85051b19fc6764107850a087c233836b0342065423d800b08ee154404a80bd01720b3412a82330b5e041c1d082b10afa0b5c4e685c30a460a343cd88ab104604fc22a84050b961c1c361843f078a224a146c46706d610e4146841f080a10041ec441f827e10e422485c30d76459c2f483d90b960f1440d43d9878a2262146c7a10f0a101414685cb0a263a4a158c2cd0aa2159c1be83811f0a0e0c1b58bf3000e0184356800b020a1afc20f833d05621e3c3c687910f3e1e0c21b84c7149e30a2158c13f07b2212443680eb056210dc2f643d9827e0f643f687f301d63bb220fc00700c222ac3d0880711160f6609f82bb00a618cc5c5841f17990cf63cd888710c622a419e880087531dbc3ae42d788ce0dac23d84770afa22b445e89cd08921714202852305ae0de41bf8f850d710b5e3d1813f10fa10dc8b383c51135041e0ca800b017a0b3405c825504660a1410f81a1000e15442b2857307520f641c082d7020e413a35cc7a3117a21a444688b310160cf6241833c85af1c5c00580bd017209541b582d70f46226c3be88bd10fa04fc22a843d091e171435d88290bd2442a16bc717001602f405c82550bc60b5c22a86ad0f421d643c7837b091e1e7c3c687850962120c35c42d7801602f405c8255012a0dac16b80e3085d0b7e2e1882710361e1440a851114e50b5e23d85210016001c16b848f1e3203ec0248b1f0ebd0b5e2f182d7027e0b7c3d087930f0a172c2888e928e2f101420088988d5b1154228879085af170c2f184650d761b0c2f785e90e2e0b5c3d085cb0f090b5e09382d705623f0c2c545e3887e110c43743d988ce11ec0058007085e03ec51383c4875306542b98565001602f416680b904aa08cc04a8285043e06841c28fc90c8e0ea435f83d90eb21df409f84550ef617141b583db0d56178c22183810ed90f66005908100e2045a1d4c09506d60ea41ec845501ca0ac4093862d0d5a0f6c35fc4050806219a1ecc14106d61e843d185c5080a) (ReplayFast.packedGroup 6 0x12f42a5914b047a100445b80a70a9e228443288890ea21c14009836f0d26283a45bc405081e2182200c3251146219c3a990dd00262b82053c40110ba20643eb913f028a029a200c23d0a9e1c142f5869305ea0ba41b8860d080213040e487f10ff61ce40098a0e897b08f439987b70f4e1f043df90e106e2076c209840105ea0ba426084c703921ea206cc0d9097a136e14284db013914b63a8873509661d5226dc2f500b626521c4c23d0f821eb43ae87c321c2133c7ae43558b9a1ed206cc35504a212f417a82e9050a027423d847701b22484292813902760efc26d801b092e140429683890b7914b617a84970a020c941748477116e072445c87910a59248604e82ef01b23f341aa84bd05ea0a1423d84770b3603e423088ed09b63e84494871891af209c3b188291242206c22088d691cb08f43b8889b1132111c28989be8e3311dc1c4415fa1de44643a540d986aa094425e82ef05ea069c1748285013a11ec2a880e304fa0ffc4728f250b5e08b45058711039213f42918bf302be1c6440f87c910321d8c412882908a20dc425980d88e33124c60b8969099e1c6400d8939957603043bc415f892611ec2918939069a018c49389e9157629040af87a6924f20643f387ad104a131c4934a41982e05148674939892611ec29182ad182e27a421d887b10ee12143da48e5850a02741aa84bd05ea0ba423b8237025a071c47285bd09ca24a624b850091cb0a1425e82f508ee13a427e8493117235d400d89270a590d5625e825d05de0bd40d38285000e0d5400d807f009224e41a44355801602ec174809d027a01647ca88e5050a12f412e847b0a7e0bd423b82150a420d5439b84e919da13f445c84931d0e385c6ea8d91203e3212472c00b01760ba4494809c915b239474344bd85d202740058253017624a425e46ef89fa22b225ec32505de0bd40d38007013a0a1400582571482012419f8253017611ec29f815505d209f47ca813d07fe3f24031834902de120418c83a3077e12442cd84eb097a293c60b86ef0d9a08ec24f8a508ddf094c4bc862b1b3608a4377497992d225e469b8b2d1a9925e64b4823b12f22cb46054a4f903e20444d0869092f325e44b48209165a350a25ecd77149e305c24f819d0979293e19287c91316067472946ef84ae094c11e883f0f9e20443b288410a2606743774a4188f6094c29f825705ea0ba423b807f00f605a402c805b0a0213942de88ad88ee1394194847b0a7e1cdc45c88ac850b0e0c14240f985de0ba423d84770aee15d407c8272883f107c3a44a2b82aa286624a89ff924e1db46a0815d1b0526ee3b78aec83cf11ec23b86df03ce15dc152827a92eb0b9c82a4925965606745ad476f88f611dc07980f10afd0a1614284770ede0df4270488791161214444476f813a0a14443876e91cb37346c38af516b205640cd8548918721ac43284c50fe123061658fd48e6f1cdc46088a2915b385c6c88e57190a22ae102898a9153228c445882721ba1b34479488786fa218c45c88871127096c3464887892214b42a58e668a5b124423d853b0a591dbe23d82850a760ca404e847707020df4248831709c21dbc00d886311721e44296c7c50f821eec870852d1d0d218e1678f848f23249c8718d828edf002c31981ed02de02ec0b6806b1d4d1cde46188a70a5e20da319c2cb1ed1152e1e088af090e219a1e0c48509122192142c09d05a60a1429583830a960f0439b846111da457c26d87910c661dba411c24f16411e6e5748ac315891db655c8925159118ce1a8801b09260ca41b5847b0702019c0368059062e046c520829f054e29a42918633083e07743b68a968f2307b44b5476f8ede0ca400d806700da29043be476f86fa1d2239bc3c1013a1194153876f0e6d1df6249838106fa217418b888b0f6e1f5c2f7c0130bdd1dbe033811c8edb004c8a088670eb31214239441f8e9e1d1420f87348e6f0f0404e8465054e0b4c1428a0b09b609ec03983c1013a1c9e75184648e2f002c00387368e23002c00385650ace040a37ac75f0f92022439a45cd8f7e12d43d344f18876305a1e0c2850a960e0c2d7852b013a0b4c194846708f6001c1c0837d062e124437a856509e2148c2e6804900ce01c40ef88ed02de0ea47e483c1036a1f043d987ad0f7214a43da45cd88f60a142a586f50aca027429585af070613c4291838109220c5c1be8467001606a453685cc89e30e041be905f06520c5c482849117e6086c169836b03f6094449d82310bfe06a404a80ab0c5242740a0844702de13c4388842f070a1c5c430886710ba10148134717861a449a388c12d0cd601da37ac3830a9612441c0831706fa027423d800b000e11dc1d087110afa3d9c02487cb0b9b0ca4233847b0a460f042e686f50036094c84e46f582de1bd2388c00b08f60e841c1828509220e0418b837d013a0b4c1948467000e159c081846111da136c033806d00d609ec0b68591054a0a841e086f5836a13c22a5c54b05091afe6ad819b033a2c4235dc369111220ec428882503e623ca35cc33102b236da232c47b08ee03cc23244b1890e12c425bce4d06622bba21dc4b708751ab65998b2902b229f22ffc1a90bfe2232346c1ed18ed18ce194806d00d6019c0b581a909e118a63af911b22b117fe45287e3083e21a226dc47b09b517f623d84770fa6)) (q (ReplayFast.packedGroup 6 0xa141b1408f850a09f420c847b2126149418c80a7013a298404786910b1a04441c388c0811f11ec29288a3106e1dd4448881f011e049628a88ee8223293c4bc8229165a2454105866f106900b61538464802b02740888131014e04b41188fc901c60a1413e83ff0aa2055c00a802d0ede049413d8065069a0db44518775114e220c3ed85eb10e5049623d84770b222a52016c01502ae143c23d809d022204c4053812d046214fc192828504fa0ffc2a885bd051a157c13d802d04fe16440798521083204940b6816b09021244031841f0c5217fc48784470556093c4df4125850a055c23d809d022204c4053812d046214fc2de828d04f6164429083bf04fa1064192801b092e075422981250f7500560ab847b013a044409880a7025a08c429f80150b7a0a3413d82a5053a148a00ac47b013a044409880a7025a08c429f83251f9211dc39b81e703d6138424981df035222e40318dd51cae33fc7408e87002a2bea0abc47b013a044409880a7025a08c429f83251f920a1413e83ff08ee1544126873702ae079c78c81a103d613840ef88b91cae441c67f41eb88f611dc86881eb0abe15da0d0c47b0a7e1cdc4518837114e220c3dd881f04860ae422b91310b521c7c0d085e9090215320abc09d022204c4053812d0462093439b876f050a09f41ff855102ae228c41b8775114e220c3ed85c50486050415c8457051e16a438f87250bd227ec2a681db090224d44504157813a09343b7847b022204c4053812d046214fc1928fc901c60a1413e855106da0d3403280630abe09ec0b5805904fe125c0ab83c086db0c9423d853f0d221cdc1ff8007009218342a2805906da1f843bd803910f50db60038049064a1a442a283ff0b8a090c32c87d70ebe1f1c3ea87e508ae050415a84c906da111479a4659864a456488d8141051e00e443687f310fe115c15a84c903a62322306c83f1066210c3b287cf106217ae2e2845706da1962126c2150499151658e8223167d13ee11181ba87830f0441687e902ea1f3a1e0c32508f614fc2a242ab900e214c0ba87e0849b0934088809d026211ec053812d046214fc38c85bc849b02740538111026211ec09682310a7e16f41268465051a157c13d82a9050a14040d4806321be125a146c47703863ec2126c711054e166a088c3251f92038c142827d014e027423d855105560b4c50581110832034c05583191772424c52884970a4a03c423281b5054e1ebc3e087ad0f721ec413d85c50d2e07441464111813a0aac50582d3050a029c00580bb046616bc088824d0cd613f21d4c2850cd613fa126c0a702220a14248866b213a01f2088c2ab014e0274169800b141602ec11985af03960254192828508f604442878525077e148c2c8827b03e2124484e816f049a0ea41e08205124d0f060b788f3121244943db43a982de438c6b8424d892205bc3bc87330f82438436d423b839608ec44587490fea14540468921037a2dca11dc8f304761b341268921075a081c60d424d86a6297c5ca4111801602741558a0b0176029c169823309f6124484e816f1f920a1413e841b078e0c5c19285af1152072c29580e307fe265403c81e9008600cc38883a9135209341e0854d0d261bfc382913f1e1217ac08888b30c1a202a4d4c7ad099e305a27dc00b013a0aac50580bb014e0b4c11982850b5e37dc005809d0556282c05d80a705a608cc14285af092e13ea155cf2505551bbe0af89a90e790aae520809d0ede3f24142827d014e11ec23b8a6114a204f48b082ab05ce0bac167857714ce29bc377851f04211bbe142847709d21bba539c317078d29be20d827c94cf0ffc20c858d10c222443ba88a711061fec0a0844106de115c2648a7494a30c9423d800b0176106406983191772424c24b8525036a1eec3d687b30f6e1d743dc831d011e1b3448f4a41813a029c2958a610e6d230629588c10e6d283e23b84e10396417c45c8c2b16e230fc4f3c2251235029e4f38fc9014e0a145078a4101ae09f2520c25b092e0ca412c827d083206d2507c0a7050a09f412d87bb04aa1ebc3e0853101aa16324f3c0a705d20a1404e827d01aa04e24b6c013126225b439e49bb892e2aec41387ad102a204c895848904ca2ab2458c8b10d8e1eca4d0c8130f9205d43f34929984e212c3ec81750ff124866418e15040a363a45bc493116e1ee444c87f9112e12144f48d3d036e2e5a45bc9b1184e27a452f815b036e1ea2349c32915c22bcc4c544db91721e42200c00b017611ec29f840109b61d4c39e874b0e7e14540af88ee89b7136c41f8811106a14540468c8689b7026c65c8993226226a43b14401801602ec45188371122207c28a90ef11dd036666f91311315029e17782f505d20a1404e800b0aa2069c06c80a709fa19fc349890f09a6136c13e825304ae0ffc05d8f9501c63f2407980f113ce1cec0a188391156100241cc83f107220c42e28941106522ae19286911342026c66f8ca9198e22ac4c94693813a26ec07c44db850a0bd449480a68803228c44f888310e617144a040a781b20bbc04e80a70b36119408c40a781b20ba404e800b014e094c200876f1f291006005825301760bbc04e8a0b023a1244031816e814f0364177809d014e094408c876f05d211ec29f85bd001602ec50583b70e31029e249850f05de0bd40d384db0036) (ReplayFast.packedGroup 6 0x16407c847b05ea0bbc03f81ab0022006c12b8525050a24a40ef871108ba11847f0809507d61cec06486131e1212cc1128c6689671d9447b882c8897016c00a806d064e119c2c28417082a016407c83cb08f611dc274853d0896006c03184b3092222e484e82ef04ae04740ef8c75190a30fc6158c1b18aa313425bc2251ad112ce225806900da016c23b805909d2119c27e445d870e247c3ec444b80b611dc02c84e9002a01b4233858501f2036c221c1f109f9036e23d853d08ee13a41938491117205bc3c887af0f8243843e2852f1d0d01b602c805b01f209f41c0838300ce01ac0a08261062e01b445c847b092214f40b787910f8a1ebc3e090e10a5e22b2036c47700b6005413e8381062e0164130814100d6019c036838308f60b4c773849102de036c05683f1025a10bc0b189190afa0a8413d81ab0783166c28784bd0f361e4489f91410e75058e0b7831708f642141e1808e81b7005413e838305a612440b780f907ee11847ec842b07ba058c06d83c104b9058e17781ab01c60e0c248816f07020c5c00a847b0aa21c442fe841f1e5a0ab429184430a96449c56081631261110e3e0840f0711107e1c18381092205bc18b841f0886112c3ae87b500721e9a225c4910a9612dc5604443870612440b783810a5a133c21d89070efa004c3b684c710ed107e248816f083e14b426780131259107e248816f0d5a43845ab43dd8016001c13d855f005a040a1edc48b08f611dc230903b0aed0f0614f8119042a147c23243bf893e0c2c25f43bd9346316a1d4c79121c2399a1cdc47b0a4208521c3cb0b0336303216ec223044a208a14ecaaf033629da147c223044a4092143c83f091220ba142c727022d092e3eb87df09861f920f5c1a9160624948368b3483bf057c377876283ab1de435f87a681f300544ce80b5046e14e4165823104aa0944129801b01f20bbc4f5870f014e09f40a083f71fb2166c28783bd034e0df424b838307b2218c26d84bc82830d6c19340a7892e11ec20a83e707c60276292808f836a07ac3d64015811e027405381410cfe29840ea8015050a09f423d800b08ee092c2c88fcd041e077c292424b88f6002c29085230832083c1738f94811f027405381410cfe29840ea8015050a09f4047828714a20464576829904950a1e23b846116f204e2125c1d5002a11ec23b8f80811f075400a847b08ee023c7c0808f042a0ca404e80a7028219fc53081d5002a0a1413e847d08f6002c23b82c520760b747ca80d308322ee47ef84970aea06d426989a8811f005404e8aed011e0b14760408f842a0ca404e80a7028219fc53081d5002a0a1413e824b08360c6404780d31772125c4dd81b511621ebc3d881f30f59092e0ea8015050a09f404e847b001611dc0efc4190176118482041d582820054142827d014e027423d800b08ee0e747dc83bb0cfe298405d8f9508c240ec173903082830a1413e83ff014e027423d800b0aa2075404a81df0a5605041c28f93073a3ee41dd83b91206085429d862706c215cc124824b1146209c86e824d8d9a0a3c6f9424b842a092c452881f109a172c14385130dfe1a9c2c58443069221ca125c24f042a093414e88150496262c066893307b90a762898869111a0c74366828f91c63522126c90d0dfa1bfc35586a707ba0f6c4c5845d08a2451c2c5888c849308543a787530e7a1d143aa87490a260c743668df282830ca40a0416395e6081c1988e508283027412682d3002a11ec2a880a7050a09f40ea81df0a7e457c476852b07fe0504147874f0ea6092420d874502c61c4c24b87330ef2122414e86c7040a082449883bf1b090a76897912a82c71d14008909d00b612043a4836f02c50a3e04e82d3002a11ec2a880a7050a09f40ea81df0a7e457c20d82d308f609f40ef853f22be23b404a83ff051e1c4c84e816706d90a3e295847b0036125c14787b30ef202243b5811915da239c5138a72851f07ec23d829d00261de455d828f0112148c576877a853b1f043dd805b0f6e0c7422883df0d621aac7a886fd0c6a172c3ae8aed0f850a3e1238abb019a143c30b87071219050604e824d05a6005423d8551014e0a1413e81d503be14fc8af852b012a0ffc147829d0282209c39e8815049e092c06686170e0e15342408489213a43c2125c01100261c4c3d64141850a09f404e82d3002a11ec2a880a703aa077c29f915f0a5602541ff8987041e1f2c10a866b1f6609fc14f82a10a1e0efc1c3801b092e0ea45f981410736219c3f087c1115e22f4259824a8737050c486824f0dfe1c1c38486a70c2e03341cd84cf120e004c48b8845055e27ea1cdc58910d222cc12587c282831d4c39c87450e5e1ccc3a887410a5a05041bb82af0c290e1e0b6836d89fa124214ec11110350a3e04e824d05a6005423d8551014e0a1413e81d503be14fc8af83a3083509362a8809d014e0a1413e81d51e4a077a0f5c16f042a0c6455d88b10d9a07ac42f896d0f7107ae4d886a913d20cd43d941df88f6002c5308ee701760ca47dc841901a6424c4608bb9092e06d43dc87c10f5e1eec3d687c522160ae47b9844a83ab027400a846108f604e423b903b0afe0b9c2bb828504fa11f4005842f07360eec2cd41a190661fa4264884282af16bc119401586520052088c47b042a083c2c88520802b005404e805b002a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ecc3da808b0616312c5488545066a0d7c62345458a8a308a1eac3d510f515160dc8c4c85bb011418b819322261fcc3f887f9100e1ce4185808b181e308c5488c3300261ea44cb90df05ba094c3f44529808a0c5c0f4819308ee25f403e837d064e13940a384bd0fe22e9415987a9092a01b40ae8982897b0c9c25e84bf09b60cc40dc8ba089b706e45d144bf90ca131c42e4147950e2e6c5d58bc1179205640a389ed1abd12f60dc8a8089670db40b7448b8a964382236c47b08ee275455985b321a21382232c7f1100e12243d4444b82de437c24882ef1c25107e0dc8b9087b706e45d643c380da2b1c56d84a320510a7626585a70f4214bc3c3423b974e06e45ee41ab88f611dc2ba8a090aed069e5da8b97040e2f7a09dcd8b07f503e61f3827c8193427417781aa80db10a45424069805a002c00385670aca0412016c0c9035201b400a806901920a141c0832708ce2794016847b0aa204ec071842b01e60fdc1fa80ad025e25744f780f90e2217f4248823a81f301a400a802d00da032409d828508ce0c9c21583f501f2058e23d853c827711dc4f28137151a04ec476842f091a02b427282e705d222e41f88117041e077c6038c3f04ca12ca064c069005a001c064827d0702058c02480f31419058e034816312ea04ea0b1c041002a0324036827d064e00b421583f7015a01c41c18381127612440b140c9806601b4016806901f2005423d800708ee119c1ff8415082e0c64193829d01c610ac07983c3012a04bc1f589ef034e01242c381e90022006c23681df07b61c442de88db09ca1404240810d01921d1c3a9872f0e7a1d2c2948744821b184c30b8f090e0e04343b1877b07aa1dc21edc15500d227bc016842b00da11dc24584e903ce43440b488b91856321463a8c4d18aa30fc636832f1ef50f0e7b782ad941614f20d3c015082a0c640d3429d802a105c233806d00d211dc546813b11da13a417482eb00fa0db484e406d80d200b400a837d04fa01b409b83e5085d01b600a806906fa0a142c2827d005a001c23b80f306ca1acc1f483b707b629ac27190d11d6500b614e801500d200b41be827d00da1dbc1db83e90d650a7600a8069005a0df413e806d0016001c26883e906c50a2e42f88970516206c44c848311c90a1613e8417053900b603680e300d2005423d800b000e11dc2a8802d08ca122c2be84d105a602b44f7828504fa0e041c183d9064e3b9c7b383f1092201242fe823b883e006c84e82570a460ab41e18c1704760f7621d886e850b01a4036802d09160b4c4f780150016001c23284d1015a11ec23b857d08ce0fac2de84e512fa07c400d80730abd00b60368015050a1c44016838100860f0634a8319146100b6034828505a600544b2806d005a0e0c4be81f100360f74039c1690a0100b603682850e2200b418b811d002a0a14169806913de11dc2728a0b1dce0fac13e849107e601b4388802d12ca159c039807100820f740b783c0850b11dc036806901f211ec2bf82c513de0a1413e838107060c5c225807101b5112e03482c513de0e0c45c8381062e0c9c23b84e9002a259414d825f0ede03e41e5847b09b6166c82f81eb0896157c03b801b0a7a12440aa82571cce14941d184b30dea456425e84bf1f3a350225fc9611782279c6f244bd92c238da259ca0f1909112e1c18381062e01d406d428580d211dc23d857f058a27bc00a896508ce0a1414ec07b00f207b400d428580da1dbc034801508ee11ec2bf82c512ca1054233858522c20fac1ff800701c603e42a884e9034e161c02484bf0036434423688b903be30fc64282251855069e233834880db01a423d8477027623b4162857e80d3005403684670b0a0d2400a806d00d2018c142841508f6069c24b83bd0e26149414bc2ef0b350a361118943103607cc42541a780b6112c14285650ace0054036841700d2018c2338585082a0ffc2a8816f034e1f043d987b70e661ee43d887b50f7a17140a1830b128209946f041a7802a01b420b806900c6016c02c844b00ca0a142b382d321f20c9c2338415036a1de415081a71276140439d81190a9604b422980c115d10a1600a806d082a11ec290841700d2018c22582d321f2016c1938215050a1c4c24b808e850b0054036841508f6148410a8285082e01a4031844b05a643e4233858507fe016407c855105de08f412e816f09020a3404a812d023209cc0ef88d7228e23944d8891f040e1c5a146c01500da105c0348063082a11ec290821501f209740b7849100ca112c16990f908ce016c7b785af09f90a160348065034e00540368417082a01a41cd847700b6018c22582d321f211ec17782970e2615f4053842f025a3dba034c1a9002a01b420a847b00d214842338585082e085414281df14621afc4c087d30fb21f843af85290f9101a600a806d08960b4c87c805b064e119c2c28417082a12cc25e8d9b09b6151413d81ed00d20a3424b88b115a60a74895854914ed151615382a10b22077c22e44db854a06aa25ec4b3002a01b420a8111097912fe39f8143107112f6259805b08ee112c2b3801500da0b4c87c84670b0a105c20a805901f211ec292828503be1c44230809507d616f427285a521a24274494848118ce089441f873f102220d428a86da8967005403684670b0a112c2b2856705a643e420b841507fe) (ReplayFast.packedGroup 6 0x2a4016834b02be0d3e1be827c82bf002c20b80b702bd0d2e4a680a885bf166c0d5429d83c205ac17481c884df06dc6a041d983b202a41be81ed06da05b4177811c83b3005405481d9047f006c10cc37d22ad07660ec80a883cf15ac13e41d986fa458a0e8c01501520de42c2834b00860054054837904fa002c0168417016e057c2c2834f06f207b440780630965057e20a8417042a077c1e5801b092e029c3bc87af02370b7c47740a988f611dc0548f8505ce166c55940a98152001c0168061008a005408d8327022607440af81da83a31fa40f387ec82bf0c9c0ec815f174a292c005814d0446060c05b841704fa0e0418b89050729069e0dc8bc082bf1f3c0ba882c8237001c0168061023602a452580e3001609bc0af823d0432069c2ee80b703a208e411f872b061908fe00380610472060c1118ba483a3001c0168061001602dc11f80450f8e1e0c3fa87e903a2201c39c84590b8a066435b423f97222e4c0ed910316f50866003802d00c202a45ca815f0152046c003802d00c201140ec87c70f061fd43f481d1100e448414484590b8a096c35b873883b308e410381d8834f001c0168061008a1f9c40c878510221f2441381db027e0adc22c81d30b8a3e2c50881990ce5057e054811b01c6001c0168061008a08642af81ed03e2057c0d381d903b6081c4128819102213d43d641db883e2e6a0ecc3db17c9069e3e387830fea1fa43f387a9100604fc15b8459047e0a248878a110251057e5c9823922421f9a054c007005a01840548327022502a6016808b015207cc23640a9805a022c08d800700c2011405487830fea1fb415b829d03a2069c0af823d047e086416e41d1808a1f1c0e881d903b6157c3d4880312fa05a447e429d805a1e0c3fa804f0e523bca0d3c7c7051211b20afc02d0f06116409f8551119220342b385731016200440387f10b8610e41b7840f0cf902a6016808b023601140de82b502be069c3c081d301521dfc0a68dbe8153011401687810aa207b42af823d04b6095c3d0873105ba17140a18413051219cc054871b0bd20a743d2907f0ace14ac2e587a2834f06f4016808b0236001c030804500a61f5c0d388890786157c1ea82b31116002c00c816910ba02dc3a48483012e33da1eac7b7092605344438dca878706f40f68fc50f6e0b740a681451a81069e1c1897d03e213fc2af8169092d057e0af87888237046c1c1844282bf014c424411b834e001c0168061008a046c1e1815f171a2e6c5f28265040e07dc39687d10fda3adc0bc8ed68787001c0168061008a2e4c11c87c7033a2eda0afc15f07861f5c0ba87f487870f0c3ef817510050f0e26387e903cf07cc10a87e682bf21443f684c71091046e1ea859b005a005402281a707aa079c0f6849102da095c16e800b02de006405b82e9064e022c003806108f611dc2a8857d0aee16f41e184fd00e2123408d86bb02be305c2768c6289fb09f42c2869507fe0f8c08c89290516057c146891e87870c9c1e185850d2a04644f4815f21cd0f0e1c0807102360f0a0f3c4910116122c0f3846d842a0b721eac015005a0c9c0038061008a0bc417783d5053e12440b6848b07860e0413e841713290f0e003804902260f0c0de87c70fea0d4c8ac43d5834e00b4045804505ba0bbc178849102da122c0f3c6990fda44840f98d4e834f001c0168061008a079c1ea846d11720b1c2b3827305e20bbc14a849102da122c0d382dd037a241c8908d80834f069c11d87e688db001c0308e97009227921eac015070209f420a892a872f105c29e80b71edd079e0f3825f000e00b4030801500160e041ea827d0782105420b804307360e5a1eac00700c20c9c0898bd31aea0a6c13982e904320b741038e7285bb1f9c40c80530f09079e1938007005a018408983d50b36001c016806108ee0c9c08983d504e60ba410c82c704be011400a847b0aea123474b800b000e012416e80b70d1a279424a81e687ab097c022802d002a002c00382f105de0a6c14a8299009201ec4f2807716fe0b7405b8019092a26a42a583c39d0a34d46c186551d050b7646782dc872f02dc16ec1df187e30ac5fd8f4916e1022e3c3883300a61fa2022c1e90116011416e8f3d21390b7e19d8c43187630345f7895718410b760d4808b00e2455c00a41e78916399a022c4910352022c03881e9008a13f2089c8f304721fd2022c1a90116018c16e801500e2434413e849702d2105c02084150736077c23d8525008a236c1ff8481002200cc01689751c263d9c0f3827f09a6044c40c8785102e20a422c82de82270c5c1cb8113181e30cc1038c4e872f1d143b5854110bd044e79d81130c3a188450885e907861e4c3fc88811096014c22c80e5072d0f0e18583d485bb072c26b83c28117112c24b81a905ba05941e18067008a0c5c020801508da1d743d987b50a5209f420a84170f72122c399808b0616312a294c1a905ba05941e1806703d21402236c165078606a40338041008a005413e8415082e161a1e1c46d03950b760d48045062e07a40c9802d002a0f2c23b82dd12fa01f429482b3092a0df419384e50a921fc440187a91262121c56089ff0d720f0a2a4c1bd13fe1edc029877e85bb06a40208045005a005400382d700c209f420a841705ba112c24b85490b0f1de449d81de8a930c5c3ae87b90e66)) (q (ReplayFast.packedGroup 6 0x9f40fe82a904c507f61ae81fc862b01dc00a841704b61fba154c2c321e90a2e03b8065023700b400a85b30b5e0c5413e4055802a0154092847708f615fc0058007005a03ec022848d023610ba108cf6905ce166a092c07700ca00b400a827d04220b9c17882ef03c62fdc0b6411b8632119c1f183e5069208dc10a8007009200e408d884a8073001c0248237042a0f5401c87cf0fc204943e44039846e08541c3833b10221d9401c88f882371f6440d883503e60e1a072c00700921afc3ec4055801600b403b815500ca011400a83cb0aa216cc2d78f69062a09f41ff8415082e0c6405b821503da0aa408d849102de0cf41a884df01ca0d9402a83e106c5015602a892881cb0bbc10a83190016001c07d80631462166c072828a867b01dc00a802d008a01942d985af062a09f408d849102de105c005841503da08547b480b705520c641ff800701f611ec23b85511ede13941cf81c70aca018c1458a3101cb0f5421d84f1180a1e143b180e51025046e00a802d00ca01dc2d985af062a09f420a800b1ed2105c05b821503da0aa400383cb09a61354030833d06ca046c045436596de2dd45b38b7316c6255c5b2433d800e01840b4807c855301942d785b300ee011400a847b001609ec0b682a9092215942698339873e3dba18ac1ed03c7119c7b4800b032a096c05b835907f506560ca816c80ef085403b41ab8b86171445e415f88a6453c04b86c70ea61d1411382230679023e28b90ec80ef01dc0f881ab00ee0bc4047802d002a09f42c28415082e057c1e1800b005a02dc00a806501520ff47b7835f03c622da0afc02d002a10540af825d9fb204620d5c07705ea0bac0478065005a002c23382971b1606aa03bc065002a01dc20b825d05ce0bbc13e80e1052f0e0c138c06b0545097600a8077082e097413d827d00ca16cc23b82110586098e271837b09d10976047807704ba019400a841706b200b423d800b000e11dc174823d01a202a413e83f504c60f242cd8391062e15f41a3857b04e5098e00580650982011423d839f1fb2046413982110aca0e0c18c8497137622c41b5800717e6122c5348381135201243bc914b21ae13cc4eb90c9163e1bb4141826313f5097600a8417035502a623d8a5680ef023c12e801b001600b405b8065002a01dc054831904f606ac0af80a702ae09c419383e106be231426988b7078509c603b808f04ba09ec00a802d001602dc0d5815f05320a9c24b801b014e119c0548319008a0ff47ec89bb0a0226a43bc845312da03043a241ab80ca005423d835914ae0fea0abc2a7035502a60328015001610541e483c506b20c5c1c8897f11a60fea03bc065002a11ec23b82e70b6602a403b8415078a0e4483a40a9803611dc270816509c501de03285b3011e11ec29e80650b660b9c005802d011e02dc26080150aa201dc08c82711fb20b5426b8f6e811f0194260802d002a11dc2a884970152055c17385b30592138c274837b0d2a244403b801b02323f640474157802a055c20a83c9062e07461c0827c82af0054488801b00ca02a424b821b07960c640ab87ad0f821ccc3dc8abb011a14548728c2d18ae1b5c6274157802a24440548779036a077c7ec8aed023206ac177815681530d641f383e9046d01de18c801b092e077c3bc90e50f5a1ecc3bf87c50e021ee43ae8a8f13d20ce4204813f08b6132c22088f480cb011400a8065015223fc0e882e905ea094c12a8077052e06ac00d827d0d2a0ffc0ef84970ef213fc1c44297852e07420e4c81909921f9a03bc1d105de166c01681d105ea0ba40e482d7002a01941298255003623fc022800703563ab403b41d1802a019447f80a9043601141e5847b000e11dc0e882eb05e227ac11980af07d60fc413e836504be166c0d58575083a0f140ef838118ba012418a8ee908b90d96032801511fe0744178821188f611dc81841d183a211dc23d806504f60b0481841d988b604aa0e8c065002a00b423d800b000e11dc173823104660fc40e8829b054e413c2bf41d180ca0b9c119801504620fc423d84770aea300c2bb40a9802a11ec23b8fc504a2147433d82110a720a842bb406581520df41b280150152011400381d103b20df413e84170092018c03282e705de0a7c15387130356029c2de406583b2018c032836d04f608540548045000e07440ec834b001600b400a837d04fa105c05b841500920c5c1e5825d023205bc7ec848103ce231c2de83c315760f6c12f82891362030c20fc20b0cdd030e18b8c271362247c48a83d5223e081c3c3882f1dd227c422780c285131f643fc8793106a1d2c44c889d0512074c15b841e87b7002c05b83db0fb21fe441a874b1132227446f828903a6107e29785c513810f6e4a189b10e76030448f820721a90f0e00580b70f0a204440d873d072b025c4a1436d83b200540548045000e07441be827d082e018c032834b001600b405b841500920ba410887130232029c24b855f1fb2261416a873b00d226a422989d314ba24e440d434b80ba072a0ecc0a911c2076400a80a903a20c5c022802d00160d2c008837d04fa105420b815f016e055410a828503be0e541b68b12872b0c5c1ca85450786251c1ea830b00721f4a1eac215102e20c4092887a87873cec3b543958f8e1d8401c87f286db416c58684a3037211aa1a5c1d9002a) (ReplayFast.packedGroup 6 0x16042c88467082e01b44d1820e80db07ec2c283cb00da006c12b909c80db0c9c003816f00da01840d888b517e6122c0618aef1b9226246c040c382de0c9c06187a70fa61f6456083bf1261030e193819d1aca2adc69e8d5d033e065c198878d10ba1d1419084590d6d01b60b7897d00da122c5ed819d172d0196797820e80ab051c13e834f00aa2574032804b005a087c797847709c216cc119801500160c9c14b813a80cb0d3c0ab814700ab01540328045005a09f41c08007018601840a08f8500d6019c24a82d103a21e9c12589fe83a307443db888910da12d40eac9370d59074624a831703a21ed443b887f098627fa0e8c495218a173425a90cb10ca0d0c56040c38396030c3e3415783a213040328045005a005423b8157028e2574270827d06d605040358067062e0fd40ed81e10aca01a40ea87d50f1e21d442380eb163d078601c801508f611dc4af857c83ab12542608039008a00b423d800b08ee15f41cf83a30a3e2fcc53481e1096a07520f0c7810fae1f4c3ee87e1027e1164207826c83b7125418b8045005a11ec00585670ae60e7c1d181db087607543d387d30fbe1f8c2588ac083ab01148ac893714f22cec0ea8b2916862ccc1028a2483b7125418b847b08ee1f543da886d10ee1e3c42c887510fa45644eb85c71402116456084390dd60cb4361415784fa11dc1c184e109ca16cc4f7406d8f4e1f4c03684291305015623b81b1069e01542728147870609f202ac05504f9046e107852480ab001c01681b1069e018402a8045002a0f2c1c081db023601c41c18327062e12f45f1819d028d046e18b815680ab06c402a811a832b0df410f411b837a02ca072cbd3016706dc6df40a9837a09ba032c27d06fa046c01680a9036209f416b804500ca0c9c0ca81e1016612d4072805307021e3a0f0c02d008a0194054827d023606540f081bd070221b425a81b71b9d0786016804500ca02a413e811b032a06c416b838110da12d45d481b917c506560d882d70f021f5c02984c717a5046e01680a904fa011403283830235055e0ed8f2b0faa30540a1c1b91749046e0d882d70f3e1f7c1be888900a6039679581da8153011405487c700ca00b413e82d707020e0c1be80c38fe6200c3fa8327096a02ce0598e3f06a639aa059cf2b173102a603281cb053a01de035827c80cb11dc08d806504fa07f41bd84e303c23cbc4b54065823609f423b84e109d207f489c8f2f1331015613e8477069e083201cc07700aa07b401c807700ca00b400a85b30b5e078c13e405580ee00e40728064807300e410a807700ca00b400a800b082a105c0ef80550b6616bc7b480b7018607b405488c5038e3dbc0318fd9022d02a60228039042a005420a8417024a00b406380c30022019402a85af00ee16cc7b481df063202a405983c304fe0972092c7c90e6a02343ec40c7827e050c39840c3801600b400a841700ca01542d780770b663da405b8039042a10540ef871302de0bbc248811909a63f647b740b380ca01542d780770b663da400a8417042a00b405487851022209c39e87e7056e025c2e281d3016502a6005802d002a105c03280550b5e01dc2d98f69016e00e410a841503be0ffc2338045157602a41f08fd9022e2bb4031804303561acc061873f0eaa1d2c3a3858f0e71030e0468793106a217c44087f911360adc04b836f00a6178c8b240a983da08540ef8f6f07fa134c1af849100f605b402182ef0b36305c296843b011a21ba02ac039042a005420a841703be031c02a82e905bd0156005847b002a00b420a8039042a105c0ef80c702323f6402a8397023a01dc0328713213a01bc248827b0abe135c16a405580aa01dc23d847704a60e9c108857680ab00e410a8015082a105c0ef80c700ee019423d84771fe602a44f5825305f640c201cc03900aa031c06140e584c60492063c2e702ad030e2cd8055007211ec23b85750fd615da02ac03900ee0194022802d002a0f2c00585b30b5e43ec02a80c305ea0bbc12d825703c602dc13e84150b0a04640348fd907863dbc1fe84d309be0d7c248892906ca433460b40c3802a01942d7805500ee43ec2d98039008a00b423d800b08ee030c20a8417016e1c4c10a81ed0022427413d849104fe0a9c26984d50afa06ac7b7842b018e023c6208c1d181231fc4779096811f023c8768511104d031e3ec8793106a1d2c3fc82b703a6031a061c27d03da065202ac0650b6600e414c82730ace01dc1488a0904be16bc87d8015008a00b41e5847b0016015417a825b03c602dc13e84150b0a0e7c46383c31ede134c1a48c1701860f7202ac07703da157a01cc07700ca00b400a847b0016001c02a8315007216cc2d78573051643ec07e8415016e09cc1cf81ed05de3dbc0b684d3092100e602a807700ca098c19e82c30072094c1b68f6880730cf400a802d008a019403b8055062a098c2338585058627bc02e81ed082a11ec0058007072e12e413982ef02d6018c518803901c90cf600a802d00ca01dc02a831508f6002c003847709d20cf41af838705d20bbc1298273016e14f425c83fc870f019419e8015005a011403b8055062a098c233858503da10540b580631462039401c83a705820db67f98230807311ec00580b70a7a00e219ec045000e01dc00a806500aa098c0f684670b0a3acc03d426388ee))) (q (q (ReplayFast.packedGroup 6 0x3d245c544218002101c0c9801504ca099c64b85d5171d101e00a84350326085c6d4884f04ca34520bad0f71065049609281b102ea1cec1e9c84b011a204a1c9c52f1b490de62978cc686171fcc3fc830b0fe10c8e00a8432832700040c984a50da6263468c42ff9092223c2aa888c85fb0934409411388ee13a408942779f3202e20c9c0151c0900161e980051d62182474d832306a209da01fc5e100030bf40c98de105fa064c6d3837908de000417e8193007e198c17f8e1f044a088c71780f5895e332a01fc2fd032603d413282671a3e38c401f8fc886ff08146294143837a050a1bcc19305fa0de40dc8da686f30bf40c98e2b06f22efc0db8da686f30bf417f90831c3d064e0c9831686b3005435e4301a14202f2131ca5506b1068e54181b71589064e0d1830103260bfc1948e3a83270e042c281928347064c1c091510631064e17e82ff1c3e0de41a4411795ca030462c4109844617d207fc07104f903d617e840705fe0c043128e3a81d706dc47d403f807e0f841ac803f07c209f4131803f07c209f41f6803f03260c9c1bd849105fa389c7158e2d1c5e03d4714403f81d6064c17f80ff18a6358417f8e431c7e082c084819d007d04262bc825f06fd03fe07f82ff05fa387c1c8831881ff0c0417f8e3a81d70c0417f8e3b034600540758fd90856105413e81090d7a41fc2de8ee705ce03fa075c2ff0a1a0bf470f81a3002a10bc20a839104fa042407583931dce129c7af410985fe0bf42108e1e81d70bfc6918c5305fa387c00a8b47022e04243bb80eb0ed215c47af442f85fe0bf418c8e1e87270bfc17e8e1f082a09f41c98421868e0c5a1c9c2ff1a46314c5a3811702121d6a0d1c5af0a7214ac18082ff1c76118c1f181a304f900fe01f859a86ff0004237819d0c9d068e17f82fd1c3e390471f8deb062e09bc1bf8db31c7a088c276883c832710bc0d1801511b2064c17e84391a3e10bc48283ed1c5e0fbc66583cb07262efc09084211bc10e4e21c842f0346141400a89050a420e4c29a419395da0bf421c8d1f085e24141f68e2f07de332c0d183cb1bc2241400a82fd044e110c0c986f30a6a2efc090842088870004237891288733e5c21741a3885e3e5c0d142739f4e0c9a0d1c42f05fa38a448283ef07da38bc6658b4105fa35640d18de1044e09cc510442f86020bfc71d82fd085e3f6c203440984521022217c42f062e09f41bcc379064d10be17e84068853056c11a442184ca1082212c5c9142a02da209c3e904f9103e7818f6502ee26aa206c2671e91102e102902082c3104c2f480b102e205840674409824206dc4ac4407860238921eec49f033a17621edc4a5014900de01b851a875b142c1838675117640bc822419186a619440c8406d879e0eb403643d5894a0894133891a877f0484371438985fa403a1c3c01513910db60cd81ce827302b409c436b8f561ea40074365860a3cca1a1c0190e7a003a19ec459024d0cb6208840712150cae01780608147009c8324051804e06dc3fe404f80461782026c2ff009a2564051860f0c16014477a404d85fe0134347832300a6013c404404d9dd6287402681528643285418ac42d02090bee00086d3030f061c0bf89508517089414542df82b60b7a172c49f1c510b7e763900685230c04787428b9dba3d62141c225200909ce62482051ab109be24b832b0921069e13781a7174109be0db81bd1b5909b60208a5884c73dfc193425d881a102a122c023142508ae120822a82270da4089421183c61bc2106c08911b907f617f8b1483f7091417241e3812a12b2047c3a3011d078624f85f283b30afc0ec4191894606420edc2cb22bd074604090be833318f4301415d810202e200bc33502ba005c770411185fa1742036c3010bb501560148d28807308145cd402d859e0b2405b401588f6005401c8055082a1494036802d222e04420abd09d008b0d2c26b8490805b00e423d801500aa105429085910a4a011420b802d0f8e083c3f8873904ae268c00d87a908ca004c0cf402d807211ec00a8055082a14842c88525005a051e12b820e8277031c39887450e9623443ab8b3d0e8d01a6120824f107d00b6016801500aa105c06383ff0072143c02284970036051c1f383e911d208dc0e9815717e6122c034813b0efe1f0439987af0576093c2a780970e12328c0cc89fa827701540cf81d3002a105c01689ff02be004c09d419f8bda2ada0afc2370e62057c39f406982ae015400a806d08f600e420a8521008a119c2c2800708ee0d7c271834900d22bb40248284832f057c3c6415780aa005424b847b0072105429284670cd614020a3c055092e119c0a3815703e214020abc01500aa11ec01c84150a4a148420b802d001611dc27184250b66159476783fd016e0944119414780aa119c1b0806c8277005402a8bf3005a105c063803908f6105429083ff0a1e1e3443288670e8a0aec262824f0a9e21ac384856713f60a0c42240c395821ae4498406d802a015402284670b0a105c0168477064e01b402580c30276125c00d897d028213942a44141892e1f1c40387390fe217bc3d4413b8186005402a803908f6105429285210b22119c23b825703da05b413d84911bee16cc27440c3802a015401c847b082a1494290859100da012c032406d802a00b40228055007211ec20a85250a42) (ReplayFast.packedGroup 6 0x5c2057c03501ca005423b80af142a04a402d84e8825302bc08cc05901c902be00a8217015e215c1718015042e02bc42b800b000e1e2c01a80e503261fb403082d709a63d0419188bf0b7221441ff884f105a0ba417581d7089e039c0f180970ada105c3a040e7802a085c41687ed057600d426080e50096064c0058007025618b431780b10cb6070410e814d0f621a340b589450e8502be0058007002a085c3c580350982039402584770b3a116c15f80e7023220b411b809503b218b431786310162196c39185ab02521fb403082d709c60c8c427855310aa43443e881d3038202bc4cf884c815f00d4072827d07fe005410b8323109e0d7c04a882d0016001c1e580af07ca1d0c2c288531af23d5c12780cd0dae3712094c00b000e005410b878b01ca012c0738119105a08dc04a81d90c5a02c431882bf0b8204fc01a82c91fae070c1198f69015e0bbc12887b10e86214c40981fb0bce1f440d287668233005410b811881cf00040058007002a085c3c582bf08b600d426080e50096064c78587230c6207640948095046e20b404b82230ada1d046ee8417005212941e68132806b039400a8217001600d442681e701ce212419283770b6e215c1a58139105a02f4299813719bd0d2e00a821706ee16dc01a884d133e0d2a1bbc52b01ce00d4072847b0422150c09c834b951a005410b80e501ce084442b8035109a2124228804b0fda342c15e8f0b0e421a6c1ab88448423005400385bb14ca24ba073c035002a11ec8228015042e039c4298035109a20b429880e50016084405e805f0fda00d400a847b001642c41208406867b106484941ff8b8a081c0ff8bb08423000400a8217006a2134073882d0a62079c0c98211197233fc014902d20d5039e072805b0436079c00a8217006a2134072804b032611ec00580070f16115407385bb10ae0afc0ec86310e460a742958f0b21624124203429d80163d3411b40e7802a085c01a884d0016039423d82e905921fb416b829d046e02e4073868d0742213c3d8833d0832034c1948497212606d219ec0e5002a415c2038f57048206e41e78e5e853b005423d904483cf005410b8035032611ec04a81e7044620b48228236845708dc23d84610a7504e6003813900c1079e00a803508f6002c8588406806b005410b80350fda0394532885703ce09f41158849070601ac428829d098628643d8422b869e079e00a8217006a1fb41a58015042e001c00584170e8600d43f68a6510ae079c41682b9045611ec29e84151ede10cc1cf41e7802a085c01a87ed02730b247c2403581ca001c0d88035133a018416b8139046e43fc1b04139806a03940d88007133a018416b81e6817f006c05340358362039400a8217006a1d0420b80bf026604e413e82d306ed04ce16b827c817f005410b80350e8220b40a688930f6100d600a8217105a0ad4072819308f6002c05f8035016e04cc2dd8857045609f41bb82250a7a09060dc8e74845702540c98015042e0ffc1f483eb07ca1054218831910a62114427852f04560cf41208d211c72108c719433d9a4a39642118e4a84830904198832f051d08ae1158db1066236e201ac015042e20b40c9800b000e0cf404b8223044e1e2c230840706ee09f420a83e3063208446ea80351b610dde00a821710ae06c46df8d0b098a21241bd8850867b064c19e8cb506ee32640c9820517d90dde00090b6867b06e400080151a02288c64940998016001c04c8742843f0ddc2418472823f336c08f874e81d3216c0a840e5843e039479780e902ae059210fc0e901ca002c10f8421080e0cf413b841306c51086072801508f6002c85886e506c50cf610f80e50326005410b833d044610bc22e836304fa0f84210445d802a085c072821f067a064c111842f08f6002c8588420885f20b421782368133213404c878a885f0d8c07c8328867b005410b845d0fda06dc5c2421f86fa0392074c0e506fa09f41b18417065101962d6806481cb110c07240e7802a11ec00584311f7209f2072c0150866002c0038015042e03a43c5884901ca11bc07389c70fda014c10f814317a5087e20b821f04f9039e072846f082e005410b884f1092002c00380e90f16116442b842f057e072c797846b098220b419e87230c62039c06e433d802a085c78581198a5e214a073c0950b5a0afc00a8217067a039c08c446f802a085c424884d001611ec1d0884f064a3d5c09bc31d108903a609b8015042e0c8c42780e501d223b442b847b015a02ac4268543105a14cc6988e7b08463982074c47b001604dc05683a081cb005410b847701d211bc24684e9088621243f68d0b01c912360058477039600b450f446f802a002c47680b908db172405b446b88ee072c2d68f2f1bc61382217c015042e212423b87ed09d2342c0298bd281d3005410b800b000e10bc221874301d210cc42740e9802a085c424800b000e04dc3c580e90fda014c20e846b105a025c5c2446b802a085c424800b000e04dc3c587ed00a611ec1d084770b9213a46858bd281d310740058007002a085c09b878b0b5a10e44168097192203a408cc1190ecd11760c98265032600541338c968887064c00a90da887327ac4e5442f826e101c00a84350326085c00580070842213c3c5842f0872108c671840d179910e65ec812119dd10be20381931922)) (q (ReplayFast.packedGroup 6 0x58600a842c81cf00d4005800705de04dc073811980b6018c10940e781ce037c08c87530e7e04dc3a082e900be06c400a847b0b7206943ab827d0a5e10543a5816104ae1cf429281f30a2a38620b0c497222a1ccc1588aca823304dc0b0849701ce04640e9c7790f621ebc0e1813e834b119c1ad83fa8233058407390b90231039e09b82e900be06c401a801508f6002c29e85bb04c209f41f180e68233000408c8497026e0ba400a85b9034a072441687af027e024422941c9953e44b454e41a5892e04dc88e80c100b6114c3bf87b10f821f1429791108233125c174847b0232071429e81c90d8e44740d287c083932a7c89587ae838b125c17480150b7643641af848b11622b420d2c119002a16e454f87c501820de20b0c0df026e0ba402f801508f605bc12b848109220e0c86c827d0a7a0ffc20a8161034a070c22581248387447c8318992834b0bbc00a847b0a4a165409b823d107e20b44088843106a210414085150aaa10fc4df4171802a0f4c0b88811105620a411182250aaa341a0b8c1f3011a20d20b0c119027e20b4409884b011a0cea09fc119002a2b341338cbb018230c208cccab157e0304610405f802a11ec02e805f0232037c39c81610fd204fc0b7871305d2095c09b880709221f9c3f690d903e6203429e839282c327ac4dc813f8fe2002c003836b092e11940098ac6826704dc1608230823301743f8804b006a038c008821900b61ce43c18411022e05c43f44117856e025c4a4916880bf017c1e583511df2055411f83cb06a2017c77c8155135e017406f873900b61e0c04b849708a50116022816e81bf0d1406f405f822e046402f8015085a36cc094c3e120ad017e02f8035001604a43504119822e005408c81a50fd2037c39c813306b60d7c07c85b7100e20342978c2f197203045654133995a025c02d878281bf005423d841701be09f482b83fb05d20d7430d4119822e016c03182d70266161420a83c10616369a08bc015022e04fc82b835b06be0f8407c85690232240c20b87cd085a08dc02d806302521fa43c183c1100e1ce440680970a5e0c2c669413f822e04fc02e87ed0432006c03181ed21a645643e34137802a070a08bc13f002a11ec0d2811708ce0d741ad83fb02c2005423d88cb0fd9045e0d2801504fa105c09b811707c2046421681290fe21ce43f48a9f00261ea40f6816b03870ba417782748253005402f9104822f09f420a8137082e16140d2812900ba1fc439c87e9154208a408b412988f604a209bc27d082e16140d2813f002a11ec07c853d20de1fb43f887e9119604dc26984911541069600a837d034a0b0413a81c185de08c209fc25f027e0df40d2c23704fa0f8c0c9c035002a002c073417193d608dc0b1852b002a1724025803501c6016c00d867104a605b41be8695100e1ce440687830902377c127894b0da215320b1c41700ee0d1209fc219027d0586837853c827f097c08c812b026e01743f4413780ba016c39c80970f0504ae00a8cbd04ce3382094c3bd008a1f9c292824c823300d400a800b20ae0f84073c42d00b61a82072c7bf0f8a130c3db4035888600d205cc2a1073502be0e4882a806b039400a821708f6001c01a80af017204a42da811904c209f4073885109a6018423083eb1ef1039e00a8217015e11ec05c803501ca0464130827d0cc2212c1ff882d0fda0ad4295804b0326002c003847709d6075c2728323109e0e7c2038223029a1ec402d81ed0f16113c09580e70c5a095c2f488532216204a08cc015042e00d409484df109213544288371015e02e4416852b09820394025800b000e214c12181190f16116442289e3206a1bf2094c0b902c602ba05cc0af0a5600d426080e50096064c00a82170016001c05c82db05c2214c09b85c9133a215c3c5812908b61fb478581c50e3e1c8c2f4863103b20254118867104aa09443d8874310260584104890c826f02e40578035002a085c23d853b026e41bc26987ed03ae214209bc0af006a11ec29d85b50172039400a8217000e04dc115823100c2094c26a87b103ba214209bc015042e21240578035109a101429584c101ca012c04a81708173005410b800b000e04dc42b85c9109a214c05c81db0e86118404a8405015e00d429584c101ca012c00a8217027e21240b8c84508a20c741ab86af07bd04fe057852b006a130400a821709a6214410f88448173005410b80af026e215c42985c9109a10140728035136a16d423d800b000e04fc11880b902e20984030827d09a61a347dc841901a60cf43d88493036905c6057852b006a130400a821709be135442488510d1a0dc43d884a9090a11a209fc00b000e005410b878b015e04dc42b88530b8a1724426852b006a1304072804b032608f412a825104a61d0c04c88130f6204fc15d87ed09be1354424885106e21d6209fc455027e04ac3168a11016219cc10086d4826f02bc2958035098203940258193002a085c23d800b000e16742e081290fda0714429853b133a1e2c09f845b057e3c2c38f87230e3617a431881d9012a08c411e825504a219cc3a1881304062432094c59d015e14ac01a84c101ca005410b847703620af413084e90646213c2268f0b0e3e17a400a8217006a0394191884f04fa0d7c057852b08f6002c00388530a76105c2c283e3108a1d0c6e28f57065e) (ReplayFast.packedGroup 6 0x11400980c7022e08dc067819303da04f44fa81c701cd045e23d853a819f031c1be804300be07b40b58013065200d411b815705aa04c41b140c7808a00d400a800b000e0edc18a407f802a11ec1188f7880fb099c416404380be0df40098253002a0ba409b847b0a7e16e439b825705ea010c0b4807d00b6047c5ff8cc71a0e32a410281248087010c1be914c8087004c02f837d04a60ba4194849102de445c0638042808b0df423d801300be01fc129853f04ae0114005839d06520d8c13e83bb018e072456b40c7826e0bbc01a800b000e046203fc00b002611ec1ce805f06520054389909d09220df41b1827d06c2016c1dd84d30a7608dc08f87371a06331c6838ca9212a33ea022c05f002201140b7800b002611ec1ce815506520054389849105d20bbc129813706f6436429f827d0e6e0ee41dd8e130e7601fc0608c1f1902321c6459095188501fe5ff8cd31a06337c36c8ca880bf004c1948035002a11ec00580070036017c067823713d604cc2958117073a04ec1be805d00b601fc13e8361018e03ec08a83ff07720eec24b853b0b6a01042ca82151162048c1188a69047a05044d481dd08a61de404c80c1055e1d143a9873d03fe24c209dc4970026002c23d8117073a033c099823700be006c00a837d208a14ec13e85b502460ee41dd82310916071410a8abb15ee04961338812822f033c099819300bd033e02f804b0036004c01a80e308f6016c08f849708a61ccc3d7877f065a045c29f80130f761ecc19480cf0a621f02067ccf9066a337a02fc01306520df41b14043802a11ec23b83671ef2138a009c01508f6017c021837d04fa105c20a84970036059403e897d05d60bc40f489eb0cd6122c09e82750e76149406785952276004c4d4410d804e3fba067c015150a2b1c5688af7081a2a92021cfc1008502fe49b84f10f9102c621d8c7c812f00545af8b3b16022ccc2068b1a80870d3c058841508ce025c02f90b9006a00540058007017e1c4c008909d02ae12042488285019e458409e82e7041e010c268815f1c260122021c47b0a4a00d400580f3131e010c1cf83fd12520c6c086808d824a1cec3fc808d0fcd04360e1873b105e20c403483730c31033e0008015016202fc389909d0922076c02f8467050a00cc0b3848102ae004420a8097217211ec00580e704be058c173820f0a4a165406787eb131e0e7c1e18289128626c4613841f14be009c49f891e819f10541ff803501c60054005800701fa077c0af88db0276043403480ce82c700d400a800b000e09ec36f829901fa01240afc97107c210b2073c0350016001c07d82d503a502fe0588467012e017c00a82e905ea04f42dc807d05de005420a847b04ae14942ca8007001600d409b80fb023a3cbc17a8467217211dc0b4898f00861404271836707c223a41e18c17120e10ec863823903e620c2058c41508ce025c0aa805f21720f2c1a88035002a11ec005800707c60f9c29e8367055a41bc269849102de4274177813704ae0a1407d85250082010c2ca89290786093460b80e9087614b43c7839510dd025e0aa805f21720f2c1a88035002a11f423d800b000e086c21c870f046e27ac099825301f614ac0b5816d00221204248837b04fa03e434a83ff07c625c44c789730a42123c49480e9049a20541a18827102e0dcc127897a80bf00d4005800700be27ac099809704a605ac118805b00c6039a04bc05f046e058c1be827d017e09447d7823080bf017c0588035002a11ec0058007012e14f426990d900b6018c46580e785ce084a06fc73b0dd20aaa04bc05f01ce0df413e84170922427202fc0df016214ac073805f0362005423d853d0e26125c04b812309162b1c5688af7154a06cc88a8223213620bc41f821f1075048e00a838309a613fc17590d8812f039c389849701be02c402f81b1217244ec1be805b01f2032c00987b30efe025c6678aa08027004c22980970f19032e24b87450ea6445439984891b560cc46db40b181ce017c02581a504fa0ffc20b841503ae1c4c24b805b033e078c89d82b50162057c39940b18e2644ec24b803501c601a40cb87b90efe025c091862d0162032c04689cd0f59065e009819683c7000424b801503921ebc143912b008e2bda0e4ca9f03922afa0ecc0b9041d067e0eb81a504fa105420b80e700be06c401a80150016001c23b86a101f605840948361033e16e427181f10b4a074e08a827a833f001c005803501f61c4c24b801508f60b9c17582d500fe134c020848b041e23c439d852503a6164c0cf89a90182114a0ebc1a504fa105c073805f0362005484e805b0922075c0ec82d503b7134c2db41d985ce09f420b909d0902018c00882c7041e09f420a841707fe012c01a80e3002a11ec00580070a4a04742ca80fd03be05841c283c1027601a406781d90c22045c508894b1085075e0d2827d082e006c073909d02ce1204031805b002210541ff804b006a005400580070b7209ec13f81d7052a0a6c14c80fd03be05841c283c111b6076c09dc74b011e04ea0edc03501c601a40ec8653022e1d920ebc0e7034a09f420b801b213a059c13d848100b6004420a83ff00be06c4025803501c6002c00386a101f60dd414f82a702c20e1439d806903b2045c41f8811106a075c42041d98016001c3d087850f2a1e8c0ebc08d0769)))) (q (q (q (ReplayFast.packedGroup 6 0x3dc08a80cb1ef20ba4107852301b204ac17e40d9802605d44c589690c562a2c19d40d580260c9406c40cb88f614fc08f803502ba004c1928073002a1cdc66f8d07198e099c17f8845063a2132061c2cd038101e6009803500f23f4c19540b9802611ec0058415067101f623d841714b614fa039c01500e6030c01a800b000e01f44b9810280fb0584039807d04fa00542dc859308f6002c1f18fb90776106a03ec0730186004c01a801508f611dc08c80d50a7a057c0b283cb063209f420b832700fa0254096848d09d202e40658de91786388471c8e3704ce0642065c47b01aa14f4009847702ca046413e8417006a01cc0af807d025a123427480150186025405c80cb17ce043474740cb88f6035429e8165079604640af801304fa0c9c01a8073082e01f40968477091a13a406180950172032c45c810f03720c2a087c01308ee059408c827d082e00d403980d502be01f4096848d09d209bc49a40cb802a37746dc8baf03fa375205cc01308ee13a400a80af047202e409d822504ce1c0c6eb40b980260054419873f107e210c41a882f06de01a42e2845704ba25cc3b2407d80260c9c18c847b0a7a030c01a800b1ede04f41cf841d01e601f4065810f0172083c09189a30036078c89d82251161043e009832708f614f401a80e3002a14940ef8595038609fc15288330e7e20fc4218835105e20443b287cf06de01a42e284570a2a0934220825d021e19dc0a282f9189d032e065812303be3092091c0b9028d032e009832708f614f400d81e3227604ec02c813f019501f62c08dc102ce00546aa8d95024601f20b3cced18ce077c05c820f04ae006c0f180c102b21cca0b2c0d50e6e057c23d827d02ca059c0b585248087010c453416b802a02e42cc4167802a16544ed82a70801059600a805d0b25057e06a800b0d2a057c2b080ba82bf035434a873708f614f467680d50d2a1cdc0098325002a165c23d853d00e6030c0af814102ae262c0b28da51a8a081c6ec41658386088c70c820b1aa9058e0098325002a1a446d28ddd04ce21320afc013064a0e8c00a800b04fa0eec20c80bb0282055c4c5815f198e382c70e81bb1d95057e0098325067607cc1028daf1099055e66f8db9044637d20a0c013064a20440ba8c591bea08146b540d5823201cc01a847b02ae094c0a086950a7608dc09680d504f9055e23d8233046202d429d4141802a11ec17782510a4a1652073c015000e002c07380348277214c29788568247000400a82231a0e1294133854682330054003800b006a01cc073c0c312e603ea061c0151b11022e05783b3044e060a01cc013000e018440881a1011600e2057c80d100e14bc3f4409d844e08144084045802639d467680af008a117c6d24073802a0b9c2cc405d88f610645f8405b806a0054005800701cd00e601c8b70808311dc27183370662393c0618fe4806f11dc27184950f66230c4ff4013869e004c20b8329006d004e02e81f1069e119c02d801b00e60d3c009805b003601740f88095006a005423d800b02da055c2408041025e04b486c827b13ea045404e80bb082a02e40ef85250b2603a4047c08f0232206a074cf8716e606dc616409d88f61c3c29d86328083004c02d801b02ae05541a78a4d06a200d423d800b000e057405b83cb217210541f583e504363da41d382e701f6083c292811d008224a44d080e90499016e02e834f002600d4005897d00b643fc0e880b7082a0f9409381230139049e1298712813b125c23d809c806f0d3c009835108f6002c0698fb908320cf45dc83190a4a125c0da87c10f721eb44d88c27049a145455d841f13d200dc627405d869e004c00a800b00ba049c20b83eb0849049e02e8013002a002c09388bf142a02f2093c329069e004c23d853f045e1acc0098035002a11ec005800700b607447dc842d217a041202ec34f002611ec02e83eb0a7501760008127091612441a78013006a005400584770276016c334805d21fe050400d81d1016e0f2c85c821b02be3f9446180c315ee167c57a415f93fe2bc471a89fd1c9d0506245849108f6002c0698fb908320cf40da85250f723f94491413b869e119c00984770276105c069832902ca138c1b3413b80260d3c09380d50922119c0058477213a26540b282eb09c608cc1b383e90175035623382f501aa2652093c491069e119c0098035002a002c23b816f01a6293484e911704a602dc05d812d07d60d9c50a84e2824b0bac1788274824709440ec4119811e43b42898898822f005470c82671d21039e1638320819f13ec34840c780023c0a021c89f08f616742a18837002a010c426855b1c3a37741118d068087227c226847b0b3a150c41b82b9006a038c00a80f1023e44143cb8cb9024e1fec0dc91008027010c449801280ff14ec11b40459c06090488140138026010c022834f00bf11ec0058fb90832125c29d8319046e1cdc2c687bb1146218444890930912149440f8d87083e31e2022c0430026011416982c7069e00540058035000e041423d8fb90859011600a847b13b23de2021c0130086011402f82c700fd017e022813308f6004c2a1825f00be05540639161023e1cdc67d8ca91712009c1ee40c780020114099847b0026150c12f804300be07b40b5801500c6016c08f87371a0e32a458e8023094a1912022c04300be) (ReplayFast.packedGroup 6 0x3efc291808f05c6017c18c87370552058c0a0828d1c3101f6112822319d901ee030847b00f601fc01c8079009901ee01c8255009a0b34118807981a609f2026c0390ac20184005847b073a004c192803900e609f419e8bb9092e14840264061a2ae00e2021c03922ae010a02cd1050209010e0218039002600d423d800b000e016429f853b04aa0b34118812d0dba03ec519827d022a034c03c4059802600d4003807b00b204c4030405980f60b24168805880f700e403d805904aa298414e40598e6e016203dc0150b7101660398035138a01ec021803908f601f442688a300b2266c29088910a22045a02cc8a308f6148c02c407d806a271401c858d04f901ee0098325111a2294434884100fa22f2021c07b008601a203ec31d0a62055a03dc1370072004c00a800700c20b14346827d00f601f450a407b826e00d423d853b074e271402f406985863e12021c47b008604cc29f8069026e00e4346805f01b901a60098035002a285446a91050655010e021813700260c9401c8073006a11ec00589c5025a1b747eb867b0a761a3429184d5092a09f47dc841901a601360da810c80870054092403980e6004c23d80390086086c165804d026608dc118852b05de094c1288523011209f41ff807b011e1054481849700360434124877908a6030449c8827102a1224034407b87fe11ec291852b0026022c03d84151206125c00d810d0492114c060893913162b8a045c015188230b46448c1d04ce214c3a087b102b21ba203dc03508f6002c0ef810f01e604741cf8063014e022c03d8015011a40341338afc811b004c1928cc51be6382456a83d101821d3a045c0151aa6099c6c94089846e11ec3878a0b0a7501ee00a811e809b0134021803904fa02d420d404d802a010c01a804d045a09f4005800700f60854335867b091e0eec216810280f7010c01a8039025a0b2c4f78013008600e405a847b002a0b2c01a804d0a7616ec096847709ca01ec00d897c80f7004c0218039016a0c94039847b0a460924026822d0a5600d413e83ff025a025416580e3024e109c0f789990022120403d8033022a01a412682472236033404486e7021501a6009898b1032209c40a824f06de25ea026c0350072010c05a812d00e6004c00a847b08ee28543198a61091a0bd412884e90a46125c00d810d09fe22e44ff4043807201cc0098035002a11ec00584770086025409680bb04fa0f2c20a83eb07d2148418c8a15042a123404784e9009a03c40898069021e045c05782671bb606e47464069802a30b46448b7307aa321a026c47b0a42085404781df0a4e315c60e8c41189e321c25b80e8808700e40398035002a11ec021841d01e609f4026852300d214fc33083e30796023c0ef8c8911de31047a58c6e80d3013401c8043006a03cc3368073002a2854034869503be032a034c47b0a46004c1928737049203540a0809b109a228c4528059903e144c08b404d808609f40398015042a0e6c1dd842c808700e40398035002a11ec0058007009a0854290827d077610544818661142a1cdc676804313e6040a021c7370086123c0678257134620fc417801b22761ebc2448af4809b00e4026805914d50136039847b0a4600e4045827d009a198404781df18c901361ff847b0a46004c00a800b142a02e419283a10e6e09240268069114622944538775103e227c289861e811700e401a80f100e611ec291827d07fe022c295853f0cc203e41f183cb011e0c64136808d1252315c4778c1d189e1b5c06f408b802a11ec0058a1501720e8439b8043009b004c192847b0a4609244558140807301cc0098035002a11ec005800708ee013407e8105220a04dc14c848f04ea148c16382c10a7a13a405b8045002611dc274800700c202bc11c80390116089416e80a9037a374a026c015013209f402683e50859023610a808c809b026413e804d002a027411b404d8002026434a807308f6148410a808f001602dc0268c2d17fa0244620404d80e6026434a827d0186002c05b847b0a4208540478013064e0f2c01a801503be03dc087804d013b0f8c216404d842a004c00a800705c6045c030809d0232099c6628df3177608a402640c3801602dc23d8521042a023c1ff81ab002a14f406180cb021e036408fcddb0233099c6d1410f87a61d0206cc1171c0208940b8873e813b005470d8d05013a364a065c47b0a7a148410a80150196070c41f8841105a210c40885130aaa3222065c47b0a4200546168c211862099c7e140c3842a004c193803501ee077c06180330196070c19d8c208197004c4198841108620bc3b28293088e115c1b786f88187030c10a8b09161623e40e188108187008c00a8c6907b6314a04cc001006a11ec0ae80990186047c29f80d90e6e032c5ff8b1d198e32a412f8023040a29c206cc47b0a7e00d400a800b000e235407d8f7905ce0472061c03508f6002c0038133046e03ec29d80c302390266039803502ba004c192801508f6002c00380d9026608dc4f580fb0a76289c08a82cd042a092413d8253092e006c08684530ef2026449c80c1027e2af44c58ae1203e44aa086c21500260c943d691290499036601a815d00260c9423d800b000e047c29f80d901f604dc46a873719be2ffc6638ca9040a27344c540d988f614fc08f8073006a05740098325002a)) (q (ReplayFast.packedGroup 6 0x11c2044c0010d9501fe003870c80f700044ee4075800e19d2039c007140d003e003800e80d7000475e406980023b8a02cc3f1010601641d04067800e0c1c78d85091f520fb445d853f0b62158c50b823080cb19247be406184e6160a02fc0010bbd01160008ed0807300e4194401580023ffa005c0011a323444684800b1a52056c60082052016401c31e81870bbd002e68480151a22002c18c86250746348c68c805f1a5e081c0228c9107a2088c4d340459a12346402f8d2f040e002c6888045002a0c641d1848100220e140308155180207345318ff11f6a0ffc10e863b051e1462030c01b01a6073202fc01500bb193418b404d80020242022c0011a3234246008205155634440ac900b1d9206144c440159a22013468f8d0900ba348c00a800b0a063464600820507560114030821b1a5214fc1e5838b0d3a407424b405d9a3e002c0018d19180208141d590a7214a419c648821b0c0e3f9c43c404d9a12013468f8d311a223464112800b1a460f3c02e8c00808b0004022405d840a0eac4d3404d9a3e34246988d111a32089400590a5180100ce00089b68033001c311400b9a4e002c0418c9100be3442005cd111a4e00640198d231a12013468c850b073a0e8c02e8d29180208140308d1f1ada34bc0ad9013119a002c33c8c9080c3139c688405d8032349c026850b1562346468480591a5e28a402e405f8002024468c4059800e0c1c1d686750ade22ea026cd311a12344468c822500023004102804583ea3aec32f8e9b02a607d432e8ed302ee052a01ac0010619006668880351a52011468c8d0902b60062022c0591a21005e0608016806b344468c80070002011469780591a4e34ac0268d2d0d7a34cc24e803480bb00041038c01097628b40bf8eba80b3349c02c8d1880b706e44c44059844a088c69883f1192101360008600802b005469740479abe27b40a440459a12349c0228d3107e2324468c82231802254c5314045800e00046938507060e11fc24c8d19044a1b4c775895302a1010e00090b480830004023403982520c9a019c0331a3100d625d8c008067349c19483ef1a2200040488c908033298c600401598020ec410584ab1a55004e0008966801708144b740078026016423b800709ca1384168804104e200e2003c00700820064021803900e201ac0d480970396432c3e34007807201641c080070082006401c801308ee1fcc03a806b0015001e01981a908ee0cfc00380130082006401c807500d624dc3e3800b839616840e34007806601040218039006a00540058007035202c42cc897305360b9c07d806b0279010601c83830566004c23b804109c213941688039002a0f641c082a322860c9c18b8067035239c407380b1008a1ecc3d38aeb126e45641988b42808b000400c8015008a1ab401182451d5e099c6c640458d8e44aa020c04100720e0c0b780190072004c01a80150016001c1c0805d0422019c0d4804511720394125886300d203ec4b980b103a9011601c816f00320e0402e8067035201ca00cc039002606c400c82610706084403388b9070201ac0d48045008205bc0324045803200e40d8801300d60e0c1308211117228aa020c0390706124201bc25b092d006601c8383092206c4009847700b2139401c8381006e06c401c8013002a11ec020801900e2006c84e80c904ae0ba417781370b76166445c805e8083004c11c81b10086282c45c80b30082060a00cc037062e0062020c00101222eaa01bc0390702004c19381b103460164026816f00860c5c02281a71416010401b404d832a00e2021c039070600e4009805b009a0e0419383170922010c45c8061035201c40b783a880c3004c02d804d008622e401a86dd0922001c01c8381002a0184024807112e605bc4ff84cf00ba02cc5f1404380b6010c009800b0396218c09c80b680c300e4021805b09220e04030801b00e727fc032c7a706aa24dc49240618072016c02684910702005423d81ed02de05b403582ef026e095c797859900bf148c59781eb016202fa026c0150b760b4c026405b8072004c23b84e109ca0b441ec804d808600d400a800b08da0572021c03907020c5c021804d00b200660098477007201ac00c804509c213941688296808b1254009805d034e0114444885d0f6e121c34c823a808b017424a8013064e016c02f87b30efe0cbc029804480bf004c193805f0f1a12fc029810680bf0cbc243804500a61e7a02ec1cb092a004c19387f510061fc43d4848700b72f3c73383531c7901360268059870600e2026c0430072119c01a800b000e0134082813701c1013602c805b039600e4233804d063e0054216839107e20c642db801301b5016e01c8013006a1b747c2806900ce0b9c0d64059809a010c0098035002a002c003847709c2139416885b907e210b402c404d808600e4233800b0601011626d8bc8808702b401a812f015604b4021800108f6150c01c8013002a11dc1c184e1039622e439b8dd51d1e2f9c4808e168087005423d8f78807300e4026807900f6018401c801508f6002c29f804304fa16e47dc805a8087010c030847b00f600e429f801308ee13a439b805d01ba0964022405d80c211ec03d80390a7e01cc20c805d2126023c06a81411bb2088c70c404380c211ec03d80390a7e010c039801500163cbc03280dd1f6e) (ReplayFast.packedGroup 6 0xa402f86571d32411c71f90831cd505466f0802502a605420b1c9b508c6338c5018e6082a7420c6f54151801600a482f84dc825302fc7214007800e002c014826501ba3e243328e0f03ed0486094817921e501b601481648043081c4aa40078016009407c8021060600a41488dff000e0e1c0364021805228743438c371bc20eac5298acf00c6008459c40f9804a03e43128dea81f330dc6f08deb0d06420c6ff40f781f62d02053cc4900e62c3a04bc49f18c100860108dfc8067127c0b14031844a3c840198d3f0135009604b80a700620094005830317a20574026801d02e62e12053c025001600c404b8bbf014e2f3418380f915fe02bc07b40a793c2277c2a88b6d012708141d58389014e024c17b40f9825e2db207bc04d170903ae1029070813f029c31e4097806200940058097013e06dc013805f0cae078407c8e5d060e02bc673409f804e017c33286570c9218f40db809f1fea054c635814503e60622053c6850d460c4c188838b014e0e3204bc031012e0814013810500be18f4475814a814f112421b840306e61ad204fc0270e15025e5878105006102560758dfc80a30c0c00740319766051c6fe4025806201440124057801a318c62f838702b6319c85d828b18c900960068057004a2f3c0ad809517a60e1c5eb90bb05162f5204acbcf02b613045b68a4b023d0096006802502de05441c380a280af05c45d940518062014402b808306b2025c1ac80830a1a0e140068fe90cae029c04f8094814f40fc4fc8dfe80af020c02b8359012f2ecc5c28e9f17a5015e1ac8083070a009402f80970c92195c7888057014e06648268cd708c60ca202bc0251bd640fc02b8dfe81e73ae47de40cb893203ca02bc327024206fc02b4059800642ac71d4031806201645b68b851766081401480f6816b3f2c777405980a20c1c018805916da2f3c5d980b5024d01660188051060e2db45d98059016b00740074059840a143402f810d17ae01643238bd5074602d45e8406b844a099403540a781363a6c2958ee50195018628680a7094e01841dc849104fa13e47c7832682df00940ab41679d423a620afcce91fee399a051c09b1d36028c0ad8fcf024e319a051cc5f02de39a204ac025012a3adc05189f902ce0bcc06580b11cf1032e73a816f18c5028e5fa816f19d900c60af80510196009404d803103060544051813f031e056c67281b701f1063e1f8867e8147009404d8e9b036e42cc77e8e688063009404b8ea10a1a0c1c07181930062063c10280a30162027e04f8198814702fc0518cea8063143401883f100b229b47dc82768327009404a8eb7030642cc0c980b11ce9057e01280971d42057c6fe4031862e25dc183800f04fa0d1c018418f804a025c750818e82e3009402f81708197014401280971d4206547d4832706a2057c0654195804a06dc04b8ea103c238fa0b1ce3f0c4a38a2028c051176603745e8415182a2399a028c0510329027e7f486e1004a026c1a981bf008626f404f821b079613ac266854280db380c700806d186d01467f486650cae00940af80511bfa058c132814503ed06560cb81951799065e0ca819682e306dc324865702e1065e0a38e5c832b06545e88a39005206747c486571ff22eca0cac197032906660af8e6a832f0c140128f890cae057c6fe8e99017e39ac0588e6c8197032c6734195804a3e2432b815f1c7d064e7cd80bf1cf106466fc812f18b9063e0af8c6081ab0d4406a4177833a127c0008128829f05dc0a7418386a606e4013809b0bf609e20bac49f012101ee24f807a82e7020400741058046066c08281b70c92195c0a9818903e6030a0b8cefd03c238320b7c205021b0894086410f8372043a0b1c26502c505ae79c8e5482cf0f5c204416584ca26b40cd816383f205340c4416180523e243248f90821f128c087415f836e0782063c1b90946031a0aec49f007d03360cd80cc8263127c098415784ca045a08ec4a303720472021c025008505460ad805081e308940784149805200fa0a3c49f033a037a0a0c3311f3e24743444123844a048a009c19b0025042e133810a827f3a6c75885af094e05440a7821b0362286c7d584e8827b18fc048413b833a02442f2818e8273017c8084137833a004a00cc503026e140c00c85a307e6136445d413787e64112099c20503e904c60478ed307f1045e0dc811680030004207412f8002102a095c0010d91013e000804e825300040e7412780020b7a028c00100a104960008ec882470004321411f8002402a08ec0011e6d0466000836c81470004051411780023bca003c007129d044e00081ae821f0004122410d80023aea085c0011d5d03be00380ee820f000451741058002155a062c001018903ee003853481db000407640f9800241ea07bc00120c903ce0038f1a81e300043ce40e980023bea073c001127d0396000906081bf00044d240dd80023bda06dc0011201036600086fa81ab000480440cf80023cc2066c0011f45032e00085d6819300046f740c380023b12060c001204102fe0008a34817300044c640b580020662059c0071d7d02c6003864a815f001c0b940ad80021b3a055c001066502a60038f44814f001c7af409d800e17c204dc0010ba5026600085ce812f00044b1409580023bd2048c0010da5023e0008f64811b0004755408b8002))) (q (q (ReplayFast.packedGroup 6 0x10ac4da8c67001626cc631405780ae00ce01b8025000a004c02c815b0852401c31b805b00ce00cc74d8eb114c6049c77e821b005206c400586c508c63f22033ce9b19da057c09f816319ad00ce6718e610066397a02dc63f01d100ce09f8a031c75001e01b815b00b2004c0198be900b6128c062800680b72fa413280290bb206745fc4033806e056c02c8205200e18e431d8ea11d6e00cc0428e95001500ce02c801319c602040058f9b1d3200ca02bc01318b900de0268058806700340338e5e806302cc59b402f82b60cbc05a82d8802f02740054013802e004c002802f009a056c0068031040a08d408f90070c763adc0fb84a304ca02841c39090806317e402b807b02ad00be00b8013000a00bc1118c5f040a07d432e8ed31de23992017d08d18be00a413282050271005e017815b0026009461b80f900620f4400b806102de2b3a018c0031bc240f405c81610d4a05ac843402f800a37ea009c013005e056c03d805f1ee23fac01f402f806201641818005004a0144032801d005e017c005863d0cae1994036401380b200c40098303004a0144059801d024e00ca009c031000a009471e8073169a008c009403180b201340358059004a01d40ad807b006e016c01880c7013638bc09f8e2a806f01ec0ad80370e163dc402f8fea80f7056c000817f030a265a01bc05902b604c4002802500f638fc01b871d018e028c5fa8a0318c500de5518a93046a12bc01b407b80b2009403d80fb16322c3c0ad8235095e2d4a03dc063168d01d60358005004a2d3403a80051c7a02645748063004901d6182806480d701840028059025e317a032c0b31699018601180cc80bb00a4005405b81ee387a02cc0051bf6056c0988dfc8027004c8418e66808f414c31e40379c8a03ec5a9403382b62c3c04b812a800f0034638838720d100160238007001a0094002803300b601ac01b805900160214040805c80b300341328029022e018201bc033000a001c01b8007001a00cc02d806b000a011c032805880d70d64033c3871cc10196132800d021a018404184a31d3e0114675405981c6011c02d8033000a001c02c812901060d6409690790651016e0198005000e031401bc00b010a02040b94033800a011c003800d004a0e140018033006e1894032800b0102016c02e83871cf202844ad8c6680bb01740704065801a0994014829100c20e1c0838e7880c339cc73a80cb008900de71682071c52067403d4033800a011c00380370c4a00cc02d8eb901e6292486a405b809a1572019c625000600cc75c8f9a8067390c1328033008900de11280031c5a081c1728034800b011c003800d000a016c01b9039186e380410580cf1bf9016e1c38e02806f00dc023802500b60e1402ec31706320f142338063069900de0238025023230dc6fc83591c0237841d8805b00c602fa002c0070a5600dc312800500ba37aa002c007006e18940128deb06320e8c72a869f0d4a001405c903c806f14ac00380370242017603283591bf1011e02e806701120474003806b00c201d40058085008d0186003811d0112019c035802500ea002c042806102e101d600680b1021a020c0968075093240aa086ce5f094640aa035c0c50016408c0428205021a3892033c089000e019c3128e3b010a0502033c089023a001c00680b100b2020c042800b026e019c82f806b025904de7208e9f19ad04b673a8e9f19d90226003811d00ba000c00680b11c56128c714808d011e02247508ed31d3606347788edb044617e208ec007023a40e400680b11bfe00a409b8dfc80cb40e46ff8029207e380c0dc868b00c904866f08deb093637f202cc0591c49047602e8119800e00de0018de0800f001c012802f00a200da070c05b023203840ac8a6304460474674411995260474631405b986e2b3c7008dff0416016a01bc007006e0464012410d82a2043208ccfd907460c1c059809d017e01345fa812f163102fe6f080bf167103860268aa2806f00dc0128007013f00bc028409981d6054a049c023023100de0ae80370126011e712809915ce31745238a45040a0a0c0238e5c81332b9c012815918ba38ec80386371d363e448418e5e812737e401bc15d0126001c0128ad9189205646f08a630436088c1128ccb1c5e04b44e280b707d600dc070409382ba001c04f80e30aa2026404980eb02421c2a075c159000206140bf86c081272a4c4e889cf0125026661b83ab159e0564198891d05b219040a78098813f057400380e30aa205f404f80eb152631840ac8176813f2b7c6298a3d147605641d5809f200d05f60128deb159e05646fe819d1f0618dc74d90831f2237fa0b9c04d19c505c60318b4a82bb0094030815d00c62d020aec02500c205740b8820502dd05c60b7815109ba017c061817d202105be0318b3882bb01840318b0e82a30e2417d406183220184624812f1bc101860118061025e0eac05fc1111bf9018604b870a800f002c003806106b200a40b74061817e001c03081418016314c6f589911c7d02fe0038151001602fc012404782b205041028a63061e28940238223068210f41d79026817f0c1c0598029060e017c31e86570cca05bc05880bf02ba37f205fc0bf00da2d420b7d05f014905961ce83cb1abd054e090803e800f002c00380291bf2017c32b90471cb905460a8800b004a) (ReplayFast.packedGroup 6 0x9ec1fa90af022a0ffc0528349184e0854438881d0e9a1dcc222820c815300b4006803d00a608cc38780a9003502d6006802d007a014c05b823302d2006a029c2d3059a02da01ec02d002a0c1c5d280ab060a0ff43488a0b110a1e6402987ff05a20272016c0150156028c23a84e909c216b40f289cb038e0ba4183807b060a083c01683fd0d2200f4410402d859e0c1c0068305005a02f406983f481570c14038806306c5029e6d480b08147028c182806306d1028e00a830500c62e940e580a30fee050c6df40a39b660d4c6df40779b5202aa01ec03d1b3500a6051830706060c146138215078e2074053802913d209346cb8da300ee3082058c3070606309c1e3889481572e946578135044100ce06882f505d20054183800d06060c1405d83f5082a006c49e816904ae309c019881c802b018c00a40a588f2029408d40a9801a034412980ba814f08b40688a3e805f0c1c1818009020242a41539036802b01ec0238091005e0c0c00a8bbf010e2db2052c4790a4a0a8429040a385ea0c1c1818f6312790286183800d0012045421680fc813b01bc0e3409b808e1372011c02300bd022e023808a812f2ecc06e807a8113011c0174077808e025a036c00500f5017e023803e80b736ec0028d6e808f016c1d2403b8052366a019c24d005200ca01ccd57000a388a019cd971b3a30846d280471b3d00be01c8deb005e352c04d803b0132018c567403182b20cc47c182d90c6e0e8c7588164805f00545d98de11bd600cc017806d006100be0178df8806337846f58091143a0074028402f805e027401840558a0e017c03b4031860e01546f380910c7e00c480d8d4680ab0c1c6a58005013e02cc044800b1672066c18b833f011601542fb826b1d86311204ecf971bc1026e8218bb2807700ec052408980ba02a4044409787623c8a04ac023143902360118b508113009c851407b80f62e52043c2050711020e10380c30296061c09e407d894a01f203fc3f70a7d013e252804e80fb099c09d407b9e26005203ac069162d00be042802e80db002c0408cbf07a23ce438a406b80063562034d09902e9019e13384a500cb008c0cd805480c30104639405f8776290a021c3310085015e0118b26809f40cc0484047865e0eac502404387561a0201cc013008637e402780470086352c02b800b060a03bc01c8b38809f000c3128de08073010c00280390336043c6ff908301be2eca023cd9b008718940238d5900ae002c02180610026021c18280ef164e304c1d581111ae5011e02b800b008601840098305008e021c077805f00ca019c19483f300d21294133804f040a13ba027c04f161d01a60028c69214e33ba033cb5317ae043c8418e7480cb00141128041214a31a202fc005020a036c5aa40478086011c02f8e2e808f010c02b800b008e018600983051c4a35bc043800501de398c84f8b4b04ce043c0118e5f01ce420c6718329179a0fcc0918e6080bf312402f8e2706520fcc665822312a60c2202fcc49203e03d2023cc49040a010c0028e31044a3ef432f866506521bdc35183cb0a6e0e3c2ad855900d1010e02f80570016004c1828da71a76021c0778b310336309402183ab008e052a02fc0131b75015e3128057006700cc0a4405780ae052202dcf13000a39c202bcf1300ae0b9424f8c6120ce081431f866718d5016682983ab1825015e0098059002636ec02b8df91ade004c0028e6304d201a4009831b01ca036c0b18bcc80b3127c72e40578026397c25180131cbe37e46dd8167011901561768090808700f469d402f80ba00fa014c029040a00ba01cc4a51c0900ce24f8dfc804b008c58c401380721894009401f84460102009c2630025005e5aa8e71009d004e00980171aea352c5938b951a7642b40788d76802f005c0128013003e2e945e9810f15fd007e00980170066007c6df90ad07aa39d200fd0ad003e044c7d4807c803f1284598801f00a900ce6e18e7716aa42b40788e7a8027005c00980259b3638146ff8bb3037e42b470180ab004a0d447a38cbe804b08a40894013802e00940198ba5170a2f645e9807f094242b4005809117ae09a40094033a15a00cc02140559b7e050c08540439b8639dc73d8cef044a01fc021800a804b005c0128ba517b2426c5e94025802e009201ec205184900960128033894a0052012c04d1b85005e00b80850106002c01b805700660fb419280d5004900ce02b8083006600de64f8005195d00ce18d8083010a002c01b8121064a00941a8803c804b38ac24d8e6a802f009483b800b095e015402b89c3083a03b400b82651a9500967d4805700663f647e483e1079201640128d9b023a352a02cc057004a37ec6cd80951a95009682f8057002e35dc0918d3a802f015c0128dbf002e36f202bcba5004a2e52019c00b00aa3eb40194055993e00946574037879600cc2318cbf216632ba019c0d9006637041138d9a806700146ba8d77193e06fc1df402f8412350a014cc0b040e30b200bc0270191004e3338ed8800f0e8c7f34005802600140038e5b060e01640128c5f002e02140978064802f01641028007000a002c02a805f1ff9001e01b805b00ae14341838033000e009400b815b005202e40528f7100c21a3c0bc802f014d00de019803717e9016e01b803300ae2fd4012850d00b2314c1cc83ef215a)) (q (ReplayFast.packedGroup 5 0x42f2803f829a00fa024c023004200ac0ce802d000a02240078049212a023403e404981062d8201ac023005a00ac00280890042003c7cb88f9146e01d2015c0230042003c0098b2502ea015c50e4021801e004c0108b290092359a010c02d001e022402a819b006a00ac103802080ab003c5a74035805a02240128005012600d40288af8806b019c044402b811200145ae80671d11008604480050042030401a400f80560c1c0074053806602b45e840378066026c775838903024002012c02d005e009401b8aa3005a026464f40378026335a013c00100bd00960098cd7004a3e5c01b9137009e33ba012c02d004a01ec036802719aa006c5c04025805200cc0128a1c804f026c0138151040a2d8a01ac26716bd005611280348007000c00a4031800600c2028c00300a90136001809e8087000c0284029800600a2007c003001d00be0268088803f01b45bb401b81b60222003c073000700b4003801f0036000c624401f800e012c0298223006a01ac00d400780a60c641d1801f0c4a012c1118c531ac204cc10286650cba04243028ed315be3c5c003401f80a6010c00dc01b010a00ba00dc02d0112006c01680530446016c030401b80a600b4111803500a600b402d801f1afd001e18c80070035014e0298081005d014e6738caf00a6327c0028cef1ff62fd201ac2050069014e0448caa80870f44021404b811200b2023c04700c9012602390188003011c0004045808e047a01ac0470069010e0238714807f011c0c5403d808e0114047803f1da605ec7a14009801202ba01dc047008500ce0238090805f017402f402d9b7a34ec61280691b3500a600480b2802b0024007400d804e017a004c307001a11e423a80a3015600b4019804b001213a427081e5038e272c1678543072e03fa004c033009600b405180150b6a16bc0378009005e09ec014800900e201e2014ca0b014200a2017c30708f20c1406880d704aa01fa014c307001610d403b4009803601bc03880a3005a16bc2da8015060e0c0c004802902d209ec2168349007600f408a89f71b5200bc058403d860e003423c8009009216fc029403b930e2012014c06f014611d4055803d09ca00b42da8033009601ec00a802708f22664129853f007600a41b2403b88f2094c0aa804b00f6198449e803b0249014e36f8103014d00f6051802d0b6a00cc025809c806700540318ba4805b018c016807100a500b601e802d00de05b4129803280a700f413e80d3003500b6037802d0156028c23a805309ca0b440e34053807a028c27b8079014613dc016803d002a0c1c0068303060a004402980b511da038c05480330176) (q (ReplayFast.packedGroup 4 0x7e2006c01d00862d02005c04b005a0024005826700aa011c02f802d001203ac53e400b800a005a003c0130016012c004802d001a00cc02f8001013217940038267009e003c0204007800a012c0048a89000e2a640438adc802700b40258009000a017c00980010032056401e8a98803300240168005000200bc0ac8aa900322bf2009c04b001200b402f801184ce00cc000804f00821794007c145007d001601680050013002403d800700ae017a004c00f001235ba007cd590022002c0078d7280230164045400f82ea01ec04a8b270052304c01d8ab4801700b40058d6115be012c0ac804518a5002e016800f011201ec00580130066021c00840138072006c5de4011801a2daa007c04b005a00a45a38d61000a019c723400b8022004c007804d0096002c6b0837f2029004e03d802d178e051c71f400f968e00a456f4009805a00ac010800f01120154004800d007a007a004c009001e00345ea4009801a141c7cb802d0056004c010808900aa00940ce800f00da025c5e28b8f004600c458280091511004e015800f005a01b40108013006a01545e54035805a00840a3802b801e014a010c07b001f003c0098023168e00d401180210056067401680050112009400780490a0e01545a2803100a229fa02ac19d0112099c03e804102ea) (ReplayFast.packedGroup 2 0xbe012c004802d0022002401680050002000c0064005801200b4002800701d62a62003c04b0012001400380691d16012c00480150059001e0038003001d001e003800a8007017c00e8002801f00240168027001b012c004802d004600cc2f2866700be003401b8151001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31086 : (runProg 6 (evenMask 217) (s31086,get4 s31086 0) p31086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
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
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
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
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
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
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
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
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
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
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h66 h67 h72 h74 h82 h83 h85 h89 h100 h101 h110 h111 h114 h115 h118 h124
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u80 := (R u112 (R u96 (R u72 Z823 72) 96) 112)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s31086 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4402,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1313,Z6288,Z1313,Z1313⟩,⟨(R u48 Z2243 48),(R (R (R Z7194 u37 37) u74 74) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3412,(R (R (R Z7709 u37 37) u89 89) u101 101),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z443 65),Z4622,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1520 32),(R Z6735 u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2628,(R (R Z7285 u74 74) u118 118),Z2628,Z2628⟩,⟨Z3632,Z7828,Z3632,Z3632⟩⟩,⟨⟨Z668,(R Z5337 u124 124),Z668,Z668⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6896 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2892 u118 118),Z7394,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3860⟩,⟨⟨(R u21 Z1056 21),Z5734,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u112 (R u72 Z2071 72) 112),Z7058,(R u112 (R u72 Z2071 72) 112),(R u112 (R u72 Z2071 72) 112)⟩,⟨Z3158,(R (R Z7552 u82 82) u118 118),Z3158,Z3158⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4448,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1372,(R Z6440 u83 83),Z1372,Z1372⟩,⟨Z2307,(R (R (R Z7216 u74 74) u83 83) u89 89),Z2307,Z2307⟩,⟨Z3454,Z7739,Z3454,Z3454⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4678,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z6770,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u49 Z2692 49),(R Z7313 u82 82),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3703⟩,⟨⟨Z735,Z5432,Z735,Z735⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6941 u118 118),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R Z2993 u114 114) u124 124),Z7451,(R (R Z2993 u114 114) u124 124),(R (R Z2993 u114 114) u124 124)⟩,Z3884⟩,⟨⟨(R u21 Z1105 21),(R Z5811 u124 124),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2135,(R Z7097 u83 83),Z2135,Z2135⟩,⟨Z3223,(R (R Z7584 u83 83) u89 89),Z3223,Z3223⟩,(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4506,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u32 Z1419 32),Z6577,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2361 48),(R (R Z7245 u74 74) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3498,(R (R Z7772 u37 37) u101 101),Z3498,Z3498⟩⟩,⟨⟨Z567,(R Z4726 u124 124),Z567,Z567⟩,⟨(R u96 Z1599 96),(R Z6808 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2787,(R Z7346 u89 89),Z2787,Z2787⟩,Z3761⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5483,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1936,(R (R Z6993 u37 37) u101 101),Z1936,Z1936⟩,⟨(R (R Z3050 u115 115) u124 124),(R (R Z7497 u82 82) u83 83),(R (R Z3050 u115 115) u124 124),(R (R Z3050 u115 115) u124 124)⟩,Z4078⟩,⟨⟨Z1173,(R Z5867 u124 124),Z1173,Z1173⟩,⟨(R Z2183 u110 110),Z7133,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7610 u37 37) u83 83) u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z4566 u100 100),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u21 Z1477 21),Z6664,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2462 48),(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3557,(R (R Z7801 u37 37) u101 101),Z3557,Z3557⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z5183,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u32 Z1636 32),Z6850,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2834 u115 115),Z7369,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3824⟩,⟨⟨Z1008,(R Z5581 u124 124),Z1008,Z1008⟩,⟨(R (R Z2024 u101 101) u111 111),Z7035,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨Z3132,(R (R (R Z7531 u37 37) u82 82) u101 101),Z3132,Z3132⟩,Z4134⟩,⟨⟨(R u96 Z1232 96),(R (R Z6139 u37 37) u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2217,Z7161,Z2217,Z2217⟩,⟨Z3326,(R (R (R Z7689 u37 37) u89 89) u101 101),Z3326,Z3326⟩,(R Z4358 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4411 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1317,(R (R Z6352 u82 82) u83 83),Z1317,Z1317⟩,⟨(R u48 Z2253 48),(R Z7199 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3424,(R Z7715 u89 89),Z3424,Z3424⟩⟩,⟨⟨Z471,Z4634,Z471,Z471⟩,⟨(R u32 Z1530 32),Z6747,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2648,(R Z7291 u74 74),Z2648,Z2648⟩,⟨Z3642,(R Z7847 u118 118),Z3642,Z3642⟩⟩,⟨⟨Z676,(R Z5374 u100 100),Z676,Z676⟩,⟨Z1712,(R (R Z6904 u74 74) u83 83),Z1712,Z1712⟩,⟨(R u113 Z2930 113),(R (R (R Z7403 u37 37) u82 82) u101 101),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3864⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z5744 u124 124),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z2105 u9 9),Z7066,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3180,(R (R Z7558 u82 82) u118 118),Z3180,Z3180⟩,Z4210⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4462,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1380,(R Z6524 u89 89),Z1380,Z1380⟩,⟨(R Z2319 u37 37),(R (R Z7221 u74 74) u83 83),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3460,(R (R (R Z7743 u37 37) u101 101) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z542,Z4694,Z542,Z542⟩,⟨Z1570,Z6778,Z1570,Z1570⟩,⟨(R (R (R Z2731 u85 85) u101 101) u118 118),(R Z7318 u82 82),(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R (R Z2731 u85 85) u101 101) u118 118)⟩,Z3710⟩,⟨⟨Z748,Z5436,Z748,Z748⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R Z6954 u82 82) u118 118),(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨(R (R Z2998 u114 114) u124 124),(R (R Z7462 u37 37) u101 101),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩,Z3919⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z5832 u124 124),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2144,(R (R Z7102 u83 83) u118 118),Z2144,Z2144⟩,⟨Z3234,(R Z7590 u83 83),Z3234,Z3234⟩,Z4258⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4522,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1426 32),(R (R Z6604 u37 37) u101 101),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z7249 u37 37) u74 74) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3505,Z7776,Z3505,Z3505⟩⟩,⟨⟨Z587,Z4945,Z587,Z587⟩,⟨(R u96 Z1603 96),(R Z6814 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2807,Z7353,Z2807,Z2807⟩,Z3765⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5505,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1971 u101 101) u110 110) u118 118),(R Z7004 u118 118),(R (R (R Z1971 u101 101) u110 110) u118 118),(R (R (R Z1971 u101 101) u110 110) u118 118)⟩,⟨Z3073,(R (R Z7513 u82 82) u89 89),Z3073,Z3073⟩,Z4090⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z5872 u124 124),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R (R Z2188 u74 74) u110 110),Z7141,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7618 u83 83) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z4318⟩⟩,⟨⟨⟨(R u72 Z385 72),(R Z4582 u100 100),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1485,(R Z6684 u118 118),Z1485,Z1485⟩,⟨(R u112 Z2482 112),(R (R (R Z7271 u37 37) u74 74) u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3566,(R (R Z7806 u37 37) u101 101),Z3566,Z3566⟩⟩,⟨⟨Z628,Z5208,Z628,Z628⟩,⟨(R u96 Z1644 96),(R (R Z6857 u37 37) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2839 u115 115),(R (R Z7373 u37 37) u101 101),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3830⟩,⟨⟨Z1035,Z5606,Z1035,Z1035⟩,⟨(R (R Z2029 u101 101) u111 111),(R (R Z7042 u74 74) u89 89),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨Z3137,(R Z7536 u82 82),Z3137,Z3137⟩,Z4147⟩,⟨⟨(R u96 (R u72 Z1241 72) 96),(R Z6205 u74 74),(R u96 (R u72 Z1241 72) 96),(R u96 (R u72 Z1241 72) 96)⟩,⟨Z2224,(R Z7173 u74 74),Z2224,Z2224⟩,⟨Z3333,(R Z7695 u89 89),Z3333,Z3333⟩,Z4374⟩⟩⟩,⟨⟨⟨⟨Z141,Z4422,Z141,Z141⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z6384 u82 82) u118 118),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2260 48),(R (R Z7206 u74 74) u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3432,(R Z7721 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4650,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1534 32),(R Z6754 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R (R (R Z2675 u100 100) u114 114) u115 115) u124 124),(R (R Z7299 u37 37) u101 101),(R (R (R (R Z2675 u100 100) u114 114) u115 115) u124 124),(R (R (R (R Z2675 u100 100) u114 114) u115 115) u124 124)⟩,⟨Z3654,Z7852,Z3654,Z3654⟩⟩,⟨⟨Z695,Z5414,Z695,Z695⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R Z6912 u74 74) u118 118),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2958,(R (R (R Z7415 u37 37) u83 83) u101 101),Z2958,Z2958⟩,Z3873⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R Z5750 u124 124),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2110,(R (R Z7082 u82 82) u83 83),Z2110,Z2110⟩,⟨Z3191,(R Z7562 u82 82),Z3191,Z3191⟩,Z4222⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4478,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R (R Z1407 u83 83) u89 89),Z6541,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z7226 u74 74) u83 83),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3465,(R (R Z7747 u37 37) u101 101),Z3465,Z3465⟩⟩,⟨⟨Z550,(R Z4711 u124 124),Z550,Z550⟩,⟨(R u32 Z1575 32),(R Z6796 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2748,(R Z7325 u83 83),Z2748,Z2748⟩,Z3724⟩,⟨⟨Z764,(R Z5440 u124 124),Z764,Z764⟩,⟨Z1822,(R (R (R Z6963 u37 37) u83 83) u101 101),Z1822,Z1822⟩,⟨Z3009,(R (R Z7466 u37 37) u101 101),Z3009,Z3009⟩,Z4054⟩,⟨⟨Z1148,(R Z5850 u124 124),Z1148,Z1148⟩,⟨Z2156,(R Z7106 u83 83),Z2156,Z2156⟩,⟨Z3250,(R Z7595 u83 83),Z3250,Z3250⟩,Z4270⟩⟩,⟨⟨⟨Z316,Z4538,Z316,Z316⟩,⟨(R u96 Z1440 96),(R (R Z6616 u37 37) u101 101),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2406 48),(R Z7255 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3519,Z7784,Z3519,Z3519⟩⟩,⟨⟨Z599,(R Z5055 u124 124),Z599,Z599⟩,⟨(R u96 Z1607 96),(R Z6833 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2815,Z7359,Z2815,Z2815⟩,Z3773⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5524,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1977,(R (R Z7013 u37 37) u101 101),Z1977,Z1977⟩,⟨Z3105,(R (R (R Z7517 u82 82) u89 89) u118 118),Z3105,Z3105⟩,Z4106⟩,⟨⟨Z1201,(R (R Z5999 u37 37) u101 101),Z1201,Z1201⟩,⟨Z2204,(R (R (R Z7147 u37 37) u101 101) u118 118),Z2204,Z2204⟩,⟨Z3318,(R (R Z7625 u83 83) u118 118),Z3318,Z3318⟩,Z4326⟩⟩,⟨⟨⟨(R u72 Z392 72),Z4596,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1508,Z6712,Z1508,Z1508⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z7276 u74 74),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3613,(R (R (R Z7811 u37 37) u101 101) u118 118),Z3613,Z3613⟩⟩,⟨⟨Z647,Z5217,Z647,Z647⟩,⟨(R u96 Z1649 96),Z6870,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2864,Z7377,Z2864,Z2864⟩,Z3847⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z5649,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u48 Z2038 48),(R Z7049 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3146,(R (R (R Z7540 u37 37) u82 82) u101 101),Z3146,Z3146⟩,Z4162⟩,⟨⟨(R u96 (R u72 Z1247 72) 96),(R Z6223 u74 74),(R u96 (R u72 Z1247 72) 96),(R u96 (R u72 Z1247 72) 96)⟩,⟨Z2231,(R Z7178 u74 74),Z2231,Z2231⟩,⟨Z3341,(R Z7701 u89 89),Z3341,Z3341⟩,(R Z4382 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u72 Z184 72),Z4438,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R Z1359 u74 74) u82 82),(R (R Z6405 u83 83) u89 89),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u112 Z2281 112),(R (R (R Z7210 u74 74) u82 82) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3439,(R Z7730 u89 89),Z3439,Z3439⟩⟩,⟨⟨Z519,(R Z4662 u124 124),Z519,Z519⟩,⟨(R u96 Z1548 96),(R Z6763 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2681,(R (R Z7307 u82 82) u83 83),Z2681,Z2681⟩,Z3680⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z5423,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R Z6924 u37 37) u101 101),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7436 u37 37) u89 89) u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3879⟩,⟨⟨(R u21 Z1100 21),(R Z5788 u100 100),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2121,(R (R Z7090 u82 82) u118 118),Z2121,Z2121⟩,⟨(R (R Z3208 u110 110) u118 118),(R (R Z7579 u83 83) u89 89),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩,Z4232⟩⟩,⟨⟨⟨Z267,Z4494,Z267,Z267⟩,⟨(R Z1411 u83 83),Z6568,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u48 Z2351 48),(R (R Z7241 u74 74) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3491,Z7768,Z3491,Z3491⟩⟩,⟨⟨(R Z560 u67 67),Z4718,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1579 32),(R Z6802 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2755 u50 50),(R Z7330 u83 83),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3756⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5460,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1837,(R (R (R Z6984 u37 37) u89 89) u101 101),Z1837,Z1837⟩,⟨Z3044,(R (R Z7491 u82 82) u83 83),Z3044,Z3044⟩,Z4066⟩,⟨⟨(R u21 Z1161 21),(R Z5863 u124 124),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2164,(R Z7124 u89 89),Z2164,Z2164⟩,⟨(R Z3260 u111 111),(R Z7603 u83 83),(R Z3260 u111 111),(R Z3260 u111 111)⟩,Z4286⟩⟩,⟨⟨⟨(R u72 Z334 72),(R Z4554 u100 100),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u96 Z1451 96),Z6629,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2410 48),(R Z7263 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3525,Z7796,Z3525,Z3525⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z5126,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u32 Z1628 32),(R (R Z6840 u37 37) u101 101),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2827,Z7363,Z2827,Z2827⟩,Z3810⟩,⟨⟨Z992,Z5557,Z992,Z992⟩,⟨Z2009,Z7025,Z2009,Z2009⟩,⟨Z3119,(R (R (R Z7523 u37 37) u82 82) u101 101),Z3119,Z3119⟩,Z4122⟩,⟨⟨(R u32 Z1212 32),(R Z6081 u118 118),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2211,(R (R Z7151 u37 37) u101 101),Z2211,Z2211⟩,⟨Z3322,(R Z7630 u83 83),Z3322,Z3322⟩,Z4342⟩⟩,⟨⟨⟨(R (R u72 Z401 72) u80 80),Z4607,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R Z1516 u85 85),(R (R Z6723 u37 37) u101 101),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u113 Z2518 113),(R Z7281 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3617,(R (R Z7815 u37 37) u101 101),Z3617,Z3617⟩⟩,⟨⟨Z660,Z5314,Z660,Z660⟩,⟨(R u96 Z1656 96),(R Z6877 u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2885,Z7386,Z2885,Z2885⟩,Z3854⟩,⟨⟨(R u21 Z1046 21),Z5692,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u112 Z2058 112),Z7053,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3154,(R (R (R Z7545 u37 37) u82 82) u101 101),Z3154,Z3154⟩,Z4174⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6272,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2238 u111 111),(R (R Z7183 u74 74) u118 118),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3380,(R (R (R Z7705 u37 37) u89 89) u101 101),Z3380,Z3380⟩,Z4394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4406,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1314,(R (R Z6320 u37 37) u101 101),Z1314,Z1314⟩,⟨(R u48 Z2247 48),(R Z7195 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3417,(R (R (R Z7710 u37 37) u89 89) u101 101),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z447 65),Z4626,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1521 32),(R (R Z6740 u37 37) u101 101),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2645,(R Z7287 u74 74),Z2645,Z2645⟩,⟨Z3637,(R Z7833 u118 118),Z3637,Z3637⟩⟩,⟨⟨Z669,Z5368,Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6897,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2921 113),Z7395,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3861⟩,⟨⟨(R u21 Z1057 21),Z5737,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u112 (R u72 Z2076 72) 112),Z7059,(R u112 (R u72 Z2076 72) 112),(R u112 (R u72 Z2076 72) 112)⟩,⟨Z3163,(R Z7553 u82 82),Z3163,Z3163⟩,Z4198⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4450,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1374,(R Z6444 u83 83),Z1374,Z1374⟩,⟨Z2314,(R (R Z7217 u74 74) u83 83),Z2314,Z2314⟩,⟨Z3455,Z7740,Z3455,Z3455⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z4682 u124 124),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),(R (R Z6771 u37 37) u101 101),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z7314 u82 82),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,Z3704⟩,⟨⟨Z745,(R Z5433 u100 100),Z745,Z745⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z6948 u82 82) u89 89),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R Z2994 u114 114) u124 124),(R (R Z7453 u37 37) u101 101),(R (R Z2994 u114 114) u124 124),(R (R Z2994 u114 114) u124 124)⟩,Z3885⟩,⟨⟨Z1114,Z5813,Z1114,Z1114⟩,⟨Z2136,(R Z7098 u83 83),Z2136,Z2136⟩,⟨Z3224,(R (R Z7585 u83 83) u89 89),Z3224,Z3224⟩,Z4246⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4510,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u32 Z1420 32),Z6600,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2362 48),(R (R Z7246 u74 74) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3500,(R (R Z7773 u37 37) u101 101),Z3500,Z3500⟩⟩,⟨⟨Z568,Z4730,Z568,Z568⟩,⟨(R u96 Z1600 96),(R Z6809 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2795,(R Z7347 u89 89),Z2795,Z2795⟩,Z3762⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5492,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1943,(R Z6996 u118 118),Z1943,Z1943⟩,⟨(R Z3051 u115 115),(R (R Z7498 u82 82) u83 83),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4080⟩,⟨⟨Z1184,(R Z5869 u124 124),Z1184,Z1184⟩,⟨(R (R Z2184 u74 74) u110 110),Z7135,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7611 u37 37) u83 83) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4306⟩⟩,⟨⟨⟨(R u72 Z380 72),(R Z4570 u100 100),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1478,Z6672,Z1478,Z1478⟩,⟨(R u48 Z2463 48),(R (R (R Z7268 u37 37) u74 74) u101 101),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3559,(R (R Z7802 u37 37) u101 101),Z3559,Z3559⟩⟩,⟨⟨Z618,Z5189,Z618,Z618⟩,⟨(R u32 Z1638 32),Z6853,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z2835 u115 115),(R (R Z7370 u37 37) u101 101),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3826⟩,⟨⟨Z1014,Z5582,Z1014,Z1014⟩,⟨(R (R Z2025 u101 101) u111 111),(R Z7037 u74 74),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨Z3133,(R Z7532 u82 82),Z3133,Z3133⟩,Z4138⟩,⟨⟨(R u96 (R u72 Z1235 72) 96),(R (R Z6140 u37 37) u101 101),(R u96 (R u72 Z1235 72) 96),(R u96 (R u72 Z1235 72) 96)⟩,⟨Z2218,(R Z7163 u118 118),Z2218,Z2218⟩,⟨Z3327,(R Z7691 u89 89),Z3327,Z3327⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4414,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1327,(R (R (R Z6372 u37 37) u82 82) u101 101),Z1327,Z1327⟩,⟨(R u48 Z2254 48),(R (R (R Z7202 u74 74) u82 82) u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3427,(R Z7716 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z472,(R Z4638 u124 124),Z472,Z472⟩,⟨(R u32 Z1531 32),(R (R Z6750 u74 74) u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7292 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3644,(R Z7848 u118 118),Z3644,Z3644⟩⟩,⟨⟨Z692,(R Z5376 u100 100),Z692,Z692⟩,⟨Z1723,(R (R Z6906 u74 74) u89 89),Z1723,Z1723⟩,⟨(R u113 Z2933 113),(R (R Z7406 u82 82) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3866⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),(R Z5747 u124 124),(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7074 u37 37) u101 101),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3181,(R (R Z7559 u82 82) u118 118),Z3181,Z3181⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4466,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1385,(R Z6525 u89 89),Z1385,Z1385⟩,⟨Z2340,(R (R Z7223 u74 74) u83 83),Z2340,Z2340⟩,⟨Z3462,(R (R Z7744 u37 37) u101 101),Z3462,Z3462⟩⟩,⟨⟨Z544,(R Z4698 u124 124),Z544,Z544⟩,⟨Z1572,(R (R Z6785 u37 37) u101 101),Z1572,Z1572⟩,⟨Z2742,(R (R Z7321 u83 83) u89 89),Z2742,Z2742⟩,Z3716⟩,⟨⟨Z749,Z5437,Z749,Z749⟩,⟨Z1819,(R Z6955 u82 82),Z1819,Z1819⟩,⟨Z2999,(R (R (R Z7463 u37 37) u101 101) u118 118),Z2999,Z2999⟩,Z3927⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z5836 u124 124),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2145,(R Z7103 u83 83),Z2145,Z2145⟩,⟨Z3235,(R Z7591 u83 83),Z3235,Z3235⟩,Z4260⟩⟩,⟨⟨⟨Z300,Z4526,Z300,Z300⟩,⟨(R u32 Z1430 32),(R (R Z6608 u37 37) u101 101),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2403 48),(R Z7251 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3506,Z7780,Z3506,Z3506⟩⟩,⟨⟨Z588,Z4953,Z588,Z588⟩,⟨(R u96 Z1604 96),(R Z6816 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2810 u51 51),(R (R Z7354 u37 37) u101 101),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3767⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z5506 u124 124),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1972 u101 101) u110 110),(R (R Z7009 u37 37) u101 101),(R (R Z1972 u101 101) u110 110),(R (R Z1972 u101 101) u110 110)⟩,⟨Z3075,(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),Z3075,Z3075⟩,Z4094⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R (R Z5922 u37 37) u101 101),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2189,Z7144,Z2189,Z2189⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7619 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4319⟩⟩,⟨⟨⟨(R u72 Z386 72),(R Z4586 u100 100),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u21 Z1486 21),(R Z6688 u118 118),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2484 112),(R (R Z7273 u74 74) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3572,(R (R (R Z7808 u37 37) u101 101) u118 118),Z3572,Z3572⟩⟩,⟨⟨Z634,Z5209,Z634,Z634⟩,⟨(R u96 Z1645 96),(R (R (R Z6858 u37 37) u101 101) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2840,(R (R Z7374 u37 37) u101 101),Z2840,Z2840⟩,Z3831⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5624,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z2030,(R Z7044 u74 74),Z2030,Z2030⟩,⟨Z3139,(R Z7537 u82 82),Z3139,Z3139⟩,(R Z4150 u100 100)⟩,⟨⟨(R u96 Z1242 96),(R Z6212 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2225,(R (R Z7174 u74 74) u82 82),Z2225,Z2225⟩,⟨Z3335,(R (R (R Z7697 u37 37) u89 89) u101 101),Z3335,Z3335⟩,Z4375⟩⟩⟩,⟨⟨⟨⟨Z161,Z4426,Z161,Z161⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6388 u82 82),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2261 48),(R (R (R (R Z7207 u37 37) u74 74) u82 82) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3433,(R (R Z7724 u89 89) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4654,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1535 32),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R (R Z2676 u114 114) u115 115) u124 124),Z7303,(R (R (R Z2676 u114 114) u115 115) u124 124),(R (R (R Z2676 u114 114) u115 115) u124 124)⟩,Z3656⟩,⟨⟨Z697,(R Z5416 u124 124),Z697,Z697⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z6913 u74 74),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2959,(R Z7421 u83 83),Z2959,Z2959⟩,Z3874⟩,⟨⟨Z1095,(R Z5751 u124 124),Z1095,Z1095⟩,⟨Z2113,(R (R Z7084 u82 82) u89 89),Z2113,Z2113⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z7565 u82 82),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩,Z4226⟩⟩,⟨⟨⟨Z247,Z4482,Z247,Z247⟩,⟨(R (R Z1408 u83 83) u89 89),Z6557,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R Z7238 u74 74) u89 89),(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R (R Z2345 u101 101) u110 110) u111 111)⟩,⟨Z3467,Z7752,Z3467,Z3467⟩⟩,⟨⟨Z551,Z4714,Z551,Z551⟩,⟨(R u32 Z1576 32),(R Z6797 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2749,(R Z7326 u83 83),Z2749,Z2749⟩,Z3733⟩,⟨⟨Z767,Z5441,Z767,Z767⟩,⟨Z1824,(R (R Z6966 u83 83) u118 118),Z1824,Z1824⟩,⟨Z3018,(R (R Z7467 u37 37) u101 101),Z3018,Z3018⟩,Z4058⟩,⟨⟨(R u21 Z1149 21),Z5853,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2158,(R (R (R Z7120 u37 37) u89 89) u101 101),Z2158,Z2158⟩,⟨Z3252,(R (R (R Z7597 u37 37) u83 83) u101 101),Z3252,Z3252⟩,(R Z4274 u100 100)⟩⟩,⟨⟨⟨Z320,(R Z4542 u124 124),Z320,Z320⟩,⟨(R u96 Z1444 96),(R (R Z6620 u37 37) u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z7257 u37 37) u74 74) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3521,(R Z7789 u118 118),Z3521,Z3521⟩⟩,⟨⟨Z600,Z5056,Z600,Z600⟩,⟨(R u96 Z1608 96),(R Z6835 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2821,Z7360,Z2821,Z2821⟩,Z3774⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5528,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1996,(R (R Z7014 u37 37) u101 101),Z1996,Z1996⟩,⟨Z3108,(R (R Z7519 u82 82) u89 89),Z3108,Z3108⟩,(R Z4110 u124 124)⟩,⟨⟨(R u32 Z1203 32),Z6005,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2205,(R (R Z7148 u37 37) u101 101),Z2205,Z2205⟩,⟨Z3319,(R Z7627 u83 83),Z3319,Z3319⟩,(R Z4330 u100 100)⟩⟩,⟨⟨⟨(R u72 Z395 72),Z4598,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6717 u82 82),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u113 Z2515 113),(R Z7277 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3614,(R (R Z7812 u37 37) u101 101),Z3614,Z3614⟩⟩,⟨⟨Z648,Z5303,Z648,Z648⟩,⟨(R u96 Z1651 96),Z6871,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2865,Z7380,Z2865,Z2865⟩,Z3848⟩,⟨⟨(R Z1040 u83 83),Z5652,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u48 Z2041 48),(R Z7050 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3147,(R (R (R (R Z7541 u37 37) u82 82) u101 101) u118 118),Z3147,Z3147⟩,Z4164⟩,⟨⟨Z1255,(R Z6224 u74 74),Z1255,Z1255⟩,⟨Z2235,(R Z7179 u74 74),Z2235,Z2235⟩,⟨Z3351,(R Z7702 u89 89),Z3351,Z3351⟩,Z4386⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z4442,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z1360,(R (R (R Z6420 u37 37) u83 83) u101 101),Z1360,Z1360⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z7211 u74 74) u82 82),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3446,(R Z7731 u89 89),Z3446,Z3446⟩⟩,⟨⟨Z522,Z4666,Z522,Z522⟩,⟨(R u96 Z1549 96),(R Z6765 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u49 Z2682 49),(R (R Z7309 u82 82) u89 89),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3684⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5427,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1765,(R Z6927 u118 118),Z1765,Z1765⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7441 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3880⟩,⟨⟨(R u21 Z1101 21),Z5800,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2131,(R Z7091 u82 82),Z2131,Z2131⟩,⟨(R (R Z3210 u110 110) u118 118),(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩,Z4234⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4498,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z6569 u37 37) u101 101),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2352 48),(R (R Z7242 u74 74) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3493,(R (R Z7769 u37 37) u101 101),Z3493,Z3493⟩⟩,⟨⟨(R Z562 u67 67),Z4720,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1580 32),(R Z6803 u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2756 u50 50),(R Z7331 u83 83),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3758⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z5468 u100 100),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1843,(R (R Z6987 u89 89) u118 118),Z1843,Z1843⟩,⟨(R (R Z3046 u115 115) u124 124),(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),(R (R Z3046 u115 115) u124 124),(R (R Z3046 u115 115) u124 124)⟩,Z4068⟩,⟨⟨(R u21 Z1163 21),Z5864,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2165,(R Z7125 u89 89),Z2165,Z2165⟩,⟨(R Z3261 u111 111),(R (R (R Z7605 u37 37) u83 83) u101 101),(R Z3261 u111 111),(R Z3261 u111 111)⟩,Z4290⟩⟩,⟨⟨⟨(R u72 Z335 72),(R Z4556 u100 100),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u96 Z1456 96),Z6641,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2411 48),(R Z7264 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3540,(R (R Z7797 u37 37) u101 101),Z3540,Z3540⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z5158,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨(R u32 Z1629 32),Z6842,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2828,Z7364,Z2828,Z2828⟩,Z3813⟩,⟨⟨Z993,Z5562,Z993,Z993⟩,⟨Z2010,(R Z7027 u118 118),Z2010,Z2010⟩,⟨Z3121,(R Z7524 u82 82),Z3121,Z3121⟩,Z4123⟩,⟨⟨(R u32 Z1216 32),(R Z6084 u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2212,(R Z7158 u118 118),Z2212,Z2212⟩,⟨Z3323,(R Z7631 u83 83),Z3323,Z3323⟩,Z4346⟩⟩,⟨⟨⟨(R (R u72 Z403 72) u80 80),(R Z4610 u124 124),(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R (R Z1517 u85 85) u89 89),Z6725,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u113 Z2519 113),(R Z7282 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3618,(R (R Z7817 u37 37) u101 101),Z3618,Z3618⟩⟩,⟨⟨Z665,Z5323,Z665,Z665⟩,⟨(R u96 (R Z1658 u80 80) 96),Z6879,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R Z2887 u118 118),(R Z7390 u118 118),(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3855⟩,⟨⟨(R u21 Z1050 21),Z5704,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u112 Z2064 112),(R Z7054 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3155,(R Z7549 u82 82),Z3155,Z3155⟩,(R Z4178 u124 124)⟩,⟨⟨Z1307,Z6284,Z1307,Z1307⟩,⟨(R Z2240 u111 111),(R Z7184 u74 74),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3384,(R (R (R Z7706 u37 37) u89 89) u101 101),Z3384,Z3384⟩,Z4398⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4407,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1315,Z6336,Z1315,Z1315⟩,⟨(R u48 Z2248 48),(R (R Z7197 u74 74) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3418,(R (R (R Z7711 u37 37) u89 89) u101 101),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z450 65),Z4628,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1522 32),Z6742,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2646,(R Z7288 u74 74),Z2646,Z2646⟩,⟨Z3639,Z7837,Z3639,Z3639⟩⟩,⟨⟨Z670,Z5371,Z670,Z670⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6900,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2924 113),Z7396,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3862⟩,⟨⟨(R u21 Z1058 21),Z5739,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨Z2083,(R (R Z7060 u37 37) u101 101),Z2083,Z2083⟩,⟨Z3166,(R Z7554 u82 82),Z3166,Z3166⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4454,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1375,(R (R (R Z6504 u37 37) u89 89) u101 101),Z1375,Z1375⟩,⟨(R Z2317 u37 37),(R (R (R (R Z7219 u37 37) u74 74) u83 83) u101 101),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3456,(R (R Z7741 u37 37) u101 101),Z3456,Z3456⟩⟩,⟨⟨Z539,Z4686,Z539,Z539⟩,⟨(R u96 Z1560 96),Z6773,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z7316 u82 82),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3706⟩,⟨⟨Z746,Z5434,Z746,Z746⟩,⟨(R (R Z1812 u100 100) u115 115),(R Z6950 u82 82),(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨(R (R Z2996 u114 114) u124 124),Z7459,(R (R Z2996 u114 114) u124 124),(R (R Z2996 u114 114) u124 124)⟩,Z3886⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z5814 u124 124),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2138,(R (R (R Z7099 u37 37) u83 83) u101 101),Z2138,Z2138⟩,⟨Z3229,(R (R Z7586 u83 83) u89 89),Z3229,Z3229⟩,Z4250⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z4514 u100 100),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u32 Z1424 32),(R (R Z6601 u37 37) u101 101),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2363 48),(R (R Z7247 u74 74) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3501,(R (R Z7774 u37 37) u101 101),Z3501,Z3501⟩⟩,⟨⟨Z569,Z4732,Z569,Z569⟩,⟨(R u96 Z1601 96),(R (R (R Z6810 u37 37) u83 83) u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2796,(R Z7350 u89 89),Z2796,Z2796⟩,Z3763⟩,⟨⟨Z894,Z5499,Z894,Z894⟩,⟨(R Z1948 u37 37),Z7000,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z3054,(R (R Z7499 u82 82) u83 83),Z3054,Z3054⟩,(R Z4082 u100 100)⟩,⟨⟨Z1194,(R Z5870 u124 124),Z1194,Z1194⟩,⟨(R (R Z2185 u74 74) u110 110),Z7136,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7615 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4310⟩⟩,⟨⟨⟨(R u72 Z382 72),(R Z4574 u100 100),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u21 Z1483 21),(R Z6676 u118 118),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2471 48),(R (R (R Z7269 u37 37) u74 74) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3560,(R (R (R Z7803 u37 37) u101 101) u118 118),Z3560,Z3560⟩⟩,⟨⟨Z621,(R Z5191 u124 124),Z621,Z621⟩,⟨(R u32 Z1642 32),Z6854,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2836 u115 115),(R (R Z7371 u37 37) u101 101),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3828⟩,⟨⟨Z1015,Z5583,Z1015,Z1015⟩,⟨(R (R Z2027 u101 101) u111 111),(R (R Z7039 u74 74) u82 82),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨Z3134,(R Z7533 u82 82),Z3134,Z3134⟩,Z4142⟩,⟨⟨(R u96 Z1236 96),Z6168,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2219,Z7167,Z2219,Z2219⟩,⟨Z3328,(R Z7693 u89 89),Z3328,Z3328⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4418,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1333,(R Z6380 u82 82),Z1333,Z1333⟩,⟨(R u48 Z2255 48),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3428,(R (R Z7718 u89 89) u118 118),Z3428,Z3428⟩⟩,⟨⟨Z475,Z4642,Z475,Z475⟩,⟨(R u32 Z1532 32),(R (R Z6751 u74 74) u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7294 u83 83),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3649,Z7850,Z3649,Z3649⟩⟩,⟨⟨Z693,Z5410,Z693,Z693⟩,⟨(R Z1734 u2 2),(R Z6907 u74 74),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u113 Z2936 113),(R Z7408 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3868⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z5748,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R (R Z2108 u9 9) u57 57),Z7078,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3182,(R (R Z7560 u82 82) u118 118),Z3182,Z3182⟩,(R Z4214 u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4470,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1396,(R Z6528 u89 89),Z1396,Z1396⟩,⟨(R (R (R Z2342 u101 101) u110 110) u111 111),(R (R Z7224 u74 74) u83 83),(R (R (R Z2342 u101 101) u110 110) u111 111),(R (R (R Z2342 u101 101) u110 110) u111 111)⟩,⟨Z3463,(R (R Z7745 u37 37) u101 101),Z3463,Z3463⟩⟩,⟨⟨Z545,Z4702,Z545,Z545⟩,⟨(R u32 Z1573 32),Z6787,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2743,(R Z7323 u83 83),Z2743,Z2743⟩,Z3719⟩,⟨⟨Z761,Z5438,Z761,Z761⟩,⟨Z1820,(R Z6956 u82 82),Z1820,Z1820⟩,⟨Z3005,(R (R Z7464 u37 37) u101 101),Z3005,Z3005⟩,Z3931⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5848,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2146,(R Z7104 u83 83),Z2146,Z2146⟩,⟨Z3236,(R Z7593 u83 83),Z3236,Z3236⟩,Z4262⟩⟩,⟨⟨⟨Z314,Z4530,Z314,Z314⟩,⟨(R u32 Z1431 32),(R (R (R Z6612 u37 37) u101 101) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2404 48),(R Z7253 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3515,(R Z7782 u118 118),Z3515,Z3515⟩⟩,⟨⟨Z590,Z4959,Z590,Z590⟩,⟨(R u96 Z1605 96),(R Z6817 u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2812 u51 51),Z7355,(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z3769⟩,⟨⟨Z941,(R Z5507 u124 124),Z941,Z941⟩,⟨(R (R (R Z1974 u101 101) u110 110) u118 118),(R (R Z7010 u37 37) u101 101),(R (R (R Z1974 u101 101) u110 110) u118 118),(R (R (R Z1974 u101 101) u110 110) u118 118)⟩,⟨Z3077,(R (R Z7515 u82 82) u89 89),Z3077,Z3077⟩,Z4096⟩,⟨⟨(R Z1198 u85 85),(R Z5977 u83 83),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2202,(R (R Z7145 u37 37) u101 101),Z2202,Z2202⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7621 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z4320⟩⟩,⟨⟨⟨(R u72 Z389 72),Z4590,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1489,Z6704,Z1489,Z1489⟩,⟨(R u112 (R (R (R Z2487 u80 80) u110 110) u111 111) 112),(R Z7274 u74 74),(R u112 (R (R (R Z2487 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2487 u80 80) u110 110) u111 111) 112)⟩,⟨Z3579,(R (R (R Z7809 u37 37) u101 101) u118 118),Z3579,Z3579⟩⟩,⟨⟨(R Z644 u9 9),Z5211,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1647 96),(R (R Z6860 u37 37) u101 101),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2841,(R (R Z7375 u37 37) u101 101),Z2841,Z2841⟩,Z3832⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5636,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u48 Z2032 48),(R (R (R Z7045 u37 37) u74 74) u101 101),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3141,(R Z7538 u82 82),Z3141,Z3141⟩,Z4154⟩,⟨⟨(R u96 (R u72 Z1244 72) 96),(R (R Z6216 u74 74) u118 118),(R u96 (R u72 Z1244 72) 96),(R u96 (R u72 Z1244 72) 96)⟩,⟨Z2229,(R (R Z7175 u74 74) u83 83),Z2229,Z2229⟩,⟨Z3337,(R Z7698 u89 89),Z3337,Z3337⟩,Z4378⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z4430 u100 100),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z6393 u82 82),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z7208 u74 74) u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3434,(R Z7727 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z512,Z4656,Z512,Z512⟩,⟨(R u96 Z1546 96),(R Z6758 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R (R Z2677 u100 100) u114 114) u115 115),Z7305,(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z2677 u100 100) u114 114) u115 115)⟩,Z3660⟩,⟨⟨Z705,Z5418,Z705,Z705⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6914 u74 74),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2962,(R Z7422 u83 83),Z2962,Z2962⟩,Z3875⟩,⟨⟨(R u21 Z1096 21),(R Z5781 u100 100),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2115,(R (R (R Z7087 u37 37) u82 82) u101 101),Z2115,Z2115⟩,⟨(R Z3206 u118 118),(R Z7566 u82 82),(R Z3206 u118 118),(R Z3206 u118 118)⟩,Z4228⟩⟩,⟨⟨⟨Z255,Z4486,Z255,Z255⟩,⟨(R Z1409 u89 89),Z6560,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R (R Z2346 u101 101) u110 110),(R (R Z7239 u74 74) u89 89),(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,⟨Z3488,Z7755,Z3488,Z3488⟩⟩,⟨⟨Z557,Z4715,Z557,Z557⟩,⟨(R u32 Z1577 32),(R (R (R Z6798 u37 37) u82 82) u101 101),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2750,(R Z7328 u83 83),Z2750,Z2750⟩,Z3735⟩,⟨⟨(R Z771 u80 80),Z5442,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1828,(R Z6967 u83 83),Z1828,Z1828⟩,⟨(R (R Z3023 u51 51) u57 57),Z7475,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4062⟩,⟨⟨(R u21 Z1151 21),Z5859,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2159,(R Z7122 u89 89),Z2159,Z2159⟩,⟨Z3255,(R Z7598 u83 83),Z3255,Z3255⟩,Z4278⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u8 8),Z4546,(R (R Z323 u3 3) u8 8),(R (R Z323 u3 3) u8 8)⟩,⟨(R u96 Z1445 96),(R (R Z6624 u37 37) u101 101),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2408 48),(R Z7261 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3522,(R Z7790 u118 118),Z3522,Z3522⟩⟩,⟨⟨Z601,Z5058,Z601,Z601⟩,⟨Z1624,(R Z6836 u89 89),Z1624,Z1624⟩,⟨Z2822,Z7361,Z2822,Z2822⟩,Z3794⟩,⟨⟨Z989,(R Z5547 u100 100),Z989,Z989⟩,⟨(R Z2001 u37 37),(R (R Z7015 u37 37) u101 101),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z3109,(R (R Z7520 u82 82) u89 89),Z3109,Z3109⟩,Z4114⟩,⟨⟨(R u32 Z1206 32),Z6008,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2206,(R (R Z7149 u37 37) u101 101),Z2206,Z2206⟩,⟨Z3320,(R Z7628 u83 83),Z3320,Z3320⟩,Z4334⟩⟩,⟨⟨⟨(R u72 Z398 72),Z4602,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6718 u83 83),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u113 Z2516 113),(R Z7279 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3615,(R (R Z7813 u37 37) u101 101),Z3615,Z3615⟩⟩,⟨⟨Z652,Z5309,Z652,Z652⟩,⟨(R u96 Z1652 96),Z6872,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2866,Z7381,Z2866,Z2866⟩,Z3849⟩,⟨⟨(R u21 Z1044 21),Z5656,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u48 Z2044 48),(R Z7051 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3152,(R (R (R Z7542 u37 37) u82 82) u101 101),Z3152,Z3152⟩,Z4166⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6264 u37 37) u101 101),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2236 u111 111),(R (R (R Z7180 u37 37) u74 74) u101 101),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3359,(R Z7703 u89 89),Z3359,Z3359⟩,Z4390⟩⟩⟩,⟨⟨⟨⟨Z194,Z4444,Z194,Z194⟩,⟨Z1362,(R Z6425 u83 83),Z1362,Z1362⟩,⟨Z2295,(R (R Z7212 u74 74) u82 82),Z2295,Z2295⟩,⟨Z3451,(R Z7732 u89 89),Z3451,Z3451⟩⟩,⟨⟨Z531,Z4670,Z531,Z531⟩,⟨(R u96 Z1556 96),(R Z6766 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u49 Z2686 49),(R Z7311 u82 82),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3697⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z5429,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨Z1770,Z6930,Z1770,Z1770⟩,⟨Z2978,(R Z7442 u89 89),Z2978,Z2978⟩,Z3881⟩,⟨⟨(R u21 Z1102 21),Z5803,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2133,(R Z7093 u82 82),Z2133,Z2133⟩,⟨Z3211,(R (R Z7581 u83 83) u89 89),Z3211,Z3211⟩,Z4236⟩⟩,⟨⟨⟨(R u72 Z276 72),Z4499,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1413,(R (R Z6571 u37 37) u101 101),Z1413,Z1413⟩,⟨(R u48 Z2359 48),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3495,(R (R Z7770 u37 37) u101 101),Z3495,Z3495⟩⟩,⟨⟨(R Z564 u67 67),(R Z4722 u124 124),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1581 32),(R Z6805 u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2757 u50 50),(R Z7344 u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3759⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z5478 u124 124),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1844,(R Z6989 u89 89),Z1844,Z1844⟩,⟨(R (R Z3047 u115 115) u124 124),(R (R Z7495 u82 82) u83 83),(R (R Z3047 u115 115) u124 124),(R (R Z3047 u115 115) u124 124)⟩,Z4070⟩,⟨⟨(R u21 Z1164 21),Z5865,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2170,Z7128,Z2170,Z2170⟩,⟨(R Z3262 u111 111),(R (R (R (R Z7607 u37 37) u83 83) u101 101) u118 118),(R Z3262 u111 111),(R Z3262 u111 111)⟩,Z4294⟩⟩,⟨⟨⟨(R u72 Z336 72),(R Z4558 u100 100),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R Z1463 u124 124),Z6648,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u48 Z2456 48),(R (R (R Z7265 u37 37) u74 74) u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3553,(R (R (R Z7798 u37 37) u101 101) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z5163,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R u32 Z1631 32),Z6847,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2829,Z7367,Z2829,Z2829⟩,Z3821⟩,⟨⟨Z999,(R Z5563 u124 124),Z999,Z999⟩,⟨Z2013,(R Z7028 u118 118),Z2013,Z2013⟩,⟨(R Z3127 u57 57),(R Z7525 u82 82),(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4126⟩,⟨⟨(R u32 Z1219 32),(R Z6120 u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2213,Z7159,Z2213,Z2213⟩,⟨Z3324,(R Z7632 u83 83),Z3324,Z3324⟩,Z4350⟩⟩,⟨⟨⟨(R (R u72 Z404 72) u80 80),Z4614,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6726 u118 118),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u113 Z2520 113),(R (R Z7283 u74 74) u118 118),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3619,Z7819,Z3619,Z3619⟩⟩,⟨⟨Z666,(R Z5330 u100 100),Z666,Z666⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6882,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2890 u118 118),Z7392,(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3858⟩,⟨⟨(R u21 Z1051 21),(R Z5706 u124 124),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u112 (R u72 Z2065 72) 112),(R Z7055 u83 83),(R u112 (R u72 Z2065 72) 112),(R u112 (R u72 Z2065 72) 112)⟩,⟨Z3156,(R Z7550 u82 82),Z3156,Z3156⟩,Z4182⟩,⟨⟨Z1309,Z6285,Z1309,Z1309⟩,⟨(R Z2241 u111 111),(R Z7185 u74 74),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3385,(R (R (R (R Z7707 u37 37) u89 89) u101 101) u118 118),Z3385,Z3385⟩,Z4399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z4410 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1316,Z6344,Z1316,Z1316⟩,⟨(R u48 Z2249 48),(R Z7198 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3420,(R (R Z7713 u89 89) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4630,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1523 32),Z6744,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2647,(R Z7290 u74 74),Z2647,Z2647⟩,⟨Z3641,Z7838,Z3641,Z3641⟩⟩,⟨⟨Z671,Z5372,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6903 u74 74) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2927 113),Z7397,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3863⟩,⟨⟨(R u21 Z1062 21),Z5743,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z2084,Z7064,Z2084,Z2084⟩,⟨Z3167,(R Z7555 u82 82),Z3167,Z3167⟩,Z4206⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R Z4458 u124 124),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1376,(R (R Z6516 u89 89) u118 118),Z1376,Z1376⟩,⟨Z2318,(R (R Z7220 u74 74) u83 83),Z2318,Z2318⟩,⟨Z3458,(R (R Z7742 u37 37) u101 101),Z3458,Z3458⟩⟩,⟨⟨Z541,Z4690,Z541,Z541⟩,⟨(R u96 Z1561 96),Z6777,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u113 Z2718 113),(R Z7317 u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3708⟩,⟨⟨Z747,Z5435,Z747,Z747⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z6951 u37 37) u82 82) u101 101),(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,⟨(R Z2997 u114 114),(R (R Z7461 u37 37) u101 101),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3911⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5816,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2141,(R Z7101 u83 83),Z2141,Z2141⟩,⟨Z3233,(R (R (R Z7589 u37 37) u83 83) u101 101),Z3233,Z3233⟩,Z4254⟩⟩,⟨⟨⟨Z293,Z4518,Z293,Z293⟩,⟨(R u32 Z1425 32),(R (R Z6603 u37 37) u101 101),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2364 48),(R Z7248 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3503,(R (R Z7775 u37 37) u101 101),Z3503,Z3503⟩⟩,⟨⟨Z586,Z4930,Z586,Z586⟩,⟨(R u96 Z1602 96),(R Z6812 u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2797,(R Z7351 u89 89),Z2797,Z2797⟩,Z3764⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z5503 u124 124),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1963,(R (R Z7001 u37 37) u101 101),Z1963,Z1963⟩,⟨Z3061,(R (R Z7512 u82 82) u89 89),Z3061,Z3061⟩,Z4086⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5871,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z7137 u37 37) u101 101),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7616 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4314⟩⟩,⟨⟨⟨(R u72 Z383 72),(R (R Z4578 u100 100) u124 124),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u21 Z1484 21),(R Z6680 u118 118),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2481 112),(R (R (R Z7270 u37 37) u74 74) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3561,(R (R Z7804 u37 37) u101 101),Z3561,Z3561⟩⟩,⟨⟨Z622,Z5192,Z622,Z622⟩,⟨(R u96 Z1643 96),(R (R Z6856 u37 37) u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2838 u115 115),(R (R (R Z7372 u37 37) u101 101) u118 118),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3829⟩,⟨⟨Z1034,(R Z5585 u124 124),Z1034,Z1034⟩,⟨(R Z2028 u111 111),(R (R Z7040 u74 74) u83 83),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3135,(R (R Z7534 u82 82) u118 118),Z3135,Z3135⟩,Z4146⟩,⟨⟨(R u96 Z1238 96),(R Z6193 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2223,Z7168,Z2223,Z2223⟩,⟨Z3331,(R Z7694 u89 89),Z3331,Z3331⟩,Z4370⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4419,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z6381 u82 82) u118 118),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2259 48),(R (R Z7205 u74 74) u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3430,(R Z7720 u89 89),Z3430,Z3430⟩⟩,⟨⟨Z478,Z4646,Z478,Z478⟩,⟨(R u32 Z1533 32),(R (R Z6753 u74 74) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7296 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3651,Z7851,Z3651,Z3651⟩⟩,⟨⟨Z694,Z5411,Z694,Z694⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R (R Z6909 u37 37) u74 74) u101 101),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2946,(R (R Z7412 u83 83) u89 89),Z2946,Z2946⟩,Z3869⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z5749,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R (R Z2109 u9 9) u57 57),Z7081,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3184,(R Z7561 u82 82),Z3184,Z3184⟩,Z4218⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4474 u100 100),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1405,(R (R Z6540 u37 37) u101 101),Z1405,Z1405⟩,⟨(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R Z7225 u74 74) u83 83),(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R (R Z2343 u101 101) u110 110) u111 111)⟩,⟨Z3464,(R (R Z7746 u37 37) u101 101),Z3464,Z3464⟩⟩,⟨⟨Z548,(R Z4710 u124 124),Z548,Z548⟩,⟨(R u32 Z1574 32),(R (R Z6795 u82 82) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2744,(R (R (R Z7324 u37 37) u83 83) u101 101),Z2744,Z2744⟩,Z3721⟩,⟨⟨Z762,Z5439,Z762,Z762⟩,⟨Z1821,(R Z6958 u82 82),Z1821,Z1821⟩,⟨Z3006,(R (R Z7465 u37 37) u101 101),Z3006,Z3006⟩,Z4050⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5849,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2151,(R Z7105 u83 83),Z2151,Z2151⟩,⟨Z3248,(R Z7594 u83 83),Z3248,Z3248⟩,Z4266⟩⟩,⟨⟨⟨Z315,Z4534,Z315,Z315⟩,⟨(R u32 Z1432 32),(R (R Z6613 u37 37) u101 101),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2405 48),(R Z7254 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3517,Z7783,Z3517,Z3517⟩⟩,⟨⟨Z591,Z5053,Z591,Z591⟩,⟨(R u96 Z1606 96),(R (R (R Z6831 u37 37) u89 89) u101 101),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2813 u51 51),Z7356,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3771⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5508,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R (R Z7011 u37 37) u101 101) u118 118),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3078,(R (R Z7516 u82 82) u89 89),Z3078,Z3078⟩,Z4098⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R Z5997 u37 37) u101 101),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2203,(R (R Z7146 u37 37) u101 101),Z2203,Z2203⟩,⟨Z3317,(R (R Z7623 u83 83) u118 118),Z3317,Z3317⟩,Z4322⟩⟩,⟨⟨⟨(R u72 Z391 72),Z4594,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1502,Z6708,Z1502,Z1502⟩,⟨(R u49 Z2500 49),(R Z7275 u74 74),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3591,(R (R (R Z7810 u37 37) u101 101) u118 118),Z3591,Z3591⟩⟩,⟨⟨Z645,Z5214,Z645,Z645⟩,⟨(R u96 Z1648 96),(R Z6869 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2853,(R (R Z7376 u37 37) u101 101),Z2853,Z2853⟩,Z3842⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z5643,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u48 Z2035 48),(R Z7047 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3145,(R (R (R Z7539 u37 37) u82 82) u101 101),Z3145,Z3145⟩,Z4158⟩,⟨⟨(R u96 Z1245 96),(R Z6221 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2230,(R (R Z7177 u74 74) u89 89),Z2230,Z2230⟩,⟨Z3339,(R Z7699 u89 89),Z3339,Z3339⟩,Z4379⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4434,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z6400 u82 82),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2275 112),(R (R Z7209 u74 74) u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3437,(R Z7728 u89 89),Z3437,Z3437⟩⟩,⟨⟨Z518,Z4658,Z518,Z518⟩,⟨(R u96 Z1547 96),(R Z6761 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R (R (R Z2678 u100 100) u114 114) u115 115) u124 124),Z7306,(R (R (R (R Z2678 u100 100) u114 114) u115 115) u124 124),(R (R (R (R Z2678 u100 100) u114 114) u115 115) u124 124)⟩,Z3677⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R Z5421 u100 100),(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),(R Z6916 u74 74),(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨Z2965,(R Z7435 u89 89),Z2965,Z2965⟩,Z3878⟩,⟨⟨(R u21 Z1099 21),(R Z5782 u100 100),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2116,(R Z7089 u82 82),Z2116,Z2116⟩,⟨(R Z3207 u110 110),(R (R Z7578 u83 83) u89 89),(R Z3207 u110 110),(R Z3207 u110 110)⟩,Z4230⟩⟩,⟨⟨⟨Z257,Z4490,Z257,Z257⟩,⟨(R (R Z1410 u83 83) u89 89),Z6564,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2350 48),(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3489,Z7764,Z3489,Z3489⟩⟩,⟨⟨(R Z559 u67 67),Z4716,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1578 32),(R Z6800 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2754,(R Z7329 u83 83),Z2754,Z2754⟩,Z3741⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5459,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1834,(R Z6982 u89 89),Z1834,Z1834⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7490 u82 82) u83 83) u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4064⟩,⟨⟨(R u21 Z1160 21),Z5862,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2162,(R (R Z7123 u89 89) u118 118),Z2162,Z2162⟩,⟨(R Z3258 u111 111),(R Z7599 u83 83),(R Z3258 u111 111),(R Z3258 u111 111)⟩,Z4282⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4550,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1450 96),(R (R Z6628 u37 37) u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2409 48),(R Z7262 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3524,Z7792,Z3524,Z3524⟩⟩,⟨⟨Z611,Z5089,Z611,Z611⟩,⟨(R u32 Z1627 32),(R Z6837 u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2823,(R (R Z7362 u37 37) u101 101),Z2823,Z2823⟩,Z3799⟩,⟨⟨Z990,(R (R Z5548 u100 100) u124 124),Z990,Z990⟩,⟨Z2002,(R Z7022 u118 118),Z2002,Z2002⟩,⟨Z3115,(R Z7522 u82 82),Z3115,Z3115⟩,Z4118⟩,⟨⟨(R u32 Z1210 32),(R Z6045 u82 82),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2209,(R (R Z7150 u37 37) u101 101),Z2209,Z2209⟩,⟨Z3321,(R Z7629 u83 83),Z3321,Z3321⟩,Z4338⟩⟩,⟨⟨⟨(R (R u72 Z400 72) u80 80),Z4606,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R Z1515 u89 89),(R Z6720 u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u113 Z2517 113),(R Z7280 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3616,(R (R Z7814 u37 37) u101 101),Z3616,Z3616⟩⟩,⟨⟨Z654,Z5312,Z654,Z654⟩,⟨(R u96 Z1654 96),Z6873,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2872,Z7384,Z2872,Z2872⟩,Z3852⟩,⟨⟨(R u21 Z1045 21),(R Z5671 u100 100),(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u48 Z2047 48),(R Z7052 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3153,(R (R (R Z7544 u37 37) u82 82) u101 101),Z3153,Z3153⟩,Z4171⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6269,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2237 u111 111),(R Z7181 u74 74),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3378,(R Z7704 u89 89),Z3378,Z3378⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4446,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1371,(R (R Z6432 u83 83) u118 118),Z1371,Z1371⟩,⟨Z2302,(R (R Z7213 u74 74) u82 82),Z2302,Z2302⟩,⟨Z3452,(R (R Z7733 u37 37) u101 101),Z3452,Z3452⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4674,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),(R Z6768 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R (R (R Z7312 u37 37) u82 82) u101 101),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,Z3699⟩,⟨⟨Z724,Z5431,Z724,Z724⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6932 u82 82),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2991,(R (R Z7445 u37 37) u101 101),Z2991,Z2991⟩,Z3883⟩,⟨⟨(R u21 Z1104 21),Z5807,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2134,(R (R Z7096 u83 83) u89 89),Z2134,Z2134⟩,⟨Z3222,(R (R Z7582 u83 83) u89 89),Z3222,Z3222⟩,Z4238⟩⟩,⟨⟨⟨(R u72 Z277 72),(R Z4502 u124 124),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u32 Z1414 32),(R (R Z6572 u37 37) u101 101),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2360 48),(R (R Z7244 u74 74) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3496,(R (R (R Z7771 u37 37) u101 101) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z565,(R Z4723 u124 124),Z565,Z565⟩,⟨(R u32 Z1582 32),(R (R Z6807 u83 83) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2759 u50 50),(R (R (R Z7345 u37 37) u89 89) u101 101),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3760⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5480,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1924,(R Z6990 u89 89),Z1924,Z1924⟩,⟨(R (R Z3049 u115 115) u124 124),(R (R (R Z7496 u82 82) u83 83) u118 118),(R (R Z3049 u115 115) u124 124),(R (R Z3049 u115 115) u124 124)⟩,Z4074⟩,⟨⟨Z1167,(R Z5866 u124 124),Z1167,Z1167⟩,⟨Z2176,(R (R Z7129 u37 37) u101 101),Z2176,Z2176⟩,⟨Z3264,(R (R (R Z7608 u37 37) u83 83) u101 101),Z3264,Z3264⟩,Z4298⟩⟩,⟨⟨⟨Z346,(R Z4562 u100 100),Z346,Z346⟩,⟨Z1466,Z6652,Z1466,Z1466⟩,⟨(R u48 Z2461 48),(R (R (R Z7266 u37 37) u74 74) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3555,(R (R Z7799 u37 37) u101 101),Z3555,Z3555⟩⟩,⟨⟨(R Z616 u80 80),Z5176,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u32 Z1634 32),(R (R Z6848 u37 37) u101 101),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2833,Z7368,Z2833,Z2833⟩,Z3823⟩,⟨⟨Z1005,Z5565,Z1005,Z1005⟩,⟨Z2022,(R Z7030 u118 118),Z2022,Z2022⟩,⟨(R Z3130 u57 57),(R Z7528 u82 82),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4130⟩,⟨⟨(R u96 Z1229 96),(R (R Z6137 u37 37) u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2214,Z7160,Z2214,Z2214⟩,⟨Z3325,(R Z7688 u89 89),Z3325,Z3325⟩,Z4354⟩⟩,⟨⟨⟨(R (R u72 Z405 72) u80 80),Z4618,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1519,Z6730,Z1519,Z1519⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R Z7284 u74 74) u118 118),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3620,Z7820,Z3620,Z3620⟩⟩,⟨⟨Z667,Z5336,Z667,Z667⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6893 u37 37) u101 101),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2891,Z7393,Z2891,Z2891⟩,Z3859⟩,⟨⟨(R u21 Z1052 21),(R Z5712 u100 100),(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u112 Z2070 112),(R Z7057 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3157,(R Z7551 u82 82),Z3157,Z3157⟩,Z4190⟩,⟨⟨Z1312,Z6287,Z1312,Z1312⟩,⟨Z2242,(R Z7186 u74 74),Z2242,Z2242⟩,⟨Z3388,(R (R (R Z7708 u37 37) u89 89) u101 101),Z3388,Z3388⟩,Z4400⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31086 ok31086)
