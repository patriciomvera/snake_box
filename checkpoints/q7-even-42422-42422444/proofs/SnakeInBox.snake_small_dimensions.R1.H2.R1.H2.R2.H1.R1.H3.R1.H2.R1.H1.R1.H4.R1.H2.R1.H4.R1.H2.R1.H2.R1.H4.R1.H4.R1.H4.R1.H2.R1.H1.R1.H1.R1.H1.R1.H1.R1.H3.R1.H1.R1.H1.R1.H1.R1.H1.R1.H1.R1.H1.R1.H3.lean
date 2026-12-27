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
private def s17913 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 8043708252224643252268) (lf 548875) (lf 548875)) (node (lf 30239992635415) (lf 130849265975316) (lf 30239992635415) (lf 30239992635415)) (lf 2007273) (lf 3178857)) (node (node (lf 114908697043081) (lf 9372081028500401651824) (lf 114908697043081) (lf 114908697043081)) (node (lf 516157) (lf 10335059994) (lf 516157) (lf 516157)) (lf 2023543) (lf 92363809120296)) (node (node (lf 8043618172539944263818) (lf 17248206870) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 130855844044998) (lf 884774) (lf 130855844044998) (lf 130855844044998)) (lf 2105599) (lf 6715371531134182948888)) (node (node (lf 7181131821) (lf 1126030759531855982) (lf 7181131821) (lf 7181131821)) (node (lf 118211661586583) (lf 135255903092846) (lf 118211661586583) (lf 118211661586583)) (lf 3211559) (lf 6715398556030482104350))) (node (node (node (lf 1138699) (lf 8855355985369596788782) (lf 1138699) (lf 1138699)) (node (lf 12416639145) (lf 884756) (lf 12416639145) (lf 12416639145)) (lf 893035) (lf 3277173)) (node (node (lf 30238650343447) (lf 725157614727577612) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515681) (lf 115459056353306) (lf 1515681) (lf 1515681)) (lf 66528306077753) (lf 1135020364117164099)) (node (node (lf 34636696870927) (lf 2105382) (lf 34636696870927) (lf 34636696870927)) (node (lf 14027432081) (lf 1071972167417741362) (lf 14027432081) (lf 14027432081)) (lf 3449251) (lf 7600770212876601507868)) (node (node (lf 4094009357) (lf 134149546344456) (lf 4094009357) (lf 4094009357)) (lf 14564384981) (lf 3375425) (lf 8043708244528061857822))) (node (node (node (lf 95117487743115) (lf 9372026953419035902006) (lf 95117487743115) (lf 95117487743115)) (node (lf 1126004373065261210) (lf 82466727821334) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 69826572574767) (lf 3244411)) (node (node (lf 963857191877664914) (lf 10805690382) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1468216364308684866) (lf 108856349179940) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1144052860663316666) (lf 6346391609265000529936)) (node (node (lf 270353) (lf 135250735710258) (lf 270353) (lf 270353)) (node (lf 1744981) (lf 9002956971651933814852) (lf 1744981) (lf 1744981)) (lf 3178773) (lf 6862972507520915324956)) (node (node (lf 3288719401) (lf 135249326424076) (lf 3288719401) (lf 3288719401)) (lf 16779010202) (lf 3457353) (lf 8855364989270316662824))) (node (node (node (lf 96217938927759) (lf 1144052852273938504) (lf 96217938927759) (lf 96217938927759)) (node (lf 4228341815) (lf 9002902903167637831702) (lf 4228341815) (lf 4228341815)) (lf 111225898279994892218925104) (lf 79172890812432)) (node (node (lf 1269787) (lf 10804936724) (lf 1269787) (lf 1269787)) (node (lf 59928820162629) (lf 884772) (lf 59928820162629) (lf 59928820162629)) (lf 69827243729007) (lf 7527055287578597376016)) (node (node (lf 31338833174565) (lf 1319020) (lf 31338833174565) (lf 31338833174565)) (node (lf 134154915848388) (lf 9224471024023693590598) (lf 134154915848388) (lf 134154915848388)) (lf 3440925) (lf 981870486714122268)) (node (node (lf 1378133375436881971) (lf 9530343438) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 6375989279) (lf 3359067) (lf 7896017206044386557996)))) (node (node (node (node (lf 1122313) (lf 8855419034664868462636) (lf 1122313) (lf 1122313)) (node (lf 104465954168982) (lf 127550328553492) (lf 104465954168982) (lf 104465954168982)) (lf 1908841) (lf 3178861)) (node (node (lf 7674638256168252833928) (lf 141296371138568) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 466993) (lf 10335076378) (lf 466993) (lf 466993)) (lf 69826975031351) (lf 810742495423397932)) (node (node (lf 51129237069837) (lf 1157560354500165658) (lf 51129237069837) (lf 51129237069837)) (node (lf 1712209) (lf 16778215462) (lf 1712209) (lf 1712209)) (lf 3187075) (lf 7527046284777389129752)) (node (node (lf 7181033483) (lf 9126969352) (lf 7181033483) (lf 7181033483)) (node (lf 972895731106496662) (lf 9076897078030818508882) (lf 972895731106496662) (lf 972895731106496662)) (lf 3326247) (lf 6862999530218191224862))) (node (node (node (lf 1812062219) (lf 7822239241346715402292) (lf 1812062219) (lf 1812062219)) (node (lf 4094124083) (lf 1044950569250865172) (lf 4094124083) (lf 4094124083)) (lf 68726792478765) (lf 3211639)) (node (node (lf 1252047977422454807) (lf 10805673996) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 2105505) (lf 135250265948186) (lf 2105505) (lf 2105505)) (lf 113643749955257345633878072) (lf 131949449314371)) (node (node (lf 86441664369572614550798358) (lf 141303619682342) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1522263958689046594) (lf 134148204101682) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 3383707) (lf 8855148809891132719132)) (node (node (lf 12617908397) (lf 78074720927756) (lf 12617908397) (lf 12617908397)) (lf 1794139) (lf 3506497) (lf 9371927861033094037534))) (node (node (node (lf 774704907479523466) (lf 8043708259921224646714) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4094124077) (lf 945838390623109142) (lf 4094124077) (lf 4094124077)) (lf 140203907735759) (lf 3506557)) (node (node (lf 13745439023113) (lf 88520216379406) (lf 13745439023113) (lf 13745439023113)) (node (lf 1687751) (lf 13153894436) (lf 1687751) (lf 1687751)) (lf 68727732084845) (lf 8043492064049366286352)) (node (node (lf 1319057) (lf 13288128545) (lf 1319057) (lf 1319057)) (node (lf 46734814781461) (lf 9076897070334237114436) (lf 46734814781461) (lf 46734814781461)) (lf 3211543) (lf 8043591149838238384156)) (node (node (lf 3288702993) (lf 1098956382188765198) (lf 3288702993) (lf 3288702993)) (lf 6241869853) (lf 3457357) (lf 9372080988917983051816))) (node (node (node (lf 927837190414786698) (lf 9372081008709192351820) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4228309023) (lf 130851950936086) (lf 4228309023) (lf 4228309023)) (lf 1153054011731607728) (lf 1134990677303123992)) (node (node (lf 50031738724379) (lf 1318932) (lf 50031738724379) (lf 50031738724379)) (node (lf 114912724033677) (lf 16778215460) (lf 114912724033677) (lf 114912724033677)) (lf 115457138711704186634616894) (lf 7600977371862391160848)) (node (node (lf 57727649128485) (lf 16375881844) (lf 57727649128485) (lf 57727649128485)) (node (lf 47834326425623) (lf 134154512400466) (lf 47834326425623) (lf 47834326425623)) (lf 3359007) (lf 9298140883638609985564)) (node (node (lf 29140480991253) (lf 891795194289242132) (lf 29140480991253) (lf 29140480991253)) (lf 1056863) (lf 3408225) (lf 9371756731943835041836)))) (node (node (node (node (lf 40134926082057) (lf 9372026947921477763116) (lf 40134926082057) (lf 40134926082057)) (node (lf 135252682399894) (lf 107759387836436) (lf 135252682399894) (lf 135252682399894)) (lf 66527500509225) (lf 3342703)) (node (node (lf 115459056910483) (lf 891801246032773128) (lf 115459056910483) (lf 115459056910483)) (node (lf 1564857) (lf 1098962979258777626) (lf 1564857) (lf 1564857)) (lf 17047675094) (lf 95665565229102)) (node (node (lf 85837127663781805736280076) (lf 1318948) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5436448841) (lf 1098987168514752562) (lf 5436448841) (lf 5436448841)) (lf 3252619) (lf 9372026936926361485336)) (node (node (lf 1342130966160048138) (lf 74774038855688) (lf 1342130966160048138) (lf 1342130966160048138)) (lf 5973401673) (lf 3260715) (lf 8043618172535514284062))) (node (node (node (lf 10403029131) (lf 981883680853655604) (lf 10403029131) (lf 10403029131)) (node (lf 4228341787) (lf 1099005860212703252) (lf 4228341787) (lf 4228341787)) (lf 62129722466349) (lf 3408249)) (node (node (lf 100615582834835) (lf 141296773791758) (lf 100615582834835) (lf 100615582834835)) (node (lf 1613893) (lf 9003056027753991962650) (lf 1613893) (lf 1613893)) (lf 68727731871803) (lf 6346364587667236257808)) (node (node (lf 720663361889681550) (lf 409633) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 118211795902611) (lf 115461874925636) (lf 118211795902611) (lf 118211795902611)) (lf 3211535) (lf 6641584557038233780252)) (node (node (lf 3154436111) (lf 84671790792716) (lf 3154436111) (lf 3154436111)) (lf 67626072694811) (lf 3195205) (lf 6715425583125804515368))) (node (node (node (lf 918828892453732493) (lf 9371927876426256826426) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8389107757) (lf 10066739222) (lf 8389107757) (lf 8389107757)) (lf 139654084813006) (lf 3473791)) (node (node (lf 48929945346057) (lf 1098966829294845966) (lf 48929945346057) (lf 48929945346057)) (node (lf 57729796874311) (lf 945864778902454308) (lf 57729796874311) (lf 57729796874311)) (lf 114852675792889672658288700) (lf 774698305577123856)) (node (node (lf 160532187676709) (lf 1044943976006484038) (lf 160532187676709) (lf 160532187676709)) (node (lf 64327135043605) (lf 130855172161606) (lf 64327135043605) (lf 64327135043605)) (lf 3408153) (lf 837755297430192156)) (node (node (lf 11879702697) (lf 9529868302) (lf 11879702697) (lf 11879702697)) (lf 6376087639) (lf 3277139) (lf 8855220876281263800364))) (node (node (node (lf 9346855575561) (lf 9372026969911710318676) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341855) (lf 8560235088593331830806) (lf 8523341855) (lf 8523341855)) (lf 68727597867093) (lf 85766739353628)) (node (node (lf 10404369013426501148682) (lf 10805411860) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 13758922892) (lf 1099009158747635748) (lf 13758922892) (lf 13758922892)) (lf 1153061709118619838) (lf 6346382606463792283672)) (node (node (lf 127555698294953) (lf 16778535034) (lf 127555698294953) (lf 127555698294953)) (node (lf 65426780905495) (lf 130857453863016) (lf 65426780905495) (lf 65426780905495)) (lf 3522847) (lf 6715371534432717832222)) (node (node (lf 12617973941) (lf 882790193923571732) (lf 12617973941) (lf 12617973941)) (lf 1777873) (lf 3514795) (lf 8855274919476792344620)))) (node (node (node (node (lf 10201727113) (lf 8043618181331607306286) (lf 10201727113) (lf 10201727113)) (node (lf 3825639449) (lf 1044943972181000212) (lf 3825639449) (lf 3825639449)) (lf 16175145129) (lf 3506545)) (node (node (lf 46732801187861) (lf 1044923633363648520) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548465) (lf 9076680874462378754074) (lf 1548465) (lf 1548465)) (lf 139654554370230) (lf 131948912115779)) (node (node (lf 103364831715468) (lf 141302814277668) (lf 103364831715468) (lf 103364831715468)) (node (lf 14027448525) (lf 15972810802) (lf 14027448525) (lf 14027448525)) (lf 3318163) (lf 6641539521041959993372)) (node (node (lf 3288702989) (lf 108860778528776) (lf 3288702989) (lf 3288702989)) (lf 8120901717) (lf 3277107) (lf 9371783745845017919518))) (node (node (node (lf 42333143965709) (lf 8043618185729653817398) (lf 42333143965709) (lf 42333143965709)) (node (lf 67623924949019) (lf 7305604289999667413014) (lf 67623924949019) (lf 67623924949019)) (lf 13429788191944845393964) (lf 3506553)) (node (node (lf 100615985488019) (lf 141296773922830) (lf 100615985488019) (lf 100615985488019)) (node (lf 1459212463857246274) (lf 115454224154660) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 13946306040904549089338) (lf 6420169578360718196752)) (node (node (lf 1318945) (lf 127554154201138) (lf 1318945) (lf 1318945)) (node (lf 981902380739747986) (lf 134153572876356) (lf 981902380739747986) (lf 981902380739747986)) (lf 3440913) (lf 6862963500321660567580)) (node (node (lf 104465417232526) (lf 115458116829196) (lf 104465417232526) (lf 104465417232526)) (lf 138003407855771) (lf 3162439) (lf 8043618178033072422952))) (node (node (node (lf 43433863553039) (lf 113257751363656) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091061) (lf 108861718052886) (lf 16980091061) (lf 16980091061)) (lf 139654017433774) (lf 702640711203520528)) (node (node (lf 828750302635278472) (lf 1125988427059118094) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 99135754527523827993837576) (lf 1107994367903711268) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 140754468946164) (lf 8855211853688846254096)) (node (node (lf 161631296618535) (lf 14094180434) (lf 161631296618535) (lf 161631296618535)) (node (lf 134704470319301) (lf 9002956972751445442630) (lf 134704470319301) (lf 134704470319301)) (lf 3522841) (lf 8855274910680699322396)) (node (node (lf 16174686381) (lf 107761669537806) (lf 16174686381) (lf 16174686381)) (lf 6376054863) (lf 3424597) (lf 810742495758942252))) (node (node (node (lf 82209907429036952849072136) (lf 9372026973210245202010) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 17114325175) (lf 1098960780235997206) (lf 17114325175) (lf 17114325175)) (lf 1675407238955171892) (lf 810734798842003486)) (node (node (lf 102814874558603) (lf 141303619682324) (lf 102814874558603) (lf 102814874558603)) (node (lf 100949364644900102929432590) (lf 1107993268392067110) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1056895) (lf 6198817661073102192664)) (node (node (lf 1044936280432255112) (lf 141302814310504) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 135804250415315) (lf 15972810860) (lf 135804250415315) (lf 135804250415315)) (lf 3260709) (lf 6862963501421172195358)) (node (node (lf 16376103093) (lf 2550431764) (lf 16376103093) (lf 16376103093)) (lf 1712289) (lf 3228003) (lf 94566053642284))))) (node (node (node (node (node (lf 17314627594) (lf 8855364991469339918380) (lf 17314627594) (lf 17314627594)) (node (lf 65424633258023) (lf 311316) (lf 65424633258023) (lf 65424633258023)) (lf 1908933) (lf 3211625)) (node (node (lf 6493974569610265067656) (lf 1144052852273938552) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 516153) (lf 945840589646364698) (lf 516153) (lf 516153)) (lf 69827109511255) (lf 1080956277062393896)) (node (node (lf 1286173) (lf 1157559254720086038) (lf 1286173) (lf 1286173)) (node (lf 114363102445710) (lf 15972810790) (lf 114363102445710) (lf 114363102445710)) (lf 2105597) (lf 756688305114120216)) (node (node (lf 7181017099) (lf 1157562559697469558) (lf 7181017099) (lf 7181017099)) (node (lf 135804116164759) (lf 135256305746036) (lf 135804116164759) (lf 135804116164759)) (lf 3227943) (lf 6862972508620426952734))) (node (node (node (lf 1006739467) (lf 9372026949020989390894) (lf 1006739467) (lf 1006739467)) (node (lf 12416622761) (lf 16375513108) (lf 12416622761) (lf 12416622761)) (lf 909419) (lf 3309941)) (node (node (lf 47830836387863) (lf 141296639574028) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105529) (lf 127553684439066) (lf 2105529) (lf 2105529)) (lf 113643749955258445950943320) (lf 1135023662652096579)) (node (node (lf 52228882915343) (lf 115459526115366) (lf 52228882915343) (lf 52228882915343)) (node (lf 16174948497) (lf 1098993765584617522) (lf 16174948497) (lf 16174948497)) (lf 3482023) (lf 7822131141761518780444)) (node (node (lf 7315234829) (lf 135249057988616) (lf 7315234829) (lf 7315234829)) (lf 14564384921) (lf 3408193) (lf 8855419026968287068190))) (node (node (node (lf 112709673787531) (lf 1144014369366933558) (lf 112709673787531) (lf 112709673787531)) (node (lf 1126004373065261210) (lf 882787994900398102) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 62129856700463) (lf 3309947)) (node (node (lf 963870386017198226) (lf 17248141326) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1468220762355195970) (lf 409636) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 138555311210682) (lf 6862900443329807499280)) (node (node (lf 1319071) (lf 141303753916466) (lf 1319071) (lf 1319071)) (node (lf 64327403610195) (lf 1044942872938086468) (lf 64327403610195) (lf 64327403610195)) (lf 3277077) (lf 7527055294175667142684)) (node (node (lf 3288719377) (lf 78067875872782) (lf 3288719377) (lf 3288719377)) (lf 6241869909) (lf 3490121) (lf 927833890268758056))) (node (node (node (lf 113810124972175) (lf 8855365009061525962828) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228341807) (lf 115458787917846) (lf 4228341807) (lf 4228341807)) (lf 132507191877809) (lf 1134986279256612880)) (node (node (lf 32437673631771) (lf 17247387668) (lf 32437673631771) (lf 32437673631771)) (node (lf 59929625468997) (lf 15972810788) (lf 59929625468997) (lf 59929625468997)) (lf 69827243663423) (lf 7896044212248988041232)) (node (node (lf 22542605918217) (lf 2105452) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761367) (lf 127557442535506) (lf 1761367) (lf 1761367)) (lf 3473693) (lf 8043708243428550230044)) (node (node (lf 168228903354419) (lf 134149948997646) (lf 168228903354419) (lf 168228903354419)) (lf 8523603999) (lf 3391835) (lf 8043591158634331406380)))) (node (node (node (node (lf 22541666230281) (lf 9298140892434703007788) (lf 22541666230281) (lf 22541666230281)) (node (lf 135252682408119) (lf 7248166932) (lf 135252682408119) (lf 135252682408119)) (lf 66528037642313) (lf 3244397)) (node (node (lf 10403111059) (lf 88519813136392) (lf 10403111059) (lf 10403111059)) (node (lf 1056825) (lf 10335174682) (lf 1056825) (lf 1056825)) (lf 1684412239320891446) (lf 1080958476085649452)) (node (node (lf 51129237020685) (lf 10804838436) (lf 51129237020685) (lf 51129237020685)) (node (lf 5436465229) (lf 1099005860212703270) (lf 5436465229) (lf 5436465229)) (lf 3195139) (lf 7822194189957278826520)) (node (node (lf 7181131787) (lf 7231817306008113594376) (lf 7181131787) (lf 7181131787)) (node (lf 1108004270019068054) (lf 1099005860212736104) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3162411) (lf 837756396941819934))) (node (node (node (lf 122891) (lf 8043600170231632674868) (lf 122891) (lf 122891)) (node (lf 4094124059) (lf 115455969345556) (lf 4094124059) (lf 4094124059)) (lf 59930564993069) (lf 3252619)) (node (node (lf 1252047979033067543) (lf 17248124940) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 565315) (lf 137449289236506) (lf 565315) (lf 565315)) (lf 2056315) (lf 1135039055815114819)) (node (node (lf 86441664369572614550798350) (lf 135250735710246) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1522266157712302146) (lf 108864805060676) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 3211529) (lf 711654511084814364)) (node (node (lf 103365905588364) (lf 882782497342128140) (lf 103365905588364) (lf 103365905588364)) (lf 67626206978075) (lf 3522881) (lf 9372026940224896368670))) (node (node (node (lf 918820095555379338) (lf 8855419042361449857082) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4094124061) (lf 82470620135446) (lf 4094124061) (lf 4094124061)) (lf 140203907735727) (lf 3359103)) (node (node (lf 31337759301653) (lf 141296774512654) (lf 31337759301653) (lf 31337759301653)) (node (lf 1753287) (lf 945863679390810148) (lf 1753287) (lf 1753287)) (lf 68727732084797) (lf 6420241635954756255760)) (node (node (lf 1315079681447624741) (lf 13288874054) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 64327135158293) (lf 115462009143366) (lf 64327135158293) (lf 64327135158293)) (lf 3277079) (lf 9371756723147742019612)) (node (node (lf 7583703081) (lf 82472901722126) (lf 7583703081) (lf 7583703081)) (lf 6241820701) (lf 3539277) (lf 6641611587432091074604))) (node (node (node (lf 927837191354318991) (lf 1080977168320561230) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8523341879) (lf 134150485868566) (lf 8523341879) (lf 8523341879)) (lf 9445818464106941382832) (lf 711654507528044572)) (node (node (lf 50029859659787) (lf 115459526115348) (lf 50029859659787) (lf 50029859659787)) (node (lf 13960323268) (lf 115455969345572) (lf 13960323268) (lf 13960323268)) (lf 115457138711704186097745982) (lf 9372026932528314974224)) (node (node (lf 57727112224777) (lf 17248977012) (lf 57727112224777) (lf 57727112224777)) (node (lf 65426781003799) (lf 135254024044626) (lf 65426781003799) (lf 65426781003799)) (lf 3408159) (lf 9371927859933582409756)) (node (node (lf 64324987412517) (lf 10066509844) (lf 64324987412517) (lf 64324987412517)) (lf 761945) (lf 3440993) (lf 837764093523214380)))) (node (node (node (node (lf 1188989886728962057) (lf 9372080991117006307372) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3825655861) (lf 1098986069003108372) (lf 3825655861) (lf 3825655861)) (lf 1621361844068098120) (lf 3441009)) (node (node (lf 29139004497941) (lf 10805641224) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564833) (lf 1107970178647736346) (lf 1564833) (lf 1564833)) (lf 17047675062) (lf 1080962874132160564)) (node (node (lf 85837127663781805736230924) (lf 2105380) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7583965257) (lf 14093533234) (lf 7583965257) (lf 7583965257)) (lf 3260675) (lf 9372080980121890029592)) (node (node (lf 1342130966965354506) (lf 107761266884616) (lf 1342130966965354506) (lf 1342130966965354506)) (lf 8120901719) (lf 3309867) (lf 8855274911780210950174))) (node (node (node (lf 10403045515) (lf 9371864822732938641460) (lf 10403045515) (lf 10403045515)) (node (lf 67624193450011) (lf 1126027458379579412) (lf 67624193450011) (lf 67624193450011)) (lf 68726792233005) (lf 3424633)) (node (node (lf 118207768879251) (lf 725162012908371982) (lf 118207768879251) (lf 118207768879251)) (node (lf 46734412161093) (lf 1107970178648211482) (lf 46734412161093) (lf 46734412161093)) (lf 69827243499579) (lf 7526956208386795044880)) (node (node (lf 855771900802187414) (lf 1318962) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 120410819158163) (lf 127556503011396) (lf 120410819158163) (lf 120410819158163)) (lf 3244303) (lf 6715371533333206204444)) (node (node (lf 7449468967) (lf 9395535884) (lf 7449468967) (lf 7449468967)) (lf 12765570287955625000986) (lf 3260741) (lf 7822230227550390878248))) (node (node (node (lf 1171471) (lf 9372026955618059157562) (lf 1171471) (lf 1171471)) (node (lf 8389107741) (lf 1044917583901769750) (lf 8389107741) (lf 8389107741)) (lf 139654084812974) (lf 3506559)) (node (node (lf 84628054252200188107210772) (lf 1157559254183215118) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 57729259986953) (lf 1044943972181000228) (lf 57729259986953) (lf 57729259986953)) (lf 114852675792889672121417788) (lf 7600833256674315042832)) (node (node (lf 1315079681447624741) (lf 1157552660871446598) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 102762089264516544363790356) (lf 134153707094086) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3424537) (lf 7600896313666168111132)) (node (node (lf 11879702673) (lf 1044913185855258638) (lf 11879702673) (lf 11879702673)) (lf 6376087631) (lf 3293523) (lf 9371729710346070769708))) (node (node (node (lf 26939175854093) (lf 9372081013107238862932) (lf 26939175854093) (lf 26939175854093)) (node (lf 17114325179) (lf 945838392368316438) (lf 17114325179) (lf 17114325179)) (lf 68727597867061) (lf 927827290380328988)) (node (node (lf 87421711769747) (lf 17247862804) (lf 87421711769747) (lf 87421711769747)) (node (lf 114362968211596) (lf 1126035154961088548) (lf 114362968211596) (lf 114362968211596)) (lf 1153061709118554302) (lf 6862891440528599253016)) (node (node (lf 127555161366664) (lf 17249026170) (lf 127555161366664) (lf 127555161366664)) (node (lf 103366625961301253300994070) (lf 134155988795496) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3178789) (lf 7895963155152276619294)) (node (node (lf 134153036562613) (lf 10334978068) (lf 134153036562613) (lf 134153036562613)) (lf 2105561) (lf 3539297) (lf 963864884029227052)))) (node (node (node (node (lf 11275468937) (lf 9297996778346138517550) (lf 11275468937) (lf 11275468937)) (node (lf 8120639541) (lf 1098987168514752532) (lf 8120639541) (lf 8120639541)) (lf 16108036264) (lf 3539313)) (node (node (lf 1243039680132481045) (lf 1157552656710696968) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1548449) (lf 108861986488346) (lf 1548449) (lf 1548449)) (lf 66528440393833) (lf 8053653571)) (node (node (lf 17044242358287) (lf 17247862820) (lf 17044242358287) (lf 17044242358287)) (node (lf 16174948559) (lf 16375513138) (lf 16174948559) (lf 16174948559)) (lf 3326211) (lf 6862900449926877265948)) (node (node (lf 4094009381) (lf 115457848393736) (lf 4094009381) (lf 4094009381)) (lf 8120901705) (lf 3309875) (lf 927828389891997726))) (node (node (node (lf 42334217707533) (lf 9371783759039157452854) (lf 42334217707533) (lf 42334217707533)) (node (lf 8254873627) (lf 84672461881366) (lf 8254873627) (lf 8254873627)) (lf 1957999) (lf 3539321)) (node (node (lf 118208171532435) (lf 88520215805966) (lf 118208171532435) (lf 118208171532435)) (node (lf 14228750533) (lf 127550328455204) (lf 14228750533) (lf 14228750533)) (lf 140204713140443) (lf 6862891436130552741904)) (node (node (lf 270367) (lf 17247862834) (lf 270367) (lf 270367)) (node (lf 117661972979858) (lf 135253084520516) (lf 117661972979858) (lf 117661972979858)) (lf 3457297) (lf 7527046286976412385308)) (node (node (lf 130854635831471) (lf 127552744914956) (lf 130854635831471) (lf 130854635831471)) (lf 16779010258) (lf 3211591) (lf 927833887450136616))) (node (node (node (lf 43433863667727) (lf 1144027563506122824) (lf 43433863667727) (lf 43433863667727)) (node (lf 12684992669) (lf 7748524306153106620438) (lf 12684992669) (lf 12684992669)) (lf 62129856946281) (lf 756683906732064784)) (node (node (lf 972865490711134344) (lf 1157562552718147598) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 99135754527527676485877768) (lf 1126008766681628708) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 140754468946108) (lf 774698308798349328)) (node (node (lf 161631833489447) (lf 17248698450) (lf 161631833489447) (lf 161631833489447)) (node (lf 134704738771141) (lf 9003056051943247773766) (lf 134704738771141) (lf 134704738771141)) (lf 3277083) (lf 837755300651417628)) (node (node (lf 11879653521) (lf 108861181181966) (lf 11879653521) (lf 11879653521)) (lf 8523604055) (lf 3473749) (lf 7527082324569524437036))) (node (node (node (lf 82209907429036952849055752) (lf 9372081016405773746266) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819226783) (lf 1107967979624955926) (lf 12819226783) (lf 12819226783)) (lf 16980549845) (lf 837756396606275614)) (node (node (lf 6862900449933387776138) (lf 135250735710228) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 131405666967751) (lf 13288128550) (lf 131405666967751) (lf 131405666967751)) (lf 1056893) (lf 6862900447727854010392)) (node (node (lf 3154485259) (lf 1157559260223012968) (lf 3154485259) (lf 3154485259)) (node (lf 119311441748119) (lf 16375513196) (lf 119311441748119) (lf 119311441748119)) (lf 3309861) (lf 7527046288075924013086)) (node (node (lf 134153036562613) (lf 107756703219732) (lf 134153036562613) (lf 134153036562613)) (lf 140751985574048) (lf 3260771) (lf 7600977387255553949740))))) (node (node (node (node (node (lf 1204363) (lf 9298086849239174463532) (lf 1204363) (lf 1204363)) (node (lf 65424633258007) (lf 108856349179924) (lf 65424633258007) (lf 65424633258007)) (lf 2007237) (lf 3309929)) (node (node (lf 7674638256168252850316) (lf 725157614459142152) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 516145) (lf 84669643391002) (lf 516145) (lf 516145)) (lf 69827109511223) (lf 92367030345768)) (node (node (lf 15944730714125) (lf 882790198017556506) (lf 15944730714125) (lf 15944730714125)) (node (lf 130855844044942) (lf 16375513126) (lf 130855844044942) (lf 130855844044942)) (lf 2105585) (lf 7895963151853741735960)) (node (node (lf 3959808011) (lf 630578717978099720) (lf 3959808011) (lf 3959808011)) (node (lf 135804116066455) (lf 137455463252086) (lf 135804116066455) (lf 135804116066455)) (lf 3260711) (lf 783713201413275678))) (node (node (node (lf 1812045835) (lf 9372080992216517935150) (lf 1812045835) (lf 1812045835)) (node (lf 12416524441) (lf 16509747220) (lf 12416524441) (lf 12416524441)) (lf 1007723) (lf 3342709)) (node (node (lf 47832447000599) (lf 141296639705100) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450145) (lf 10335649818) (lf 1450145) (lf 1450145)) (lf 113643749955258445950812216) (lf 1135024762163740739)) (node (node (lf 52231030431771) (lf 127554154201126) (lf 52231030431771) (lf 52231030431771)) (node (lf 1728595) (lf 127550597431346) (lf 1728595) (lf 1728595)) (lf 3514795) (lf 7895918118056491204636)) (node (node (lf 59927477723173) (lf 137448081276936) (lf 59927477723173) (lf 59927477723173)) (lf 14564368537) (lf 3440961) (lf 981871588239163422))) (node (node (node (lf 95118293049483) (lf 9372080996614564446262) (lf 95118293049483) (lf 95118293049483)) (node (lf 1548349) (lf 891795194289356822) (lf 1548349) (lf 1548349)) (lf 69826438094895) (lf 3391869)) (node (node (lf 963870386419851410) (lf 1044923633766301710) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1468220762757849154) (lf 7248166948) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 139654822838458) (lf 711647910793822224)) (node (node (lf 1319069) (lf 13154656324) (lf 1319069) (lf 1319069)) (node (lf 64327672045651) (lf 1098986069003436100) (lf 64327672045651) (lf 64327672045651)) (lf 3293461) (lf 7600842270470639566876)) (node (node (lf 7583703087) (lf 78068681179150) (lf 7583703087) (lf 7583703087)) (lf 6241869901) (lf 3539273) (lf 9298239969427482083368))) (node (node (node (lf 113811198713999) (lf 9298086866831360507980) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228341791) (lf 127553416003606) (lf 4228341791) (lf 4228341791)) (lf 1153054011731804368) (lf 756688304778575896)) (node (node (lf 50029859676187) (lf 107756703195156) (lf 50029859676187) (lf 50029859676187)) (node (lf 59928551661581) (lf 16375513124) (lf 59928551661581) (lf 59928551661581)) (lf 115457138711704186634747998) (lf 8043618164838932889616)) (node (node (lf 57727112241189) (lf 15973228654) (lf 57727112241189) (lf 57727112241189)) (node (lf 48934106488855) (lf 14093746258) (lf 48934106488855) (lf 48934106488855)) (lf 3490077) (lf 8855419025868775440412)) (node (node (lf 168229171789875) (lf 135249460641806) (lf 168229171789875) (lf 168229171789875)) (lf 778333) (lf 3318163) (lf 8855247897879028072492)))) (node (node (node (node (lf 40133852274697) (lf 1080958476622889004) (lf 40133852274697) (lf 40133852274697)) (node (lf 1107989974287310998) (lf 13153894420) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 66528037642281) (lf 3244399)) (node (node (lf 14161207443) (lf 88519813152776) (lf 14161207443) (lf 14161207443)) (node (lf 96718788214909369626001440) (lf 1044919782925025306) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1684415537855774774) (lf 94566053601324)) (node (node (lf 85835946946058649289785356) (lf 10804936740) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 5436465225) (lf 13153894450) (lf 5436465225) (lf 5436465225)) (lf 3219847) (lf 8043555118842196099096)) (node (node (lf 1342104577880981514) (lf 84671522357256) (lf 1342104577880981514) (lf 1342104577880981514)) (lf 1108004270018969750) (lf 3195179) (lf 7600896314765679738910))) (node (node (node (lf 221195) (lf 9371765743541136310324) (lf 221195) (lf 221195)) (node (lf 67624059232283) (lf 1098993765584617492) (lf 67624059232283) (lf 67624059232283)) (lf 68727060930637) (lf 3342711)) (node (node (lf 1252047979033116695) (lf 141296640294924) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 581699) (lf 8560235090792355086362) (lf 581699) (lf 581699)) (lf 69827377979483) (lf 138546787582019)) (node (node (lf 86441664369572614550765582) (lf 137449758998566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1522266157846519874) (lf 891820485607211076) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3293449) (lf 9297870667660967264284)) (node (node (lf 103365905588364) (lf 9395404812) (lf 103365905588364) (lf 103365905588364)) (lf 52232909905947) (lf 3547567) (lf 9372080983420424912926))) (node (node (node (lf 918828891648401546) (lf 981886981401952314) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8389107771) (lf 1071939182068531222) (lf 8389107771) (lf 8389107771)) (lf 132507191861423) (lf 3383707)) (node (node (lf 48929945346069) (lf 1071945231530573838) (lf 48929945346069) (lf 48929945346069)) (node (lf 57729259987013) (lf 1098986069003108388) (lf 57729259987013) (lf 57729259987013)) (lf 68727329366109) (lf 6641602564839673528336)) (node (node (lf 160531650773029) (lf 13288611910) (lf 160531650773029) (lf 160531650773029)) (node (lf 48933972254741) (lf 127556637229126) (lf 48933972254741) (lf 48933972254741)) (lf 3293463) (lf 6863008536317934354460)) (node (node (lf 7583703057) (lf 84671925010446) (lf 7583703057) (lf 7583703057)) (lf 6241755165) (lf 3359055) (lf 7527055302971760164908))) (node (node (node (lf 927837191354310794) (lf 9298239990318203011150) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4228243487) (lf 135249997512726) (lf 4228243487) (lf 4228243487)) (lf 1153054011328954544) (lf 783712101566103580)) (node (node (lf 50031738740763) (lf 127554154201108) (lf 50031738740763) (lf 50031738740763)) (node (lf 114362968211596) (lf 1071972167417741348) (lf 114362968211596) (lf 114362968211596)) (lf 115457138711701987074490430) (lf 9372080975723843518480)) (node (node (lf 57727649128457) (lf 16510099574) (lf 57727649128457) (lf 57727649128457)) (node (lf 65427317907527) (lf 137453047332946) (lf 65427317907527) (lf 65427317907527)) (lf 3440927) (lf 9372026939125384740892)) (node (node (lf 64324987412501) (lf 1044917583901540372) (lf 64324987412501) (lf 64324987412501)) (lf 1056861) (lf 3473761) (lf 7600896322462261133356)))) (node (node (node (node (lf 92919001391241) (lf 7600878309163263246382) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639543) (lf 1107993268392067092) (lf 8120639543) (lf 8120639543)) (lf 1621361844068098088) (lf 3457393)) (node (node (lf 46731190542357) (lf 945844441561317384) (lf 46731190542357) (lf 46731190542357)) (node (lf 2105535) (lf 7305793443383040573466) (lf 2105535) (lf 2105535)) (lf 16577642678) (lf 98964100112436)) (node (node (lf 87971467575436) (lf 115459526115364) (lf 87971467575436) (lf 87971467575436)) (node (lf 5436416017) (lf 15570108466) (lf 5436416017) (lf 5436416017)) (lf 3285391) (lf 6346391615862070296604)) (node (node (lf 1342130966965370890) (lf 882780301003620360) (lf 1342130966965370890) (lf 1342130966965370890)) (lf 5973401625) (lf 3162419) (lf 837756400163045406))) (node (node (node (lf 1155085) (lf 9372026952319524274228) (lf 1155085) (lf 1155085)) (node (lf 3959840795) (lf 134148204101652) (lf 3959840795) (lf 3959840795)) (lf 13429788193594314407980) (lf 3449251)) (node (node (lf 118208171548823) (lf 725164211931660302) (lf 118208171548823) (lf 118208171548823)) (node (lf 1459208065542299714) (lf 108856349081636) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 13946306041455445885018) (lf 8043465042451602014224)) (node (node (lf 855771900802187406) (lf 1056818) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 120410953375891) (lf 13154222148) (lf 120410953375891) (lf 120410953375891)) (lf 3375377) (lf 8043537106642709839900)) (node (node (lf 7449468943) (lf 107761535320076) (lf 7449468943) (lf 7449468943)) (lf 104576584825608357357961242) (lf 3293509) (lf 7896026211044618059816))) (node (node (node (lf 25840603766799) (lf 9372080998813587701818) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091067) (lf 82470620250134) (lf 16980091067) (lf 16980091067)) (lf 131957436039342) (lf 3539327)) (node (node (lf 84628054252200188107210760) (lf 1107974028549603342) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 57729259970569) (lf 1071965570347876388) (lf 57729259970569) (lf 57729259970569)) (lf 114852675792886373586534460) (lf 7895981161854204739600)) (node (node (lf 30239724216359) (lf 1071965573770756166) (lf 30239724216359) (lf 30239724216359)) (node (lf 102762974726248130400518164) (lf 135253218738246) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3473689) (lf 7822257242551085383708)) (node (node (lf 16174686383) (lf 1098956382189010958) (lf 16174686383) (lf 16174686383)) (lf 8523604059) (lf 3342675) (lf 6715425585324827770924))) (node (node (node (lf 82209907356971112272592904) (lf 9372026971011221946454) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12819292335) (lf 9002956946363166375958) (lf 12819292335) (lf 12819292335)) (lf 66528305913909) (lf 963856087936163868)) (node (node (lf 102814874558611) (lf 130852689133588) (lf 102814874558611) (lf 102814874558611)) (node (lf 1695823) (lf 409638) (lf 1695823) (lf 1695823)) (lf 1153061708850118846) (lf 7526974227183351070744)) (node (node (lf 127555698237576) (lf 1098993768604794962) (lf 127555698237576) (lf 127555698237576)) (node (lf 103367511432038939215052822) (lf 135255500439656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3195173) (lf 6420241643651337650206)) (node (node (lf 134153036562613) (lf 1044919782924828692) (lf 134153036562613) (lf 134153036562613)) (lf 1777825) (lf 3162467) (lf 981879282807144492)))) (node (node (node (node (lf 11275534473) (lf 9371783754641110941742) (lf 11275534473) (lf 11275534473)) (node (lf 8120639529) (lf 14093533204) (lf 8120639529) (lf 8120639529)) (lf 7449976939) (lf 3178869)) (node (node (lf 1243039680132513813) (lf 1157559253780561928) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 2105533) (lf 7748524308352129875994) (lf 2105533) (lf 2105533)) (lf 66528440393817) (lf 138546787188803)) (node (node (lf 34636696870935) (lf 141303619682340) (lf 34636696870935) (lf 34636696870935)) (node (lf 14027448465) (lf 1044950569250865202) (lf 14027448465) (lf 14027448465)) (lf 3350935) (lf 711654507863588892)) (node (node (lf 3020201997) (lf 127552476479496) (lf 3020201997) (lf 3020201997)) (lf 5973286937) (lf 3326259) (lf 981871586225750046))) (node (node (node (lf 42334217805837) (lf 1144014369366540342) (lf 42334217805837) (lf 42334217805837)) (node (lf 104466222637210) (lf 8559982887014198624278) (lf 104466222637210) (lf 104466222637210)) (lf 69826572574827) (lf 3187075)) (node (node (lf 118209782210711) (lf 88520215904270) (lf 118209782210711) (lf 118209782210711)) (node (lf 1630279) (lf 130849265991716) (lf 1630279) (lf 1630279)) (lf 139654890217690) (lf 7600761199080276983824)) (node (node (lf 270365) (lf 134151224066098) (lf 270365) (lf 270365)) (node (lf 119860996235410) (lf 137452107808836) (lf 119860996235410) (lf 119860996235410)) (lf 3490065) (lf 8043555121041219354652)) (node (node (lf 1071961176731410574) (lf 9396125708) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14698561690) (lf 3342663) (lf 1080956277062434856))) (node (node (node (lf 9961593105863934074890) (lf 1135039055815114824) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16980091053) (lf 8560181045397803286550) (lf 16980091053) (lf 16980091053)) (lf 111225898279995991998988336) (lf 79169669586960)) (node (node (lf 972878685320454294) (lf 141297310679060) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 99135754527527676485861384) (lf 14093533220) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 140754468896956) (lf 6715398548333900709904)) (node (node (lf 161631833538599) (lf 15570575464) (lf 161631833538599) (lf 161631833538599)) (node (lf 118761551708356) (lf 9003083073541012045894) (lf 118761551708356) (lf 118761551708356)) (lf 3375389) (lf 9297996768450533867548)) (node (node (lf 16174686353) (lf 115458251046926) (lf 16174686353) (lf 16174686353)) (lf 6376054815) (lf 3359063) (lf 7600869300864496861228))) (node (node (node (lf 79724190736521) (lf 1135039055815180400) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325167) (lf 9076897045045469675542) (lf 17114325167) (lf 17114325167)) (lf 16980549813) (lf 1134993975838007326)) (node (node (lf 8043492070650799079562) (lf 141297310793750) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 114912858267791) (lf 14093533222) (lf 114912858267791) (lf 114912858267791)) (lf 1056889) (lf 8043492068447412797464)) (node (node (lf 7181033517) (lf 1126027460996972648) (lf 7181033517) (lf 7181033517)) (node (lf 135804250415303) (lf 16509747308) (lf 135804250415303) (lf 135804250415303)) (lf 3326245) (lf 7600833264370896437278)) (node (node (lf 1499191) (lf 108856349065236) (lf 1499191) (lf 1499191)) (lf 876611) (lf 3309923) (lf 8855355984270085161004))))) (node (node (node (node (node (lf 1196170) (lf 9371873825534146887724) (lf 1196170) (lf 1196170)) (node (lf 65424633159703) (lf 409620) (lf 65424633159703) (lf 65424633159703)) (lf 16376463556) (lf 3342697)) (node (node (lf 7674638256168252850312) (lf 74775447896072) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1056831) (lf 1071941381091786778) (lf 1056831) (lf 1056831)) (lf 66528440148023) (lf 1134999473396146216)) (node (node (lf 51129237069845) (lf 10805788698) (lf 51129237069845) (lf 51129237069845)) (node (lf 1071971074416623758) (lf 16509747238) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3162371) (lf 6641602569237720039448)) (node (node (lf 7181131823) (lf 882780298318872584) (lf 7181131823) (lf 7181131823)) (node (lf 1108004270019068102) (lf 1098993765584830546) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3309863) (lf 8043564129339985739806))) (node (node (node (lf 106507) (lf 819754093060210740) (lf 106507) (lf 106507)) (node (lf 1531963) (lf 16778215444) (lf 1531963) (lf 1531963)) (lf 68726792478797) (lf 3162487)) (node (node (lf 47832447049751) (lf 882782501436162060) (lf 47832447049751) (lf 47832447049751)) (node (lf 2105521) (lf 134150754304026) (lf 2105521) (lf 2105521)) (lf 113643749955258445145505848) (lf 1135026961187029059)) (node (node (lf 52228882882575) (lf 17247862822) (lf 52228882882575) (lf 52228882882575)) (node (lf 50033618231379) (lf 1099005860212703282) (lf 50033618231379) (lf 50033618231379)) (lf 3547567) (lf 8043492070646436053020)) (node (node (lf 59926403915789) (lf 9003056017858387312648) (lf 59926403915789) (lf 59926403915789)) (lf 119311374647448) (lf 3473729) (lf 9298140884738121613342))) (node (node (node (lf 112710479093899) (lf 981886979388538938) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094124085) (lf 10066624534) (lf 4094124085) (lf 4094124085)) (lf 13503521126143666798638) (lf 3416479)) (node (node (lf 1253401) (lf 1157552657113350158) (lf 1253401) (lf 1253401)) (node (lf 14362984647) (lf 891820483057057828) (lf 14362984647) (lf 14362984647)) (lf 2072701) (lf 7526983229984559317008)) (node (node (lf 1319065) (lf 17248583748) (lf 1319065) (lf 1319065)) (node (lf 64327135158341) (lf 1107993268392394820) (lf 64327135158341) (lf 64327135158341)) (lf 3326229) (lf 8043564128240474112028)) (node (node (lf 3288703017) (lf 9529622542) (lf 3288703017) (lf 3288703017)) (lf 8389369947) (lf 3440973) (lf 9372026945722454507560))) (node (node (node (lf 927828394321764490) (lf 9372026965513663807564) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8523341883) (lf 10067214358) (lf 8523341883) (lf 8523341883)) (lf 1153054011731804336) (lf 83570937323544)) (node (node (lf 50029725442059) (lf 107760797122580) (lf 50029725442059) (lf 50029725442059)) (node (lf 12249052440094493409292) (lf 16509747236) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 115457138711704186634747966) (lf 927820693310603280)) (node (node (lf 57727112241161) (lf 17248927854) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426781003847) (lf 130855977467986) (lf 65426781003847) (lf 65426781003847)) (lf 3522845) (lf 981870488727535644)) (node (node (lf 168229171806259) (lf 82465788182548) (lf 168229171806259) (lf 168229171806259)) (lf 778321) (lf 3375457) (lf 810742498980167724)))) (node (node (node (node (lf 40134926016521) (lf 9298239971626505338924) (lf 40134926016521) (lf 40134926016521)) (node (lf 135252279746710) (lf 1044942872669356052) (lf 135252279746710) (lf 135252279746710)) (lf 62129453998121) (lf 3285391)) (node (node (lf 14161240211) (lf 88519813251080) (lf 14161240211) (lf 14161240211)) (node (lf 1564861) (lf 84669643505690) (lf 1564861) (lf 1564861)) (lf 140204310192311) (lf 1135001672419401772)) (node (node (lf 85837127663781805736280084) (lf 108862456250404) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5436465169) (lf 13288128562) (lf 5436465169) (lf 5436465169)) (lf 3227907) (lf 8043618169236979400728)) (node (node (lf 1342130966965370924) (lf 1044909887320375304) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 1777753) (lf 3244331) (lf 7896044219945569435678))) (node (node (node (lf 9597722763) (lf 954862082686779444) (lf 9597722763) (lf 9597722763)) (node (lf 4228341811) (lf 127550597431316) (lf 4228341811) (lf 4228341811)) (lf 68727060930605) (lf 3375481)) (node (node (lf 87421443301523) (lf 88520215658510) (lf 87421443301523) (lf 87421443301523)) (node (lf 680003) (lf 945840591391571994) (lf 680003) (lf 680003)) (lf 69827377979451) (lf 5756068777307456864272)) (node (node (lf 87421577519247) (lf 108862456250418) (lf 87421577519247) (lf 87421577519247)) (node (lf 120410953392339) (lf 9002902928456405270596) (lf 120410953392339) (lf 120410953392339)) (lf 3178765) (lf 9371657643955939688476)) (node (node (lf 1433647) (lf 82472767504396) (lf 1433647) (lf 1433647)) (lf 67626341195803) (lf 3178821) (lf 6641602578033813061672))) (node (node (node (lf 918828892453707914) (lf 9298140900131284402234) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4094009373) (lf 1098960780235407382) (lf 4094009373) (lf 4094009373)) (lf 140203773255855) (lf 3441023)) (node (node (lf 31337759301641) (lf 1157555955648282638) (lf 31337759301641) (lf 31337759301641)) (node (lf 40136939708425) (lf 13288128548) (lf 40136939708425) (lf 40136939708425)) (lf 68727329366077) (lf 6862963493724590800912)) (node (node (lf 160532187643941) (lf 17248600134) (lf 160532187643941) (lf 160532187643941)) (node (lf 64327672045589) (lf 13288439878) (lf 64327672045589) (lf 64327672045589)) (lf 3326231) (lf 9371765730346996776988)) (node (node (lf 11879702701) (lf 9529753614) (lf 11879702701) (lf 11879702701)) (lf 8389369885) (lf 3162451) (lf 7600842279266732589100))) (node (node (node (lf 1187857) (lf 9372081009808703979598) (lf 1187857) (lf 1187857)) (node (lf 8523341871) (lf 137449020801046) (lf 8523341871) (lf 8523341871)) (lf 2007157) (lf 837755297094647836)) (node (node (lf 10404368998033204142090) (lf 141302814277652) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 13960323212) (lf 1098993765584617508) (lf 13960323212) (lf 13960323212)) (lf 140204578889967) (lf 5829873772398985314328)) (node (node (lf 101166882300040) (lf 17248993398) (lf 101166882300040) (lf 101166882300040)) (node (lf 52232641372183) (lf 15570141288) (lf 52232641372183) (lf 52232641372183)) (lf 3473695) (lf 9372080982320913285148)) (node (node (lf 64324987297813) (lf 82470620020756) (lf 64324987297813) (lf 64324987297813)) (lf 106390194915959185433296928) (lf 3490145) (lf 8043618180232095678508)))) (node (node (node (node (lf 92369178460297) (lf 7896044228741662457902) (lf 92369178460297) (lf 92369178460297)) (node (lf 3825639465) (lf 13288128532) (lf 3825639465) (lf 3825639465)) (lf 1621357445551554600) (lf 3482023)) (node (node (lf 46732801155093) (lf 1157540562082611208) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548473) (lf 107762474844186) (lf 1548473) (lf 1548473)) (lf 139654554370230) (lf 1135006070465912884)) (node (node (lf 103364831715482) (lf 127554154201124) (lf 103364831715482) (lf 103364831715482)) (node (lf 7583965201) (lf 884786) (lf 7583965201) (lf 7583965201)) (lf 3293443) (lf 6420178592157042720796)) (node (node (lf 1417261) (lf 9002893888271801679880) (lf 1417261) (lf 1417261)) (lf 5973385289) (lf 3195187) (lf 9297996769550045495326))) (node (node (node (lf 24740957921293) (lf 9372080995515052818484) (lf 24740957921293) (lf 24740957921293)) (node (lf 8254873651) (lf 693636808403271702) (lf 8254873651) (lf 8254873651)) (lf 13429734148749316948012) (lf 3473785)) (node (node (lf 118209782161559) (lf 1157509776159227918) (lf 118209782161559) (lf 118209782161559)) (node (lf 1459212463588810818) (lf 311332) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 13946297033705294348346) (lf 5829873768000938803216)) (node (node (lf 855771900802154638) (lf 2105394) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 119861130461395) (lf 130855037943876) (lf 119861130461395) (lf 119861130461395)) (lf 3408145) (lf 6641602571436743295004)) (node (node (lf 61026049777679) (lf 108861046964236) (lf 61026049777679) (lf 61026049777679)) (lf 12765696389844770185242) (lf 3342661) (lf 819747499211669544))) (node (node (node (lf 43432789811215) (lf 1080977167783411784) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685058221) (lf 107762206408726) (lf 12685058221) (lf 12685058221)) (lf 1144046262788145326) (lf 684626312694005776)) (node (node (lf 84628054252200188107194376) (lf 1157560353694859278) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 99135164195684672269221896) (lf 1098987168514752548) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 139105067245757) (lf 8043555114444149587984)) (node (node (lf 1324087980348211239) (lf 1098987171535028294) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 119311307530437) (lf 137452242026566) (lf 119311307530437) (lf 119311307530437)) (lf 3490073) (lf 8043618171436002656284)) (node (node (lf 11879686313) (lf 1107963581577969678) (lf 11879686313) (lf 11879686313)) (lf 6376087583) (lf 3391829) (lf 6862999537914772619308))) (node (node (node (lf 82209907429036952849072140) (lf 9372081014206750490710) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292319) (lf 9003056025554968707094) (lf 12819292319) (lf 12819292319)) (lf 1675405039931916340) (lf 1134992876326379548)) (node (node (lf 120407060603027) (lf 134151224066068) (lf 120407060603027) (lf 120407060603027)) (node (lf 61028197523471) (lf 13153894438) (lf 61028197523471) (lf 61028197523471)) (lf 2105473) (lf 8043483061248158040088)) (node (node (lf 1044936280432255112) (lf 1108000967859552338) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 119311441748167) (lf 137454523727976) (lf 119311441748167) (lf 119311441748167)) (lf 3227941) (lf 6641602572536254922782)) (node (node (lf 16376070325) (lf 84669643309076) (lf 16376070325) (lf 16376070325)) (lf 2105553) (lf 3195235) (lf 1080958476085690412)))) (node (node (node (node (lf 92369178460297) (lf 927837185985019950) (lf 92369178460297) (lf 92369178460297)) (node (lf 8120639513) (lf 15570108436) (lf 8120639513) (lf 8120639513)) (lf 8255283307) (lf 3228021)) (node (node (lf 1237015) (lf 1125988426656464904) (lf 1237015) (lf 1237015)) (node (lf 1515697) (lf 8560181047596826542106) (lf 1515697) (lf 1515697)) (lf 66528440393785) (lf 1135019264605519939)) (node (node (lf 52228882915351) (lf 108862456250406) (lf 52228882915351) (lf 52228882915351)) (node (lf 16174948557) (lf 115455969345586) (lf 16174948557) (lf 16174948557)) (lf 3416479) (lf 7526983236581629083676)) (node (node (lf 7315234853) (lf 9127690248) (lf 7315234853) (lf 7315234853)) (lf 8120901657) (lf 3350935) (lf 7600977379558972555294))) (node (node (node (lf 9887797121270329483274) (lf 9371927874227233570870) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 137451705696443) (lf 693636813235109910) (lf 137451705696443) (lf 137451705696443)) (lf 69826572574799) (lf 3219847)) (node (node (lf 819742003801809042) (lf 891801246435426318) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 47834058006599) (lf 134148203528228) (lf 47834058006599) (lf 47834058006599)) (lf 139654890217658) (lf 8043483056850111528976)) (node (node (lf 270361) (lf 141303619682354) (lf 270361) (lf 270361)) (node (lf 119861130453138) (lf 945863681135755332) (lf 119861130453138) (lf 119861130453138)) (lf 3522833) (lf 9297933718055750565916)) (node (node (lf 1071961176731410574) (lf 134149814779916) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 137453652033690) (lf 3424585) (lf 1144006672785145896))) (node (node (node (lf 9961593105864873598986) (lf 1144046255204073544) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16980091037) (lf 891795196839772182) (lf 16980091037) (lf 16980091037)) (lf 111225898279995991730552880) (lf 1080943082922860560)) (node (node (lf 972878685320454280) (lf 17247272980) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1679437) (lf 15570108452) (lf 1679437) (lf 1679437)) (lf 2089087) (lf 783705504831881232)) (node (node (lf 1384489) (lf 17248878696) (lf 1384489) (lf 1384489)) (node (lf 134154915848402) (lf 9076897071433748742214) (lf 134154915848402) (lf 134154915848402)) (lf 3391773) (lf 9371783744745506291740)) (node (node (lf 32439284441139) (lf 127552879132686) (lf 32439284441139) (lf 32439284441139)) (lf 8523604047) (lf 3424599) (lf 7822230229749414133804))) (node (node (node (lf 114908697059465) (lf 1144046255204139120) (lf 114908697059465) (lf 114908697059465)) (node (lf 17114325151) (lf 891797393312612378) (lf 17114325151) (lf 17114325151)) (lf 138554908508340) (lf 810740296400142376)) (node (node (lf 8043618172539944263826) (lf 10805755926) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 131405532684431) (lf 15570108454) (lf 131405532684431) (lf 131405532684431)) (lf 1056881) (lf 6641584554839210524696)) (node (node (lf 3959791627) (lf 137449758998636) (lf 3959791627) (lf 3959791627)) (node (lf 135804116164807) (lf 16778215532) (lf 135804116164807) (lf 135804116164807)) (lf 3162407) (lf 8043555122140730982430)) (node (node (lf 31339772796951) (lf 294932) (lf 31339772796951) (lf 31339772796951)) (lf 23757406274) (lf 3342691) (lf 9371864818334892130348))))))
set_option maxRecDepth 524288 in
private def p17913 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa740798116802f1414280887f002e0104003808b00861eac05c80bb105a21d424b84871212250c5ea8bb1130608e442940438a0614042828881053a005c020800701160aa408b876d04a602cc38881f108de027c43f821f073e04fc27b82a705460a54021851f0aa2168c31880d5095212940048409090205dc10587c7105a05b449d40438a0614042828881053a005c020800701160aa408b876d04a60f3c059871103e211bc046813f006a13dc2af86450222134407284ab077e21e2020c5050a020aa41538295005e00c429c81b901f2208c3d580550dd6010c02087ff1066149449341f18a061404282888110fe0fcc15482a3053a023404581f506be045c41a88710e9611cc47c40178a021414281888110fe07c441a8473123602cc28085050a5214e400381f10aba21fc28183f305520a9c151829d052a11fc200840502e20d7400b8333011e0cc45e7807d097a045c1208875041222dc3a788d68abb0a9c151816f10bd14e628185010a0a220414e8295005e00c45ea82430782236c42984b110f114a648085010a0a02cc38882a905460a5402981370f560284104882c8a4b141428082a7052a014c0dc81b1104502de2a986350a7102ce61180b70a0a140443f80af184a02cc058808b0f561db443a882d092e121c6158908816f308c04f80350a0a1404154829d052a001c0178031183a03e43b687ab184e30b441680b710ea0f7461485030a0214144408253079e04f427b829d052a04442ae85650a5214942b486490252134413284ab0486214a616c5030a0214144408253079e04f427b8269185a04442ae85650a5214942b48649025213441eb84ab078221e2616c5010a0a30ae14e82951853038c11e8852984f14042828503110221fc151829d08de11cc0fa8834984b0aa414e8c230116045a60ec2a9053a3072611c2a905460fcc06e493f8be2155a49dc269051924a610d84a8923724fc49482a3052a240c1048c2291e7226c2f3453b8aa618d42f545238a4614ea44dc64d0ad118a631f862890cf2f640f148338a0a140c2808833110210c440948338a0a1404419485f8a0a106c280887f0e221f1c42f84110022226a419c42d086620423ffc5010a0a219c2818869106610bc42287fe906724ec48d850103e220cc0f488f283e30a8c14e81f0984708044164c218a4e14fa60fc2a70a02140c434850510ce0a740d687ff085e302a5cccb9907fd30760188116983718dc25445af8b5e0ae22fac5f507fd30662af86470aa1305e2918614908b0a9c14e81a8908712a416e88418c6e20f630b85c08e97025c04a874a905b20f44b5883d0a02210c281884505460a74416483d880214042828841108620f4205895e905b11cc4164c158116001a2dccbad0b71304e32386448b6b17942da482d83f620b2608c43b0379303e29385588b5f0ffc2d78c0d8c7a17d2605c8ad033a246a604c2a9053a04622e8c32d0a27000c2e8860f0a25301e2818501097a0ee45ea4c05811e20fe01980068e7f07bc0a8473987920f442f7425184a20934124873e84a31ce4128875c90770a3425385210b4917be2f781128e9f121c241874f107603a441f40f9852a04d207ac0f901ea001a601c145022d30061f78bef0c96179a5ffc14507f5040619d83bc81ff040400280fe88db14142364bfd8b460a323cdc45b088d1e163cd805900ae1e123cdc79b00aa207a5fdcbfb05192fd6018804897a7149c2f9454997a61522290c5210c6517be1f7855f0c8e17a2086cbf50219175e32385d6891314942f783ee8427084c244828d17de2fee2d0864b8c9a192a5fcc63f0a912fde12b81f281b3051c06c4bf58aca0a3429285a88df3050c0a386f88b23183c2c84bf388422b825f8c62b0a651266277849889db13e41ef84ec97df13e42764bed8c8e157a5f5c4ff08be169e14686150c2e169a5f4c4fb09fe10d22eec62b0c81174e32685dc8b9b19342e645198ba611e428c86228c1318f430445818b0205622fbc5f707fd152e307854a97cf00ac0d881948b132efc2bf451d8a3a16225f2c589058a14742de45318c7e14c2286c50d02b914562cc851517c7144c0014b95857214262d785090a0f141c001457d8a3a15f20c7cb95031d0cae157832a97c305445df858a973f000c5cf81508a8318f42a0436784060d9c5ed4bdf8bca174a2fdc3ff065617ec5eec60f0ba116061ff85810c7e17da5edc2af065a079c5ecc5d30bca166a5ebc1b702b92f562818501176212fa5e9c63f0b2d2f460b2815a976f0ffc5db81e6979f140415182950922124c1c182088a1b1604286859703cd2f36082809c97972e442cb4bc98b2e2f1e286858102b52f1610181e6978717ec1ff4bc18b2a2efe31e8572977b2eec5db83fe977707ac0f2452f8c7a14ba5dcc1ed07fe07945dbc5fb176b183c2cc450f8c56143a5d9cb9503252ec614e8295047916362c6850d0b0205625d7c50f00052eb631e85ae975714041bf8490975308d40f34ba7805e01f40344ba582ba2e6e5cd858097470ffc2fe85178a32145c0014ba180062e7e2b9863d0a0d2e7601780068b770b142dd8b9b8a1a142e2858002973317dc5cbc63f0b75163e315858e8a2314442fcc5f907fd2e561ff858f0c5617e25c9c15d0b1a2e4631f8580971f00b40d9842303292e36156894e83970c4c0e5840f08bd) (ReplayFast.packedGroup 6 0x45e1e481168447088c5fb408982920222041c1490105021e0a48086810b05240424115828a045209bc143026d04ce0a1813288d7141423544698a0a11a2233c50508cd11962828464839713fc0e540df828e037a06dc14701b503760a380dc89bb140c26e44f58a0213d2098c143026104d60a1813489e7140427944f18a0213c226dc50309b5136628184d885db0524176457383ce15640c94571898e130a2b4c28d07de2f4c2d545658b420a322afc28d0b5a16aa2aec1e7032a15662c88598825f04bc033455785fe0b1a026c02f00fa0132036c03300d9154e20e8962829707ac0a545258a02124c24881fd06c614921a7c029069d149e28285270aa6104420688568aa71414435840f10b1149e282852685830ab4160455182a214fe1ff8c0d0ae514f620e8bc28a4b0ab4292453b8c56183229ac63d0ae60532288c5110c81054e0b2815289ef141428184f68a67032438140c5811604bc0624529855a16ea293c7c10f86102c3dd406d825e01b2292cbe502b9143e2ff83fe89ef21f43e2841110b911163e8843f0f9d110e3f784af1015005e2228443002d117e37086e900b61b1a22bc7ff0a0a140c431843f0ff610bc43243f3903e216c2208856871b1e14373434f8236017c001850f0a65011e06b82db008e1562176c32303ba021a154c3190605090627f845e825b051c05a813682330fbc479812c822f04f412580e9021d03e60a08039079a044a07bc1eb03de281207ac21f073e0fbc29d80d2808b0e8c06e40418482011401780530a06140400b82a9053a03e4004807d000e1bb41a78141039a0c5c03c876f0a6a045c07a804101ee193407088550f5a21ec2b4826507ae04aa07cc52705460a74280850307e603e41b0887311060464280850305520a8c1f980df0e26149c07c836110e60a7444e88f9012a03243b789030172045a120c3f701f20bb4120434f81f2149c281850107e60a8c14e836110e6154404c85528483140c28082a7053a21a40d58813048200f4604876e81f3100c07c412785de0aea07cc0170a06140444188610816049a022c5030a02220c00b804501f2100c29288c681f3149c022838d11a5011628185011106005c430840b01f20114093c52712f62464281850105460a7422b4045802e140c28088610626220c1cd8045057a102c16d85c30be218e429384f705460a7420181fb071a24a441b40f98a06140443082a907ee0a9c00480870dda01c407c411988ea154a07cc5010a060aa415183f301be1c4c2938883002e003429f889d0a522222022c5030a020aa41fb83f3054e0a8c09380870dda011406f87130232228c444807111610116281850105520a5402280f90f5901162818501008a0fdc15382a9024e021c37683f30546037c389853d1162015c1a7453f873e0c5c0e681410816003403d82dd0a7e011e2d685c4808b140c28080470aae1eb402280068aaf0aa414a80f9826e02e409a40478a06140443083f7054e0aa409380870dda149c281850105520fcc151829d01be045c38980b9011e03dc006835f071221ec44b8873064e21da022c5010a060fdc15382a9024e021c3768017008a011c181881310d221bc21880f8824f140c2808883002e1494093453d8a4e140c28082a3053a14f22a9c1fb106d154629385030a020a8c14e88f903f6237c41b81eb11c5046629385030a020aa4151829d023214f60fd876f012620da22bc8ef03f607bc41b41278012149c28185011106005c27b886106260e6c093871308ae25ec463895311de14a416e85c30be2186429e845f039607343e480150dd914f6281850107ee10ec17b830710dd14a629385030a020fcc15883510a79115e2808503024e1c4c44188610736005c18985270a0a13dc151829d083600540fd86ed106e073410d84570876117c30a84030c2e0e3460d445787ee0a9c14a8456824f049c04f85030a02220c430839b002e0c4c00484f7027e087c06a85570ab217c42d686390b8a12a416e82b1071b149c281850111060fcc151829d03f60d8441b847510e50d3e181886e824f14042818c230e26218400481270a061404441821f0a4e005c27b83f305460a740fd8837069e14a447c82b1012e14f2093c5010a06308c3898295055204dc3d688610012149c48e88fd024e22e21a7c5030a020a5415481370f5a07bc46e88b1024f049c09d85030a02220c1cd801708160c4c29384f707e6087c0518877071a120425386330c6e18e431a86170be217ac2e0855707de0b7406b834f056214f61b0887288af0c1c0df85030a0221bc00b88250886140c280886f0a0a209422b8059119d14e62f8853c80ef073418b80768a530c4c205839b1085149e28185010a4e21144094527880210141fb82eb0a061404441801710d210c44bc85258816218228fc919033e25e224bc3810181090612087fe890f17c42b240f381e61dac3af80ed0e5d03ce079879901ca214223fc5270ae10cce2d3846081e703a407187a8802f141428082a9053a005c07981190ed9090641988ac81e7005c1fb80f305de307a0b6c13d02d907c61cc813d043e02540b6c0d71832043a07cc057119503ce00b82a7053a03cc07c88ac81e7005c2828501054e0a7401e80f281f306ac41940f38356204205dc033182902e60458031000d02ce31a85528087169414640418552)) (q (ReplayFast.packedGroup 6 0x1dfc0748778880f01f400c43f782220d9e03b85230ac50c1610f839f094e090460b8636854f067c0a642a38ee21ed40518700853b08040f142958936116c354412f806604ba0c7c3850415010642780e30ed1005e2808503031e12fc4b9804112de0a5400b850508a20bfc461849303fa258c20f8453035e00ac49b82370ab90a56020896f0a0a140400b8453035e114417a894f0a4a2482020c0170a021414228829505fe230c0158503031e12fc4b98963083e114c0d78937046e06542c78040852b1404281818f097e25cc4b1841f0a0a005c22981af171a2484287851d02ba080c49b418f8a0a140400b8453035e114417a8503044e1f0c25e83a9031e230c17f894f12421494603896f12b60d9c49b418f92c61f0c2108501044e141400b8453035e11441fb805300560c0c0ca84a10b1e25bc020c041128e0aac2fc404192c61084153829d0806101448981a912be25ac0cf849b0d1a17e200bc84512c6122c4b3850507ee244c0cf8295002e0b7c175840312be116c345863e802f258c489819f0916259c020815f0a0a140c15382a3080e257c0bc845b009a005c407880d0d16063c455429587ee0a9c14a8305037a11120c7c96305ca251c0c7840512d5101e4b18913033e01040af8403128e0aac0a68bbf12c6122c2fa418f88e614fc0a7401780820a9c15181790a0a0fdc14a87fd0fa2013418281bd08ae005c410404192ce01044b1845b0a0a106c4af40418082141420d84f712bd010602084070802259c4b1895f128e0aac0c785530b4d101e0208505080d0106020896312ce154c201840512be25ac2648973094225bc24d84148943140428184bf044e12f41d4849109262eac1b181fd12b62f6c49b44358a421662216c5a90869101e20d8406831f0bd4164804192c6259c2a985030a022e3402084bf044e10b400b8913033e063a216c29d054e06a41fb830112c6259c2828503085a2014436845b0862219417584030a3d10b614e82a703520fdc180896312ce10b4219845705d6100c293851e885b0a7415381a907ee0c044b189670a0a200c22d842d08ae0bac201895e80830a7415381a907ee0c044b185030a020a544898973033e01044028807095e08fc3f6404192c6244c0cf8973053a0a9c0d489670a0a0104264896b080a10044af84a108b61fda020c5050a06010421f880e8ff72f0c3e9cbb503c51e6e207814c80bb00ac02e4629855a2e8a2f6cbbf02a1133e26785688b4f17e429d879b03662482245c41d12cd1056282845b0bda1aa42fc85f70a76169c31482cb0f3610541b1848b02aa24822f2c2050bc91f46605819f034622923e4c62f0c9613a23e3c16502b11f160f7814e8f5b1eb40f2458982ca05342c481588f870a7414a823e8f8305f42bd814c8f7706dc0ac443d887a0ffa3d6cbd9065519460a684e3978e15d2222c5050a02111226acc170ca112864af894f059a251a222c4a1088a1f4a250c0170a0a14044018441100d11860e6831704a60f3c09e86490c32134c26a845d08c21284271828c8f57113c27a47a9828216842cc8523016601e414480d68f3309ec09a463f88b618fc21b476f8772023c19e476d97262e3a315c2350c551dae103815a867f0ee4047833e8ebf08140f340ef97c6156c077474f868e11e23a5c20303c51ce618f846c870f0e1c060472f874a03720ecc1d908d11c4e190801a8e232fec275403f834600fa381c3290ddb0d8c16546eb86c60b12374c38105951b9e5d0814c8dc3131425e825509b90a4617d82c8842315640f2420f84220a44107464d846a2f12323c2cd0569073e02581cf04b606a2322c2351771190626184dd051e13d231fc6090be9142628482b48c7b2ffc07e463586960ca2319c21f0ad118ae101855c8c431484327426b844e09aa30ecb990585185e0f581e28c2b06c40c8460f833e054223bc49b08ed17862f083fe8c1b145c2cd81e28c1707b40f146038c62304c26846018b4a16522ffc19f0bfb05ac0a645f397be15ea2f8c1e90bd117be1a581ed10ce0ca22f6c2f5059117ae0f585e983c6179e5e081508ae708d42b945e58bee18a424545e38912194a2f0cbdf0651177e2858b97058515260f18549015517661578ba284d70ea4262421384d6084a023c39d008d16b609e85ee821b04f4086459f827a1ce207ac13f01e907c61e581f085730aac15c44a989fa12a2253c4fd094d128e27e84a2822304f4088410f827a043a089c13d022513a627c84e889d713e427544e589f21392273c4f909cd01d60a08074856f0aac15b42b585560ad2252c4fd09490b0e15682c280f7050403d446189fe118206bc13f01ad034e09f80d281ab04fc06a44d189f6134226ac4fb09a9134e27d84d288bb13fc22e45678b5a159a001c59f000516762cf859c8a9f167c2a745478b3e151a2a6c5e50a9915162f285448a5b179429645c98c2e17222e2c6350bbd170e31a85d88b7f18d42df45c18c8e178a2ddc64d0bc116ae30786208ab7183c2ad45438c1e150a2d4c62b0c15169e31f86028a5718fc29545a58c7a18722d1c63d0c010ffe2fe83fe87df17cc1f745a18bda0fba2ccc5eb07dd16462f483ee8a37179c1f7428d8b520a32001c51b00050ca61578328865b0abc1964129827604a2095c13b025501e60a08078858b0ab41624045828e011203bc14100ed) (ReplayFast.packedGroup 6 0x8843dc40d3823e0c5c0e68569051a041c0848539127e01dc08d80d2823f073408f4123839a0e7c10f82530496047e0928123023e0a3429c893f0465092e12983cf062e07341cf821f0ad20fbc090811d184201dc08280f48393010c0a18791028a0a6c1fc82a509fe13ec42585250081010e0a184f70392038c021839d0f39010e0a181c901c613dc021821f0f49010e118804284170a84149820a84370fe4152844b08d1010e0e480e3043605240a186c9045a04e40a2829b07f20a9402181c3039a1e1c3d1846908761134225879d0f4203cc262831507be136c27585050bc5010e0e480e3028613dc0a486c90272086c125804301660a3429c82230f39092621781a90829088e006831501ae041403d421b828613f43d241c9853605140e4876909ba050c393826509ee0fe4152876703b211b43b2821b0492206c39e421b828a052435f81cd073e087c27e846f0272157c31d82230951076614d851e8393050c0a2872704ca052435f84f707f2131c1268767043e0e7c10d84c1050e10241d581c90386073439e87470eca112c0ec43ab873e087c27d8145054204e414d855f0c7612a4237847303ea1d22143c4c7043e0e7c10d84c109f605140a486bf02720fe4152829308da1d940e683170abe18ec14384a717d6120421d84f4850f051415283f908da1d94111c40b0ec1086e27d814502921afc0a18727045a04e41fc82a5052625fc10d84f101e60f8c111840908da1d940e6845b0e21088e0a181450e4e0f8c27d81490d7e04e41118765039a0c5c2af85690c76133425442238286051439383e309f6052435f813907f20a94234843b09d6193c32986550a42157c25481c3099a1d1c244844d061e1d8a10dc4fb028a052435f822d028604e41fc848104361024253862f0c76192c2af81c90386073439e87470eca0764225843b09ce03ca10dc481045a25fc27d814502921afc09c83f9054a11b44be8765039a1034217855f0e6a1cf431d84a5043611bc1118748847705240a38018845b110c14d84ab09b6050c0a2822d047603b407484b10e5908ee255829309e212042798149028a140c11d83ab050e039435d8317061e1d64224875287570a0c1cf821f053612ac26d84ad09f60ebc1d58149027205141fc82a5095e1224204863908da1294265856908ba039435d81cd0eb111760a481430d8607343c9423b853612ac26d84ad05060a4c279843b09e2120422e823a8a07050c0a2879501ca1d6a256c143028a140a22ec149028a0a1c072826d0d761d0418b844b0eb10a1e0a481430d860c5c187879308921e32141c143028a051c37980e50df508ee1428283050e0ebc1d58143027205141fc82a5073e12bc24484090c72186423684a5099211743c980e50eb108b62558293088613cc21d84f109020a6c26d8149028604e41fc82a5028e08ec2368637045a1e44372884f0e1e213442584fb04a6087c1cf81cd062e12b46108c0f0abe048408e823380ee0414069422d8292050c09c822d046613dc07187a50f4e1b2430d87a28c6f052409c8145028e1d5c3b487670d7e1bdc3b2822d0466186e27d821f073e073418b855f095b18ec30d84a50992117211dc4ab0526110c278848109e60a6c26d8409047612b2282c0e3079e1e9a27bc143028a051c37e80e30ded12be27e821f073e10d425344ad887605240a18139028a051c3c886e5109e1d5c387884d09f60f3c10f839f094e18dc31c8c170dfe212c224884907c20c3c2444443853612ac26d8149028604e40a283f9028e03cc27c84af095a1e44372884f0eae1c3c1f183cf0a0a07240e681c30886212c27b81d9089a21344238849073e003418a80570b421ea4291810500e914160a28757053612ac26d884f079e094c0a1879107c609c40a3870f02921b9427c81390a0a211c18a839d0ad114160a3870f043e2132259c2a5052606ea257c143028a12cc2578504895b050c0a284ad0a07140c3cb481b85360a940d4462b836618aa409c19d029918560158614815304fc09d8369015103be09e813b01dd187615682cd0c3920460da8423088d203e05e813290170e441ec83ee86b70d6c0fc4807833e179a402c02d0005200e5f0819287ff1cfc0f783ff0fff10a423c454397c6150c5da809d0ffb03a40f247ed8a8615e22d7c2ab0b5d17ee15785fa8fa31dc414d82a5004205140a481a900911f0e0d3814c831f0a840a18293028e02fc0c780c08f6b13bc22847b386d208042f747ab805623022f3c5e703c9154e047841b0aa5125e0a18147011a125a3bcc201123d1dc601388a88e6314540f342d585aa0b3444841d3863a074a37fc1cd062e090205bc21f073e035405b8078844308840e881768d1b0aac595468b86d20ca231fc31b08c9074e0e98065010909f613e87aa8c7b11640ea846c80270324009413784ee02f409b45a78056000a2a9c23f01f514fe1d081f884b713bc248404b805e01f4026804b04b6300a1c5c3a1065e0e2a293c08d07060cea10dc21b08e6129213cc279091e13c2292c46d0a3f100426e43fb8dfe1ecc04a8730802f005c31e41f9802e0fea0fbc1f9052e07da0a5c19f0295141602087a68a0703943ae45018046145a27bc81b103a12b440c44bf88f20cac5ef862289430aac5d1448b83da1fea22bc1fd088b0d8c2f7441b811e0ee407e44158e2a))) (q (q (ReplayFast.packedGroup 6 0x532126c1650f8e16042c3857f0a2e2efc0c1814c84970d8c0e4424983d60a72123c385059508ce0f78bbf0b4a1cfc219874e845b07ac0a742138442084c111c2b90b6e16cc2be85ab0ffe0542109c42b084e0544109847884430aac5e1850f0b5e16ac2be84790866054210dc42b084e05443a782138b5615e2105c237100d076601682350a2a2eea0e8c36303fa12520cbc2351775040e11c83b10f59013e04e873f0206065c0274097827e025a0e4c2af0bc106f61558508828313e410940eb828203aa020c13f0081005e0188016808f04fc02341ab827e12ba0d4c02d0c5505d6186880a807f009c01f40f589fa03d20b9c2ad000503b61cf80ec82af05d414f8172824b09dc407412384fe13c2090c2ad0d19047e29d858282130e6c20584a6820f071412040ff83a203ce13a81b881db087c25340eb839a0c5c19940e5979a150428340d383d6146419440b78bf2163c30a4097873e18ca03bc4e10919010e00687ea8017050c0a280ff0016241a020c21f073e20ea005c0770876041c0a28041001603b40a4814301d21adc0218729062e13fc09c829b01ca025c37f861909120f1c1e1872d016e1c8a04bc041001603b407481450286010c3948145028603ac395407780ee0514020800b01da050c074829b09ba1cb412683c7020e052435b80430e520c5c27f822d02720a940728591182609242694077820e0514020800b01da05240a180e90d6e010c394831709fe051c377822d027211bc03b872d078e0934268864901a6122203bc47d0536041c0a28041001603b40a4814301d21adc0218729039a13fc0a386ef045a04e41fc82a505261c641238219012e03cc133828d0abe14e432a84eb08821c5c0de805300ee00d417781ab0e3e00ec20a4097828a050c38c81490d6e0c5c0a386ef02720a4c27a848108f61c8c39583c3012e23c4257845b11e9041e020800b01da05140a180e905260f441ea83ad07a61c940798721020e0514020800b01d203b40a1829b02120934123872d0e3211f426e41098016010407680e9028605141ea80f307a61c84227871704c610ec0a386ef0e56087c0a486b700861ca418b81cd02722fac075c40b0e39010e020800b01d203b40a1814507f20a94234804307aa0f4c07984490e41010e020800b01da03a40728043028605141fc82a508da0764396824d078e13ec20481490d6e051c377822d027212242cc86490b7e134438e800d05ba0ac4395846f028605141fa847106c21c8a072c143028e051437780d3873a1c72021c00b0286010407680e9028a052435b83150e39002e020822d0292050c09c814505360fe4152828300161c6c36180e50a06087c02183e7062e0c3c3c9878d08d203ac2268525087603cc3c184ad04de070c1298710808701041418503073e087c0728143028a002c38d83c902921b0c116813907f20a9402180f307aa12241f786531842303c0848469087613ac14280d2821301041418503073e04e40a1814500161c6c1e480e5008603cc1ea84890c32192432980e702921b0c33d822d05361e4c28b811f021210ec26284eb09ca136c140849b09a212b208fc43d0dfd04260a1814900161b0c0208283028a1c6c281839f01ca0f2409c804301e60f543c98489045a0a6c08484c509b504260a1814501e612b4260846108b62602021c0e500820a0c281839f02860514005871b079204e402183ef181e308410f81490d86042410d87830386034a084c1430016039402082830a060e7c0a2871b079204e402183ef181e308410f81490d86117406940438082140c0a1800b07a61e3407587930086050c3c5840b12b9041e27a83f906020dfc4ac40438812002c0a180410506140c1cf821f028a1c6c1e4822d03b212b4129810708de11cc021878881d70fe4152844908d103960a1800b05360fe415284ff09f61e4c292879681a7088c3c5404385420a6c0fd400b8536010c26d800b0989010e02080e500160a0c11684c10292051435d823b113e00343a8400b801605240a2804101ca1aec1eb822d028604e41fc82a500861d64234846d043611240ec87410ea601ac06984ad0386015418788c911b213ec277840111aa2344281849d093e133a021c04101ca0a4c02184f50902140c069804105060e7c10f8149028a039435d8317039a13fc00583d702720a6c1528569091218e4252846f09ba06a4128404381ca0f5c141843b01a6140c1cf804281a7051414d83c707861d743aa80b788f61372021c149028a1aec18b81cd09fe04e424486190482102c3a8400b8292051402080e50d7619bc0758283045a050c142827102420474136826901e61d043a6821b0eb2140c18b80b70016145c2c38157096624b4277820a8083050c0a280430f22034c425804104e209b4079821b103101060a280430eae050c3c883f9054a034c425846908da07640208253079e10ec0a3870f109a0e7c10f81c902921b941168139021203cc1f184eb0ca61954244855f061e070c424844d103104261fc82a508d2052437281430f2204e410d8449103221240e183e1061e15a2083c6030951034e0a380430e1e21341cf821f039205143ab81490dca050c3c8813905360a940e683170246010426e810701a6093c0d487ee820f051c38781490dca050c3c88121023a09b413480b7103220e420080090016) (ReplayFast.packedGroup 6 0x5340098a51011a2c4c503834703de086a0b4ca5301162a320a6c01314a22c6c046808b08022c4c5038a8b162a0d2416682b702e616da072c22300260534156819f01ca02a40168b9f03de281a072c34701ca173c1198a06829b004c156893512622c6c210819f08022c5416682c1005a201428b8507173e06f42de8593029a085c17182e10586064c0b4836f06ca08c41158568823f116c08f42d189b62f7c1f340a981522c4a162cb1b08022c52160c01301522c4c58d8401140e0f5458a422380262c32054c08f1515004e054801315c107260e4808f011a28da0e4ca8301162922009c0a90392004c15689ff096e109a009c013080a02a457241c981522b840548013080a072415689ff096e2b920e4c1c9015205fa0e4c0a9002610141b48ae5084207241a589fe802702a40098ac881530b0411180a9055a299c04581d915490b06160840504462dea160c22300262cd20a5c42102950a1e268850e84470d340f58222845f28442018a2e845316fc2e341ff896210142018b8a815302a4156822903fe07640264229845202a40ff87b3160107fe11480a90026149427181fe845302a451041ff960a101457b414b833e0eb2054c2ad08860d340f582ad058210840cf8287177a143c5e185f90bee1fec1d8822f0452153c2be8bdd0b522e5c0ff8369039202a40a5832d17d20f1c1628345068605a41e982d10ad1104e20e8b02875b08d403e855917750b061608403143d0d3625f834c84470ab4111434d85820cde2028a228583004c50642b9907a176a077c0ef16e6100c59c40ef88021014599401381de004c57040ef88420b04077801302ff291c0458a8081df0ab41d6817f005a08d45f18bb50a0605fc11a82ad075a00b45f18bb50ebe201430385b70b7a027c070809108420ae421c82cd0c8e0adc16182e305c210c41a0834d06c60dbc20b8413066e13f410e83a9094a03bc21a4439802614520bfc17f0026109e56e808f15010eb621082ad075a05fc1d842c1805a18a20bfc42100260da44ff83490391004e21c817f00260b04213447d88fa023c0468a3c88fb2ab40458a70884f299c0468b64858310840cf849f0aee163c03e80f181e2023c0468a3a81e32a840458a6280fb00b423e4013813e10e40f482ad002601f4070802d046a20140ec80910a2e2f8c2de85b70a4a166c2ad82cd03c20b0c15b8363014e0d0407883a9066d01f6009817f009b2a940478b6480270ab421c81e909f205fc210819f093e0ae45cf85750af600ac5cb852b0b6a004c2848513011e133a009c09f0562102416680130c8e0b0416f82f5009a023c4d889cd084e2632026c07d137227740268ba68a1314240478510887305fc5108421033e0ec415cc2ad05710ec650e808f13e505fe2b88349097e07a40bf82ad14ce022c21c8aa482ff0ec434585cf0baa2efc2ce815102fe07922b8c57114420ab425985188ae328841b4842101a618742824543945602344f744fb89f6023c0468a3e8a772bac0468a4a8a732bac0478a848a5b14840764447888e28d2292cb6f0a3f10045bd451993e6022c4f5451595ca100456f44cf899e27ca289c4cf143914465b1840116d114265538401154514165118401143d140e0f681e489f729cc0458aae89f3009c0ce8b9e89ef2cfc2028b8689cb0bd437544e388e605942bf8bbf099513865168401145112b60f782228853290c2028a4e81cf07bc1f3834b0852151407343e78c4615ec25640e5868e1a2a012c02503de03921d8c2ad07cd0e761d88239083e14441ce44db86961a2a124c249179611ca142c1ed0509134e27184ca89a315f426544cf86a2084a265c1e9029d017e5f8805e898b166c14244c1875215c423c44bf855a110a21cc02d087112de210864481cf027407385168447108411144b38842067c15c44b1968a10045a144af846a07a440344ad86960ffa24fc1e90c1d11ce0b28472850f1084143449d893a284c2018a30893b10042028a0e88fb08d40c944738402056a238c0c7015511864fb808b13dd1176063809a889b27b404589f4888f100451740d3868e034a110c1e90442173a221c421088307a411141cf83de0d2c0e7443d83da026a214c32b0bf612fc2e784290bd910e600185430baa0caa1e7c0c903de0d2c0b581cf81361fb43e2407d943a266c5318b6316622d940b582d3002614ac29685750b6218142fe83cf0569013603e8005039e013221bc19f005a2e8439f411f888e047c3e34433974217fa213c005084d10be3cd8436885713bc31e87b480270b4c0b58012858b0da4162404f800a07bc027442780fa2e9c033827b84f604ca1f3c5130d150f561a482cd056e16e41e3414d859a2efc5d685a3029a191c1e7c431082d0f1e1b482c2875f10841d6c8050a1d05ce0168172809305140a4804887570c84175439d899212da1b0c151087216a42bb42238bea08865df860e8437088410d82228667108c28742b9805a08d45d9429d846a201a143c23517790a1611a81e4850713bc25e42818a2a079213fc361067509be13789c903d2275213ac14f04e31f4c2bc426f83d607bc4e2426d8c0211e2129c4ef0925034e0f5832901a6173c5df8bad02a210cc15c4233975a08cc15c425186ee0b2a125c24b0595093e21089e0849b0594155824d049e05f40c486e6849f143c5d1857d02f6)) (q (ReplayFast.packedGroup 6 0x50c0a3808b017e030424782a102920fe41528293028e1014200846d02e2007c16780bb03720c0c22983f9054a11ac1508177052606fc1c688bb119a221446283f302ce1ef421f87be831f12dc0c7438787ea050c0a38386831f063c4a544578286051c05f845701811356155894480b705240a184d509b6143401e86c100b61b2a286c1490286051435c805b0d6d136e0a181450076015c01c871489ab136c01c84d489b705240a286d3007a1af2002c00509b51426121803309b50da61b4837112ed141644980c911d1140e1008207128113ae0a3892f111e24e447082d302ce14ca167c2cf128913864a582f712c9136e12184cf077513560a181450e8a0154390424385360a4c12144d1902a1b7402b878087770a6c149823f0776002a1b7c29b05260dba267c143028a0a6c1498552897f22ec45e88b505c622ca121c2430782002a25bc29b0526022c1b744b183621622257c1ef02d60fea1b7c23d06dd12960b5816712150e360a4814307190b562108190859f0b5444c82cf12a10e363c2838d0dbe016c362438d8292050c1c644a1847a002a112c2250089111e1d280da88870e8c1d2833a84ef076c044403180620f02061c277018604c221cc35d080a0d7a1dbc3c50b2217041db42f9857e0be221bc43f048213542754435864e0ed20eec32303b902c60588006842308d4108807c88670abc28b41038696040a218c7fd065507760ee8084878f0d6419d4187833e16220c2c201030e0f1c0c2439d855e0e720a0c3db02810ffe15785d081d713fc07542cd8c460ffa0c3cba3059a061c069442f88422c02115c58f0455105e52e808b153d061610085f717462edc5c8818502b90f9e537808b15550f5653f808b14890dae210836a878f062c0c4850c846308d411841a9884606a21d8cb9b17ad08c61018230875f032405543ad9566022c53d436f877a002a1b5c42516fd040e0f6810284e309c426543658afa127a1a7c1eb0ff50d36210819f005a15ca1a3c1eb04150d1617f82c884e709cc27a42e3846a08040d9876c81a708045d24025870a0dfc0484003802600940018a16804b004c00180d3004a022c54d40258026009417143438686022c0468a9c868728e40478a5a85c7000c52c40d38026034c0018b0e81a7000c00980d3169d0b860f68ad681e316542d2847681a712bc0098acf0007034c503800301a6009410d4003805a000c078424b870a155a078c0f104950a060b282e080070d24001424b81a60094528418194aa022c54740f1811a2c4c069c0250502146417181e901e2034c2ce81e50afa05440c0824a86530e1424a42e3850200940bf40f185020094078428185c6288417182350502034c2ce81e503d22b82140c02505c614ec0f48235005a0aac14042e385560eba168c22703cd034e1a482d0809f0804306402585c6009406980130556013c568808f14fe2b040168235059b0804398404f804a034c1a182e3009e080401280d30556145c2cd8329009e0b8c1558517004a034c2108add084e166c2c982350c9a2f9c5c78ae7139e0b34571404f804a034c0278343805a109a027c04f004a2b12194cba90a710bf60d8834e85c7009455b42c588462de208fc013159d026e42082da809f1084250404d833e0642025c41d023d0096025804d058a00940268a06804b00b41a882ab004a0d440f782ab0a2e141c5ca857b0a820b7c3e2809b009e057c06380c9003a2612162c0d301520136026804b05560762026c2c501a60132166c37f0aad0b16025824d00960b34047814b15110ad6064809a849b08040f0c19f0bd5012e0258b17049a00b415a82ab03c2067c0b942b580962bd20f0c2c500970934025802d04020aac28b85870b3611cc171844703d208d40f0404b9602093417e84af138600b4210850501c20aac21982b513120b7c172804b13590bf6580802905c70aac28b85930457108411542e197361eea161c2fd03f10ad6115819f056a162a126c0d305c2093405482c309c627ca126c2e101a602a40698201049a07a40f18597172211cc284424d811e034c12684e085c30b340478a88859b034c57e42c381a61422001c2ab00050b060d887c681a70b0416182cd01a60b2417f8b790846034c1258a20859b034c4f042c385820b0c069834914410b060698013169d034e21080d30582004c1258b0e85870aac17042b5975a0ad43048bbf085d000e00182d08583034c50342b7846e079a119c235171d088e24d836b0bc9034e11183470026034c0f682b70586166c0f1820104662ada15bc2c1159d088e155801304460d241668acf056e0b2457182ff139e0b862d382d18baa1c0a166c22306920b02161c34917be1c0a160c1e9033e127c2f8857b0a8a2f7c04d80a506510ade20e824b8692092a069c9ff0026034c1b182cb142d08ce0f5857b0c1d08c60d8850c8457067c03e42238a0a27fc15584210a1e14742398a02829b0df416540e5880a2dea009c01301ca2c5a073c34b065503960728013158503960a680e5002629440468b1281cb0394202814d0026088c11582ad01ce2c6a115c013140d088e009821b94a2022c545414d80260ab40a68a0701ca101421b80131635053607284050026053210bca8d011e2c720deca91011e2c8a0a6c2ad163602a41688a0681cb004c072814d161905ce0b286e6829b) (ReplayFast.packedGroup 6 0xc4418987db0fca1ce420182f2810b0fc41d180890fce1f643f0801509fa1ebc0ba821d0fba15940e981c10f9501563eb826501c604ec14b8245053204a4095809f00a6037406c804507e20e3c3f387e10fb213f405387d500aa1b3400a80850f5e00d410e84110222158424385670a420a340ba84a703821f7424084830f9609f43f4405589fa014c3eb826501c604ec1228055062a1f2c2c88bed022201cc2b4821d01fe1eba04ac0990fb6226c15d87d906220acc1cb89050a35024e0498707012a1f7a049c09901261c2a07ac13b061e015c1f0811881ab0f6417c40c3827e0e7c244403b862e00ea05fc341024d028618c82ee80f3028c06a405b86ae002a024c31d04ed011e16482fb0015010e0618134807f00fc0f481ef164d00fe51881eb141100f60cf89b2806f0f4c18583b68067021c019806300ca1dd2019c77d00c21f3a018c38f07e204fc1b1803301261f8c3eb87d90fca0f4407484ff07de16643f38567181e14842df821f081604440848035006203541b882da80670e3c1f88033007a002401f8809006e13fc0438089006a16b41ee83d90efe018c400403f80120e3c1f8813f07a200fc2cf83ef006a159c044811700861b3a01fc4ff101900f61c7813f007a0f4401f83ef09fe0a2c3f880e902d900fe2b38c0f022e035c10c87d6807b0e3c09f87ef0fc61fd4404821909fe05b406b80e101c6155460784150a4605d409a880100a6018c36b803b839a01e2019c38f027e13f410f803301ae24fc05986390b320f443fa8809081604241b68046806713f41b1838f07e2002401880350b5a167c1ee83d90efe00dc4008063010d00c609f8009011200c4019803707920f4401d84fd0b222fb401e80930fb20034366403d81ea027c051810f01c204cc20a403b8ff2003436d40378fea003436b403380661fdc18b86d08067003418986d880631fcc00686d4800b001429f401f800a0b0a00bc00506b5002e0fc8005801605140a4836f000a0fe417740059152051c0a480191126206c0028147029200641c680710a0a05240a38193007a00ea002c1470292006400288a1110a0e340a48147103622bc064803e800b002c0198143028a005c00280fc802f002c11d83f90752005c15e800b006605240a1806706020bd41c687d1017e0fd4150829307760e24104849900b50016002800b011e0fd41fc8439024d005e00b86ed1295005e018800b0286051400b801f00661dc420d8036802f00c40a3814900321eac40d800b006e023c1dc838d0a0a005a01bc3ff12b100c6284881b028e052400c800b0776023c1c688c10a0a005c01b88a90062012201bc14702920064449838d0a0a01c4358819d1221005e00583f50292050c0a283f9028e005c37b86b50e1a00dc454401f805e0e1a005c29b0526128414980bf00160a841068147000a052400c814505360a940b7840503ea05e40b380a10716007c0a087330f6e1c043d88093027105061c68503060d0286050814082df100c00240a181420e320b3c1671132222c0b2888c82830e340a181470545028605080a7014a1be2050c38d0286051c38280a10ee501ae21082c4803f0a841528179053607cc0a28147111e243449c893d095e2382005c293053608f400583bd054a0a4c14d823d0016007c0dd82a1017e08243e8849506c605240a183f906fe0c040358141031e05ba00fc7d1000a100c1508405017e0a4c104849506c60a940b883f908da0e3412983bf06fe007c4ab890f125e247c1248950803f0e340a48147055a0b3c29482f5003e11540bb81af01a613aa0b7c0bf05420a4c104838d125e1de40df4141817e12fc466413991da23dc24d88fa800b0fe4175800481f706c42c68614807f064c01d8039007b00f4358403b829205140a381930de200ec3574005928a03ec01f800505ca258201fc0350ee100160a08005071a00fc40d81930272028c05089070556050c0a28033083625640dc8932827305bc09c4193828a051c0c986f4807f230440d82ab175e163c283852f12c2068c16a803f00aa04e20c9c149028e1c2401b86b282df05240a1814502de1c7c01b86c682df05240a18145007a00ec35b414181f6206c0a288e912c2041417281a30e7504e60a48143028a1dec38a80390d8103ee0a48145103601444544005800a0eea02dc3690a51001614d8293047e002c0a18145000a090c07d823b006222a4499881b12e213544608425046e0e3400587d1075204e41fc85170b26166c3218193032a0adc3af81e5097206640d081af036a050402d816f12da0dfc181438d817e23fa1c3c81b00910dbe40d8bf4860f081449542d3855a0b465cd815882cf059c252892482ef247c0bb888c82cf058c0b3891682df05240a188170f1e0154371405b8292050c0a2805b08be05bc3e680370e8505be02a80590f3d02fe49980bf02de125c4a5423b8066133a0dfc8bf123e05240a183f9054a0a4c4aa81bf060e06dc26840bf8fa20ab40b7808d0286051c05f81fd047509c60f48270859f0ab42ef423b8a2e166c0f188e903d224420c7c4e10a5105de169892482df05dc0c7897511d607b414d82a103ea0fd41af89230476245444a82a1028a0a940a3816302de0fea0c7c4b7031e115c47441b987fe145c1d4859b05a2002a0c7c96902ef063c15e836f01160e1c0c782bd06de)))) (q (q (q (ReplayFast.packedGroup 6 0x97c39b813d04aa1f5c122828f073601243f480a309ea1f8c24080e90016100c01b82f3006a04442b08bed0a42164407683d10e0e0e8c3f040378fae1f8c074828f09e612ac27a839b027a1f6c01b87dd029a0c02031c37d06010126005825d04b201243ef82550fae099c3ec839b00461f9418980a704be1cdc09e824505320a3c04387e107461c1c049808907be0f8c3ee877700c61f54242804101da07340e286310d9a1f2c5f68065010a043a044c21f027a166404b85ad0166073401a80d70d9a0024044408787b6120c24486530c7213a425184ab00f311bc26c404984ba09643ec80230fca0c4c002800b0fc20e941ed848303561c1a022c40904ba09643ec80230fca0c4c0538049001601e438380a3008a1fa43ef80050fc21f9c1ed84830355011612c825d014e008c024800b00f21c1c022825f0e6e09543eb824505320a3c05187e904ce10ec20487d90fca0c4c09e87e7043e2fac22981cd0d9a01940438085001207c203cc38f0876097412c87d90fca0c4c12f8737027a09543eb83a30fce1f8405187e904ce0f6c2418c008093002c12e825504b21f5c12f87370fc603a402282f5087610243ec80230fca0c4c053813d048a0a641c780310fbe00cc1d187e108020c9c1e884d90a3612ac03c40338fbe0e3c3eb87370fc603a43ec87e5062604f43838093022e158c5f68c170b221f9c37f810707ae07c43668009006500c612e82590fb2008c3f2831304be1cdc12a824505320a3c0028030808b10ec204825d04b21f6401187e50626029c12f873704aa1f5c1228299051e1f7402487e3008a001400580318fc20e9401887068093028c22840458fbe0e5c189813d01d20f4c24483ef0c32159c0e586ff022e04443d786cd012600d400a82768047029c12e82590fb2097c39b813d04aa1f5c14b82990fce0e6c01187e9018610ec22584490f961f74186804908da102405087e101461f8c1e9809907de1ddc2b38117012602d402240a38976100426c40a1861a0afc1ec85990a3616fc2e682db01aa0024029805901b1012612e82590fb2008c3f480c30fce029c14c800500161f841d28707043e11b412f825d04b21cdc09e82550fae091422584490f961f7413181750abe070420c87ae8047097412c87e704aa1f5c14c8267001611b423484090876008c00283a50fc21c1c1ed848317de188407640238532097412c80bf0fb611a421d846d0812002c05182550fae099c3ec87e70736029c12f8737027a0a5c14780230fc20e9c1ed848318022fbc18683150c9e1f743668521094e085410e87d50f5e00540248087041a00bc058402384ba09643ef82550fae099c12f8737052e091414783a30e0e024c05084850faa02f43bb80e307c6008c0f8812b0012003402980d985da1b3205ec0bd0419028613380ed0c5e18c43258bed09da044c3ee8035014102fe00580a304ba09643f387d904be1cdc1228299017e0f8c1ef83db0eee1f743f0800507461f7c38380930566018c3ea8485142a100c2364063826e049403180e10d9a00340f840bf84ba09643ec8311001609543eb82670fce0e6c053825f0e6e04f412283ef0a36159c32580c308762fbc24184850fc21f5400283a30132024c3bb810f01c20492051c00b0146030c20080be81870a6423440bf8812120412e825504b21f5c13384df0fce10ec26c84ab0922139c1d1864f0a5a1c1a053c25904ba13f43f340a3853211b204ac009001a037c383408581c2025203cc5bb0769008e12e82590fb20914039825d04aa09643eb825f0e6e038c2b58bed022200d423f802309fa04f41cd83ef06220bbc3ed407384ba096401180850fba09543eb826504be1cdc07184fd027a091414c83eb07960f343ef87db000a002c3f083a50e0e1f64051821f025215b444d80b30aca01e4004800d00221b343d7808700ca1f2c0e287e508321ce2011c25d04aa09643eb826504be1cdc071828f00460f341e487db0fc60c8418f83190fb21b343f287dd0816015c095856f182e1bfc21d843f0fd212ec27940238612097412a825904be1cdc27e813d098e008c44d80730a35008e18484fd027a008c5f6859100e70e6c3ec40238fae0994071812b02520c2404c834109fa1a241228111021e008c02a85170e0e188c04b839f0196030c03986390d9a0c8c3f287d9081611e425440998fae038c27e813d048a1f7c1cc859107de2fb423f810f00aa024a042c25d04b2097c39b84fd027a02643f080a7010a2fb400287df0732164418687d8814f096412e80990fc2097c39b83cb00160e843ef408584b2097404c87e104aa1f5c132825f0e6e038c27e813d052e091408780a70fbe024c1cc804500aa027c04280f50d99029e12c825d013200143f0409984ba095412c87d704ca097c39b80e309fa04f414b8299013211fc05381750fb1029e14c829704b2097412f873704aa1f5c0718265013215b42e28393051e0f2c1e487df0fc6002c1d287070fb2028c15f83750902120c3f484bb09e102661c984fd027a04ac094805300ae027c05186cd0e0e021c00a80090f5e1f64208830d057e0b6c41e85a107961cbc3ef409581c604d43bb4085848a15ac5f68111006a11fc44d825d04b202641a08093052e0a6404280dd0fb20e5c05383ef09fe1f9419181dd0176025405f82f2814f097412c82990612) (ReplayFast.packedGroup 6 0x279a01ec03d137901be1f8838880db2f3423c85470c4901961ac833c80c70abc29e40618a9e18b202acbf908e1014e03684e5018901461ec8395027e0c3415f80498a36174c1b9404583da03c43a540418b9e2f7c5df82cc807707ac0ce85e88073076c0414037834e0d82019c03114da0e045aa403186fe0e0c52c40238406134a00bc01713d2286c4fe8a050492286200bcb0f002e297c530814b1489005e56784e316990056205809b0211001612e825904be0a5c39b813d000a0c241f880170fbe0f2c01980230d9a0c8c18e83210fca1f643ee87db09fe0acc018809301ba037c0208009002a16843d7883d081e0b72018c25d04b2001401186cd0fb2005c3ef83210fb60acc19187e509fe091412a87d704be1cdc01983cb061204f401883ef0b32159c2e1810f022e0d4c07087e3064a0ef2018c25d04b2001401186cd063a1f743ec83230fca097c39b80170fbe0f2c184813d04aa1f5c122828f07be0f641e983e10fd21f843f18777097609e427984f10fce1f5421d8481042a102c130810917d618c40e28bed0f96043c03080848047096412e87d9051e091414b825f04b2097412a87d7000a005c01880230e6e1f7c1e58309006e021408785610ac614842e4803b0fca01143ee83190fb600e415982e6808b096412e828f07be0f641e983e10fd21f843f18777097604dc27887e70faa120410a81088077091412f825d04b21cdc00b87df079609540028031051e1f5c01b8085021e15842e18297004600cc18d831f0fba1f6c1ef83d305661fa43f18355097601e201bc28f048a0a5c12f825904ba09543eb8005002e00c401183e906121cdc09e8053006e1f741ef83d907a61fa43f087e3097609e427987e70faa10ec10a826100761f9418f844b0fb61f2c01c83c103860384086403b839a102c5f5403786320c6c3ed87e500720d9c07c40238e6e00cc3ef83cb07e2008c06f8707006e221c00687d8806f0fc4184813d07de159c08780850fb2014c04a87a880471cdc3ef83cb061204f400480370fca13fc2d083ef0a46159c01d8023021d00de03787df0e6e0c7c3ec82bb0fb601441598039135500c6037828f048a0a5c3eb873700661f7c1e583f1061204f404980dd01be002401b87e506360c7c3ec82bb0fba1f6c02882b3008200e4453803107dd00de049829707e2037c00480dd013e09143eb80330fbe0f2c184813d09fe00dc01c87db06321f643ee80410a36168444d85d3107a01543bb80b50fc20afc16b834906e501061ec83e10fc202d43bb4037839a1f7c1e5830900f614dc5f6811101c2038c07487770fc602d4057810080671f7c1cb87d8802f097412c87d9002e0e6c3f3401784be097412c8737000a005c3f2831f0fb60f3419186cd00721f641f8830904aa1f5c14b8245051e025401885cb00660ac41734033851e091412c825d04aa1f5c12f8737000a0c2400b87e506461b3418f87db00720f3414b83f10fb20254018831b0fba04f41ae87e709fa0fbc0ba83d30fc20cbc3f140318ace308408880750047014c042401784ba096400b87e3000a00c418c87dd07a61f6419086cd04aa1f5c12f873701d20f2427f83f1061204f414787e70736102c244851b0c3216ec37f843b087e1fa427984ab09ae008a018c25d04aa09643eb825f0e6e005c3f180e9079200141848245051e1f6c01883d107a60f5c3f087dd0eee0c7436687d90072073408883f70ac6014c291812d00f60034383403184ba09643f3825904ba09543eb825f0e6e001418483f109fe005c3f180e9079204f43ec839b0a3616ec1d9832508f60d7a011c3b5064a0d7a00bc00507e2097c12e82590e6e09543eb87e7006212ac26b84bb0fd2099c01187db079a005c3f0832f06bd008e184832106321b343ec87dd039a102c1ef8436802f0e4c27f80050612097c12e82590e6e04f412a87d704ce021c20587d8800b096412e87e704ba095412c87d700661fa4133825f0e6e008c1e587df000a1f841e687db07da0f941228299051e01cc241877700160e9438380370fca1ce400b840909561f240764037843e1f643f084830fae099c2058109008218bc0e681c50c961b343e58bef00c2304200bc4d9002e0baa019c02304ba096412f873707921f8c25d83cb0fbe00c623d84d88047002c12e825900621f7c1c780450fd200dc3ec80230fca0c4c053825f0e6e04f414787e7081600cc24483ef0a3618e430c85670b7601243f0806309e613c421d848104820a24253406384be097412c873704aa1f5c25584bb0fc603a421a404984be097412c873704aa1f5c122828f07461c1c049811700ca12ec3f1403384ba096402287e9051e00cc21d84f309ea12ec3f183d107a61f8403187dc8067097412c87d900461f943f3840b006201143f48037014e097c39b82550fae091414c828f00921f841d187070126019425d87e307a600ca032c4f114661204076863114122fb411c810e8093097412c87d90fce102c1c78313051e0f441ec83dd0fc61f743bb84bb024613cc240844f0f96041c309852100f2128a018c25d04b201143f487d900461f94189828f000a00c41d287e10fce12ec383840b09e613c421d8481060a06ac0e283d90f96113c3ee404584ba09643ec80230fca1f9c2058048806f097412c87e7008a102412e82590fb2008c3f28313014e)) (q (ReplayFast.packedGroup 6 0x804050408b83fa094a042c01d15b901ae00e8011080a2b9201fc011003a101401f806b157a28045788a870402023c0508aec80d7009420e801d0022101455b8ae5084e0804157848b13fd00fe016803e80830074571403f803a2b8c012841d05c6004420281f7080600740128abf13f22aec0f680af17450096570801d803a004c0208b0e803b01040088405080602440128b2516522a3c5058181011e2c7c00e83cf13210096048804100221014201803f004a28245938217131e007600e82ca804b01045038421033e02440208011080a01ac0de81ef0e7e15ec5df857d004a02141998b21068a025c28b4025802210140fb808f05960094549849b0d2a17d2035c04101160abc256401d86c6007201fc041140e067c048804100221014201806b164e05a410b803f0e7e0d2c2bd8545056901ae0488041002210140b580a9043601ac58d40978056274204ac3a3080e049a048c041162e038400882cb004a10140fb80910082100c0cf8421012a274c4ea826f13ae126c34a8550812b10840cf8011080a07dc0208403068a02fc5038b1516362c640f7845b0d261542048c041162e00440208403162a067c2588af4811700442028b1a803b0d2c0f786350116173c0af854108ba0072045c7c50be618d2042c2af162501ae06481ce8083010405880a3012209240f580970026067c210814b0aa20abc1a140418146024405881eb02ca02541018249012e00442028403008202fc042857d00d6143c0fb869308b62e041238a68810b02c40518165045a0242020c0a3012202c40b282490082021426589ea810b02c404880a3049207ac0b280950406010453680110522025c20185750af22e445da87c7177608d40d8820b13960f9c17f842a8083028c04880b103d6059404a820303fa025c046808b06522aa45b58a250082021426540b18146024404b814b016101061a582af008102c604880110806004c0588417089a11f405a86ed0c6902d60088403089a088404b40b18122093404b4091812e00442028403002602445858b5b01622ac40458a77146200fc10081e30b2e09c45fc815f02c6269c165801d06c611c2058c011080a100c01f829c8123028c0088405012202d42718aa7011629aa048c097012202c40618011080a004c5ac808d14c1030e00884050596030c0628203069903165c4808d14f9030e1bf824714e902c604b84730456160a048c32501c202441578165012e0044202801301620d340fe82030186286c5af8287083a107c5ae849916c1030e04b8165059602c6058820304e202d2058c363055e00442028013016201d450d8b5f050e132c20e841f0af615e45ae8b6117be2ed4277832d04d60792058c011080a0e145c140978162031406780c3014607ac1248165012a07f4101809701aa054c06b81e5177a165c5c8817d0f8d035e11a846081ab09240b2809503fa080c04b84610af22ed40cb40d189820caa04bc1eb099615ec5ef80850c6a025c1d640c58022100c0518b6f018a0044202840300060342067c011080a100c00182af0146033c068cb8b09ee023451a84e314f1033e15780c3018b09240b2854309f6132c5e08284818700442018b6e817f18fc16440bd83aa119a05ac337002102ce0c581830bcd02c60728010814f18d41b1825a8147280c008840503ee028c580801108062bfc05381e9015e104c22040af8022100c164863f0d26116c58140a780262bea051c1e9002210142018b0115fe2c14057862501462bf41a580a708ee2c1a057c3651601029e1a585d50c4a039c23c83a9098e13241418b0881472c040f4808f053a2a2204dc1651742132a04bc3630929004604b809b0022029a04cc2330ab20a12008c0030022026454b40118006022c5868a0d14ae004457b84e3014d026600180991662023452b801109c62bda04cc003055e12cc59a409780062c3204acbc90c2d02162bc8bb50af615141a584310139004604a84010006004c04b808f014e00445968b2f02962a5202ac3af1419004604a8097014e1004047800305960d8c1bf8055010a00441028a9902962d1a008c095012e029c001840105960d8c1bf8055010a07ac198833503ee023c19286170b2e2fe404c822f130e27c447388e5015602b42f58275019e0344008811d038e06945fe8831105e175c1e183528133185c2cb8bf90802000c1d78099131502164cb8b491426032410281e90a91015604b82cb06620cd41bf8095014e10040fb8325013e000c107808501460024001801303d620a4415882700aa0e5c1e1835305720b62042c2010109015616583630c2e015413840a780062b2204bc0970402000c57b409b8006283204bc0950802000c04b809b167e07845a0409b812e000c009809a814710040018013165e284c16581e904e20d8c0f1805582be165c02a801c8137026c0ff8b2d1422028622282ca81370abc210819f0be20d3c24e4099932e052c4ca4097812a000c565800308022b340098ac705960d8c2f789fa812b000c5994093941a07a45644069846e13240344089855e088a022c34b008900561898014809b108402640878af60b32042c20515f1020e0168aa2802b0e6c00a407b86fa002a03cc075162203dc560407580ea07a40f58a1a80eb0b844fe406984da0792026c02b0099019e033827b00d101ce5278a4103da) (ReplayFast.packedGroup 6 0x941128383002a01ec1c08224802b031c004802500220aac1b18121167a0e041bf8a5716760d1459b806b00ee01840554009804a002409082ab001b0dfc59d838114ae057c035808b15910026012803106ee0e0400582250012006418e82c8801300c4012808507020894008835909b2002401a8039015a005405880a3001a02bc06484030152199c24d8b8509922df2006c669001a1a72051c403002226944cf84c91346028c4ce40b18cc6195c05780c9134a13244cf40af94ce132453740ad93c626844df80ad00e2195a00aca21144e26b44c489c709920052042c031006a0212056ca6b1342032451140a996ee2dbc2648b72814f19a435686630d3a1aac006840b1339021605081268063002403d401580e2198a004c035004a0044156848106fe0e0c0188b57169e26dc042835901022d4c26c8a17044a002426486690d3a032c0af82ad07fa2b3c35681a70f8600542168576810b0ab401a802506fe01564db8b4f00222d5c2028b5309922b3c26c81a70d5a1a8c347847503ae06b412b8696807f041433b4035804a004415582ad00aa0dfc1c1837900622cac2028035007e02061568999169e2d5c5a984c9088e13640428a16806b0ab4012837f169e00445ab837905562cac2028b53099200c41c1803500120204197800b09b2285c112830905d21a9c334869f0d3a03341e282d704520b9a040c2ad169e2d5c1558b2b080a2d4c264815f07fa000c19e8acf0752136435186ad08ea053c2bb85dd096a137c24981fd04ea2c3a02ac02500aa029c054808100f71014201807a81030ddc1c0800b0102089400c40a9804a057c155812116762cd4564838114ae2bdc103819f0ca1029e15589930806055a02ac0550012055a03dc2ad169a2d545a7801116ae01ec5a940a389361ab202ac2ab055a01542018b2a812713645a98a1709920216064866880ab0aac01284030702295c59d815f06c62bdc103876b0b0e153402a40738556100c02040258556010420182af004a2dac5b18b6500222db40398b6900f7132424d84d90d59012e15782ad05922d2a012c07300220ab41578b4b16ca2db45b484c916c600945b380bf08b613643554025855a0abc5a5829100f5004615580970082100c1578097000a00445b282af16c62bf41fe8add02ca0d144ee819f01f5004600880250556025c0208403055e025c5b58b6716ca02145b48b6308ca0a52012c01100f60012008c097055e2bf400283f101260e140088b67009606dc4ee801f0049004627782fb068a114422c84630021012e157809716ce001404983850556025c02082af16ca009417a8add0096100c5b140938556025c02080050522028c20182af012e2d9c5b58b65010a2da45b1845b0936024a051c2af012e001414881b316cd025e0028377008e025a04cc0990d521a6c207868481330264340840b0d050266208840d0d31025e042800506fe025c1dc8099065e00141bb800b014301d415d409985562cdc54b8b3b05562c340d48af6812f1b84139864081271a4405e86a8807f00fc005409182ca2bea044c2ad1536285c4db8115020a19aa002c085055e0ab45a58b4f16a602241978a17159e07bc0cf8091044e130c00284dc812300041fe819f1005022615682af16961dbc54d808516a62d3c567814b161d021604282ad055610145954085810a01cc1bf838109be0aac1b1840516762cd452b8ac900d612343138bbf161a127c506408580e602143b783b908f612f2042c2ab080a2a5c2378ac901de000c039812106fe2cec1c08a57010a0d8c0358089173a2762045ca0d04e22c32044c11b015a152c2c28bd115ed0216202807305562cd4090838106fe2cec52b89b505562b240d38b0d040a024c2f44073880a01ca03ac319059101ce155804080df0594011406b855608145864063855e26e44cd807113b901262c085f502f614d2022c1e909f101061578b30807f0ba415d4025859201ba00ec3d9057e0e4402440178056013a009c02b03620b42008c0f30925000e0088403003a2b7c00e8ac30022018c00b801d080a01040e4804500062bbc04c8ab880070094020804508b6107400e801700220724031840503ee100c009803f017e000c046807308521a4c32240458026005c00e8aed011a2932020c013004a011420e8040808b018c00e8011080a01140f68ae4808b018c012801d00d60abc5e18bb503ca089c2d58bdd069611dc042847901a213245794013804a108400980750022007400b8a45011a2b441ea8063080a2b5c560810315b6100c5698ab5055e0114245808b15b101d600e801108062b7c00e8ac300c6005c012801d00221014523817f15ca2adc0468add073a01145748ae7070a096a031c01d13fd005e00b801d158500fe00e811e802f004c01f8011003a005c568840515ae100c569802500ea2b5420e806301122f7456c89fd010b0abc24581d10c6901d6009803f0022007400b8ad1080a2b5c2018ad3004a10840448ad900ea27f40f6834b04a601a456d4075804a004400e8013080a07f456b89fd00ea0d2c30580690b362b6c5ef80a6802f0074009803f156a0074009803f0022023c53f84050806027c00b403f807e0d1404f8085011e04c4008840503ee0c9400e8ae5084e273c4ff81ed0052046c33c804f156d021600e8011080a021455b8ae513fe))) (q (q (ReplayFast.packedGroup 6 0x340cd82690c220584298881101d60172018c027033a011c0d885870b2605740c681df0061017e01581b100be006a025c2030095018611a8813033a079c0aa818c80b706c402640598842001201bc19d006d0056210801480af059400940558842067c01d40518006001a024cb91172e13bc0ad815903fa06bc24c84e508b1005600a8bbf054d00060008048808b0004022404f8002026a009c0010025005e000801680970004306404780021402021c00101a50106000804e807f0004199403b800202da01cc001050100de0008172806b000417e403180022e7a017c00103b100960008086803f00042d3401d8002142a00dc001175d00660008be2802b00042fa40118002145a005c00115162a24540800b154605944f981e9050e132c2bd80b30a2d003e00081848017002c2018a9680172a04200800b154d003600083b0801727cc1a881ef04262a92004c043018100165d180018556001458682ab000a2bdc00483fd00020aac002800b0aba0ab4595820304022cec1238a5680170aac002800f046a08dc54b8b3d012e0cfa002c00f055a0ff4005800d06820d645a98011169e006423c84c916ae001419f8a9b002a0844587401580160ab400a8b4e8033002c1568b4f001200041fe861f0b1e064400ac19f159d004600582ad001e00341ac807880170b240078251003a006c00a80db080a0b2c00884d900160c7418d840300610056374800f855e01cc5b18b6500122b740c38afc8013006400e80150012100c007801b0dd2094406d809915fe287c56f899d14ca058c01f401b84a20b2400d831d0015003e00a8009003a100c157809916c50026007800905960062007c015001e10ec202840308ce0a6414f801f055a2bec5a68acf16a6059450b81fb03de19fa00fc015001e10ec20180be8033003c15681b315f50056155800f03662bda007c2ab001e2cdc00a89d903622bda00ac2ab055a0d14595400f801e0ab45a88acf055a003450b8341080a2d4c2018b4d03de005400c87c50af216ac23b847916aa096c01c8b5680330ab40484015855a2d4c0088009002a2d3a006c00d057500565ab84d909922bec0b28686801f006400a82af16ce155c00740158806006400f80150012026200fc2af16c5007600482ca8033005412884030596002404c804716e1005600a8403017e09440234015855e2d9c1578345001f27740d88afc801b003c157800d055a0b2c5a5400d855e003c017801d0012003417483210806006c5b1899b00c6005432d400f803200bc00e800f00120034174831f0642100c00d840513c626fc5b989a100e2009200cc00f001211bc0178011001a006418f8403013202a2007c2cb001d0066237800f005e0064050800d801a00ba00cc00f07020ddc017800b09b20c7c19084030036111c053400f855a2c3c156801f00222d5c5a7802f001e023c00c806516a60ab41a38ace803f0ab45a782ad005e003c047801900ca2d4c5878a1703da0ce41a0833f00c100661568b0f055a00bc00c840516a50066156800f07722d5c01782df07fa00645a7800d09920ba456789b703d600da00cc00f011e0cec237801f055a003c1dc8b57003a0aa44a6802f055e0d0402d8a1705d207b45a784d9136e006426486230d3a1a943508545087a0274052810b00a1007e00f802f055a2d3c00682e9159e26dc0d385f1142d007e156802f001e023c1e38b53142e182c0f685950b4a0cec00cc2ad001e0ee45ab8341007211e2007c019001e00bc01a805b003d00e62648b4e806b00bc007801900b6000c080401980320ab401782e9136e0c8418c8a9b003a276c50b8115020a19cc32c805700b202243cc866c801f0ab400c802f0012003c0064019803a00bc37482cb02620024008800d063e100c20284d90132277c5518a6501520062017c2ab055a2cac03a82ea803b007418c82eb003a0c64006802f00b60152017c01d06320aac15782ad1696010400682ca803b012c017801d007200d41ab803b05d2002a030c06916ad00ee1568b0f06b22d4c52c89b7055a00ec1008afa80770ab401d8ace806b00d402ac003067500e601a82c6803b00d4163802f006a0ab404683c716a62c3c4a68949013e0abc01c830905d20c845a789b7025e2a6c19d8341142e045408281ed0ce619d4338806d099a007201cc08d00160d5c19d4035806a0dec0058035070200bc00482ad001f0c8400d8999080a003a01ac2ad006a0b2452c4035859200d2018c099006100d60178039180a00d201fc0c90cc900e6004801106b20204389800c806b000c00883c1067900be15582ad165600d41c082f1005e30141d58066806b0aac15682c71655003e156801116ae00245a78b5309b2132400740318152029a007c6630d3a003c34340258cbe19742058660803f000c19c4019823619f200ac16b15b90036202800d055e2d940088b6d00122da426484d908061a1c34e86ad08222d8a006c0150015002600482ab004a00340904009804a002400ac37706f201ea004c031055a002400c801f14b2266400a8011080a0ab45a7809316ad007e00f82c8806300240128011055a0e040468b57169e00c41ac8b5309b2285c2648b9d136e02ec54d8115007d00c60048025011a2e7415680250702015200cc0150012006401883a1012900c600480150016006603f8018802b) (ReplayFast.packedGroup 4 0x2c0038b9d005a00442bd85930b3610040098059162d004e0178013137d005e2ab803314c6092c5b54013805a0182004cb9d1359001e003800b0012004c00c89a90172005a00cc045138d005e00789ca80270024003800b002606c401580110b26013402180b914cd004e004801303d200ac01880110af600f40a84013935a00c4004c9d100aa2c5a003c0030012001c4e389cb13a207a40168040800f002400989c713be2744003804e8027002401c89c713a2004c003c021000d004e0f4801100962794200852713c60d0401289e0801b29a42398b708013006c01c803500520074004800d0076004c024801702ca29940d88042802f0e0c12d4013805200745c881b104621f1c5ba400981c20064004801303d21004017801714d500262018383080209fc2218008803300a400c8bb50802007a00dc0290036163c02d8b16802700a400d858f002500d601c80290036163c02386e905920bd402d8034808f00a40d8801b0b1e01345a7403b80ae2dc201cc03b0072277201dc03900aa2d9201cc03913c2093c016819f0866164c03e89d0807300e401484330b26161c02d82c116dd00e601484330b26016c58b802f0a3d00d601a8a66803f19340178b828027016c510400d884600ec17b819f084606cc015803b00be007c009801d0072)) (q (ReplayFast.packedGroup 3 0x2404780450035002600a81e90006004c005808300221312001c00d0006001c00c8008801b003c0038013000200540b2806f099615d400f800d003a2e445cb84d3009e1f1c0fe802d035e002c0298033067d00365c88a6d001a012400b8a58803b298c5b5801d16cd007e2be803e803b01241258b4a801f003c00a400180060054007801d003e00040b280230bb20b4c00887c080030594000818303121622011c015000e00945ce89af135a05940118247138100965ce89b6803f0074009801b000d007600c8013002a011450f401b973a26ea00cc027006d00560098b1502ca005458b40138006004c41f80068027) (ReplayFast.packedGroup 1 0x60014000842e80070084028400197e60dac000801300062d8c00a8007143e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17913 : (runProg 6 (evenMask 217) (s17913,get4 s17913 0) p17913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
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
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h66 h67 h74 h82 h83 h85 h89 h100 h101 h110 h111 h114 h115 h118 h124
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
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s17913 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z5483,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1374,(R (R Z7211 u74 74) u82 82),Z1374,Z1374⟩,(R u114 (R u113 Z2550 113) 114),Z3793⟩,⟨⟨Z392,Z5871,Z392,Z392⟩,⟨(R u32 Z1627 32),(R (R (R Z7403 u37 37) u82 82) u101 101),(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2999,(R Z4275 u100 100)⟩,⟨⟨Z668,(R (R Z6264 u37 37) u101 101),Z668,Z668⟩,⟨(R (R Z2024 u101 101) u111 111),(R (R (R (R Z7607 u37 37) u83 83) u101 101) u118 118),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,(R u112 (R u96 Z3300 96) 112),Z4940⟩,⟨⟨(R u21 Z1051 21),Z6698,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2230,(R (R Z7813 u37 37) u101 101),Z2230,Z2230⟩,Z3500,Z5223⟩⟩,⟨⟨⟨Z194,Z5555,Z194,Z194⟩,⟨(R u96 Z1444 96),(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u49 (R u21 Z2688 21) 49),Z3847⟩,⟨⟨Z518,Z6030,Z518,Z518⟩,⟨(R u96 Z1653 96),(R (R Z7461 u37 37) u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3067,Z4643⟩,⟨⟨Z738,(R (R (R Z6420 u37 37) u83 83) u101 101),Z738,Z738⟩,⟨(R u112 Z2071 112),(R Z7714 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3333,Z5065⟩,⟨⟨(R u21 Z1103 21),(R (R Z6860 u37 37) u101 101),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u112 Z2269 112),Z3614,Z5287⟩⟩,⟨⟨⟨Z276,Z5704,Z276,Z276⟩,⟨(R Z1515 u89 89),(R (R Z7309 u82 82) u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,Z2796,Z3869⟩,⟨⟨(R Z560 u67 67),(R (R Z6138 u37 37) u101 101),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7513 u82 82) u89 89),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R Z3155 u117 117),Z4769⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6526 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2136,Z7751,Z2136,Z2136⟩,Z3412,Z5104⟩,⟨⟨(R u32 Z1206 32),(R (R Z7014 u37 37) u101 101),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R (R (R Z2345 u101 101) u110 110) u111 111),Z3656,Z5393⟩⟩,⟨⟨⟨Z334,(R Z5788 u100 100),Z334,Z334⟩,⟨(R u32 Z1573 32),Z7367,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2866,(R Z4039 u124 124)⟩,⟨⟨Z618,(R (R Z6190 u74 74) u89 89),Z618,Z618⟩,⟨Z1936,(R (R (R (R Z7541 u37 37) u82 82) u101 101) u118 118),Z1936,Z1936⟩,Z3222,Z4817⟩,⟨⟨Z991,(R (R (R Z6610 u37 37) u101 101) u118 118),Z991,Z991⟩,⟨(R (R Z2188 u74 74) u110 110),Z7795,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3454,(R Z5152 u100 100)⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R (R Z7147 u37 37) u101 101) u118 118),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u48 Z2410 48),Z3733,Z5437⟩⟩⟩,⟨⟨⟨⟨Z141,Z5499,Z141,Z141⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z7242 u74 74) u89 89),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,Z2628,Z3810⟩,⟨⟨Z405,(R Z5964 u74 74),Z405,Z405⟩,⟨(R u32 Z1636 32),(R (R (R Z7415 u37 37) u83 83) u101 101),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z3018,Z4319⟩,⟨⟨Z680,Z6344,Z680,Z680⟩,⟨Z2030,(R (R (R Z7611 u37 37) u83 83) u101 101),Z2030,Z2030⟩,Z3318,Z4957⟩,⟨⟨(R u21 Z1058 21),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R Z2237 u111 111),Z7830,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3506,Z5236⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5591,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u21 Z1471 21),(R Z7272 u74 74),(R u21 Z1471 21),(R u21 Z1471 21)⟩,Z2743,Z3852⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z6070 u37 37) u101 101),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1657 96),(R (R Z7466 u37 37) u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z3078,(R Z4711 u124 124)⟩,⟨⟨Z747,(R Z6440 u83 83),Z747,Z747⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7724 u89 89) u118 118),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3341,Z5069⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R Z6893 u37 37) u101 101),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,Z2295,Z3618,Z5306⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5727,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1521 32),(R Z7313 u82 82),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2821,Z3878⟩,⟨⟨Z567,(R Z6150 u118 118),Z567,Z567⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R (R Z7523 u37 37) u82 82) u101 101),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115)⟩,Z3163,Z4779⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6569 u37 37) u101 101),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2145,Z7766,Z2145,Z2145⟩,Z3424,Z5122⟩,⟨⟨(R u32 Z1215 32),(R Z7050 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2352 48),Z3675,Z5417⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5816,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1578 32),(R (R Z7373 u37 37) u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2890 u118 118),Z4115⟩,⟨⟨Z628,(R (R (R Z6202 u37 37) u74 74) u101 101),Z628,Z628⟩,⟨Z1963,(R (R (R Z7545 u37 37) u82 82) u101 101),Z1963,Z1963⟩,Z3234,Z4868⟩,⟨⟨Z1002,(R (R Z6618 u37 37) u101 101),Z1002,Z1002⟩,⟨Z2204,(R (R Z7800 u37 37) u101 101),Z2204,Z2204⟩,Z3460,Z5185⟩,⟨⟨Z1315,(R Z7179 u74 74),Z1315,Z1315⟩,(R u48 Z2459 48),Z3759,Z5442⟩⟩⟩,⟨⟨⟨⟨Z161,Z5505,Z161,Z161⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z7252 u74 74) u118 118),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,Z2648,Z3825⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5994,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1644 96),(R Z7441 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R (R Z3046 u115 115) u121 121) u124 124),(R Z4411 u124 124)⟩,⟨⟨Z695,(R (R (R Z6370 u37 37) u82 82) u101 101),Z695,Z695⟩,⟨(R u48 Z2041 48),(R Z7702 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3322,Z5053⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),(R (R Z6834 u89 89) u118 118),(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,(R u48 Z2247 48),Z3522,Z5263⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5612 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u21 Z1480 21),(R Z7280 u74 74),(R u21 Z1480 21),(R u21 Z1480 21)⟩,Z2750,Z3859⟩,⟨⟨Z541,(R Z6104 u74 74),Z541,Z541⟩,⟨Z1712,Z7476,Z1712,Z1712⟩,Z3115,Z4736⟩,⟨⟨(R Z772 u111 111),(R (R (R Z6501 u37 37) u89 89) u101 101),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z2113,(R (R Z7741 u37 37) u101 101),Z2113,Z2113⟩,Z3384,Z5075⟩,⟨⟨(R u21 Z1160 21),(R (R Z6938 u37 37) u101 101),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2314,Z3633,Z5340⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5746,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1534 32),(R (R (R Z7345 u37 37) u89 89) u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z2834 u115 115) u117 117),Z3884⟩,⟨⟨Z574,Z6158,Z574,Z574⟩,⟨Z1824,(R Z7532 u82 82),Z1824,Z1824⟩,Z3181,(R Z4803 u100 100)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6578,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2156,(R (R Z7772 u37 37) u101 101),Z2156,Z2156⟩,Z3433,(R Z5138 u100 100)⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z7120 u37 37) u89 89) u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2402 48),Z3703,Z5427⟩⟩,⟨⟨⟨Z354,Z5849,Z354,Z354⟩,⟨(R u32 Z1582 32),Z7377,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2958,(R Z4151 u100 100)⟩,⟨⟨(R Z644 u9 9),(R (R Z6214 u74 74) u118 118),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R (R Z1975 u101 101) u110 110) u118 118),(R Z7561 u82 82),(R (R (R Z1975 u101 101) u110 110) u118 118),(R (R (R Z1975 u101 101) u110 110) u118 118)⟩,(R Z3260 u111 111),Z4906⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R (R Z6626 u37 37) u101 101),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z2209,(R (R Z7804 u37 37) u101 101),Z2209,Z2209⟩,Z3467,Z5196⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z7192 u74 74),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,(R u112 Z2481 112),Z3763,Z5460⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z5537,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R u32 Z1425 32),(R Z7259 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u114 Z2667 114),Z3831⟩,⟨⟨Z478,Z6006,Z478,Z478⟩,⟨(R u96 Z1649 96),Z7451,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z3051 u115 115) u121 121),(R Z4575 u100 100)⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R Z6380 u82 82),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u112 Z2058 112),(R (R (R Z7708 u37 37) u89 89) u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3326,Z5060⟩,⟨⟨(R u21 Z1098 21),(R (R Z6848 u37 37) u101 101),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u48 Z2254 48),Z3559,Z5267⟩⟩,⟨⟨⟨Z262,Z5658,Z262,Z262⟩,⟨Z1485,Z7298,Z1485,Z1485⟩,(R Z2759 u50 50),Z3863⟩,⟨⟨Z550,(R Z6116 u82 82),Z550,Z550⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z7494 u82 82) u83 83),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,(R Z3131 u57 57),Z4754⟩,⟨⟨Z777,(R Z6510 u89 89),Z777,Z777⟩,⟨(R Z2131 u97 97),(R (R Z7745 u37 37) u101 101),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3394,Z5091⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z7009 u37 37) u101 101),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2340,Z3642,Z5368⟩⟩,⟨⟨⟨Z310,(R (R Z5765 u100 100) u124 124),Z310,Z310⟩,⟨(R u96 Z1558 96),(R (R Z7362 u37 37) u101 101),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2839 u115 115) u117 117),Z3979⟩,⟨⟨(R Z612 u74 74),Z6166,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1842,(R Z7537 u82 82),Z1842,Z1842⟩,(R (R Z3205 u110 110) u118 118),Z4809⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z6602 u37 37) u101 101),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2170,Z7779,Z2170,Z2170⟩,Z3439,Z5144⟩,⟨⟨(R u96 Z1242 96),(R (R Z7129 u37 37) u101 101),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2406 48),Z3710,(R Z5433 u100 100)⟩⟩,⟨⟨⟨Z378,Z5865,Z378,Z378⟩,⟨(R u96 Z1605 96),(R Z7389 u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2971 u50 50) u57 57),Z4203⟩,⟨⟨Z652,(R Z6224 u74 74),Z652,Z652⟩,⟨Z2002,(R Z7595 u83 83),Z2002,Z2002⟩,(R u48 (R u32 Z3274 32) 48),Z4921⟩,⟨⟨(R Z1041 u82 82),(R Z6656 u118 118),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2218,(R (R (R Z7808 u37 37) u101 101) u118 118),Z2218,Z2218⟩,Z3493,Z5211⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z7202 u74 74) u82 82) u83 83),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,(R u112 Z2485 112),Z3769,(R (R Z5470 u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z5484,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1375,(R (R (R (R Z7219 u37 37) u74 74) u83 83) u101 101),Z1375,Z1375⟩,(R u114 (R u113 Z2551 113) 114),Z3794⟩,⟨⟨Z400,(R Z5872 u124 124),Z400,Z400⟩,⟨(R u32 Z1628 32),(R Z7404 u82 82),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z3005,Z4299⟩,⟨⟨Z671,Z6284,Z671,Z671⟩,⟨(R (R Z2025 u101 101) u111 111),(R (R (R Z7608 u37 37) u83 83) u101 101),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,(R u112 (R u96 Z3306 96) 112),(R Z4942 u100 100)⟩,⟨⟨(R u21 Z1052 21),Z6712,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z2231,(R (R Z7815 u37 37) u101 101),Z2231,Z2231⟩,Z3501,Z5224⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5583,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1450 96),(R (R (R Z7269 u37 37) u74 74) u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u49 (R u21 Z2694 21) 49),Z3848⟩,⟨⟨Z519,(R Z6036 u74 74),Z519,Z519⟩,⟨(R u96 Z1654 96),(R (R Z7462 u37 37) u101 101),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3073,Z4667⟩,⟨⟨Z739,(R Z6422 u83 83),Z739,Z739⟩,⟨(R u112 Z2076 112),(R Z7715 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3335,Z5066⟩,⟨⟨(R u21 Z1105 21),(R (R Z6861 u37 37) u101 101),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u112 Z2275 112),Z3615,Z5303⟩⟩,⟨⟨⟨Z277,(R Z5706 u124 124),Z277,Z277⟩,⟨(R Z1516 u85 85),(R Z7310 u82 82),(R Z1516 u85 85),(R Z1516 u85 85)⟩,Z2797,Z3871⟩,⟨⟨(R Z562 u67 67),(R (R Z6140 u37 37) u101 101),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R (R Z3156 u117 117) u121 121),Z4773⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6528 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2139,(R Z7754 u118 118),Z2139,Z2139⟩,Z3417,Z5106⟩,⟨⟨(R u32 Z1209 32),(R (R Z7040 u74 74) u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2349 48),Z3658,(R Z5394 u124 124)⟩⟩,⟨⟨⟨Z335,Z5792,Z335,Z335⟩,⟨(R u32 Z1574 32),(R (R Z7370 u37 37) u101 101),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2876,Z4043⟩,⟨⟨Z621,(R (R Z6192 u74 74) u89 89),Z621,Z621⟩,⟨Z1941,(R (R (R Z7542 u37 37) u82 82) u101 101),Z1941,Z1941⟩,Z3226,Z4853⟩,⟨⟨Z992,(R (R (R Z6612 u37 37) u101 101) u118 118),Z992,Z992⟩,⟨Z2189,(R (R Z7797 u37 37) u101 101),Z2189,Z2189⟩,Z3455,Z5167⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7149 u37 37) u101 101),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2411 48),Z3735,Z5438⟩⟩⟩,⟨⟨⟨⟨Z158,Z5501,Z158,Z158⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R (R Z7243 u74 74) u89 89) u118 118),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,Z2645,Z3813⟩,⟨⟨(R u65 Z443 65),(R Z5974 u82 82),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1638 32),(R (R (R Z7436 u37 37) u89 89) u101 101),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R (R Z3023 u51 51) u57 57),Z4355⟩,⟨⟨Z689,(R (R Z6350 u82 82) u83 83),Z689,Z689⟩,⟨(R u48 Z2032 48),(R Z7620 u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3319,Z4959⟩,⟨⟨(R u21 Z1062 21),Z6783,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R Z2238 u111 111),(R Z7834 u118 118),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3517,(R Z5258 u100 100)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5593,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1474 21),(R (R Z7273 u74 74) u118 118),(R u21 Z1474 21),(R u21 Z1474 21)⟩,Z2744,Z3854⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6072 u37 37) u101 101),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7467 u37 37) u101 101),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3105,Z4715⟩,⟨⟨Z748,(R Z6442 u83 83),Z748,Z748⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7733 u37 37) u101 101),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3352,(R Z5070 u124 124)⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6907 u74 74),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,Z2305,Z3619,Z5309⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5743,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1522 32),(R (R Z7315 u82 82) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2822,Z3880⟩,⟨⟨Z568,(R Z6152 u118 118),Z568,Z568⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R Z7524 u82 82),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115)⟩,Z3165,Z4799⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6570 u37 37) u101 101),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z2146,(R (R Z7769 u37 37) u101 101),Z2146,Z2146⟩,Z3427,Z5126⟩,⟨⟨(R u32 Z1219 32),(R (R Z7060 u37 37) u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2361 48),Z3679,Z5418⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z5832 u124 124),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1579 32),(R (R Z7374 u37 37) u101 101),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2891,Z4123⟩,⟨⟨Z633,(R Z6206 u74 74),Z633,Z633⟩,⟨(R (R (R Z1971 u101 101) u110 110) u118 118),(R (R Z7547 u82 82) u118 118),(R (R (R Z1971 u101 101) u110 110) u118 118),(R (R (R Z1971 u101 101) u110 110) u118 118)⟩,Z3235,Z4900⟩,⟨⟨Z1005,(R (R Z6620 u37 37) u101 101),Z1005,Z1005⟩,⟨Z2205,(R (R Z7801 u37 37) u101 101),Z2205,Z2205⟩,Z3462,Z5186⟩,⟨⟨Z1316,(R (R (R Z7180 u37 37) u74 74) u101 101),Z1316,Z1316⟩,(R u48 Z2461 48),Z3760,(R Z5454 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5508,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1414 32),(R Z7254 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R (R Z2649 u50 50) u51 51),Z3828⟩,⟨⟨Z471,(R (R Z5998 u37 37) u101 101),Z471,Z471⟩,⟨(R u96 Z1646 96),(R Z7442 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R (R Z3047 u115 115) u121 121) u124 124),Z4455⟩,⟨⟨Z697,(R (R (R Z6372 u37 37) u82 82) u101 101),Z697,Z697⟩,⟨(R u48 Z2047 48),(R (R (R Z7705 u37 37) u89 89) u101 101),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3323,Z5056⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),(R (R Z6840 u37 37) u101 101),(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,(R u48 Z2248 48),Z3524,Z5264⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5624,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1482,(R Z7282 u74 74),Z1482,Z1482⟩,Z2754,Z3860⟩,⟨⟨Z542,Z6106,Z542,Z542⟩,⟨Z1723,(R Z7481 u118 118),Z1723,Z1723⟩,Z3121,Z4742⟩,⟨⟨(R Z773 u111 111),(R (R (R Z6502 u37 37) u89 89) u101 101),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z2116,(R (R Z7742 u37 37) u101 101),Z2116,Z2116⟩,Z3385,Z5076⟩,⟨⟨(R u21 Z1161 21),(R (R (R Z6951 u37 37) u82 82) u101 101),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R Z2317 u37 37),Z3637,Z5345⟩⟩,⟨⟨⟨Z300,Z5749,Z300,Z300⟩,⟨(R u32 Z1535 32),(R Z7347 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2835 u115 115) u117 117),Z3885⟩,⟨⟨Z588,Z6160,Z588,Z588⟩,⟨Z1828,(R Z7533 u82 82),Z1828,Z1828⟩,Z3182,Z4805⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z6580,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z2158,(R (R Z7773 u37 37) u101 101),Z2158,Z2158⟩,Z3434,Z5140⟩,⟨⟨(R u96 Z1235 96),(R Z7122 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2403 48),Z3704,Z5430⟩⟩,⟨⟨⟨Z356,Z5852,Z356,Z356⟩,⟨(R u96 Z1602 96),(R Z7378 u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2959,Z4159⟩,⟨⟨Z645,(R (R Z6216 u74 74) u118 118),Z645,Z645⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7566 u82 82),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R Z3261 u111 111),Z4910⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R (R Z6628 u37 37) u101 101),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z2211,(R (R Z7805 u37 37) u101 101),Z2211,Z2211⟩,Z3488,Z5202⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R (R Z7194 u37 37) u74 74) u101 101),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u112 Z2482 112),Z3764,(R Z5467 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z5540,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u32 Z1426 32),(R Z7262 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R (R (R Z2679 u100 100) u115 115) u124 124),Z3832⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6008,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1650 96),(R (R Z7453 u37 37) u101 101),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z3054,(R (R Z4579 u100 100) u124 124)⟩,⟨⟨Z735,(R (R Z6384 u82 82) u118 118),Z735,Z735⟩,⟨(R u112 Z2064 112),(R (R (R Z7709 u37 37) u89 89) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3327,Z5062⟩,⟨⟨(R u21 Z1100 21),(R (R Z6856 u37 37) u101 101),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u48 Z2259 48),Z3560,(R Z5269 u100 100)⟩⟩,⟨⟨⟨Z263,Z5662,Z263,Z263⟩,⟨(R u21 Z1486 21),(R (R Z7299 u37 37) u101 101),(R u21 Z1486 21),(R u21 Z1486 21)⟩,Z2787,Z3864⟩,⟨⟨Z551,(R Z6118 u83 83),Z551,Z551⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R Z7495 u82 82) u83 83),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,Z3134,Z4757⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6516 u89 89) u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z7746 u37 37) u101 101),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3395,Z5093⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z7010 u37 37) u101 101),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,(R (R (R Z2342 u101 101) u110 110) u111 111),Z3644,(R Z5374 u100 100)⟩⟩,⟨⟨⟨Z320,(R Z5767 u100 100),Z320,Z320⟩,⟨(R u96 Z1559 96),Z7363,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2841,Z3987⟩,⟨⟨(R Z613 u74 74),Z6168,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1843,(R Z7538 u82 82),Z1843,Z1843⟩,(R (R Z3208 u110 110) u118 118),(R Z4810 u124 124)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6604 u37 37) u101 101),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2176,Z7784,Z2176,Z2176⟩,Z3446,(R Z5145 u124 124)⟩,⟨⟨(R u96 Z1244 96),(R (R Z7137 u37 37) u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2407 48),Z3712,Z5434⟩⟩,⟨⟨⟨Z379,Z5868,Z379,Z379⟩,⟨(R u96 Z1606 96),(R Z7390 u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u114 Z2989 114),Z4211⟩,⟨⟨Z665,(R Z6226 u74 74),Z665,Z665⟩,⟨Z2009,(R (R (R Z7597 u37 37) u83 83) u101 101),Z2009,Z2009⟩,(R u48 (R u32 Z3280 32) 48),Z4926⟩,⟨⟨(R u21 Z1045 21),Z6664,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z2219,(R (R (R Z7809 u37 37) u101 101) u118 118),Z2219,Z2219⟩,Z3495,Z5213⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R (R Z7205 u74 74) u82 82),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,(R u112 (R (R Z2487 u110 110) u111 111) 112),Z3771,Z5473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5486,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1376,(R (R Z7239 u74 74) u89 89),Z1376,Z1376⟩,(R u114 (R u113 Z2556 113) 114),Z3799⟩,⟨⟨Z403,Z5958,Z403,Z403⟩,⟨(R u32 Z1629 32),(R (R Z7406 u82 82) u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z3006,(R Z4303 u124 124)⟩,⟨⟨Z676,Z6311,Z676,Z676⟩,⟨(R (R Z2027 u101 101) u111 111),(R (R (R Z7609 u37 37) u83 83) u101 101),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,(R u112 (R u96 Z3310 96) 112),Z4946⟩,⟨⟨(R u21 Z1056 21),(R Z6720 u89 89),(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z2235,(R (R Z7817 u37 37) u101 101),Z2235,Z2235⟩,Z3503,(R Z5225 u100 100)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5586,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1456 96),(R (R (R Z7270 u37 37) u74 74) u101 101),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u49 (R u21 Z2699 21) 49),Z3849⟩,⟨⟨Z522,(R Z6048 u82 82),Z522,Z522⟩,⟨(R u96 Z1655 96),(R (R (R Z7463 u37 37) u101 101) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z3075,Z4687⟩,⟨⟨Z740,(R Z6426 u83 83),Z740,Z740⟩,⟨Z2083,(R (R Z7718 u89 89) u118 118),Z2083,Z2083⟩,Z3337,Z5067⟩,⟨⟨Z1113,(R (R Z6862 u37 37) u101 101),Z1113,Z1113⟩,(R u112 Z2281 112),Z3616,(R Z5304 u124 124)⟩⟩,⟨⟨⟨Z281,Z5707,Z281,Z281⟩,⟨Z1519,(R Z7311 u82 82),Z1519,Z1519⟩,Z2807,Z3874⟩,⟨⟨(R Z564 u67 67),Z6146,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R (R Z7517 u82 82) u89 89) u118 118),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R (R Z3157 u117 117) u121 121),(R Z4774 u100 100)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6538 u37 37) u101 101),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2142,(R Z7760 u118 118),Z2142,Z2142⟩,Z3418,Z5107⟩,⟨⟨(R u32 Z1210 32),(R (R Z7042 u74 74) u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2350 48),Z3660,Z5413⟩⟩,⟨⟨⟨Z336,Z5794,Z336,Z336⟩,⟨(R u32 Z1575 32),(R (R Z7371 u37 37) u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z2887 u118 118),Z4059⟩,⟨⟨Z622,(R Z6193 u74 74),Z622,Z622⟩,⟨Z1943,(R (R (R Z7543 u37 37) u82 82) u101 101),Z1943,Z1943⟩,Z3232,Z4854⟩,⟨⟨Z993,(R (R Z6614 u37 37) u101 101),Z993,Z993⟩,⟨Z2198,(R (R (R Z7798 u37 37) u101 101) u118 118),Z2198,Z2198⟩,Z3456,Z5183⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7150 u37 37) u101 101),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2456 48),Z3756,Z5439⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z5503 u124 124),Z159,Z159⟩,⟨(R Z1409 u89 89),(R (R (R Z7249 u37 37) u74 74) u101 101),(R Z1409 u89 89),(R Z1409 u89 89)⟩,Z2646,Z3821⟩,⟨⟨(R u65 Z447 65),(R Z5978 u83 83),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1642 32),(R Z7438 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z3025 u51 51) u57 57),(R Z4359 u124 124)⟩,⟨⟨Z692,(R (R Z6358 u82 82) u89 89),Z692,Z692⟩,⟨(R u48 Z2035 48),(R (R (R Z7689 u37 37) u89 89) u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3320,Z4961⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R (R Z6785 u37 37) u101 101),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,(R Z2240 u111 111),Z3519,Z5260⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5597,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1476,(R Z7275 u74 74),Z1476,Z1476⟩,Z2748,Z3857⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6084 u118 118),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7468,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3108,(R Z4723 u124 124)⟩,⟨⟨Z749,(R Z6446 u83 83),Z749,Z749⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z7736 u118 118),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3357,Z5071⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R (R (R Z6909 u37 37) u74 74) u101 101),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,Z2308,Z3620,Z5312⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z5744 u124 124),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1523 32),(R Z7316 u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2823,Z3881⟩,⟨⟨Z569,Z6154,Z569,Z569⟩,⟨Z1821,(R Z7528 u82 82),Z1821,Z1821⟩,Z3175,Z4800⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6571 u37 37) u101 101),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2151,(R (R Z7770 u37 37) u101 101),Z2151,Z2151⟩,Z3428,Z5127⟩,⟨⟨(R u32 Z1221 32),(R (R Z7074 u37 37) u101 101),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2363 48),Z3680,Z5422⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5833,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1580 32),(R (R Z7375 u37 37) u101 101),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z2892 u118 118),Z4135⟩,⟨⟨Z634,(R Z6210 u74 74),Z634,Z634⟩,⟨(R (R Z1972 u101 101) u110 110),(R Z7548 u82 82),(R (R Z1972 u101 101) u110 110),(R (R Z1972 u101 101) u110 110)⟩,Z3236,Z4903⟩,⟨⟨Z1008,(R (R Z6622 u37 37) u101 101),Z1008,Z1008⟩,⟨Z2206,(R (R Z7802 u37 37) u101 101),Z2206,Z2206⟩,Z3463,Z5189⟩,⟨⟨Z1317,(R Z7182 u74 74),Z1317,Z1317⟩,(R u48 Z2463 48),Z3761,Z5456⟩⟩⟩,⟨⟨⟨⟨Z184,Z5524,Z184,Z184⟩,⟨(R u32 Z1420 32),(R Z7255 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R (R Z2650 u50 50) u51 51),Z3829⟩,⟨⟨Z472,Z6002,Z472,Z472⟩,⟨(R u96 Z1647 96),Z7444,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R (R Z3049 u115 115) u121 121) u124 124),(R Z4459 u124 124)⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z6374 u82 82),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u48 Z2048 48),(R (R (R Z7706 u37 37) u89 89) u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3324,Z5058⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R Z6843 u118 118),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,(R u48 Z2249 48),Z3553,(R Z5265 u124 124)⟩⟩,⟨⟨⟨Z247,Z5649,Z247,Z247⟩,⟨(R u21 Z1483 21),(R (R Z7284 u74 74) u118 118),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R Z2756 u50 50),Z3861⟩,⟨⟨Z545,Z6110,Z545,Z545⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R Z7492 u82 82) u83 83),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,(R Z3126 u57 57),Z4746⟩,⟨⟨(R Z774 u111 111),(R (R (R Z6503 u37 37) u89 89) u101 101),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z2122,(R (R (R Z7743 u37 37) u101 101) u118 118),Z2122,Z2122⟩,Z3392,Z5083⟩,⟨⟨(R u21 Z1164 21),(R (R Z6993 u37 37) u101 101),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2318,Z3639,Z5357⟩⟩,⟨⟨⟨Z308,Z5752,Z308,Z308⟩,⟨(R u96 Z1549 96),(R (R Z7348 u89 89) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R (R Z2836 u115 115) u117 117),Z3886⟩,⟨⟨Z590,Z6162,Z590,Z590⟩,⟨Z1834,(R Z7535 u82 82),Z1834,Z1834⟩,Z3184,Z4807⟩,⟨⟨Z941,Z6586,Z941,Z941⟩,⟨Z2162,(R (R Z7774 u37 37) u101 101),Z2162,Z2162⟩,Z3436,Z5141⟩,⟨⟨(R u96 Z1236 96),(R Z7125 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2404 48),Z3706,Z5431⟩⟩,⟨⟨⟨Z375,Z5859,Z375,Z375⟩,⟨(R u96 Z1603 96),Z7380,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2962,Z4167⟩,⟨⟨Z650,(R Z6218 u74 74),Z650,Z650⟩,⟨Z1977,(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),Z1977,Z1977⟩,(R Z3262 u111 111),Z4912⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z6642,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z2214,(R (R Z7806 u37 37) u101 101),Z2214,Z2214⟩,Z3489,Z5208⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z7196 u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u112 Z2483 112),Z3765,(R Z5468 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z5541,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u32 Z1431 32),(R (R (R Z7265 u37 37) u74 74) u101 101),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u49 Z2682 49),Z3842⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6020,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1651 96),Z7454,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z3055,(R Z4583 u100 100)⟩,⟨⟨Z736,(R Z6392 u82 82),Z736,Z736⟩,⟨(R u112 Z2065 112),(R Z7712 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3328,(R Z5063 u100 100)⟩,⟨⟨(R u21 Z1101 21),(R (R Z6857 u37 37) u101 101),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u48 Z2260 48),Z3561,(R Z5272 u100 100)⟩⟩,⟨⟨⟨Z267,(R Z5671 u100 100),Z267,Z267⟩,⟨(R (R Z1513 u85 85) u89 89),Z7301,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2789,Z3866⟩,⟨⟨Z557,(R Z6126 u89 89),Z557,Z557⟩,⟨Z1765,(R (R Z7497 u82 82) u83 83),Z1765,Z1765⟩,(R (R Z3152 u117 117) u121 121),Z4760⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6522 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7747 u37 37) u101 101),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3397,Z5097⟩,⟨⟨(R Z1198 u85 85),(R (R (R Z7011 u37 37) u101 101) u118 118),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R (R (R Z2343 u101 101) u110 110) u111 111),Z3651,(R Z5378 u100 100)⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z5784 u100 100),(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1560 96),Z7364,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2864,(R Z4011 u100 100)⟩,⟨⟨(R Z614 u74 74),(R Z6172 u74 74),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1844,(R (R (R Z7539 u37 37) u82 82) u101 101),Z1844,Z1844⟩,(R (R Z3210 u110 110) u118 118),Z4814⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6606 u37 37) u101 101),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z2184 u74 74) u110 110),Z7791,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,Z3451,Z5146⟩,⟨⟨(R u96 Z1247 96),(R (R Z7145 u37 37) u101 101),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2408 48),Z3716,Z5435⟩⟩,⟨⟨⟨Z380,(R Z5869 u124 124),Z380,Z380⟩,⟨(R u96 Z1607 96),Z7395,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u114 Z2990 114),Z4247⟩,⟨⟨Z666,(R Z6240 u82 82),Z666,Z666⟩,⟨Z2010,(R (R (R Z7605 u37 37) u83 83) u101 101),Z2010,Z2010⟩,(R u48 (R u32 Z3283 32) 48),Z4932⟩,⟨⟨(R u21 Z1046 21),Z6670,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z2223,(R (R (R Z7810 u37 37) u101 101) u118 118),Z2223,Z2223⟩,Z3496,Z5214⟩,⟨⟨Z1360,(R (R Z7206 u74 74) u82 82),Z1360,Z1360⟩,(R u49 Z2500 49),Z3773,Z5477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5487,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1380,(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),Z1380,Z1380⟩,(R (R u114 (R Z2574 u82 82) 114) u118 118),Z3800⟩,⟨⟨Z404,(R Z5963 u74 74),Z404,Z404⟩,⟨(R u32 Z1631 32),(R Z7407 u82 82),(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z3009,Z4307⟩,⟨⟨Z678,(R (R Z6318 u37 37) u101 101),Z678,Z678⟩,⟨(R Z2028 u111 111),(R (R (R Z7610 u37 37) u83 83) u101 101),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3317,Z4953⟩,⟨⟨(R u21 Z1057 21),(R Z6754 u74 74),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z2236 u111 111),(R Z7824 u118 118),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3505,Z5230⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z5588 u100 100),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1466,(R (R (R Z7271 u37 37) u74 74) u101 101),Z1466,Z1466⟩,Z2742,Z3850⟩,⟨⟨Z531,Z6063,Z531,Z531⟩,⟨(R u96 Z1656 96),(R (R Z7465 u37 37) u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z3077,Z4703⟩,⟨⟨Z742,(R (R Z6432 u83 83) u118 118),Z742,Z742⟩,⟨Z2084,(R Z7720 u89 89),Z2084,Z2084⟩,Z3339,Z5068⟩,⟨⟨Z1114,Z6871,Z1114,Z1114⟩,(R (R Z2292 u100 100) u124 124),Z3617,Z5305⟩⟩,⟨⟨⟨Z282,(R Z5712 u100 100),Z282,Z282⟩,⟨(R u32 Z1520 32),(R (R (R Z7312 u37 37) u82 82) u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R Z2810 u51 51),Z3875⟩,⟨⟨Z565,Z6148,Z565,Z565⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),(R Z7522 u82 82),(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩,Z3158,Z4775⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6540 u37 37) u101 101),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2144,(R Z7761 u118 118),Z2144,Z2144⟩,Z3420,Z5110⟩,⟨⟨(R u32 Z1212 32),(R (R (R Z7045 u37 37) u74 74) u101 101),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2351 48),Z3674,Z5414⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5813,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1576 32),(R (R (R Z7372 u37 37) u101 101) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R Z2888 u118 118),(R Z4111 u124 124)⟩,⟨⟨Z627,(R Z6195 u74 74),Z627,Z627⟩,⟨(R Z1946 u37 37),(R (R (R Z7544 u37 37) u82 82) u101 101),(R Z1946 u37 37),(R Z1946 u37 37)⟩,Z3233,(R Z4860 u100 100)⟩,⟨⟨Z999,(R (R Z6616 u37 37) u101 101),Z999,Z999⟩,⟨Z2203,(R (R Z7799 u37 37) u101 101),Z2203,Z2203⟩,Z3458,(R Z5184 u124 124)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7174 u74 74) u82 82),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2458 48),Z3758,(R Z5440 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z160,Z5504,Z160,Z160⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z7251 u74 74),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,Z2647,Z3823⟩,⟨⟨(R u65 Z450 65),(R Z5986 u89 89),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1643 96),(R (R Z7439 u89 89) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z3044,Z4363⟩,⟨⟨Z694,(R Z6366 u82 82),Z694,Z694⟩,⟨(R u48 Z2039 48),(R (R (R Z7697 u37 37) u89 89) u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3321,Z5007⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),(R Z6833 u89 89),(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,Z2242,Z3521,Z5262⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5610 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u21 Z1477 21),(R (R Z7278 u74 74) u118 118),(R u21 Z1477 21),(R u21 Z1477 21)⟩,Z2749,Z3858⟩,⟨⟨Z539,(R Z6102 u74 74),Z539,Z539⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7469 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3109,Z4733⟩,⟨⟨Z761,(R Z6498 u89 89),Z761,Z761⟩,⟨Z2110,Z7738,Z2110,Z2110⟩,Z3372,Z5072⟩,⟨⟨Z1148,(R (R Z6924 u37 37) u101 101),Z1148,Z1148⟩,Z2311,Z3632,Z5314⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5745,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1533 32),(R Z7317 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2833,Z3883⟩,⟨⟨Z573,Z6156,Z573,Z573⟩,⟨Z1822,(R (R (R Z7531 u37 37) u82 82) u101 101),Z1822,Z1822⟩,Z3176,Z4802⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6572 u37 37) u101 101),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2155,(R (R (R Z7771 u37 37) u101 101) u118 118),Z2155,Z2155⟩,Z3430,Z5137⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z7087 u37 37) u82 82) u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2364 48),Z3697,Z5423⟩⟩,⟨⟨⟨Z353,Z5837,Z353,Z353⟩,⟨(R u32 Z1581 32),(R (R Z7376 u37 37) u101 101),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2946,Z4147⟩,⟨⟨(R Z640 u9 9),(R Z6212 u74 74),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R (R (R Z1974 u101 101) u110 110) u118 118),(R Z7549 u82 82),(R (R (R Z1974 u101 101) u110 110) u118 118),(R (R (R Z1974 u101 101) u110 110) u118 118)⟩,Z3248,Z4904⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R (R Z6624 u37 37) u101 101),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z2207,(R (R (R Z7803 u37 37) u101 101) u118 118),Z2207,Z2207⟩,Z3464,Z5192⟩,⟨⟨Z1327,(R (R Z7183 u74 74) u118 118),Z1327,Z1327⟩,(R u48 Z2471 48),Z3762,Z5459⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5536,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1424 32),(R (R (R Z7257 u37 37) u74 74) u101 101),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R (R Z2651 u50 50) u51 51),Z3830⟩,⟨⟨Z475,Z6004,Z475,Z475⟩,⟨(R u96 Z1648 96),(R (R Z7445 u37 37) u101 101),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z3050 u115 115) u124 124),Z4463⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z6378 u82 82),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u48 Z2050 48),(R (R (R (R Z7707 u37 37) u89 89) u101 101) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3325,Z5059⟩,⟨⟨Z1095,Z6845,Z1095,Z1095⟩,(R u48 Z2253 48),Z3555,Z5266⟩⟩,⟨⟨⟨Z261,Z5652,Z261,Z261⟩,⟨(R u21 Z1484 21),(R Z7293 u82 82),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R Z2757 u50 50),Z3862⟩,⟨⟨Z548,Z6112,Z548,Z548⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R Z3130 u57 57),Z4751⟩,⟨⟨(R Z775 u111 111),(R (R (R Z6504 u37 37) u89 89) u101 101),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7744 u37 37) u101 101),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3393,Z5089⟩,⟨⟨Z1167,(R (R Z7001 u37 37) u101 101),Z1167,Z1167⟩,(R Z2319 u37 37),Z3641,(R Z5360 u124 124)⟩⟩,⟨⟨⟨Z309,(R Z5764 u100 100),Z309,Z309⟩,⟨(R u96 Z1556 96),(R (R Z7354 u37 37) u101 101),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z2838 u115 115),Z3975⟩,⟨⟨Z591,Z6164,Z591,Z591⟩,⟨Z1840,(R Z7536 u82 82),Z1840,Z1840⟩,Z3191,Z4808⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6590,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2164,(R (R Z7775 u37 37) u101 101),Z2164,Z2164⟩,Z3437,Z5143⟩,⟨⟨(R u96 Z1238 96),(R Z7126 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2405 48),Z3708,Z5432⟩⟩,⟨⟨⟨Z377,Z5862,Z377,Z377⟩,⟨(R u96 Z1604 96),Z7385,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z2970 u50 50) u57 57),Z4183⟩,⟨⟨Z651,(R Z6222 u74 74),Z651,Z651⟩,⟨Z1996,(R (R (R Z7589 u37 37) u83 83) u101 101),Z1996,Z1996⟩,Z3264,Z4916⟩,⟨⟨(R Z1040 u83 83),Z6646,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z2217,(R (R Z7807 u37 37) u101 101),Z2217,Z2217⟩,Z3491,Z5209⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z7197 u74 74) u118 118),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,(R u112 Z2484 112),Z3767,(R Z5469 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R Z192 u67 67) u100 100),(R Z5543 u100 100),(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R u32 Z1432 32),(R (R (R Z7266 u37 37) u74 74) u101 101),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u49 Z2686 49),Z3845⟩,⟨⟨Z512,Z6026,Z512,Z512⟩,⟨(R u96 Z1652 96),Z7455,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3056,Z4615⟩,⟨⟨Z737,(R Z6414 u83 83),Z737,Z737⟩,⟨(R u112 Z2070 112),(R (R Z7713 u89 89) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3331,Z5064⟩,⟨⟨(R u21 Z1102 21),(R (R (R Z6858 u37 37) u101 101) u118 118),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u48 Z2261 48),Z3613,Z5277⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5701,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7302 u118 118),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2795,Z3868⟩,⟨⟨(R Z559 u67 67),Z6134,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1770,(R (R Z7498 u82 82) u83 83),Z1770,Z1770⟩,(R (R Z3153 u117 117) u121 121),Z4763⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6524 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7749 u118 118),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3399,Z5100⟩,⟨⟨(R Z1199 u83 83),(R (R Z7013 u37 37) u101 101),(R Z1199 u83 83),(R Z1199 u83 83)⟩,(R (R Z2344 u110 110) u111 111),Z3654,(R Z5381 u100 100)⟩⟩,⟨⟨⟨(R Z326 u3 3),(R Z5785 u100 100),(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1561 96),(R Z7365 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2865,Z4035⟩,⟨⟨(R Z617 u74 74),(R (R Z6180 u74 74) u82 82),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1924,(R (R (R Z7540 u37 37) u82 82) u101 101),Z1924,Z1924⟩,Z3211,(R Z4816 u100 100)⟩,⟨⟨Z989,(R (R Z6608 u37 37) u101 101),Z989,Z989⟩,⟨(R (R Z2185 u74 74) u110 110),Z7794,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3452,Z5147⟩,⟨⟨Z1255,(R (R Z7146 u37 37) u101 101),Z1255,Z1255⟩,(R u48 Z2409 48),Z3719,Z5436⟩⟩,⟨⟨⟨Z386,(R Z5870 u124 124),Z386,Z386⟩,⟨(R u96 Z1608 96),(R Z7402 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z2995 u121 121) u124 124),Z4263⟩,⟨⟨Z667,(R (R Z6262 u37 37) u101 101),Z667,Z667⟩,⟨Z2022,(R (R (R Z7606 u37 37) u83 83) u101 101),Z2022,Z2022⟩,(R u48 (R u32 Z3284 32) 48),Z4939⟩,⟨⟨(R u21 Z1050 21),(R Z6686 u118 118),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z2229,(R (R (R Z7811 u37 37) u101 101) u118 118),Z2229,Z2229⟩,Z3498,Z5217⟩,⟨⟨Z1363,(R (R (R (R Z7207 u37 37) u74 74) u82 82) u101 101),Z1363,Z1363⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3774,Z5480⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17913 ok17913)
