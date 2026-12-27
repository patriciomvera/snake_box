import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s33758 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 9298122885732774887482) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 945864782794866700) (lf 15638012103) (lf 15638012103)) (node (lf 15638241477) (lf 945864784405479460) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980976582788) (lf 9372026936926361485336) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1089973376620331187) (lf 801729253753634828) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5436448785) (lf 1125993374861443114) (lf 5436448785) (lf 5436448785)) (node (lf 1153054011328954544) (lf 137450362978346) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 712735) (lf 9371720695450234617886) (lf 712735) (lf 712735)) (node (lf 67624193450011) (lf 1157560354500165658) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804250415303) (lf 9076536755975767752724) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360920) (lf 1098993771087822930) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270353) (lf 8855274919476792344620) (lf 270353) (lf 270353)) (node (lf 17114325167) (lf 1098993768604794962) (lf 17114325167) (lf 17114325167)) (node (lf 6241869853) (lf 7748434236359582302234) (lf 6241869853) (lf 6241869853)) (lf 3547567))) (node (node (node (lf 11342585989) (lf 1144046259834699888) (lf 11342585989) (lf 11342585989)) (node (lf 61027123585067) (lf 9372026963314640552008) (lf 61027123585067) (lf 61027123585067)) (node (lf 129207314800843) (lf 134149814779916) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835899561) (lf 9224317882944665042980) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10035389090458612408332) (lf 9150296715071022415900) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 134702591025331) (lf 93469294051370) (lf 134702591025331) (lf 134702591025331)) (node (lf 6040502355) (lf 1098986070748332100) (lf 6040502355) (lf 6040502355)) (node (lf 68177774944340) (lf 1126008770440151090) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 102815008792731) (lf 8855274911780210950174) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001528610987) (lf 1157552658992398378) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973286937) (lf 7748515297854340235284) (lf 5973286937) (lf 5973286937)) (node (lf 138004481663163) (lf 134153975529546) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 99517413499013) (lf 7600896323561772761134) (lf 99517413499013) (lf 99517413499013)) (node (lf 1515697) (lf 801718808393170956) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 1107994370320023578) (lf 16980353181) (lf 16980353181)) (lf 3490077))) (node (node (node (lf 11476770955) (lf 9371756716550672252944) (lf 11476770955) (lf 11476770955)) (node (lf 3288703017) (lf 9371909876321398472788) (lf 3288703017) (lf 3288703017)) (node (lf 121509793849485) (lf 1107966881724022804) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846250155) (lf 9076599818465178959914) (lf 16846250155) (lf 16846250155))) (node (node (lf 29139004497941) (lf 9371765730346996776988) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 725164212334313492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158293) (lf 14094024786) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618382004) (lf 1107994373138595908) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15944730714125) (lf 9372026940224896368670) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074909) (lf 108864805806148) (lf 4094074909) (lf 4094074909)) (node (lf 67626341195851) (lf 9224281845351552991252) (lf 67626341195851) (lf 67626341195851)) (node (lf 139105067245757) (lf 137455329034356) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10920940896786848227364) (lf 9371783757939645825076) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 5637767237) (lf 6272586616372495335436) (lf 5637767237) (lf 5637767237)) (node (lf 17114587343) (lf 137449289236506) (lf 17114587343) (lf 17114587343)) (lf 3547567))) (node (node (node (lf 112709673787531) (lf 6715326495137909162008) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466419) (lf 9372063002007264231514) (lf 1466419) (lf 1466419)) (node (lf 131406606491851) (lf 945846091231412260) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507191861423) (lf 1107994371393765418) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117108525670533) (lf 8043735265026314502172) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639529) (lf 1125988427461771284) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 1126035156303298678) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805995245751) (lf 9003056050843736145988) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8117414157133615890572) (lf 9298140890235679752232) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228341807) (lf 137452242346106) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356811) (lf 7748371185964799000602) (lf 138003676356811) (lf 138003676356811)) (lf 9445881521099733975230)) (node (node (lf 3892674603) (lf 9372026953419035902006) (lf 3892674603) (lf 3892674603)) (node (lf 113263121064130) (lf 7231925394598193938444) (lf 113263121064130) (lf 113263121064130)) (node (lf 2105565) (lf 7453286336677250744356) (lf 2105565) (lf 2105565)) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 103915460059301) (lf 9298140900131284402234) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638012101) (lf 1126008767890014220) (lf 15638012101) (lf 15638012101)) (node (lf 15369543845) (lf 1098987171736354852) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124972175) (lf 6346391615862070296604) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482805) (lf 1157552656979132428) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 945853787812806706) (lf 14027448525) (lf 14027448525)) (node (lf 16443662515) (lf 7453367409167124955186) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028833030774804) (lf 6862999530218191224862) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 67623924883483) (lf 909817295487451172) (lf 67623924883483) (lf 67623924883483)) (node (lf 9076798002144061571270) (lf 891806194640175124) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 15973531758) (lf 2056315) (lf 2056315))) (node (node (lf 1319057) (lf 9371846803936382615596) (lf 1319057) (lf 1319057)) (node (lf 1056831) (lf 1157560359734657128) (lf 1056831) (lf 1056831)) (node (lf 8389369933) (lf 891820488694202394) (lf 8389369933) (lf 8389369933)) (lf 3440913))) (node (node (node (lf 13490266245) (lf 7526956208386795044880) (lf 13490266245) (lf 13490266245)) (node (lf 16040468655) (lf 9371927886321861476428) (lf 16040468655) (lf 16040468655)) (node (lf 8634058123378647646346) (lf 9224479999337111142412) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132506789159081) (lf 135250937036836) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114910844559503) (lf 9371702679952213475356) (lf 114910844559503) (lf 114910844559503)) (node (lf 99517816152213) (lf 13288874126) (lf 99517816152213) (lf 99517816152213)) (node (lf 133605361377491) (lf 127556637540456) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576181) (lf 115460666966066) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 102814874558603) (lf 8043681222930297585694) (lf 102814874558603) (lf 102814874558603)) (node (lf 138001260109979) (lf 1098971778372239402) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885015) (lf 9224254823753788719124) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034554964132026) (lf 9224444004624952574026) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1026919682631073957) (lf 9371783754641110941742) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105521) (lf 945833996469288972) (lf 2105521) (lf 2105521)) (node (lf 6376087583) (lf 9076707896060143026202) (lf 6376087583) (lf 6376087583)) (lf 3457321))) (node (node (node (lf 13624270987) (lf 8043618164838932889616) (lf 13624270987) (lf 13624270987)) (node (lf 7583703081) (lf 9372062998708729348180) (lf 7583703081) (lf 7583703081)) (node (lf 8117504253868195217548) (lf 801725405597155354) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574799) (lf 7748515309948968140842) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46182978224149) (lf 7896044218846057807900) (lf 46182978224149) (lf 46182978224149)) (node (lf 12416639155) (lf 1157518572655034388) (lf 12416639155) (lf 12416639155)) (node (lf 102762974726248130400518164) (lf 1071984264193359976) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 111063828348996) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736280084) (lf 9371729708147047514152) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107381) (lf 13154656324) (lf 12685107381) (lf 12685107381)) (node (lf 50033349713947) (lf 134150351650836) (lf 50033349713947) (lf 50033349713947)) (lf 1153060609204125884)) (node (node (lf 15637749925) (lf 9371909858729212428340) (lf 15637749925) (lf 15637749925)) (node (lf 125908377215173) (lf 84671790792716) (lf 125908377215173) (lf 125908377215173)) (node (lf 778321) (lf 6567806592340562624548) (lf 778321) (lf 778321)) (lf 3490125))) (node (node (node (lf 95117487743109) (lf 7527046284777389129752) (lf 95117487743109) (lf 95117487743109)) (node (lf 3892756531) (lf 9372081028500401651824) (lf 3892756531) (lf 3892756531)) (node (lf 122609439662223) (lf 1107975677817045028) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144046262788374734) (lf 9002920928561263624234) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 7822122132367603810436) (lf 8855419025868775440412) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639129) (lf 801729254693158938) (lf 12416639129) (lf 12416639129)) (node (lf 8117540287063797563540) (lf 84672327663636) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1117028513516011702) (lf 137452107808836) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 6375858207) (lf 9372062974519473537064) (lf 6375858207) (lf 6375858207)) (node (lf 8523341879) (lf 1157552661139882058) (lf 8523341879) (lf 8523341879)) (node (lf 120410684874907) (lf 9002749782979330211866) (lf 120410684874907) (lf 120410684874907)) (lf 1056895)) (node (node (lf 129204361732267) (lf 9298059835337991585850) (lf 129204361732267) (lf 129204361732267)) (node (lf 57730333745221) (lf 9076599801972504543244) (lf 57730333745221) (lf 57730333745221)) (node (lf 1777825) (lf 9076599815166644076580) (lf 1777825) (lf 1777825)) (lf 3506545)))) (node (node (node (node (lf 1351813) (lf 981891931620196380) (lf 1351813) (lf 1351813)) (node (lf 103915460010125) (lf 9372026955618059157562) (lf 103915460010125) (lf 103915460010125)) (node (lf 49483258363979) (lf 9076707888363561631756) (lf 49483258363979) (lf 49483258363979)) (node (lf 66528037642281) (lf 111061680865316) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 783713206245908618) (lf 6862900449926877265948) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64324987412517) (lf 1157559254048997388) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 1098976175143682098) (lf 14027432137) (lf 14027432137)) (node (lf 16846315731) (lf 9076680887656518287410) (lf 16846315731) (lf 16846315731))) (node (node (lf 1269787) (lf 8043600158137004769310) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 1125990077601628196) (lf 138001394393267) (lf 138001394393267)) (node (lf 1108007568621101254) (lf 9002776801278559600660) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69827243499579) (lf 1108016363505369198) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 3489988645) (lf 9371873825534146887724) (lf 3489988645) (lf 3489988645)) (node (lf 1564857) (lf 17248977012) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 107762474844186) (lf 14832853197) (lf 14832853197)) (lf 3408153))) (node (node (node (lf 13490266265) (lf 9371648630159615164432) (lf 13490266265) (lf 13490266265)) (node (lf 16040452267) (lf 9298276018015710412876) (lf 16040452267) (lf 16040452267)) (node (lf 42336231399437) (lf 801722107062272020) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992018976014504) (lf 9224480012531250675748) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10403094675) (lf 8043564128240474112028) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 1319054) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 135253218934902) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641205941) (lf 135251876560946) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 120409073868947) (lf 8043735266125826129950) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150620029082) (lf 882803394304573490) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368537) (lf 1071965572898340884) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084829) (lf 135254024044626) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12282355881) (lf 9372026949020989390894) (lf 12282355881) (lf 12282355881)) (node (lf 1630403) (lf 1107963583054921740) (lf 1630403) (lf 1630403)) (node (lf 8523603999) (lf 9076743924857162055706) (lf 8523603999) (lf 8523603999)) (lf 3391797))) (node (node (node (lf 7453250302387237781643) (lf 9372080975723843518480) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702673) (lf 9298239994716249522262) (lf 11879702673) (lf 11879702673)) (node (lf 61029271330891) (lf 1098962981004148762) (lf 61029271330891) (lf 61029271330891)) (node (lf 69276749652046) (lf 9076680883258471776298) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 117108257235091) (lf 9297996768450533867548) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577388723) (lf 141300532936724) (lf 16577388723) (lf 16577388723)) (node (lf 134705007206611) (lf 16375726196) (lf 134705007206611) (lf 134705007206611)) (node (lf 69277286588502) (lf 9224281871739832057924) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 103914386186389) (lf 9371783751342576058408) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685058221) (lf 1126007669787672644) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439179) (lf 9076897043945958047764) (lf 121510733439179) (lf 121510733439179)) (lf 69827243663455)) (node (node (lf 15637881001) (lf 8043618185729653817398) (lf 15637881001) (lf 15637881001)) (node (lf 125908377182341) (lf 9076536751577721241612) (lf 125908377182341) (lf 125908377182341)) (node (lf 106390194915959185433296928) (lf 7748398213060121411620) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359067))) (node (node (node (lf 95118293049477) (lf 9371765728147973521432) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816485367955) (lf 141302814277665) (lf 102816485367955) (lf 102816485367955)) (node (lf 8191291231262545068174) (lf 108863060820010) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144045712696787118) (lf 115460130095146) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7822230220957885309060) (lf 9372026939125384740892) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622837) (lf 1157536165243994138) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834291348) (lf 6272631656766815633428) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 66528440393833) (lf 9224480030123436720196) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 999887088878043278) (lf 8855220876281263800364) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12819325111) (lf 1098989370558283850) (lf 12819325111) (lf 12819325111)) (node (lf 8191345281055680184474) (lf 7231889373497756303386) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105599)) (node (node (lf 1053944579064430763) (lf 9371864826031473524794) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912455614661) (lf 7748515293456293724172) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925349) (lf 7748515306650433257508) (lf 1925349) (lf 1925349)) (lf 3449251)))) (node (node (node (node (lf 13221601413) (lf 981891933633462330) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580123788) (lf 9371864833728054919240) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120410416455883) (lf 9076743917160580661260) (lf 120410416455883) (lf 120410416455883)) (node (lf 65977744687144) (lf 115459727441956) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 927837191354310794) (lf 7822131141761518780444) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 93091568025198314593337380) (lf 88520619311124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027399313) (lf 909834886398427204) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867093) (lf 13289013298) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50031738740763) (lf 7600896314765679738910) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276715) (lf 882798996258062378) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973401625) (lf 891810592686751764) (lf 5973401625) (lf 5973401625)) (node (lf 140204713140443) (lf 1126035160061395062) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 125905692598437) (lf 9371927868729675431980) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548473) (lf 17249026170) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 945864783734390810) (lf 16980353237) (lf 16980353237)) (lf 3522841))) (node (node (node (lf 109962438312068) (lf 8043492064049366286352) (lf 109962438312068) (lf 109962438312068)) (node (lf 16040452239) (lf 9150666037728258162766) (lf 16040452239) (lf 16040452239)) (node (lf 114912724082885) (lf 1044916486940721172) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846282987) (lf 7748434245155675324458) (lf 16846282987) (lf 16846282987))) (node (node (lf 14161240211) (lf 9371756723147742019612) (lf 14161240211) (lf 14161240211)) (node (lf 6936804533563976614036) (lf 134151224279156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369477) (lf 1071967771518943306) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664330421) (lf 1044943978355294276) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8043618172539944263818) (lf 8855419026968287068190) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094124085) (lf 17248436274) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 111060607123476) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 130857453863016) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1491118) (lf 7822257255745224917044) (lf 1491118) (lf 1491118)) (node (lf 46734412161093) (lf 7748299120674179547148) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 9224416956638909235226) (lf 14967070879) (lf 14967070879)) (lf 3440961))) (node (node (node (lf 42334217707533) (lf 7526974227183351070744) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686381) (lf 9150666044325327929434) (lf 16174686381) (lf 16174686381)) (node (lf 114912858267791) (lf 801730903155294244) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192090831) (lf 1044943976610463786) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 99516339658901) (lf 8043699236229295472668) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639543) (lf 10805739540) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319253) (lf 1108016359747272814) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204444672215) (lf 9002956971651933814852) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 121506572181645) (lf 9298077839840896450600) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091053) (lf 2105542) (lf 16980091053) (lf 16980091053)) (node (lf 121510733373595) (lf 6567779565245240213530) (lf 121510733373595) (lf 121510733373595)) (lf 115457138711704186097745982)) (node (node (lf 32438747504683) (lf 9371873831031705026614) (lf 32438747504683) (lf 32438747504683)) (node (lf 8412670170696942895236) (lf 891806194103304204) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2105567) (lf 9076563786369625047076) (lf 2105567) (lf 2105567)) (lf 3473761))) (node (node (node (lf 7526974222789667537028) (lf 8043699234030272217112) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 133603213631667) (lf 88520216641548) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465225) (lf 11409670186) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991730552880) (lf 9224317886243199926314) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 450585) (lf 8043537107742221467678) (lf 450585) (lf 450585)) (node (lf 1531963) (lf 10805788698) (lf 1531963) (lf 1531963)) (node (lf 7986667603) (lf 7453223277486374420500) (lf 7986667603) (lf 7986667603)) (node (lf 136905775554793) (lf 1098989373041311818) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1318945) (lf 9371765739143089799212) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 14093533217) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956382669815962) (lf 9002776804577094483994) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3416479)) (node (node (lf 1417261) (lf 8043735281518988918842) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 9002893890470824935436) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925315) (lf 9002893903664964468772) (lf 1925315) (lf 1925315)) (lf 3375485))))) (node (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 11068316686594672508940) (lf 9371909862027747311674) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 128107132035269) (lf 13288701964) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 1044943976207810596) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387275) (lf 9372062965723380514840) (lf 96216999387275) (lf 96216999387275)) (node (lf 1089971177462849682) (lf 882794047046451212) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7583965257) (lf 882803393029505074) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 9076897056040585953322) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921759) (lf 6862972508620426952734) (lf 5838921759) (lf 5838921759)) (node (lf 32439015923739) (lf 1125988427864424474) (lf 32439015923739) (lf 32439015923739)) (node (lf 122609976631495) (lf 9224110708565712601108) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302812229816) (lf 1126015368852095058) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319071) (lf 9150422824656682041388) (lf 1319071) (lf 1319071)) (node (lf 17114325151) (lf 1126015366369067090) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 97866870046746) (lf 6241820749) (lf 6241820749)) (lf 3383707))) (node (node (node (lf 13490069637) (lf 1144052856904466556) (lf 13490069637) (lf 13490069637)) (node (lf 1360147564766560303) (lf 9372062992111659581512) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 8634058124478226456770) (lf 135249326424076) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 128108474212521) (lf 127554355527716) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9731956877) (lf 9297870667660967264284) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995749) (lf 97867340562482) (lf 103915996995749) (lf 103915996995749)) (node (lf 120410953392339) (lf 1126007668512604228) (lf 120410953392339) (lf 120410953392339)) (node (lf 65978550091828) (lf 111062620389426) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 120407194837147) (lf 9150422816960100646942) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001528610971) (lf 11409825834) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901657) (lf 8560172037099036901396) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034555501134042) (lf 135253487173706) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 125906229502117) (lf 8043618181331607306286) (lf 125906229502117) (lf 125906229502117)) (node (lf 1515681) (lf 882783601685987340) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 1126008768829538330) (lf 6376087639) (lf 6376087639)) (lf 3359007))) (node (node (node (lf 13624254603) (lf 9371765723749927010320) (lf 13624254603) (lf 13624254603)) (node (lf 3288702993) (lf 9371927890719907987540) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 1125981280233537556) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 9224173771055123808298) (lf 15772246187) (lf 15772246187))) (node (node (lf 46731190542357) (lf 7527109337371195686940) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 1157509776561881108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 1071972169565454418) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150688575524852891828) (lf 1126008771648110660) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 33537051025429) (lf 9372062969021915398174) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107765) (lf 909834887673495620) (lf 8389107765) (lf 8389107765)) (node (lf 52232909840411) (lf 115458653700116) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067049149) (lf 137455463252086) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11879653541) (lf 9371864822732938641460) (lf 11879653541) (lf 11879653541)) (node (lf 117111747322053) (lf 6567734521552385032204) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 9076897047244492931098) (lf 14966972575) (lf 14966972575)) (lf 3424585))) (node (node (node (lf 95118293049483) (lf 6862900447727854010392) (lf 95118293049483) (lf 95118293049483)) (node (lf 32439284441139) (lf 9372081016405773746266) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439694991) (lf 11007016996) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773485263) (lf 1126008769903280170) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117110136348821) (lf 9371900838335818137628) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639513) (lf 1157515274522755098) (lf 8120639513) (lf 8120639513)) (node (lf 121510330671253) (lf 6272586620770541846548) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310192311) (lf 9076843027138708570180) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302559) (lf 9371927866530652176424) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 945866983227408458) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 8560027925209495666714) (lf 122610245001371) (lf 122610245001371)) (lf 9445881521099197104318)) (node (node (lf 3892690987) (lf 9372062982216054931510) (lf 3892690987) (lf 3892690987)) (node (lf 117661167575234) (lf 891810592149880844) (lf 117661167575234) (lf 117661167575234)) (node (lf 1810593) (lf 7748434241857140441124) (lf 1810593) (lf 1810593)) (lf 3441009)))) (node (node (node (node (lf 106662426919044) (lf 3506559) (lf 106662426919044) (lf 106662426919044)) (node (lf 95119232770189) (lf 9371927876426256826426) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638077641) (lf 7748542315054057996300) (lf 15638077641) (lf 15638077641)) (node (lf 1099005867796758692) (lf 1107994370991112228) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 113811198713999) (lf 6420178592157042720796) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339638579237) (lf 10805673996) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448521) (lf 1044932979615137842) (lf 14027448521) (lf 14027448521)) (node (lf 16846348531) (lf 8560172053591711318066) (lf 16846348531) (lf 16846348531))) (node (node (lf 12416393365) (lf 8043591150937750011934) (lf 12416393365) (lf 12416393365)) (node (lf 94905178115550791936065562) (lf 1157552658589745188) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 999917878962176198) (lf 7453250299084138692628) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69827377979483) (lf 16376184948) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1351717) (lf 8855355984270085161004) (lf 1351717) (lf 1351717)) (node (lf 466993) (lf 1157562558757945448) (lf 466993) (lf 466993)) (node (lf 6241755165) (lf 7453367395972985421850) (lf 6241755165) (lf 6241755165)) (lf 3457297))) (node (node (node (lf 11342651537) (lf 5829873768000938803216) (lf 11342651537) (lf 11342651537)) (node (lf 131403519221903) (lf 9150666036628746534988) (lf 131403519221903) (lf 131403519221903)) (node (lf 8634058124478159274122) (lf 693635716005183508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835670185) (lf 137449960325156) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14026940557) (lf 8043555121041219354652) (lf 14026940557) (lf 14026940557)) (node (lf 134702322573477) (lf 111061480095818) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410953375891) (lf 1622158) (lf 120410953375891) (lf 120410953375891)) (node (lf 134706483601589) (lf 127555295051826) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 120409073885339) (lf 8043699237328807100446) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001260044443) (lf 1107978977626996778) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564384921) (lf 909835986312708116) (lf 14564384921) (lf 14564384921)) (node (lf 9298289549712696230074) (lf 9224480033421971603530) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1026915284316102788) (lf 9150512897748741242926) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 2105505) (lf 9530605580) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 8560235090792355086362) (lf 8523604055) (lf 8523604055)) (lf 3506473))) (node (node (node (lf 11476885643) (lf 9371783738148436525072) (lf 11476885643) (lf 11476885643)) (node (lf 7583703057) (lf 9372081013107238862932) (lf 7583703057) (lf 7583703057)) (node (lf 990906280989769868) (lf 882790198889971738) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826572574767) (lf 8560172049193664806954) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46182978256917) (lf 8043618171436002656284) (lf 46182978256917) (lf 46182978256917)) (node (lf 135802102669491) (lf 801729254290505748) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307530437) (lf 1108013061212389480) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511255) (lf 8781560013969997512772) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85837127663781805736280076) (lf 9371765736944066543656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 17248583748) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694811) (lf 135249863294996) (lf 67626072694811) (lf 67626072694811)) (lf 2089087)) (node (node (lf 1450153) (lf 9372026952319524274228) (lf 1450153) (lf 1450153)) (node (lf 117111478853765) (lf 891802895568371724) (lf 117111478853765) (lf 117111478853765)) (node (lf 761945) (lf 7231889378995314442276) (lf 761945) (lf 761945)) (lf 3391829))) (node (node (node (lf 95118293082253) (lf 9371720692151699734552) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816619602099) (lf 9372081032898448162936) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532684431) (lf 1125990076326559780) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788374702) (lf 9076707904856236048426) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7822230220957885309074) (lf 9150566931048665137180) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622839) (lf 1157522971104264218) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406036) (lf 9002704743684521541652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144050661371592886) (lf 9076870048736472842308) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10551960982613844549658) (lf 9372080988917983051816) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 4228243487) (lf 13557309514) (lf 4228243487) (lf 4228243487)) (node (lf 138003407855771) (lf 9076536759274302636058) (lf 138003407855771) (lf 138003407855771)) (lf 1056893)) (node (node (lf 129205167038635) (lf 9371846811632964010042) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101532535098593321028) (lf 9224173754562449391628) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2105553) (lf 9224173767756588924964) (lf 2105553) (lf 2105553)) (lf 3539313)))) (node (node (node (node (lf 1613957) (lf 878304192522305566) (lf 1613957) (lf 1613957)) (node (lf 6936768500368374268044) (lf 9298276008120105762874) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5235114059) (lf 9224281840953506480140) (lf 5235114059) (lf 5235114059)) (node (lf 62129453998121) (lf 8781559996377811468324) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 927828394321764490) (lf 7379409283991684235292) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64324987412501) (lf 1125988426924900364) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948557) (lf 1107983374398439474) (lf 16174948557) (lf 16174948557)) (node (lf 16846315699) (lf 9224254840246463135794) (lf 16846315699) (lf 16846315699))) (node (node (lf 32437673631771) (lf 9371765731446508404766) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399583387) (lf 1157562554194542628) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108007568553951430) (lf 9076563777573532024852) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68177976049722) (lf 1126030762014883950) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 3490021413) (lf 9371900847131911159852) (lf 3490021413) (lf 3490021413)) (node (lf 1564849) (lf 16510099574) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 9076680874462378754074) (lf 16980353243) (lf 16980353243)) (lf 3424537))) (node (node (node (lf 92369178460292) (lf 6346391609265000529936) (lf 92369178460292) (lf 92369178460292)) (node (lf 131403384971407) (lf 9372062994310682837068) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 882786900355088404) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020815994978472) (lf 7231925411090868355114) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 12013707411) (lf 6862999529118679597084) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 2105486) (lf 103915996881045) (lf 103915996881045)) (node (lf 8929206032956583854226) (lf 137452242190458) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641074869) (lf 137450899849266) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 6862900449933387776138) (lf 9371900839435329765406) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9224227824150619963546) (lf 108863597846578) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885001) (lf 1098987170662613012) (lf 16711885001) (lf 16711885001)) (node (lf 68727732084797) (lf 137453047332946) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12215238824) (lf 9372062977818008420398) (lf 12215238824) (lf 12215238824)) (node (lf 1663171) (lf 1125977981564436492) (lf 1663171) (lf 1663171)) (node (lf 14967070935) (lf 9224317877447106904090) (lf 14967070935) (lf 14967070935)) (lf 3359035))) (node (node (node (lf 1155085) (lf 5829873772398985314328) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 9372026971011221946454) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300615) (lf 1107970180258906138) (lf 114912858300615) (lf 114912858300615)) (node (lf 69276749652014) (lf 9224254835848416624682) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 99516339626131) (lf 9371783744745506291740) (lf 99516339626131) (lf 99516339626131)) (node (lf 16577454263) (lf 945844442366623764) (lf 16577454263) (lf 16577454263)) (node (lf 121510330785941) (lf 16509943926) (lf 121510330785941) (lf 121510330785941)) (node (lf 69277286588470) (lf 8560235113882099269700) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 121506572230805) (lf 7822320299542938452008) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685058205) (lf 115462009790546) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139091) (lf 9224470996535902896148) (lf 138003542139091) (lf 138003542139091)) (lf 69827243663423)) (node (node (lf 1908905) (lf 9371783759039157452854) (lf 1908905) (lf 1908905)) (node (lf 8412670172896167502018) (lf 9224110704167666089996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827037) (lf 93469494558756) (lf 1827037) (lf 1827037)) (lf 3375457))) (node (node (node (lf 112711552835717) (lf 7527109335172172431384) (lf 112711552835717) (lf 112711552835717)) (node (lf 133603213615283) (lf 2105377) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092566125297806) (lf 909820592747266090) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913489) (lf 8781596028473365381162) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 253977) (lf 9372062967922403770396) (lf 253977) (lf 253977)) (node (lf 12416524441) (lf 945844442769276954) (lf 12416524441) (lf 12416524441)) (node (lf 1761367) (lf 6567779561946705330196) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 945866985710436426) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 999903581619609754) (lf 9371729710346070769708) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12819325103) (lf 1098989368410800202) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675162) (lf 891806195042828314) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105597)) (node (node (lf 1053937981860438154) (lf 8043708259921224646714) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119310502125765) (lf 8560172032700990390284) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990885) (lf 8560172045895129923620) (lf 1990885) (lf 1990885)) (lf 3473785)))) (node (node (node (node (lf 11074183301) (lf 1144026468625399884) (lf 11074183301) (lf 11074183301)) (node (lf 846771849111306380) (lf 8855392028460266979400) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 129206509478091) (lf 9224317869750525509644) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789388489) (lf 8781596025174830497828) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1225023081257508876) (lf 7895918118056491204636) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 93091568025198314593222676) (lf 141297177444372) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 945863683417456708) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 1071965574911606834) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 49481915793435) (lf 7822257243650597011486) (lf 49481915793435) (lf 49481915793435)) (node (lf 105015911276699) (lf 108863060975658) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901717) (lf 97866467393556) (lf 8120901717) (lf 8120901717)) (node (lf 139105067163867) (lf 115462277578826) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 99517145063557) (lf 9372026947921477763116) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548465) (lf 1157559260625666158) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 1044943975536721946) (lf 14832803997) (lf 14832803997)) (lf 3375389))) (node (node (node (lf 109962438312080) (lf 9371657637358869921808) (lf 109962438312080) (lf 109962438312080)) (node (lf 8781505959783715651726) (lf 9372026966613175435342) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082829) (lf 9933275156) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 8560090984400371990570) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161436819) (lf 6863008536317934354460) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759972) (lf 141303619895412) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995625029) (lf 1098989369283215434) (lf 51132995625029) (lf 51132995625029)) (node (lf 134705544077493) (lf 13289160772) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8043618171440365453450) (lf 9150566932148176764958) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124077) (lf 1098976176418750514) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978123) (lf 8781559987581718446100) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227422780) (lf 134155988795496) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1384489) (lf 7896044232040197341236) (lf 1384489) (lf 1384489)) (node (lf 46184589230149) (lf 81373255860236) (lf 46184589230149) (lf 46184589230149)) (node (lf 14967038159) (lf 130852219371546) (lf 14967038159) (lf 14967038159)) (lf 3473729))) (node (node (node (lf 42334217805837) (lf 7822122132363240767512) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879653521) (lf 9298239996915272777818) (lf 11879653521) (lf 11879653521)) (node (lf 122609439695047) (lf 882795696448110628) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507192090799) (lf 13288947754) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108525703317) (lf 9371864809538799108124) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825639449) (lf 17248190484) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771141) (lf 1126030758256787566) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204444672183) (lf 9076743947946906239044) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6936696433977169445004) (lf 9371864816135868874792) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980091037) (lf 134153707462772) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066955) (lf 7231862351899992031258) (lf 122610245066955) (lf 122610245066955)) (lf 115457138711701987074490430)) (node (node (lf 31888924573739) (lf 9371900852629469298742) (lf 31888924573739) (lf 31888924573739)) (node (lf 8412670172895966150788) (lf 7748398199865981878284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1826977) (lf 9224137738959569895460) (lf 1826977) (lf 1826977)) (lf 3490145))) (node (node (node (lf 7527046280383705464964) (lf 9371864807339775852568) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 133602945163411) (lf 725160913262510092) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436465169) (lf 1071950179332898858) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161131920359472) (lf 130853293113386) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 712729) (lf 6862963501421172195358) (lf 712729) (lf 712729)) (node (lf 33539064422427) (lf 17248239642) (lf 33539064422427) (lf 33539064422427)) (node (lf 7986733143) (lf 7748371182666264117268) (lf 7986733143) (lf 7986733143)) (node (lf 136905775554777) (lf 1107996572296069194) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 270367) (lf 7527109346167288709164) (lf 270367) (lf 270367)) (node (lf 12819292319) (lf 14094180434) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 9076563780872066908186) (lf 6241869909) (lf 6241869909)) (lf 3449251)) (node (node (lf 26941055131685) (lf 9298113878533520130106) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399367) (lf 9076680866765797359628) (lf 14027399367) (lf 14027399367)) (node (lf 1990851) (lf 9076680879959936892964) (lf 1990851) (lf 1990851)) (lf 3391869))))) (node (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 11068316686594672459788) (lf 8855419042361449857082) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027399365) (lf 1071965572361469964) (lf 14027399365) (lf 14027399365)) (node (lf 16443547845) (lf 13288898596) (lf 16443547845) (lf 16443547845))) (node (node (lf 113809185431691) (lf 9372080980121890029592) (lf 113809185431691) (lf 113809185431691)) (node (lf 1089973376486105234) (lf 108862456823820) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 5436416017) (lf 108863597690930) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 9224480015829785559082) (lf 16846332147) (lf 16846332147))) (node (node (lf 712759) (lf 8043564129339985739806) (lf 712759) (lf 712759)) (node (lf 67623924949035) (lf 1157562553523453978) (lf 67623924949035) (lf 67623924949035)) (node (lf 135804116164807) (lf 6567806583544469602324) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302006923448) (lf 15570878568) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319069) (lf 9297996777246626889772) (lf 1319069) (lf 1319069)) (node (lf 516153) (lf 17248878696) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 9002812833374113513498) (lf 8389369941) (lf 8389369941)) (lf 3375377))) (node (node (node (lf 11342651525) (lf 5756068777307456864272) (lf 11342651525) (lf 11342651525)) (node (lf 11879702699) (lf 9372081006510169096264) (lf 11879702699) (lf 11879702699)) (node (lf 8043708269824413548682) (lf 137448349712396) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905372803273) (lf 130852890460196) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 97316511015053) (lf 9371657643955939688476) (lf 97316511015053) (lf 97316511015053)) (node (lf 103915996995733) (lf 107762945212484) (lf 103915996995733) (lf 103915996995733)) (node (lf 118211795902611) (lf 111063963123786) (lf 118211795902611) (lf 118211795902611)) (node (lf 68177573347380) (lf 9076707909254282559538) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 102814874558611) (lf 9297996769550045495326) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816351084699) (lf 17248370730) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384981) (lf 107762072190996) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034555501134010) (lf 137452510462026) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 125906229436549) (lf 8855274920576303972398) (lf 125906229436549) (lf 125906229436549)) (node (lf 2105529) (lf 108861181755404) (lf 2105529) (lf 2105529)) (node (lf 6376087631) (lf 111061009776666) (lf 6376087631) (lf 6376087631)) (lf 3408169))) (node (node (node (lf 10403045515) (lf 7527109330774125920272) (lf 10403045515) (lf 10403045515)) (node (lf 7583703085) (lf 9150666041026793046100) (lf 7583703085) (lf 7583703085)) (node (lf 121509793800333) (lf 738675010813853722) (lf 121509793800333) (lf 121509793800333)) (node (lf 1126030764498567338) (lf 891820489767944234) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 46732801155093) (lf 7600896313666168111132) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 738678859507204116) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 1098993767329726546) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298262528114529304756) (lf 7748542345840383574084) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 33537051025421) (lf 9372080983420424912926) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107757) (lf 945863684692525124) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195803) (lf 127553281785876) (lf 67626341195803) (lf 67626341195803)) (node (lf 1153060609606975676) (lf 9076897093423981297774) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12416524453) (lf 9298113875234985246772) (lf 12416524453) (lf 12416524453)) (node (lf 125907840344261) (lf 7231817308207136849932) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587295) (lf 9224470999834437779482) (lf 17114587295) (lf 17114587295)) (lf 3457353))) (node (node (node (lf 112710479093899) (lf 7526983234382605828120) (lf 112710479093899) (lf 112710479093899)) (node (lf 3624304691) (lf 9298276037806919712880) (lf 3624304691) (lf 3624304691)) (node (lf 131405532717199) (lf 1071946880798015524) (lf 131405532717199) (lf 131405532717199)) (node (lf 131407411798191) (lf 7748542331546732412970) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 117110136283269) (lf 8043744272225569259548) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 765700457674129434) (lf 12416639157) (lf 12416639157)) (node (lf 134704470204565) (lf 6567734525950431543316) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050661371822294) (lf 134153572876356) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 4228112411) (lf 9150666016837537234984) (lf 4228112411) (lf 4228112411)) (node (lf 8523341883) (lf 1157540566511796298) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 90170288537626) (lf 138003676356763) (lf 138003676356763)) (lf 9445881518900173848766)) (node (node (lf 102816082665643) (lf 9372080996614564446262) (lf 102816082665643) (lf 102816082665643)) (node (lf 117661570228418) (lf 7453286323483111211020) (lf 117661570228418) (lf 117661570228418)) (node (lf 1777873) (lf 97867541135396) (lf 1777873) (lf 1777873)) (lf 3457393)))) (node (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 103915460059277) (lf 9150666026733141884986) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560262142083443769540) (lf 111060070252556) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 1126008769500626980) (lf 1908841) (lf 1908841))) (node (node (lf 113811198697611) (lf 6641539521041959993372) (lf 113811198697611) (lf 113811198697611)) (node (lf 33538661834789) (lf 17248124940) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948559) (lf 11946541106) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 107764085456946) (lf 16577880275) (lf 16577880275))) (node (node (lf 14563877013) (lf 6863008537417445982238) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648939) (lf 17248321572) (lf 103916399648939) (lf 103916399648939)) (node (lf 1108007568621101266) (lf 7748398204264028389396) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827377979451) (lf 16510402678) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 29140078370853) (lf 9371864818334892130348) (lf 29140078370853) (lf 29140078370853)) (node (lf 96718788214909369626001440) (lf 17248927854) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 7748515301152875118618) (lf 8389369885) (lf 8389369885)) (lf 3490065))) (node (node (node (lf 13490135185) (lf 6862891436130552741904) (lf 13490135185) (lf 13490135185)) (node (lf 12819226795) (lf 9298239989218691383372) (lf 12819226795) (lf 12819226795)) (node (lf 1679437) (lf 738671712278970388) (lf 1679437) (lf 1679437)) (node (lf 1117024664621449416) (lf 9076870031144286797860) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 14027202705) (lf 9371720694350722990108) (lf 14027202705) (lf 14027202705)) (node (lf 134702322573461) (lf 115459526606930) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929206034056162730178) (lf 130855172423790) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 130853829984306) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120407194820755) (lf 9371864810638310735902) (lf 120407194820755) (lf 120407194820755)) (node (lf 7010609527555859234970) (lf 1125993376136511530) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564368585) (lf 945864783331737620) (lf 14564368585) (lf 14564368585)) (node (lf 9372076526007534436538) (lf 130855977467986) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1026919682362613892) (lf 9371900848231422787630) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 9445588753034933305504) (lf 1071934786035892236) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 115459056353306) (lf 8523604047) (lf 8523604047)) (lf 3391789))) (node (node (node (lf 13624369291) (lf 9371864802941729341456) (lf 13624369291) (lf 13624369291)) (node (lf 11879702701) (lf 9298140915524447191126) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989720716) (lf 10335928346) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129856700463) (lf 107763548586026) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 86321931657363) (lf 8855274910680699322396) (lf 86321931657363) (lf 86321931657363)) (node (lf 16577405111) (lf 882794047583322132) (lf 16577405111) (lf 16577405111)) (node (lf 134704738771155) (lf 1126027459721904232) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511223) (lf 9002920942854914785348) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736230924) (lf 8043618178033072422952) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 1098986072023400516) (lf 12685107357) (lf 12685107357)) (node (lf 67626072629275) (lf 137448886583316) (lf 67626072629275) (lf 67626072629275)) (lf 69827243729007)) (node (node (lf 15637815465) (lf 9372062981116543303732) (lf 15637815465) (lf 15637815465)) (node (lf 117111747289221) (lf 7748371178268217606156) (lf 117111747289221) (lf 117111747289221)) (node (lf 1056857) (lf 891806195713916964) (lf 1056857) (lf 1056857)) (lf 3424597))) (node (node (node (lf 112710479126669) (lf 6862999526919656341528) (lf 112710479126669) (lf 112710479126669)) (node (lf 100617462112403) (lf 10805690497) (lf 100617462112403) (lf 100617462112403)) (node (lf 131406606491791) (lf 801734201690177578) (lf 131406606491791) (lf 131406606491791)) (node (lf 1080995317913600174) (lf 9224281857446180896810) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 7822230218758660702340) (lf 9298140883638609985564) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622761) (lf 882794047985975322) (lf 12416622761) (lf 12416622761)) (node (lf 9002984002601856041108) (lf 9076491719979493965844) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144050111280234678) (lf 9224444001326417690692) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 105014032031887) (lf 7527055302971760164908) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341871) (lf 17248632906) (lf 8523341871) (lf 8523341871)) (node (lf 138003407790235) (lf 9224110711864247484442) (lf 138003407790235) (lf 138003407790235)) (lf 1056889)) (node (node (lf 129205167055019) (lf 7822338323837052616762) (lf 129205167055019) (lf 129205167055019)) (node (lf 1477237858288402505) (lf 891820487754678284) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 1712289) (lf 891820489365291044) (lf 1712289) (lf 1712289)) (lf 3408249)))) (node (node (node (node (lf 10000375941) (lf 981891931754414110) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580123812) (lf 9372062984415078187066) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6040420427) (lf 115458116829196) (lf 6040420427) (lf 6040420427)) (node (lf 66527500509225) (lf 9076707901557701165092) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927837190414786698) (lf 7526983236581629083676) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 31339638464533) (lf 1157562552583929868) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432081) (lf 1125997772907954226) (lf 14027432081) (lf 14027432081)) (node (lf 16309182643) (lf 909835988325974066) (lf 16309182643) (lf 16309182643))) (node (node (lf 50029859676187) (lf 7379535385880762466334) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001394393259) (lf 801734202965245994) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973401685) (lf 9224137730163476873236) (lf 5973401685) (lf 5973401685)) (node (lf 69277487677498) (lf 1108019662040252532) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 99517413531813) (lf 8043744281021662281772) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564833) (lf 17248993398) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 9224254827052323602458) (lf 14832853149) (lf 14832853149)) (lf 3473689))) (node (node (node (lf 109961364504708) (lf 6862900443329807499280) (lf 109961364504708) (lf 109961364504708)) (node (lf 12819226767) (lf 9372081008709192351820) (lf 12819226767) (lf 12819226767)) (node (lf 12249052440094493458444) (lf 108861584424980) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1117024664621220008) (lf 891810594163146794) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 14161191059) (lf 7822230220953321111580) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460757) (lf 130852689395822) (lf 134702859460757) (lf 134702859460757)) (node (lf 8929206034056095482002) (lf 945866981952340042) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461525) (lf 9224480020227832070194) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8043492070650799079562) (lf 8043744273325080887326) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9224218816401005428890) (lf 909824992068845618) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564270233) (lf 1107994369917370388) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025499227619420) (lf 9224444009022999085138) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1425576) (lf 9372080992216517935150) (lf 1425576) (lf 1425576)) (node (lf 1728707) (lf 6051198665889813790732) (lf 1728707) (lf 1728707)) (node (lf 14967070927) (lf 127553684439066) (lf 14967070927) (lf 14967070927)) (lf 3375425))) (node (node (node (lf 24740957921293) (lf 6346382606463792283672) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686313) (lf 9372062999808240975958) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300559) (lf 1125984578768420890) (lf 114912858300559) (lf 114912858300559)) (node (lf 61580100878382) (lf 909835987789103146) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 117108525670547) (lf 8043681221830785957916) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974287311026) (lf 1157540562887917588) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 134704470319301) (lf 16778379386) (lf 134704470319301) (lf 134704470319301)) (node (lf 65978684325942) (lf 115461874925636) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 121506572230797) (lf 9371846801737359360040) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091061) (lf 141302815047784) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439131) (lf 9224480003735157653524) (lf 121510733439131) (lf 121510733439131)) (lf 69826975227999)) (node (node (lf 15637749925) (lf 9371846809433940754486) (lf 15637749925) (lf 15637749925)) (node (lf 7822338331541218279556) (lf 6567806579146423091212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827033) (lf 8781415881189735350308) (lf 1827033) (lf 1827033)) (lf 3408225))) (node (node (node (lf 112711552966797) (lf 8043618169236979400728) (lf 112711552966797) (lf 112711552966797)) (node (lf 133602810945683) (lf 141303619682337) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092566125265038) (lf 945849389766295594) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913457) (lf 9002956957358282653738) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691241497) (lf 9372080982320913285148) (lf 3691241497) (lf 3691241497)) (node (lf 16711622825) (lf 1157540563290570778) (lf 16711622825) (lf 16711622825)) (node (lf 5973401683) (lf 7231862348601457147924) (lf 5973401683) (lf 5973401683)) (node (lf 113643749955258445145505848) (lf 13557612618) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8191210140627843104910) (lf 6862999537914772619308) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 1157559258209747018) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029609626) (lf 7748398207562563272730) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105593)) (node (node (lf 1053944578930204810) (lf 8855364999165921312826) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 128106595147973) (lf 107761535320076) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876163) (lf 107763145932836) (lf 1876163) (lf 1876163)) (lf 3506553)))) (node (node (node (node (lf 13221666949) (lf 981902379597906006) (lf 13221666949) (lf 13221666949)) (node (lf 846773498580074636) (lf 9150539933640156676168) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 113813212455051) (lf 127552744914956) (lf 113813212455051) (lf 113813212455051)) (node (lf 132506789388457) (lf 9002956954059747770404) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10035389090458612408332) (lf 8043492070646436053020) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 101716973740197) (lf 88521021964314) (lf 101716973740197) (lf 101716973740197)) (node (lf 5772050515) (lf 1044942875219787844) (lf 5772050515) (lf 5772050515)) (node (lf 66528305913909) (lf 1098987172675878962) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 49481915809819) (lf 7896044219945569435678) (lf 49481915809819) (lf 49481915809819)) (node (lf 138001528610995) (lf 909820594022334506) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385241) (lf 891820488291549204) (lf 5973385241) (lf 5973385241)) (node (lf 139105067032763) (lf 8781596046065551425610) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 125906229469349) (lf 9372080991117006307372) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548449) (lf 1126035157578367094) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 13288816666) (lf 16980353229) (lf 16980353229)) (lf 3391773))) (node (node (node (lf 9597722763) (lf 9371702673355143708688) (lf 9597722763) (lf 9597722763)) (node (lf 3288719377) (lf 9372062995410194464846) (lf 3288719377) (lf 3288719377)) (node (lf 121509793849541) (lf 1071938084704993300) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943787) (lf 97867943788586) (lf 16040943787) (lf 16040943787))) (node (node (lf 945853788618653843) (lf 7822239228152575868956) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 9002857885867424759956) (lf 135250735906934) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158341) (lf 1107996568537972810) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513108) (lf 1071965576119566404) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8043618172539877081226) (lf 9298140884738121613342) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124061) (lf 1125997774183022642) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978075) (lf 9002920916466635718676) (lf 67626206978075) (lf 67626206978075)) (node (lf 14020102025498824769596) (lf 134156391448686) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1333096279248805924) (lf 8043618184630142189620) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 5100863557) (lf 9076464693983683182604) (lf 5100863557) (lf 5100863557)) (node (lf 17114587351) (lf 134150754304026) (lf 17114587351) (lf 17114587351)) (lf 3506497))) (node (node (node (lf 86321394720907) (lf 8043483061248158040088) (lf 86321394720907) (lf 86321394720907)) (node (lf 16174686377) (lf 9372026973210245202010) (lf 16174686377) (lf 16174686377)) (node (lf 131405532717255) (lf 108862658166820) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735759) (lf 1071965574374735914) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108257235077) (lf 8043708243428550230044) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120639541) (lf 1098966829697499156) (lf 8120639541) (lf 8120639541)) (node (lf 119311307415701) (lf 1108019658282156148) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775308983) (lf 9224317900536851087428) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8117414157133615939732) (lf 9150539916047970631720) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9298010295745849426076) (lf 141303620354164) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003676356819) (lf 891802896507895834) (lf 138003676356819) (lf 138003676356819)) (lf 140204578889967)) (node (node (lf 31888924573739) (lf 9371909859828724056118) (lf 31888924573739) (lf 31888924573739)) (node (lf 118211393167559) (lf 93467883945996) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 7231925407792333471780) (lf 1810649) (lf 1810649)) (lf 3514795))) (node (node (node (lf 7527046286980976582794) (lf 9371909843336049639448) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 133603213598867) (lf 1157509776025010188) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436448841) (lf 1098971777097170986) (lf 5436448841) (lf 5436448841)) (node (lf 1153054011731607728) (lf 134151828045866) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 5838921753) (lf 7527046288075924013086) (lf 5838921753) (lf 5838921753)) (node (lf 67624059232283) (lf 1098966830100152346) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311441748167) (lf 90169885884436) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554745) (lf 1126010970805583946) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 270365) (lf 7600896322462261133356) (lf 270365) (lf 270365)) (node (lf 17114325175) (lf 17248698450) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 7231925402294775332890) (lf 6241869901) (lf 6241869901)) (lf 3482023)) (node (node (lf 33538124898341) (lf 9371900854828492554298) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107668906183) (lf 9224254819355742208012) (lf 128107668906183) (lf 128107668906183)) (node (lf 133056612303042) (lf 9224254832549881741348) (lf 133056612303042) (lf 133056612303042)) (lf 3416479))))) (node (node (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 9150566947541339553850) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 1107994369380499468) (lf 14564270277) (lf 14564270277)) (node (lf 16443547813) (lf 1071965573972082724) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938927759) (lf 6198817663272125448220) (lf 96217938927759) (lf 96217938927759)) (node (lf 1089973376620322962) (lf 909815644810723340) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7583965201) (lf 909824990793777202) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 891820490304815154) (lf 16443662547) (lf 16443662547))) (node (node (lf 5972893717) (lf 9371729702649489375262) (lf 5972893717) (lf 5972893717)) (node (lf 67623924949019) (lf 108862658322468) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804653068487) (lf 7231889370199221420052) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854496202495295672) (lf 1099005865715728488) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319065) (lf 9371783753541599313964) (lf 1319065) (lf 1319065)) (node (lf 516145) (lf 1157559260223012968) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 9224173762259030786074) (lf 6241820701) (lf 6241820701)) (lf 3408145))) (node (node (node (lf 13490135173) (lf 6346364587667236257808) (lf 13490135173) (lf 13490135173)) (node (lf 11879702671) (lf 9371900864724097204300) (lf 11879702671) (lf 11879702671)) (node (lf 8634004080183119200394) (lf 9076870017950147264524) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803241) (lf 134151425392676) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14026940559) (lf 8043537106642709839900) (lf 14026940559) (lf 14026940559)) (node (lf 134702859460787) (lf 141300398669892) (lf 134702859460787) (lf 134702859460787)) (node (lf 120410819158163) (lf 115462009634898) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664576213) (lf 9224281861844227407922) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 120407060603027) (lf 9371783745845017919518) (lf 120407060603027) (lf 120407060603027)) (node (lf 138001260109995) (lf 1071950180607967274) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564384969) (lf 9076680871163843870740) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034555501002938) (lf 9076870052035007725642) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 810742502202318980) (lf 9297996778346138517550) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1450145) (lf 909805199450259468) (lf 1450145) (lf 1450145)) (node (lf 8523604059) (lf 9002920919765170602010) (lf 8523604059) (lf 8523604059)) (lf 3424553))) (node (node (node (lf 11476787339) (lf 7822257235954015617040) (lf 11476787339) (lf 11476787339)) (node (lf 3288670225) (lf 9372026969911710318676) (lf 3288670225) (lf 3288670225)) (node (lf 990906280989769924) (lf 765696608578125850) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1957999) (lf 7453367404769078444074) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 7822257242551085383708) (lf 46732801187861) (lf 46732801187861)) (node (lf 7986405427) (lf 765700457271476244) (lf 7986405427) (lf 7986405427)) (node (lf 102762974726248130400632852) (lf 15570419816) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298276040562678857908) (lf 8560199085085080240196) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51129237069837) (lf 9150368779262130241576) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107741) (lf 1157552660737228868) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694859) (lf 9224416953340374351892) (lf 67626072694859) (lf 67626072694859)) (lf 1153060609606779068)) (node (node (lf 1384613) (lf 9371900851529957670964) (lf 1384613) (lf 1384613)) (node (lf 112713432342661) (lf 891797398010150924) (lf 112713432342661) (lf 112713432342661)) (node (lf 778329) (lf 9224480007033692536858) (lf 778329) (lf 778329)) (lf 3391821))) (node (node (node (lf 112711552835723) (lf 8043492068447412797464) (lf 112711552835723) (lf 112711552835723)) (node (lf 3892740147) (lf 9372063014101892137072) (lf 3892740147) (lf 3892740147)) (node (lf 131406606491847) (lf 1098968478562287652) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773255855) (lf 111062083518506) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6641530511650192507012) (lf 9371909845535072895004) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639145) (lf 1157518573057687578) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834406084) (lf 891797398547021844) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050661371822262) (lf 135253084520516) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 6375596059) (lf 9372026945722454507560) (lf 6375596059) (lf 6375596059)) (node (lf 4228309023) (lf 1044946175029739594) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855819) (lf 8781388854094412939290) (lf 138003407855819) (lf 138003407855819)) (lf 2105473)) (node (node (lf 96218878664843) (lf 8043681238323460374586) (lf 96218878664843) (lf 96218878664843)) (node (lf 1646665) (lf 97865930522636) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 8781451909986754379812) (lf 2105561) (lf 2105561)) (lf 3482023)))) (node (node (node (node (lf 1220741) (lf 878288799225069596) (lf 1220741) (lf 1220741)) (node (lf 97318390243469) (lf 9298239979323086733370) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 8781559983183671934988) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 7748542328248197529636) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198828687) (lf 6715326497336932417564) (lf 113811198828687) (lf 113811198828687)) (node (lf 29140480991253) (lf 1098966829160628236) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448465) (lf 1071954577379409970) (lf 14027448465) (lf 14027448465)) (node (lf 16577880243) (lf 9002893911361545863218) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878685320454292) (lf 7527091324072197799966) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 103916399648923) (lf 1071946882073083940) (lf 103916399648923) (lf 103916399648923)) (node (lf 1108004270019068102) (lf 93468420816916) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727731871803) (lf 16778838138) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 2953117733) (lf 8855364991469339918380) (lf 2953117733) (lf 2953117733)) (node (lf 1564861) (lf 16375881844) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 8560172040397571784730) (lf 14832853205) (lf 14832853205)) (lf 3522833))) (node (node (node (lf 13490266257) (lf 8043483056850111528976) (lf 13490266257) (lf 13490266257)) (node (lf 11745452175) (lf 9372026965513663807564) (lf 11745452175) (lf 11745452175)) (node (lf 51132458688581) (lf 765693310043242516) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117024664621449384) (lf 9224443983734231646244) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 7674638256168252850316) (lf 6862972507520915324956) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973625493) (lf 141302814589032) (lf 101716973625493) (lf 101716973625493)) (node (lf 8043744303020015894674) (lf 134153707307124) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028021) (lf 134152364916786) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120409073901723) (lf 8043708244528061857822) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150620029098) (lf 1157562554597195818) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885013) (lf 13288767508) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 134154512400466) (lf 2072701) (lf 2072701))) (node (node (lf 1026919682631049348) (lf 9150666020136072118318) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1614019) (lf 1098956383800164364) (lf 1614019) (lf 1614019)) (node (lf 6375989279) (lf 9002956948562189631514) (lf 6375989279) (lf 6375989279)) (lf 3359023))) (node (node (node (lf 13624500363) (lf 9372026932528314974224) (lf 13624500363) (lf 13624500363)) (node (lf 11879702697) (lf 9371927891819419615318) (lf 11879702697) (lf 11879702697)) (node (lf 1695823) (lf 1071941383239876634) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 9002893906963499352106) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 99516071190675) (lf 9150422815860589019164) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819292339) (lf 1157532866306408468) (lf 12819292339) (lf 12819292339)) (node (lf 121510330785989) (lf 15973073006) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440148023) (lf 9076707919149887209540) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 86322065875085) (lf 9297996775047603634216) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091067) (lf 1157559257807093828) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357895706) (lf 9076870022348193775636) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 69827243728991)) (node (node (lf 1515689) (lf 9372080995515052818484) (lf 1515689) (lf 1515689)) (node (lf 125907840311429) (lf 90169349013516) (lf 125907840311429) (lf 125907840311429)) (node (lf 729121) (lf 7453250307880231714852) (lf 729121) (lf 729121)) (lf 3473749))) (node (node (node (lf 112711552868493) (lf 7527091320773662916632) (lf 112711552868493) (lf 112711552868493)) (node (lf 133602945179827) (lf 88520619204628) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125297862) (lf 882798994982993962) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144046262788145326) (lf 8560235099588448108586) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 7822230220957683957892) (lf 9371927859933582409756) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 108862456938522) (lf 12416622745) (lf 12416622745)) (node (lf 9003002017000365523092) (lf 9224065672569438814228) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2039929) (lf 9076897070334237114436) (lf 2039929) (lf 2039929))) (node (node (lf 122606218076303) (lf 7600842279266732589100) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341855) (lf 1157555959674814538) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675210) (lf 6567806586843004485658) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056881)) (node (node (lf 837765199746654346) (lf 8043699252721969889338) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12101532535098593321028) (lf 7453367388276404027404) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 9445732885817342951584) (lf 7453367401470543560740) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424633)))) (node (node (node (node (lf 11074117765) (lf 1144021519950659638) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 9372080998813587701818) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6040436811) (lf 8781596011980690964492) (lf 6040436811) (lf 6040436811)) (node (lf 65978214719560) (lf 9224281854147646013476) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 927837191354318991) (lf 7600770212876601507868) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64324987297813) (lf 81373390184468) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948553) (lf 108864805650500) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 945864785345003570) (lf 2007157) (lf 2007157))) (node (node (lf 50031738724379) (lf 7527109338470707314718) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001394393243) (lf 1157522972178006058) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901719) (lf 7231925398996240449556) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140459) (lf 1126034060549767284) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 95119098552453) (lf 9371909854331165917228) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105535) (lf 16778535034) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 909835986715361306) (lf 14832804045) (lf 14832804045)) (lf 3490073))) (node (node (node (lf 109962438246532) (lf 7526983229984559317008) (lf 109962438246532) (lf 109962438246532)) (node (lf 16040583343) (lf 9150539936938691559502) (lf 16040583343) (lf 16040583343)) (node (lf 12249052440094493409292) (lf 945837295138390036) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9150666052578913616040) (lf 7453286339975785627690) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12013756563) (lf 8043591149838238384156) (lf 12013756563) (lf 12013756563)) (node (lf 134702322458773) (lf 141303217242222) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 13557153866) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 909835989533933636) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8043618172539944263826) (lf 9371909846634584522782) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 9224227823600260169882) (lf 1157552659529269298) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711884953) (lf 1126008768426885140) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025499227619388) (lf 9224471030620763357266) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1491112) (lf 9371765743541136310324) (lf 1491112) (lf 1491112)) (node (lf 1613893) (lf 7453151215494289850380) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 9003056027753991962650) (lf 17114587355) (lf 17114587355)) (lf 3408193))) (node (node (node (lf 42333143965709) (lf 6862891440528599253016) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686289) (lf 9372081014206750490710) (lf 11879686289) (lf 11879686289)) (node (lf 131405666967751) (lf 765702106136264740) (lf 131405666967751) (lf 131405666967751)) (node (lf 69276682272814) (lf 945864784808132650) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 117110136283283) (lf 9371846795140289593372) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655833) (lf 1157552657516003348) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 1099009160492515438) (lf 117112149942421) (lf 117112149942421)) (node (lf 69277219209270) (lf 8781596042767016542276) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 121508719730843) (lf 8855355982071061905448) (lf 121508719730843) (lf 121508719730843)) (node (lf 12684992669) (lf 1622177) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139083) (lf 6272631660065350516762) (lf 138003542139083) (lf 138003542139083)) (lf 115457138711704186634616894)) (node (node (lf 1400875) (lf 9371864823832450269238) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 7231889365801174908940) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827025) (lf 9002776810074652622884) (lf 1827025) (lf 1827025)) (lf 3440993))) (node (node (node (lf 6346382602072256233604) (lf 9371783742546483036184) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102816619585683) (lf 137449759055994) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465229) (lf 1044928581568626730) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161132323012656) (lf 9076743933653255077930) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 5838725145) (lf 6862945487022662680606) (lf 5838725145) (lf 5838725145)) (node (lf 16711622809) (lf 1157552657918656538) (lf 16711622809) (lf 16711622809)) (node (lf 6376054867) (lf 891802896105242644) (lf 6376054867) (lf 6376054867)) (node (lf 113643749955257345633878072) (lf 1071967775277039690) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 999903581619609742) (lf 7822230229749414133804) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 17114325179) (lf 1157552661676752978) (lf 17114325179) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 93468823470106) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2105585)) (node (node (lf 1053944579064422538) (lf 9371873833230728282170) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 13490512069) (lf 8781532961585907662860) (lf 13490512069) (lf 13490512069)) (node (lf 1990891) (lf 8781532974780047196196) (lf 1990891) (lf 1990891)) (lf 3539321)))) (node (node (node (node (lf 13221798021) (lf 1144031966183538774) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 9371909869724328706120) (lf 1433647) (lf 1433647)) (node (lf 129207314784459) (lf 130851279847436) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835899593) (lf 9076743930354720194596) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1225023082331373585) (lf 8855148809891132719132) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 101716973740181) (lf 90170759168036) (lf 101716973740181) (lf 101716973740181)) (node (lf 6040485971) (lf 13154500676) (lf 6040485971) (lf 6040485971)) (node (lf 68727329169461) (lf 1107994371930636338) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87421711769747) (lf 8043618172535514284062) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911211163) (lf 945849391041364010) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901705) (lf 7453367392674450538516) (lf 8120901705) (lf 8120901705)) (node (lf 140204578791611) (lf 127556905664586) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 125905424130181) (lf 9371756733043346669614) (lf 125905424130181) (lf 125905424130181)) (node (lf 2105533) (lf 765690011374141452) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 1098987171065266202) (lf 14832738461) (lf 14832738461)) (lf 3440925))) (node (node (node (lf 10403029131) (lf 9371720687753653223440) (lf 10403029131) (lf 10403029131)) (node (lf 7583703087) (lf 9372081009808703979598) (lf 7583703087) (lf 7583703087)) (node (lf 112713566560397) (lf 1098959682469265428) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250187) (lf 9002812842170206535722) (lf 16846250187) (lf 16846250187))) (node (node (lf 1220629) (lf 8043600157037493141532) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 137449759162490) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 1126010967047487562) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513076) (lf 1098987173883838532) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1286173) (lf 9371927861033094037534) (lf 1286173) (lf 1286173)) (node (lf 8389107771) (lf 1157562555134066738) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905947) (lf 9076707892761608142868) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067245789) (lf 135255903092846) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1333122668064800809) (lf 9150422829054728552500) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 5637734469) (lf 9224038646573628030988) (lf 5637734469) (lf 5637734469)) (node (lf 14967038111) (lf 135250265948186) (lf 14967038111) (lf 14967038111)) (lf 3522881))) (node (node (node (lf 95117487743115) (lf 9371648634557661675544) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686353) (lf 9298276025712291807322) (lf 16174686353) (lf 16174686353)) (node (lf 113813078204559) (lf 909817294212382756) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735727) (lf 1098987172139008042) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136316053) (lf 7896161312436369653788) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825541145) (lf 1157559254585868308) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771093) (lf 1126034056791670900) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204310421719) (lf 127556503011396) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8117414157133615939724) (lf 9371909852132142661672) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341815) (lf 135253219090550) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066907) (lf 7453223280784909303834) (lf 122610245066907) (lf 122610245066907)) (lf 9445881521099734106334)) (node (node (lf 3087368235) (lf 9298239977124063477814) (lf 3087368235) (lf 3087368235)) (node (lf 963883583378350274) (lf 9076563773175485513740) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1810641) (lf 891810593760493604) (lf 1810641) (lf 1810641)) (lf 3539297))) (node (node (node (lf 7527046286980775231620) (lf 9371927857734559154200) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 837769598330101906) (lf 765700456734605324) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 7583965261) (lf 1107978976351928362) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464106941382832) (lf 135251339690026) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 450591) (lf 8043555122140730982430) (lf 450591) (lf 450591)) (node (lf 67624193450035) (lf 1157559254988521498) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804250415315) (lf 9002749779680795328532) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641238713) (lf 14094483538) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 270361) (lf 8043618180232095678508) (lf 270361) (lf 270361)) (node (lf 12819226783) (lf 1157555960211685458) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 891810593089404954) (lf 8389369947) (lf 8389369947)) (lf 3514795)) (node (node (lf 24741897609229) (lf 8043744288718243676218) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270279) (lf 909835985775837196) (lf 14564270279) (lf 14564270279)) (node (lf 16443580645) (lf 909835987386449956) (lf 16443580645) (lf 16443580645)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p33758 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x179c2f084f1075e13ac3bb87710bd617641d583a9072e21c411f8177126e250425282450496240441d80af00be205e006800a847f179c2f084f1075e13ac3bb8771102e24dc4a084a5047e092c483883b01063dea40bc5e70bc213c440b84ea8f8f1dcc3b8823f048a092412587c70d36214404389b48f8f1dc41d2839f1182021c420883f0f8e20f2460c771074a0e7c4cf89730f8e2522438c3b70bb20eac1cb8871102e05da438c7770eea1dc43b389411286183c1f7867b0f861fc43f148178bb20eac1cb8173008a02e431bc3af1ef50496008800a81cb1ddc3ba87710ece179c2f089e113c604944ea84830a3e183c4ed8913118221c40bf82e301ca25e4122867b0fc61dec3c987c302122d741f740e58ee2244c4ed877713c21dd44f1812513aa183c3b989e5102e0ea41d2839f13b21a6c4db8b850c6e0b0c10a821d01ae0394812c041001518de3bb87750346065431b4b5d876e275e05f84f09183276c3b8877513c6275c4ee80df01b626dc46082dd16b9275e4ed87710eea278c3b989e50d3626dc06f89dc92271ddc3ba81251226275a5aec7710eee27843ba89e3024a2754307851f0ee627943b3902293bb179c1d583a5021d276e3b9877113ca1dd44f189db0d32276609289d712962e424ebc7710eee278409289d50eea278c4e9c60f1709252e3bb8775122717fc31648438eea1dcc1d2839f0c0a1b1c35e83db0d12007400f82b88f8f06541614451802a002a21ac073001505a6021800a824b1dc43bb89e10eea278c8148611129618343b989e50ece40ac018802f005221c4421817f0a46121c09289d70b1205a402980a10f0e1e2c3c687790efa1dfc3e387d90fd210dc21a85d10cee0edc22889d91e8e277437584fb172905a63b888170bc20eac1d4839f151a015c02c88c112f2402c0af9001043104963b8877713c21dd44f190290c22252c0178843006221c4014902d2056205c2f585e107560e7c092844d08960f0c1e28a8d02d225e402a88c12016057c101c04d001505a63b8877713c21dd44f1861112961dcc1d4839f043a2d740ca86c6824b1dc43bb89e1090e1dd44f1852302fe1dcc4f288170ece17841d5839f00a602843c387890f161de43bd877d0f3a1eb43fd87930f761f6408480bf02d2230403a806502ba25e400580b9016e04941a28203204a2ce44e983050e6d05a63b9877113ca1d9c2ec83ab072e16341a385d102960e340b48111122540b617082e3129600c4438502b8492092c4a5802f108540a65c2840116b1409e125848701412d962a68b64a04b1dc43ba89e30ee627942f385e10d2e1a6427589daa0470d1c2c686f70e7a40863f6901f8ffa1fea80ec6990a36161437b87cb898e1f2c3f6501b8c5a2e1a5aec7730ee227943ba89e313b61a643bb89e10c1e27541fb8b5c8f331e043cc501980ea402a80bc70f160940562c6814ca02702dc1995011816e002a7cacf950fd93f7e7ef8332a01f2c9454681ff16194036007800aa01717841d5839f02c202c40af5009864a09fa803c58d068e40160a490038f421dfc401873ca003012c0054fff8172002a7fec693065202dc14342ab8c0e1a241554ffb808a04f27fcc80715f53fde21884149feb02e47f9c04500153fc614b81929fdf07e40ef4fed8ee217042f74feb8c4e1c1a7f4c76d0a2e168c2e84fe787620f920bac3970bb205d2094c129024a002a403c03f00f51f4e2e88757100e1f4a09cc1850b2a04e27f2c60303593f8e34285fc9fc3093410c4fdf807e002a09cc5b50bdd04de09c8005026d1a063bb84970d013f762ec85db07593f6e34582d49fb31ddc3404fd78f6e0e327eac3af07b13f1e7e3838c9fa71a0c3734fd18762002a7e7c03f00ed3f363c087de9f971dec3f74fc98ba21e743fe87d48f971ff43e547db8efe1f6c2e847c98fba1f227e3c7b5100f20244034fc59c42152470b4fc38ffa1ec27e0c5330e093efe1838e329f7b18041ec4fbb863a1a4c16782809f73139415d4fb7863a0b3c34982869f6b18ac3834b138c7e111a588cb1116260eb27d9c68b0bf93ec632085fc9f5f0d4412a83ac9f5b18242234fab8b3a1d227d4c37106593e9e1578fa5838a06b27c8c3af1f212b265638ac907593e8e34985fc9f430d1c7cb4f9f8c7a17f227bc3b30c8610aa27ac4f709ea17427cec75d0dd93e6e320832703ed3e6631c85fc87bf0ec41ef475b8ed21d6a7cbc76b0b1a0e340a687b71f2b1ff43ce4f938ede19e41c687e50fce1eea7c8c4d709653e3e3fe87e09f1b181c2fe4f8b8d1e17f27c4c0b300153e1e15b81ae9f0b17641d58397025a05ca7c1c5e10bb202ec05b85729f0300342264f7f87520e7c00f8019043901be2f583ab075201bc0574f7d889e105a7bdc01300153de600d800a9eef1ddc3b88668922705cc4894f758766006421f83da9ee712f424f4f71803a002a7b7c14102353db627984a09ed71a6c133469f8d3e127a7b4c3f50c593d9e18182689ecb1b9c5ca4f63818a2b7a7b0c5e70bc2006c00f84f09ebf05040654f5d97223d6e14882669eb30a4c1334f57885a1052155c7750ee60aac35f496580323d2a4a3c7770eea1dc44b489650c96251a7aac7750ee214143724f53807a028c04a4f5181760a1a7a7c00d0bf23d2a7a6c00d1e9700f40054f498eee1dc4118866a9e8f17ac2f383dd0819) (ReplayFast.packedGroup 6 0x2cc4ee87b28f5b1dd43b88a330eee28bc0cd812107520e9417f8a190c1e0e7c10e800d0d8e206c00582610f5a0ae406787b3806a1ec60518aae8f5b04841cf83a903360874029883d0eea1dc45198777145e0bfc50c860f170e29c4585851f001a1b1c40d800b0ee628d43b389c30d820d0c16e828f0dee2b5c3f680d50ef2236c3ce901486170a3c4e142ff873e0ea4090821d001a1b1c3b8881b0016014c41e821503ae1dd45198773146a1ddc51787670bc20eac1d28397005e00c4426807910f6060412584870142148c17187850f121e0c3bd87b30f261fbc08486f3017e1b240ae8111016e04a409382b905aa27c451489c301ca0cfc131870f0615066e090877110361dd45198777145e17841d5839f131a2e1430786111432256c0178029109a0fb446d819b201e0816805900102bd066e3bb8771145e21342438773146a26345398345048a04843b3805300f620f40508041008600fc3c387e30ef21fec39b41218ee21dd45198777145e066c00b812112b6184410281ab0c062e12102c7750ee228cc3bb8a2f0242256c308820517090a6e1d483a5073e0e5c11d803d036e002c06b826d057908163ba820503461ddc090862e840b1dd43b88a330eee28bc090895b0c22066c00b8773146a270c0d6869b0c0e180c5c341218336005c029818b0ee2206c3ba8a330ee628d43bb8a2f0ece048450c851f0906183c102898d032a06644e183d70d360d0c16e86f70fda1de43d8829b017e406c14cc7750ee6179c2f086bf0d821a1c2744205848a0d14102867b1f1e1eb2090c19b00a6062c3b88773146a1ddc517802f109a0604125848701421e1c3bc87ad0242270c0ca898d068a0812090c771006221ec017884d0eea28cc3b98a350d360482091c0bb001504863ba877114660b743b98a3506861ddc517824b0302066c00b818b10361d9c2f083ab074a0e7c1cb8523126602fc06088db02ba00fc4a187790f621fec14c826102420e343dc877b0fde1bcc364812913e2098c16a80e482431dc43b98a350ece22e44968121024627c451482ff0afe1ce245cc77110360d8c45c49438eea1dc451982dd0ee628d41a18777145e092c0c0881b0ece1edc1c68129001627c408f8363125924ce3ba877114660b743b98a3506861ddc5178487049606040cd805303160a6c3d8877912271e1c04e419b83161dd43b88a330ee628d43bb8a2f0bc20eac1cf89130c1e184450c895b005e21340cd8181126606544e183431286058446d82dd006221ec29180c102120a6c7e1879092871dd43b88a3305ba1dcc51a83430eee28bc308895b0c1e286405f829b0f621de43c8803110f6148c08449378c7a3d22499c19b0ee21dd45198777145e244c3078a190c22256c017884d0bc20eac1cf898d151a2e4402a860711b6058415b801b035d066e3b8877514661ddc51789130c1e2864308895b005e21343b98a350bc20eac1cf869b0d32270c5138195033626341f688db01c60582489cb850c061dd43bb862f03aa2e12483c6030eee1dd40e4862e918302e427548b9825227c241ec7750ee228cc3b98a35074a0e7c34b869b0d32270c51382c3017e038c06f88db10f605f42c68347029a148c171883b82121ff63ce87fd0f211f963be87e48fc71c243b88773146a17842ec839f072e0ccc2ba89f10e1e28a23e3c523204506861d4839f0f8e0684006821c8f8f17ac1d583a9073e002c3638195006e017c057804704311b1e1d4839f043a010410a43ed827e07e402a8081151908fe3bb87750c5e00c4316412f81ca03d441e80bf05ae1ddc3ba87730ee21d9c2f083ab073e08fc34b812f128a25044a1860f20461bdc45287ef02c21dec3f1867b048a092c480806b107504be11f869701ca03d441e83e701fa1f1c05f82d70bce17641d5839702ee05cc1f686c70d56230405b8287025e241c45c84b50a2217641cb83ab02ee0f8404781b8920f1dd43b886e691831dd43b883a5073e0ae400886e7008a1f1c7ff88b98eee1dd43b887670bce17842ec84e90a1a0edc5298a550c1e21c637b83ef0fe61f9c3e246c787ce03943bb87750ee61dc42f385d90d8e1afc34186870d1218b42868a5314aa183c59b82c717111b1e3ba87710bce17842f986050dce13a45ca80b9058e0a0c59c43ed8d2e039407e80bf05ae1dd43b9887107da1b0636385f30d8121c63bb87750ee61dc43b380c3148e292c524860f20450fb61f3894b072e17641d581730eee1dd43b883a5073e0fb415c8689016e0a1c0908b8511e2183c47943ed87ce252c3bb87750ee61dc42f385d90c0e1af434186870a1a294c4e98a54847f039407a883d01fa02fc2ec83ab072e08fc43883ed02ed21c63ba87730ee225144a18933103f1a645c843ed81ca02fc07a80fd107a08fc3b885d907560e941cf839702e60fb405b811f057a207c47180c1138d207e06280c311710fb61cb85d9075605cc02280e5017e03f43e383a5073e0fb409282c28f8f1dc42f385d907620ed4285881e87db039405f80f501fa20f411f83970bb20eac0b988710eea1dc41f68a49018a27321f6c0bf0ece183c5c887c70cf61f8c3bd87c307d921c602280bf0eee1dc42f083ab074a0e7c4108a47018a030c4e588f10586058408f8841802e002a41ec7770ee217641d583970906121423c8941109e28ec0448176847f)) (q (ReplayFast.packedGroup 6 0x210c35587730ee21ddc53483470b1a244c4a0877514ce033c440852300a620843b385e10bb20ea41cb81b50bfa08ec31d86390cca15bc4ea89f114b9068e5ae81a30ee21ddc006877514ce033c44082e30a46014c3b98a69104217ac2f385e107520e941cf8397081a00cc05181b7036a019c34b81bd0572181c0d5820b00be01ac11d800b11e216341a382410186291c35584e90bfa12943328fe6848305fc3fe41bd8ee21dd43bb8a67019e2204291817f0ece0e941cb80bf1ec5019e3b8877716ba259c48989410eea299c067888105c6148c0bf83a5073e0af415d80bf031604245c4879500ce1df44cd87a9048206f20d1c00d019e00e2033c7770ee206dc36480bf122625043ba8a67019e2204291817f0ee629a441087670416068c07b8a530dc217f40338a470d32278a033c7770ee206d405f8967001a1dd453380cf11020b8c29180531042035c14d800b0cca017c0338a3b109e048423b824701bd16163b987710eee29a42c6858511e2038c5234b5d874a2d741cf81c705752e261d2839717113e3e28282d496bb256c5ae4f6385aa1b244f14f498ee21ddc4898941019e22043ba8773074a0e5c30287b30d7a1a0c5c4c2d50fc52d761d2839f038e0ae253ac7750ee23f4a519c7750ee6135434386bc94531fc43c947a58ee61dc43bb8a690eea299c2f385e1074a0e7c3d2491392921dc43bb88211226205c2ec83ab072e02dc0b94913874a0e5c48982d512921dc43bb88211452205a517c7750ee6179c2f0878709d21b02514c7710eee20844a483970bb20eac0b98a2702221b243ba8a67019e2204171852302fe014c3b98a690ece286405c88f10f0e16341a3869702963e543794a27802a02c4005491392921dc43bb80cf110220843ba89130dce1a0c3468787002a002c0588a268f0f1dcc3b8877714d21dd453385e70bc20e941cf82bd09d61e1a489c0e512921dc43bb88211226205a3dcc7b9071925261d5803d1291244e3b88777019e22042f385d9144e02e42868912944f17641d5839702e528662f083ab073e047c0ae491381fa294a40fc7770ee217641d583a5073e0e5c15c826d016e03940b980f512811f8e07a80e48f6f0e941cf82bb01660b0a3d2c4f105861e1e52387e3139505ee05d82bc81bf05fc08480a10f261fc43c440db948e038c4e540d98ee61dc43bb8a690eea299c34c869b148e037c4e540cf801a014c3bb87711042036400583ab074a179c08780bf0ee61dc43bb8a690eea299c3b385e10bb20e5c05880b501a2033c0668173148e272c36088f11282161434c834314ea053457f87a1022a1dfc52e88030ae61c2439c40d987560e942f3810f017e1dcc3b8877714d21dd453385d9072e00f40bb894102f623c406d80d9103e291a0bdc17b007e010402987730ee21ddc534877514ce1d9c1cf858d068e05343ce87790f4a1edc3c3899b1226259c1708241071a0d9c1b180e514223ea413581bd031a272a489c7710eee00c40158a21109e090c48947878ee61dc43bb8a690b1a05ec029814d0f3a1de43c3804107520e7c02f8067109e048424080a1048e259c0e38214922712140be891293e305f408a85a91f92052a4f1c2e30de604243fa89e18fba1e5a4edc049001527660588ff2829b0d1c0a649d58eee1dc423f8477147522e605a84b0907b1ddc3b8883d0c1e22e241ec7770ee220f451049cd8efa1e2a4e1c01d07b51ff608487fd0299256e4e185f312b61dcc3ba86c1055a0a243b88b3912f21b9c16282649387256c3b987750d820ab435e868312f1256e4ad84d9096e2df44bc899f8eea1dc4341899e936f1c945cc499f8dca2636279849c92f32ce41d2839705aa2e5416380e492b7136434482ad01660a0c16282d1172a2df44aac4f90dad252e2398fe6929300fc0ba49438d8e002a499c3a9073e0874363807887db17fc1f6492d8a8e128246dc5f70d7922e630a896690f7181c0d6483d8c22255206cc7750ee6036c06c86c081ab220c367887c81a71dd43b980d501a61b0240dc3a5072e0b523f1c69b1ec5066e2ff862e8243066c3b8881b0eea28cc3b98a350242289c34c8b911086252c5a5830b87ce0ef2090c4b702420f045a5412186162ce40908b0d0eea1dc45198773146a1ecc4e1869b051e2e442728ada8f670e941cf8fb905710c2e090820500a60c2c0cd877110361dd43b9883d172217fc34486bd096e0f045a587b188120f5a1f6c7770eea074c3174205861604843b8881b0bc20eac1d4839f043a263480787b1109a0fb410288da8f6304843b8839f075208744c6900f033617ac1d580af0f5b074c3c0c22f03690c2e0cd81210ee21ddc3ba85e107560ea41cf800d043a2634546800f02c2236c02a884d0042008c31a42ff8f021e3a0cdc12107520e7c0cd821d001a1dc417f812103361b1c40d800a85ff1dd43b88a330eee28bc17f895b0c2229c412482e1073e0ea4090819b043a014c3b98a350bb20eac1cb80030f5a0c2c05f80b115ee05cc49681651f42236c03580cd00650c2e3ba877114661ddc51782ff12b6184459b812116160e941cf8ad705720c2a3d6c0030eea1dc45198777145e0bfc4ad86110242066c363839f075208742f083ab016602dc0ae87b100f10bfe090819b0d8e0e7c1d4821d0ee2206c3ba8a330eee28bc006800b05fe286430787ad166e) (ReplayFast.packedGroup 6 0x30406189cb148e09ac13980e501fa294c3ba87710bd6179c2f085d90dce144422f842507c2002c1e5844c890314e406e804d086611e405b83250ee21ddc031882107520e7c10c899b0016006c807447981ba0134088813f00c61ddc3b888210bb20eac1d4839f072e0cbc32184f708f20fb4058813502ee023c0f9800b003608721f6c7770ee2179c1d583a5021e0fb444044798eee1dc441085e707560e941cf80bf021e220406080c31396291c15c82bd0c0e1aac2fe414981ba044420787730ee21ddc53483470b1a05f43ba8a670ece0e941cf854f0fa21e0c3cd87f902921ce405f86970d360af44e544338a720374088840f0ee61dc43bb8a69068e16340be85e70bb20eac1d283970e120ca431f854f0e461f4434586910f060b54286879b01ca294c0a480fd017e0906087888081bb1ddc3b987710bb20eac1d2839702e6250406e8a5d022a090444080f501ca0fb406089cb08662c1431f87290e4609ac7ed44338ee61dc43bb8a69073e0e5c384870f142209ac19843ed8ee21dd43bb8a6705c6148c3b98a69068e16341e8c17d053720ec0a442418ee21ddc1cb85d9075605cc4a081150bce0e9414d40dd8ee21ddc2f383ab074a037412088810537043c06c895b15fd090606e87710eee0e5c2ec83ab02e625043b98a690eea299c2f385e101ee03d452980e504820a6c52384a30ae6143431f86e10e490a6e1718523068e16340be87750ee61d9c1d28397096e1a640618aff02922b0c36082ad0f3a10cc16a42418ee21ddc1cb85d9075605cc4a080f70eea299c29180dd0a721dcc53483470b1a05f414d8477148e1a6406181490f3e1dec25087cd098d03763b88777072e17641d58173128220841cf81670226284412080dd148e11e444080c307da1c24199804f07a2002a23cc7770ee2037452383970bb20eac0b98941022628440b385e7074a0e7c087800f017e11e41f6804f0e120cca06ec7710eee0e5c2ec83ab02e625040898a110536179c1d284771102043c3b88777072e17641d581731282044c508829b08ee220406c80dd08f201244ad8aba88f309043b887771042002a23bc7710eee0e5c2ec83ab02e625043b98a6910421dd453387670bce178429182e301ee03d452980e5094614342b986c90dc21c242fe84770d2e1a6c27389cb0c1209ac3d94477868e163439c82dda0421bca120c7710eee0e5c2ec83ab02e625040898a1102ce1dcc53483470b1a1dd453387670bce0e7c12083310e12159c05e80bf07da291c06b80d11396220434d82dd0a4603dc39c8a530ff61434219c7790d921fb437943ed8ee61dc43bb8a69068e16340be80630eea299c3b386990a361ce43fd87ff10061de43bd877f0f221f543e687a10ba213240a68433040a106451d847b08f2213c510802f005a259c44082e102110f463b88777072e17641d581731282044c508817d0ee629a43ba8a670ece179c1d2801107a2291c34c851b001e043c440801301ea030c4f187a501ca1b24360826b05a90f463b88777072e17641d581731282179c2f083d101ba007444080f714a6128c1ecc95b09cd0f463b88777072e17641d5817312821dd43b985e70bc20e941cf810f110203dc52984a30ae613a428684eb0d160c9c1e882b90d7d09063bb87710bce0eac1d2827701660394087824085370e7c1cb86430c7e0cca120c0f5110106f6027800a83472a3403187770ee220842f583ab07520e7c02b805b109e266c0578219019f011c00540678ee61dc43bb806680df18241ec406794d20d1c2c687670e79018e3b987710eee29a43ba8a6700c6272c34d800d12262504067888105c6148c02988210ece0e941cb80f701ea294c072806705aa1b2437086f30fda1de43ce81a311e201bc01f814f001602e43c38a2f0c0a1afa0d1c17f0b1a03040a6406f8bc20eac1cf815d0ee61dc43bb8a690eea299c03189cb0d3601ba033c7770ee2033c4408913128203dc529877314d21dd4533806313961a6c00688210bce17842ec83ab073e019428680bb001600f401f806711e20574037c95b1721019e09f80c101ce2a6a031c00d0ee21ddc48989410eea299c067888105c6148c029877314d220842f385e10bb20eac1cf806700c6019403782ab0d12207c005803f02ba23c42c683470482030c52380f701ea294c072850d094609ac52e87271422066e08a901680df019c00687710eee244c4a080cf11022084037819b001609b43f1419b807a2aea037c06700ca018c037800d0ee21ddc4898941019e22043b98a6910421dd453385e70bc20eac1cf8699148e13ac05d800b007e0574478819b0226284413587e283372bdc3788b0080cb1dd43b882d10d1e1b9a031c067001a1dc43ba877714ce033c44082e30a4605fc029877314d2208405f80b30b0a002c08487910f261de43bd879d0f120534478806300ba01944cd884f0242090c24080a080df00343b887750eee299c067888105c6148c029877314d220841d2839f0c1a241c1f682c30f6e02fc2c2800b007e010c0378a4701c623c41a3824080df1dcc3b8877714d21dd453387670bc2176434c901d15fe2dd424d85490ae22972033c7770eea0e941cf8b5d00ce241c0cd82ba80d71f9c3d4406783462d7400680cf0066019c0518f490c0a28cc5ae800d0ee21ddc41081ab041601ac03788f10242))) (q (q (ReplayFast.packedGroup 6 0x1dc43b385e70bc2401c2c6834707b2030c39e86110c1e1fec40187790efe1fb43d086f302961b3c4cb8a4112be287c02a805b09d200bc1e1884c81ab1dd43b987710ece21ac42f8883110a21f406a83450b1a0b6428b82dd0e7907a61d4839f03d208622c2c683133e12dc35e44c781623de21ecc2e30f8d081634185fc84030fdc01c40d58eea1dc406a41e9840a0aac2a783b10eea1dcc4bc86830d7e17f40ca81e9036907ae34485fc82eb0ec41cf839702ea1994199833105561a242f0839f0756057c34b80630eea1dcc3b8876703d6131c090895b08fe0f645468b0d11e623d445680db0402162412288310b0a1cf2332c175076217ac2f086850cca11dc31f844a88ef17ac2f084770bf9199634287090d2e0ec41cf839712b6199410282ab03d60cb2332c063024211fc2f0839f0756057c3ba87730ee21d9c1ec8a8d11e623d445680db0b121cd412288310b0b1fec3bc87e10cf6184430788a9005e235a263c5eb0bc2112c2268643048318142fe41eb8a9e07ac2fe419b848223bc4698119114905d60ba84c703361612120c241124e045450545858bc20e7c1d5815f12b60f643b9877111ea23bc469870f1731153e1d4839f0993181c10e44c78ee61dc434286410e49066e0ba80d90bc217642ba85730c861a1c0cd81f488ef18142264449876217f2219ca8915ee050456b419b87623e3410241758bc203641d887750ee617640ba8433089215cc1f686870336181c35e84a7024911260ba85e1073e0eac0af80d907621dd43b987710bd617643428448886705d42f0839f0756057c06c83b10eea1dcc3b885eb0bb21a2421984498e4a17c431f86bd0ae2112c25184a702920f8c011800a88670e7c1d482ab04261a242f083ab02be1dc47c18285055a403c1ec88ac83370e7c1d482130ee2403c4c341758bc20e7c1d5815f0ee217641cb819b02ea0aac2248477141610cc4694477873e0ea415582130bc20eac0af877108ee403c4cc4477873e0ea410987730ee20e941cb811711ea22b43878b2f152a07fc5884449873e0ea410987730ee229f45738b0515c607fc4ce89990e1e261a0cdc7730ee21a1439341758bc20e7c1d5815f0ee217ac1d4844907da282c23b80af02ea212c493811514fa015410c819a88ef1dc41f68a0b0bc20e7c1d5815f089203642f385d9074a0e5c23b8b050902256c578854715ea043c0b98877124e03d407b80e51f1e280a240c3b10eea1dcc2f585e108be109421585f10bee0f8435e84798786113223bc771141617641d58397086704540b9892687db0fb4219830706122c5a224c7730ee223d447788d30e1e0fb4219cb2f06062cfa1f6cae7160a0c1457540d9956617841cf83ab01b2057c1f6419b8ee61dc44ce89011332066c4c343ed808e01241d885eb0bc2112c0908149010a2db454683e108620fdc5a543d995f62a340a08ada87a30fdc01b429b80c61dd43b88a150c222542120c117022624fa102c3a9073e08720d1c30903c103662f585e107560ea41cf8045009602bc4ad816101b20526090877107520e7c546821901bb036c418805b107d036e02b8059115903662f0804d0345019e1fb803480c70e7c03185e107561dc43bb806711e205844ad8b91073e018c2f083ab0ee21ddc03388f102c21dcc534877514ce1a6434d80da80cf037403185eb0bc205240be87730ee21ddc534858d068e0904523829b00ce052c06c88810eea299c29182e307a203044e580630bd60eac1d4839f00ae016c427899b015e086410e81950f01068e2f5844a80cf037403185eb0bc2019c0a4c44b0409019e3b987710eee29a42c683470482291c14d80d911021dd4533852305c60f4405f85e70bc2019c34b84eb0182272c1d2839f057a02ec278801300c6068a033c7a10efe200c03340d985361dcc3b8877714d20d1c2c6817d0ece179c1d583a5021e03640a4429b81ba018c3bb87710bd6179c2f085d907560e941cb811102e625040898115142229742ba85710e4211dc440810f01b2256c26b8a91169e2dd422484310241090606e87730ee21ddc53483470b1a1dd453387670bce17842ec83ab074a0e5c34c851b053604440b98941022a29742ba85710e12126c39c87ff0ef61f3426380bf0186090214dc7710eea1ddc533877314d21a641a3858d02fa1d9c2f383ab074a0a6c440810f029302fc80240dd8ee61dc43bb8a69068e16343ba8a670bce0eac1d280dd02220524523829b1102043c05883d88537146c0be82e301860a6a1ecc7710eee037402688212019052606e87770ee2052452e8569009a179c2f083ed08660f6427444338eee1dc44108f7a87db15a42b687770ee220842f385e10bb20eac1d2839700063e0c0588f85021e13a427589411102181407a80f701ca294c16a850b0dc217f41fb841f07ad09ce2f385d907c2142a0a4c0dd009a1dc43bb88210bce17641d583970a7205242e385c90b4a16a42d18a3b1282294c0bb8089011e117c42789b10a16144411e80b90d1a1b2400584b302fa1dc43ba877714ce1d9c2f385e107560e940078013013e043c278878911021a5c3bd82e30fde1bca0a4c53901ba013409f87730ee21ddc5348273142204ec38780b7029109ce29c80dd009a044409f80630eee1dc441085e70bb20eac1d28397086611e405b813502ee120408783ed1102) (ReplayFast.packedGroup 6 0xe941cf82bb166e0a444e7423f804a2e1c58587730ee20e941cf823e82930f0c0a441c185c2070216cc68d1ea909ce21f804300f109261d585d9072e05da11fcad705860a5c4e741d580c61dcc3b88249049625ac0178850834300943b987710eea29ac2f385e1074a0e7c16184f1139e1a74525418d97222c3414b8ada81431f743c6402584e618340c6895b0d2e1dcc3b8877514d61ddc3b383ab0bc20e7c01283450342058447a823f110a0b8c29186f70fde1fc43c480a102fa018c3b9877107520e7c42880330496121c0ea83d8847f09cc0c6823e834309cc0c687730ee2068411f88848343014c139860d0d2e1dcc3b8877514d6018c3b3817f05c6148c37b87ef0fe21e240d0902710a106863ba8273068a06343bb80a1805e18ba013c77505b10096139860d031a256c34b87730ee21dd4535882300c61ddc3b383ab0bc20e7c0018013001a0a640b088f502fa009c51286350906147c0128021110a2144171824b0dee1fbc3f88789014201540d0899c804f1dcc3b8839f12b617841d5800d02c223d40be801104e6183434b877514d6018c3b383a9004e008c442885105c6148c12584870dee1fbc3f8878907b3028402a821d13390d163ba8273031a0b663bb862c84e70e7c4ad85e1075609cc0b0815d007e063434b87730ee21dd4535882300c61d9c2f385d9074a003400580b9143202dc4a2810f01ca221434182e30d7a13a41db82d9144a03dc1fb847684e70d143b8877304e6273c47a817d12b61dd4535882300c617ac2f385e10a120b8c29183d90c1e1844512896b081a00a401780d510a2014c125848701be028406187851496202427487af0a9e002c4a4894501ee03d452b89e51e8e06c451f89b506d61934111454f874a0e7c00280bb00ee065415c43d98ee61dc4284834511ea256c41183ab0bb20e5c56b83d90186292c2a7800d0b16002c05c84a702e62bdc53181151289162e01e8aae8a9f03545aa45098ee61dc44ad84fb8756179c1d284fa87b31dcc3b885e70bc213a41ec8a4a868b1dc43b9895b0d2e1dd453580630ece0eac2f383a5076e0d1451282d905c613ee087888489eb152453143458ee21dcc47a87730ee21dd4535834505c20b8c4b5803111090d161fb82dd12b61a5c3b987710eea29ac03187670bce17641a288850a4613d4308896b005e214412584870a9e1bcc364850914ae13ec51a83c31496030c56844fb82fa162c02b80a10f1e1f043ef84fb0ba1153e031848704961dcc3b8877514d6148c0be87ef0fea1fc43ee87890f2e02840848057018628d41e18a4a89eb1dcc3b8877514d60d14442852307ee0b740be895b0d2e018c3b385e70bb22b5c5bb86f701861fbc52587f107861f5c51a847f0b1613d423bc50b14ad0d161fb87730ee21dd45358063006225ac3088b5485b3120c307851f10e109ce0c687750ee60a2435f86830d1225e20c6c95b0ee61dc441187750756179c1d283970be6181c23b8345001a0b640c6899d128602ec252810f0dca221416a8272831b1dc43b98345001a11dc4ad8823075617841cf818d02ba120601f8ffe831b0d1430385ff001a07e430285eb0bc21204223804300ee1dcc3b888f505b21aec4e7895b0eea29ac031854f144a183c5858ad7031a03044b5802b11090b661a2800d05b1153e30385ff068a00343b987710eea29ac031802f05b225ac35d8611139e0634585448183f21dcc3b8877514d6018c0408b850c1e1844512802f12d50d16302895b0ee61dc41d585e1073e153c1a28161133a28d4546805b11e90b6623b839f12b60e9430387730eea1b0415c80bb0bfe18143b88a6b1046018c2f585e700160b642f984770ee61dc4411839f12b60e9430387750d820ae405d84b30be20eac2f385e10bb203540218949007e043c4a28575110a03d4392826b13c911de2ff86070c0a256c3b987710eea29ac03185eb0bce17841d2839f09d2292c36082b907b2183c3088a2512d61034018802f110a2144014824b00c6121c3b987710eea29ac171851b12b6208c1d585e1073e035402980df018623d40ae803f20210f6656b8b47097e2dda16cc40d13a62892139c2d913c907a634181758bfe17f20a6c6071f0d041e0be8347020d03963b987710bce17641d283970a1a0b5452b810301c9052e1178098820f1634801814c81b700fc51340d592b6035206cc2b90d8103562f085eb03d20e7c1d5816101b6041c1d880d501ca0e941cb80d902ea0d140a582d50d0611dc3ba87710dca18143b986bd078609cc20d844a829718143ba87730d1202dc35e83cd0015041e1d5839f0bc205840908a8d020e1814097c3b100260fdc1eb410796fa2b6c3b885e70bc213a45a584bf11c6016c4c940db82ea03642ec83ab072e02e416e834502422a345a5843116da15a409a848102ed03561d583a50bce043c0f4817501b20ec43b882c514ea035434380b905ba052c435834502420e7c2f083ab02c21dc40a58adb151a041c06d800b025e20fc0118988868b17ac2f0844c85bb1814519414b92f20aac1438325201d03561628a7507560e942f3810f073e17840b081e90d2e1dc42ec850d01aa052c07e88e682970b1453a85e70bb2143434b81e9073e17841d58161074a043c06a82d902ea04443ba8771029603f452a42d98ee61dc407e8a568297148c16b817f00c6)) (q (ReplayFast.packedGroup 6 0x60c0b9467f8eee19fa33ec7770cf90f561d783d487b70ebc1ed44b1876a12c2257c3b5095d12b61da84ac87a70ebc1e943e387620f8a1f0c3b107c112ce1da84b2896b0ed425a44238766108a215c3b30855043e0c3810e884b0ecc2124429876610a23a4c7730e911c1e3ba87068ecb1dc43b247058eea1c12381c7750e051c063ba870082e3060c0b847638ee21d8a3b0c7710ec11d7e3b8875e8e8f1dcc3a347458ee61d12078c3af01e106860c381a089ef013c27b47a78fe21e9a3dfc38d0ba23f343df481f8b3e111a3dac7b507191f061c687c10f7d202601e80a300f50f961d8846b07c91ffe05180908ffb151c20b47fb8e9a25e23d7c8090f5d1fe621a821c8297011c0a5458b808e162a3e3c7750ee21b9c16287c68fdf0b143c147ed8a92105a3d0c6410f411f9e29c84168fc7008404847dd8042002a3e8c22f03711f3e49b8b8c8f9b08bc2fe827903711f1e134864f09411f163b987710ada1a2c39147a18ee61dc434987a087570eac2f583a9001a02ba3dbc6f10da91ece2b4842a8f6317ac2f087a9841611323d2c7730ee2159c39147a38ada1c8a3d0c3270e491e7e034821c8f3b1e745b28af48f3b152c2a38af08f371dd43b8806314c218444b147978bc217642ba8793817215ba3c8c54b14151e3e3bb877300c6296c3868a048f1b14e425046538ee61dc4329864f14061c2c500478b8e9a1c523c3c54d082d194e3b987710ca627fa3c2c5390e291e0e17c82688eff152c250477d947a26ac3258a388ef707fc0f04779843e078a39ec44f0e6b087c33746798eea1dc4031883d0cf2184c51147218c96078a355c51b0eee1dc44fa864b13ed1a9e16282688cf71c2c20b46798eea1dc441e89688ccb1d3432b4653949a1c34527464f8e221c3c01245a980f2047c048457d92e219244b7454f95f60c245cc451f885a104a28dc64f0c9a018a284c54d082913ee0be80c305be042227ac6a70d6a17f2262c257015d11f62db876488ef194c30886d2886f042c0764433892216442f743eb8ede19e21ecc499015d0ee63b982f10d5e1c0a0b0c18502c108fe0f28fe08427095c10c41d5868e1cea078c0130c021ec2075c0f1000603aa0d0c2e9004d05ee29385bb091617ba0b5c3b908fa10da0a4c01b1fc9049e14882971a31039634383b5016a136425940278a56043a012c7710ee6009444289dd0ee21dcc0128885156605240238823075617641cb800f001602c40b9822f036a00ac04840259566052402387730ee21dd4535882300c61d9c1d585d9072e05fc1718523024e04243cb87930fba1fc43fa8789004a003c00580b5016602c40b9894501ca1b2437a860f0c2228944b581d5005e2144243809e804b2acc0a48047004e00943b98771104605ec56f800b00220682093c027004a1dcc3b883ab0bce17841cf80bf09e2049c0b0854e82930524093800d156600f43b9877110460eac2f085d9073e0e5c513800b016602d41968173142e25141f680e50d161c94393863f0ae1049e0068ab3007a1dcc3b8882300c60eac2f0839f0146002c42882130302092c243809f11ea1e140ae81291432049c4048111142e251453187a306c616a40b541498bc217ac013844d0291084e01380250ee61dc42f385e109e2292c0bd80c309f505ee3b98771004a179c01385e109e2292c3ba8a6b074a0e7c56f8acf0d3a12f44e7817b15a9052655987730ee2208c1d585e107520e7c51a8219133a2a34807805b002223d48058ff302bd009e0a48409029218040134149804a1dcc3b8877514d6208c03183ab0bc20e941cf81490426292c28d823f0c1e1844512896b005e00a401881d5001621444428181090e027c171878b0fce1e5408480bf018a030c4e788f5057a02dc0ae423f847e2d52109c23f16aa052401287730ee21dd4535882300c6179c2f0860f0c2228944b583c3079600bc0ea8031146a002c428888508fe06041718523013e1e3c3c587c10fce1f7c3ca8109017e13ac25284a714ae298c2be8fe882932acc3b987710eea29ac03183ab0bc20e7c01e8045008e057c47a817d0426183c3088a2512d600bc0ea803110a2221424382e30a46027c3c587e70f2a052408442138ee61dc42f08ab3007a0e7c1d5804502be23d4023800500020ea42848a89164210cc1f584d701de0aa4585821307b10fae559804916d2011457b87730ee217842ec8b770ae213d2170c44b07a908fe1db8ab30ee61dc43ba8a6b1046018c3b383ab0bc217641cf83f7144a120c307851f07d629c43e187c50fe21f9c3eb87cf002608fc4b2800b151201140248af702be2da447a8433028e05042e8854314c615c424d84d7098a292a11fc01305c2018c3b987710eea29ac1fb8a250c1e009441185e70bc202ec059823f09d601ba170c0630ee61dc43ba8a6b07ee289430780251046179c2f082e10a12007c304806f001611dc26388c088ef018c3b987710eea29ac512860f1566208c1d2839f072e11dc33283310c8208bc2fe8fdb0371199623b8af70a122cdc55987730ee2285c1838b8b0c82162e11781f688ef2bdc59b87730ee20e7c1cb84768a9f292c06188f48293030c0a48a4a8a132cdc55987730ee20e7c1cb8045008e142223bcb21065a11da284c32d15ee2c8423bc303142d0f660ff899c868b005481242e1804a2e1c58587730ee2) (q (ReplayFast.packedGroup 6 0x2d6252fc7090eea1dcc2f085d916fa15bc2a38a5ea05708bc2395029926e1cf45924fe580260f5a39ecfe50eee1dc40ef873d082d3f6e0ca82149f533ea47ed5027860a078a812c68b0a19408e3b987710fce1c8a810c1c70355287614b8190943707fc7f849538eee1dd450e89530c22286a80ec5e10bb2128c2b7496188e60f824a7c2c505120a0a14dc94f0536193c3cd494f8eee1dd43b989610c9e1c2c5078a130c22253a4b0c7730f1e406c30889610e1a253280dc7750ee6297c3868a06a02f113c3324a618eea1dc4530864f1429404e2f385d9017614324f5c39f072e404c19749e98c9e1dcc3b889eb0e1627a23d2c6910f4940567f384a909ed40463bb877108ba19a2805c1f9031d401e16a81b6a00b13cc442500385b20b52800c0bb09693ffe21884129feb078c28d84169fd7407c3de4aeb89e61b5a4b9caeb0c311df64b987770eea1dc43be4fe98de21d343694fe58c9e07827edc5eb0bc2004c1704fd380960cac0fb49a5883215ba4d0c9a10eee1dc44d289a89f9b12f41dd4fc9864a07da4a5c50d1295269632489a485330e941cf82b905313f1e3868f6a935f01140b9457d8eee1dc42be499183fe22e24c7c53905f21c9a4b9c51b0eee1dd43b889af0c9226ca2bec98f0afa25ca4c7c51b0eee1dc44c7864b13213f0e0ff818e97370c141344a198d362e6a066c00d014600d403c800b0122033450c4fc18cce1d921c5c2eb0e0906060c087d70faa2734514809f071604227dec001015e096c01c4fb9803e0f5a7dac1d1036d3ebe129867c9f5708ec12781b69f5300647ea4aa7954a2a9c2f74fa78d2215ac05c84b29f431bbc36a4963843e258a0ecc21f03b22b9a7cbc28903f2069a7cac1c9162e06dc0d682e51f1f0de416a4f8d8b8211ba7c3c3e707c53e160b6823501313d8e39c901f1fad3d6627c849c9eab12dc29c84b29e930b140db4b8b839206da5c4c1c9170f1a9c0db4b7785522a6a5bac56b017228ea5b4c1c7036912061da848096cb0ed47fa4b5d86a209341d64b5587c2149c2864b4f8de218624d8c693054626c25a3c531021d2cfe12c867c966f165c2254b2f8cfa2c8624683e0962f07240da4b119f8e1cda4adc54912b52c2e2798fe6960b0fdc4714b01896e2bfe29c849e95ef005c7a54af589f22402578c49d15d70f9c27983e295cf1a9c0dc4a6794ce3f9a418c40910610206162828280fb0204000807c95c71a4425984b109fa157256fc45713ed2b5e395872506fa11f256ac72d0e460d3c3a44ad1836218d2567c00d00712b0e1aa874895770bac3814aaf88ae0fe41f04a9b81760a124b3c12f07ee10b44b34a9587ee0f84227841300262a4621683d495130fdc1f14a7d80f209341ab821494eb0c0c7ac4a71858e09a2534c2c71ecd299e4278a3a94c71a441fc83fd0aba28ec259850309a217ba269c0b509a612ca52bc60509aa0f6a529c3e712cd293651e84b28abb154c2ae85ee94971cac3a4838f0ec9291e30283d69483135451fc4b1147b000c1ed4a3b8d2212d2052c0a500ed28e631c8174946b0ca44284a33891a19f2517c2890d81289e3c68726944b08a4511c1cd0369288609a818502aa17ba0bac68502e9287e16388c0942f152424f4a11896e127a501c8771fcd280600983f71fa927de1f883e093eb0fd41f047298e961c9e39485f70e4d20c6009883093e30fd41f149e5896e12724f1c6310c5a0bd44eec5290e0527561d786010bf9274e0078038939f028c01b49cb858a06ec0db49c3838e069a4dac6f10d4526c61888284935706e40da816d133f0b9c16a499d8a921052191c3170645266e149826486470c8c1d649978a6e03b24c9c2b3035d26262d0835b02c125c6114896f838606d24b5c44507b525a614486c292cb12344b2496790ee0f824b2c25d1fb1258e16281b892bf06ec0c7495b8fe2254620b887d89e621f24a4c549128b3df41f0494187ee0f5249fc2390369249e23583e092270a3c13249018982127247ac2c511e706e4478c21f03bd23be16281e311cf087c0dc48e3889e0f8246bc6850e7e1caa469c4bf0939230614882649173063c0ef81bb115b087c0da4241875e1a1412048a98606099c0f08289114b07e40d74885897a1272441c7db1015220610f82f903c521f62278fe690ef113c20948718d260ca4435c0b70509217e3428f8c90a300fc058814f0275213e29c8f7c8fe3152425047b38dae12843a585390e590b861d782e082fb05f47cb4583809a1eca27dc51d09f510de00784368403004c10043d180260f420b5c58302d507563b581d48fbf1dd47f547d985da3eba3acc7751f691bde3b686f68deb1db437a47578ed21d5a39bc7690eb1026e0c0809a8de71db4379417f8ed61cda04ec181013904260bf81088e731dac39c473b8ed61cea33bc76f0ced1f0e3f887c28ba31f7c2e847d78fb217423eac7d70ba11ef63ea85d0871b1ef41c647bb8f760e32426c3af12c9027e0c0809e8f8b18fc3e2447d8ee211f2425c7751f8113160c484c487b306241ec4273803209ca013c187004d01be00f806e847f0d2c11f414d80360532421c181204d20fe1d789c2907b0ebc421483b876a22e2418c3af1f79208e3b98faa9043006c7d3415d830a05721ebc3af07ad02be0c480ae82b706140ad415f830a057a213c3b3084d05de0c1817682e7) (ReplayFast.packedGroup 6 0x2bec05c84b48c2f2e343098b950e9a13cc7a486d68c270f3c5b685f30eea1dc437282d909e62df4309892d1731184e5be85f30be21dcc3b889de87770f3c5b68b8d0be617c43ba87730ee20eec3008b850c26185c5ca86e505b213cc5be84a10a72151c3918b988c2f0fa44ac461387ee19e21ddcb8d0776184c5ca83e917321d347a486d287d30f3c5b685f30be21dcc3b887230e4a14e417c8ff5164a1e841f446138bfe17cc3ba87710dca1b9c16c84f3058a2df44f28b8516961dd43b986c10512184c25f8adb055a099459c46138eee1dd43b88a45149225743248613146e3d1c4a943bb81022d2c5c685f30eee1dd43b885e70bc2182c5c8863507762e5437282d907ba139c5be84bd148a28dc3248a4887770f9c1e78b6d0bea17cc1cb83bf077a12dc25e84c308622df456d8a8d107602d400a84f307ba1b54005877d058a010401e8faa810317cc30486070c062d2c5c88b8516b2185c1dd84b7097a130c5be8adb05b220ec05a8b9509e61f9c59c87b7055202021ddc9570776251a4acc74d1731251e30483bf16950eee2f086090bce181c27384f1016a3d845c68603170a0f3c5ac83bb0c2e17d42f585d907ce184c1f0894708e6023400549578c12181c3018b8516b20eec30b8b4b0eea257430983be8c2f2e445a585f30eea1dc430b43bb8c0e2e44304860316b22e145a585f30eea1dc41dd86178de22e5437282d909e622145be43bb8c122d2c1e78b6d0bd617847d686071722180c5c283bb08622a3400b8b590bb2185c1f383e1139e11ca1ddc7770eea256451589570d3218541dd49598eee1dd43b98a2d12b2184451843cf879e17c45ac901117191f1e00a8f888f8b00540a780b101dd1e8e02480988da31dd43b9874d004a1b44250849d0d32193c25b8b91145e099a1e7c3cf16fa17cc3ba87710bce17644ba898515f61f142868b950f8e2ce405b87a317321d340128a550dae1274162869905062e4430282ad169612fc56d47a38be617c43b987710f451f1e5ca85f30be21dcc3b8826112fa25e417c874d136d1f164c28afb0be60f3c5be89750f8a2e6403287c7167126162f983cf16fa25d42f887730ee226145cc89df8f1a1c8a4c2c77f16f925f62f987f98ff209a24bac7750ee213cc27c86e517291fe63ba8771058a0b1c7b2478f89f21282390c1d702221dc42f085d9073e0e5c384854b061215cc1998a0b0e421e3a1e7c3cf0f4b2d6422f8ab28b0701342b484288a9f247448680fd10c50f3e2f887a50bea0e7c1cb85830a9e0ccc198804f084e02ec2fa85eb0bc2002c1e78f808a9f0e5c2f885f50b063ddc3d285f307520e941cf854f0c1218144c7821d0f62403c4ba80bb15360b0c00e800b009208ec4be47b1809e07d22a7c5f10a9e2c945ac804f03ea109c3d887f91fcd153e4c285f10bea160c3d2854e930f0c2457d49858bb20e5c2f885f50b0605cc7bb85eb0bc20ea44c28981130e075c4ef4987930e2d624efc23b0092024c21389a1814611324c3c5f11fce2c9402781f50ff21ec421347f98bea17c41d4839f009e13dc0fa842709561fe24c2c5f11eee2e324c1c04f03ed260635589a092fb15f455b4975873e0ea410a839706661ddc3ba87730ee20e941f682bb12fa261c4c08983130a25d43248a18931f010c21f84268e6b00cc311803480c72d64031873517312516105801703551fbe16287d08e9f0ec47cc426b8d221dd43b987710d7a1afc251826b0e4d1cd61f38b6d07c2113c39a8b250e9e087c3b9877103c6263c20b47e7858e1b523b3c7730ee21f9c0f1474f96da0f9c1f0844f07c613cc3b9877103720b143a78b390ece2df413487e785f2289a3b3c3a5072e400a3a7c2c509e61dd43b9877100ca1a4c5ca87e70e4e09ac35f87b717211cd62f585d9126e19043d086cd08e6162c59c87ef03711b362f585d9126e40aa241c011038e00e216ec011204105ae006848080c705ac3bb877316da120c39a8a5b0a8e193c5be8a0f05ba1dcc3ba877714ca018c384839f072e1bc43a686cd17222e344ef86870d7e24dc135832e8e6b1dcc3ba877702d6120c53280630e1217842ec856f0e6a2e5437886cb17222944343901d0d791cd62f085d9205a15ba241cb6d02d6018c3ba87710e1a1c2c1228b2516b2120c49b8b8d0e9a2e5416c8b7d0e6a2ce43478f6d0dc91cd638687750ee63f1c1338b9105121a0c35f448396b21c243bb87750bc2176452c8a0d0ade15d416c8325172a0fa65388b38848b1c2c38687770ee219ec2278ff503c61cd45c6416b96da0f9c307816b0e9e2c9453984830ece29ac216858914c22e3439e82450cee1fa45ac8fa916960fa43ed854112893ea67dc83d70032403a530c7090c8e19145ac8709073e0e5c1d888e30cf6105c29c85470bfa29845be8695065d29ae209844f14bf0f845ac47c989e61b523a7cb59126e2e341f184f30d422e5416c892d16f91a863a686d0885f1ddc3b88413082a113c32787790cdd05ae3078b6d14be05ac16ed02d172905ae1f3860f16da3f940298a5f205209143ba87730ee229ac24185eb0bc21d3c3a686770fd205ac51884471f520b7425b86a1172105ae3e48a730ece05ac3508b9105ba2d2c1f4842f0fb53f963ba87730bd617842258a8d146210c47f28b4aa0531dd43b9877114d6297c8168b950e9a40a45c6502d85b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce416c81d8848b1dcc3b88329144d076659280cd1732091458680d30ece22b40ec895e85b30cac5134245819a2e6404087750ee609145c886850d7a12dc24e80d381a613e45ca424581a62e5427c806381a62e540408907170a018c378861913961b52069c0cd17322d645b680810eea1dc416c868b16fa1b9427984111722127425e8967169503365ac80cd01021ddc3ba84010c5903361228b250f9e2d6406982d9172a0914592808116da17ac2f0874d0efa16142258121025e03322c2cb59076210be02088168537006c0d640d3848a2db40698b25171a0a6c33d441181021dd43b9858485372db42a3893716fd034e5b6829b16fa10bc0068647048a2d641d88b250082002c5ac8b6d0bd6176424f84a109e63f9c2278473082210b425b808107b62d2c25f84bd15b62e4405180d300f110be2178b7d16da17ac2f0844b0102105424f80cd096e20f441f8b9109822b6a33dc7770ee218f47be8668885f2db414dc54716f909165b682450a8e153414d842f0032185a217c5eb0bc2112c5ac8081025d0a6e1228b6d0eee1dcc2f585e1088e0a6c06681210e1628b42098649085e2e3214dc24516da15342a3829b002e185a14dc5eb0bc2111c0eb8b85048a2db42a6808100c61c241d4839f042a0a6c006867b13d200bc7fc467b96b20ec41cf839713d63f7a14dc1d7170a091429c870916b20ec41cf8397053627ac19984a9807e205a122cb6d0e1217842ec82450aea15bc33d84a902d60332254c2450e122d645b685e10bb215bc33d8417089e3f9c80e84a9085a075c1d8808107b6007c00685fd201e1cf4322424596da10541228b7d16da2d642bec417089e3db47f342458e12075c5b6857d019a003436684810f2e2db44c382448f2f1dc44c38a0a8afb2d64040857d0cf51b361cf839709020cca33dc41516d915f6216812e848b091438943ed8612078a1e7c6411fa50366504811311d902061e78b6d07da17c43bb8771010219a4227851f0be21dc43bb80810cd2113c2f9902301b22e621f4c0b51f210366366857d0ee217c43bb80810cd2113c3c383e915f600342fa80db007e18143ba87730bce17841d2839f09020364005457d8ee217c43bb80810cd2113c3c386cd07d217d43b985e70bc20e941cf857d0c022d2c5c88afb01b606342788adb0586130c4e2867b138d15f63b885f10eee0204334844f0f0e1b341f4860b0afa2bea366c5f10ee21ddc0408669089e17cc81183e9002e2e6420b854d0a8e185e57d848116f915f61cf83a90c12085400c86050be21ddc3b880810cd619a41e785eb0bce17842ec8807007e022c03f8471029e0fdc24084eb07a90fa62f887770ee20204334844f0be6408c1f48b9907da2c94807873d01010fb649b808087d3182406687710be21ddc04088770cd103365a584311519020606681c7010103560b98090819b2d641cf83a907d208540668081074a188c01780290c2e0f3c2fa87750ee6179c2f083f70c162e3406a8807201e15f45b28045001602c406c40d5879e2db41f48b250ee21dcc2f985f101aa1c8c39282f90a723fd45c640d5873e0fa40668081079e17cc3ba8771072e0ccc06a86e50dce0b6403284f307ba06c41f6898117322dbc4968b7e81ab17842ec83cf0aea0fa41cf8081019a188c1d483f70c16085401786170bd6179c06a819f00fa11cc0ae8fe701ca143206ac0d50d8f2e345cc86798e9a2e521f4cb590d8e0334040802907ee19e41f4804715650fa65ac83cf0bea17cc2f887730ee20e7c1cb81f303ea002c36680b901763f9c1f483308d8f03340408b5907ee19e401483cf0bea17c436380650f2e07cc00586cd20263f9a3cbc06516b217ac2f385d9008e252a363c0cd01022d641fb8679079e17cc2f887750ee61dc42f585e70bc217641cf83970f2e011c02584730ae23f9c391833103e206c43634797819a02045ac83f70cf20f3c2f985f10eea1dc42f385d903e61b340d88fe70d8f1b9c286467981020334311860b074a0ea401780290c2e17d43ba87730bce17841cf821d128624cc069815d0902036605b84e901b103361e780cd16d915f62f585d907520e5c239823b0af9067e0068808819b02040e983cf01021ddc2f585e1033e18143038447019a1e6c5928b8d169619e48078a8d11e610c40d8812112da192c4c54679801a1e5a066c3cf0bd61764066896116b103361cf83a9043a1b1c10a85f5045e03320cfc0810cf217ac1e785e11f5a067c0cc860916961e5c5ac8a8d11c63ffa3cbc5eb0bb22d641f0880908e519e6586808103761e5c0fc879b1722287433c900e8f370f3c2f885eb0bb22d641f084730d9a011c0f946798c16014c52f83cf0bd61764227846f082e19e454a479792be020233cc7710ee617cc2f885390e460f3c2fa8adb151a2e6426b80db0f39185e1e785eb0bc2184e1e2844687d31c8c1e785f30be21dcc3b885e10bb212ac3cb857102621c921ddcfcb0fa902065ac8b8d0c262e5404083e9173102065c680810c262e541dd83cf16da17cc3b885e70bc21764384874d004a185c33c89470ade1e6c5c286010bfe139c5c886991485251e3098b95079e2db42f986790f160be43a687770eea0e941cf877d096212dc4bc828715360b1435d8b9105863fa426b8b85169618d43d0c3e7077d1df605d89788cf314e42a3854d16fa) (ReplayFast.packedGroup 6 0x18fc3b98771073e0e5c39187250ada0cb2032c063004a18fc1d980811f45009603182450bee00948088b58804b2e3412280250d062e541cf839700ca09140128689065e01c40348b990eea1dc45928b39060a1b4413486cf142900965cc8065048a17dc031839f072e2e3401282f9065e0ccc13c868f009a2e54473878b0cca14e4227842a804b2e445cc8b8d01ae193c032824500c62c94182830916722bec34782ab009a2e54071802504de2e1437886650d42113c2798fe716b109be04087770eea18bc48381bb03622c340c6c27f02430a240c84025973201c40128b8d00d2126c12285f700c602043bb87750ee2179c2f089b30d321bc433289ad170a113c273862d0786109a071c071004a09143478b9500d2126c3b885e70bb2087c0dc826f0a1a13e434f89c881af2e443ba877100e22854012806909362e6403185e70bc21a6434d86ab13fa270402684eb01c6035c3c2813a80e301a45cc8065048a1dd43b9839f072e1b1c341868f065e2c9459c8b91060a01c40328b2517320914363868f16720c14034868317220e7c1cb832f0936018c1d987750bc217641d2870b1ed6406c2b9869f009a26fc15e84c7057501c650987750ee209a416286eb04ce13cc34e849c80d309145cc806916fa1a3433c8b8c80d30914034868d16f901a60348b7d004a01941228b990eea1dc41d2839f072e1a1c34a832f164a2ce45c88305120e285415d869b138101a60348b85073e0e5c032832f048a2e643ba877116fa1a1c5928b3917222e5418286f1142901a6122869516f90196031804f048a17dc1d4839f00ca07cc0348b69043901a65ac806503720914031804f0bee07dc13c83b300d2002c40d86e107c60f9c1cb839f066204c4214842d0d06044421f861716963f345c8406980c6013c12285f700ca07dc1cf81b904f20be40f981b50752065c10e801500d201c459c818d04cd01c600a80710241092606c893c8243018c040827304160a62039c11511a101961178b590ece018c027824517320ecc5c68065001609240398b7d0d1a2e543a6877c80e709145cc80730d1e3e0c13e8b95202613e4329407396b21d9c5c6839f072e2ce409081e5066202c41d58adb00e60204144828f035e2c32090cb590ece2e34031804f048a17dc3d88121093e2ce424d824517321dcc2f085d907562bec2b98791060e406c504874d0d322e543418b90875709145cc80b115b613041d58b9080e72ce4039826687571a0c3fd8b94824309142fb8b9900c614e42a5842915f6406409b40739732193c24f406596b21d9c5c68063048a17dc5cc80730e9a2e5403286830d1a2ce45c88b7d01ba04843d88f7f169612f4352870d04cd048659c8b9101ba0be413340dd85260a4456d801b161901ce11783ab043e01cc0f2800d00262a34031804f048a17dc3b885eb0bc21764226842902421c842b9812b01b901ce031804f048a17dc1d987710bce17842ec83a5073e1ec47bf8b4b0e422df403984290f9e005c3e9857301b62ce456d84e90d1212fc161818d138d1f4e5868b7d1696018c1d987710bce17841d2839f04c21e4406d8adb057213a425f828f138d1f3e1d4839f00220872039cf7f0bd61784039844c8f232e6457d83070d551c865ac8767171a2e6412280630d1a405480b8b94848b018c1d98081048a104632185fc848b018c1d98081048a18ec2fe4245964a2e643ba87710bc217641cf8397171a09144f582ab16720c14390841115f61aac3be86e502e612ac0cd80b502b91aae57d8b990ee217842ec8b7d0ae61e42208c0b9016225e45be8adb082225d43554721964a2e645c6824505562ce418287750ee21d345ca86a70dcd1aae4808b9085572e6405d80b716fa1c8457d424580c60ecc12282ab043e22b455980490016008404a42ab8556091435582f9050e0b145c68b9900ca2e543a68b5915d63f9a355c1e316490aae1228b8d164a2e641cf839716720cbc18286ab164a2e648138b38848b2e6459282ab16720c1412287ce8f371e6c4d347cf964a409c5cc479b93521c2c4d142ab8f360aac5c8844f171a2e644838065170a2e547f4879d92c619923cdcb8d17321e6c012874d00ca2e523cdc06301020ecc2fe839f07520854210879b201e3d3c559479b97321e6c3b8864f0e1a26623cdc1e116491e5e18282668ecf018c31d90108e9f071c0db473d8982127a36ac5b106de1f4a366c0810bce176436690251f611b36040867b8d223ec230cc68b1f61146e46c892b022627ba16cc0b90ad604d2135c88911fe045c47d41d991fa03cc43440d3814600d2066c641065607d2031c0cd17322d645b680d316fa076403180bb09e6299a031c081019a2e645ac80d316fa1a441d88fb1164a076403181b911023d42031cb6d010203345cc8b5901a62df4348874f171a076405d83b11f622c943b9877105b214e43938a3b05f209ac0f081e3172207e428d806308262acc8078585885a067a16ccb6d010203345cc8b5901a62df4348874f171a07641d88fb1164a10542168417089e146c7f381df156609ac0fc8b9100c6067c80741d996722db40408b59076203345cc80d316fa1a447d88b250e9e2e340ec85390ad62bec1818ff4848b087c57341d9967203345cc80d316fa1a443b987710e4e0be43fc40d3819a2e645b687730ee2034c3f88afb048a)) (q (ReplayFast.packedGroup 6 0x274450389bd0e1a281424383eb0e0a298c36486dd13f21d6c4ff851511050fae306862b07d6279c3f485210fb51c362f683a70c4e3f62325c5e3073a1c243a38183030a066c12489cf119628241a3891f06de062442487690bda0e9c323867d140a192c12584870f36061c43a81891092060c48f817901ea27440d8894d05be027e04f89cd0f7509260c181850e221c3412449cf83060614385807380e624923efc0d1021d1886168868f0c721d747ce86e7139e14a43ef8fbb0506000c00480bb016606e40db85fd04520bd431080691fba009c0c4850b0d0200d41ee86688fbf1a3c16886390eba273c3738ffd1f3a0bc45758a730e460c742d981b70fbe1ac42fe83b3076a15c40dc85e3045201a2575c75d05a21a3c37386af036e1f7e168868f0eba1b9c7ce85290e0e18e4539831d139e22b431087df039a17f433480691fba0ecc1d885ed08e129ce168868f0dce14a414082871ea21c9439680090d5e29cc0db85fd0c4226a24e7c311139e0d541404ae783a606dc01c863305d20e92571c0050c7e159c30b84ad0b2e2b6e4d68070959f093410e4ab7931a3f9a553caa719fe12fc6fc4ab3816602dc2e18173071e0e441bd837505860a02553c4bd098233d254ac0b7061e0a12546c30d050a00140fa4a738b66142a535c76114721d92533c5bf02e5299656780ae907f190c41f4a6385e21acc3834a6189b613840384a5f87c6122c7f34a5b86a20ae252cc429091210aa52ac01307a9294614484b701dd29261928758948b17143b0496b803225aa521c43f084928ee1478a378326099c0fc82f903e91dd631f8ad4835f0dc40d7877510f51a76244869104f21a4451d869d096528c625f849e945f14147f34a2d8c7610aa515c3f50c0218c2513c00300f1288610f866494331d743344a158312060c0494a138312060c507c45f01251bae05b86ea941b0a3c1334a0b8df21afa4fec5e90bb617b42f18aa7097e2ab24f7ca290f7127ae1a3873893d31a2414149df889e024a4e7c69306221c924e4c1cf11c600ea4b2c48f12c9271e17682e5036d2716034830f05a9270e20083e0843700cc01c84990989085e10b839b043527061d0839905ca08640d349bf807200cc293849900e1144e125848707d5143e28985d50a1d26de17186f29367152c24f49af8bee06e40db8283050e0dcc12782ed054e01a24d6c52d0a4a0f8a4d4c6ed0dce140438342758be609d40d742118ba6177c239420f841e084403449a7807a08d4048837b03710376024845f084d01be1d883dd01ba3ee42cb806e93333f9c336866f0c720eaa340c68116423f624c5c63b08ca109a4c3c1c70022180c58b8985835a0b740db837905ca00924c0c609035925f600888e3090700cc1ec848292f3164c3a3497586fa1d8a49bc81b05ca1d3a471c2e9036d079649b822503ca238a4b6c1f503ee08241038967845a01a249bc1c90c0600040d581e7162d238e0e481f303ea2e2c0d4822d05ca24da14cc20b03e607d414c88e292cb094404580ae92c3174c226495d8c860de41b8898292b30e043fc49578e4e1cb4342874892a717041be8760929719a44a3c671128b094c7ec40dd81ba16ec037852500e113de321883f09ee250e1f08fe701c716cc07148fb88620ef2471c0170416251447188fb035d24de1a4806892673fac39c49078a8e127a47dc34911f523fe195813a91f7093c03441618b3e0582473c0111f49238e1058017128a0bb40d7467f892e19fa46cc011038e21da456c239037122062cb807090ef06ac1a881ac907f013c213483d891211ca40dc0111385202600b89c2900f17043b147fb869a01da3fcc5c11f811f66023822f0c7a1df63be858a8fa7159c51d47cf83ee0d2c0f947b183a606d23d2c63d0ce1038e29380e28f3f0c540fa4777836a1ddc0fb4791887a0fcc0384785809e190c4c1877d836a1dde0f983710eeb0b9c390477383ee1c840f9477186ea05da3b3c5c30b8a19c23acc6430f611c8612a834b00d11b460c4818700221b42375c183030a0c9409946d1838e00ca367c18903061b3611780908d8f0cbc09946ab8d2a12c2354c23103711a7e2df81708d3b149433cc5bb00e1194e3ae86e48c9f19ac33889650369185e2b384288bdf1a4c14245eb84ae1e7a2f3c6930505178601e80a3001a067c03c835702b9176636e8aba8b9f14a4382455d86a20d2c1cc838f05aa2a6c28644338b9617342e7870d06ca3d8a203c2f50eb10eae2de83aa875b025c04a85bf06f626ba1d5c37d0dc61d821d4c689054e0a021d2c537021d0e7e32d867c872f3f6433e83378e8e18e419ac1750e910c8e007800d02c10b0629b87068353180c0d442bf8d520d542fe86390e8d0aae086840700690a6602081f306e607d213cc5910b2e12ca139c1d1059a06da012c02516b909be0128a62848b009451041dd804a2b8a0bdc0250ab904e6012832281c7009421940dd804a05ea06bc0250271020601287d880e300942f74069804a0eb2032c335071e0cda031c2c107320afa012c0d7161a018c0328b3900e20094034868517222c940408269058a099c473828901ba22940ee40d780c6019459c8071004a01a43428f5c80c7019459c8071164a009403187730ee20be418187270ada2bea038c02516b2018c1d980710d9a3f9a038c7a500c501a60328063004a) (q (ReplayFast.packedGroup 6 0x44c0c48839102a0eec04d8179030a0e742f18223073e0e1416b82e305b6244449d890b0e1a24e4243854503360ee436486dd126a16ac3ab880b0fb60fac2a7c6af0e910ee60c18185022620542a2819b031220e4243833d0bd20e8c0bc83b90e0a2aec1f5893d0e4e183434b8b9d0e72200440187e50fb61d5428945458bd2176c1d183950db61c145358aba873f05fc0898183073e0d841af89050362244228dc5ed074e197c33e439f82fe044c1118189030620e404d8179030a0e742f685e3074e146c11e824b120a24e41cf867d0712191c330865f125224bc0cd8957090a16b43a3873707d6220a29ec7391279146e0bf8113030614f448583bb02f2088c19e87b914521f04402839d0bc6146c3a486b9018624c229ec17902fe044c111833d0f7228a41dd80c10211030e06181088a3705fc089809b03060fac0ea893c871317b41d386291fb10d8e242833b8212090e0a0809c8447060c3b7876d12721c3449d417f877606240c18179030a0e742f18187113a20bc1b1817f11da1d2411186af0d5a22dc07588e106720b6c062851d14de0bf4453870d11d2092c12142fd848e090e4f781088447178c1ce818502fe23b43a387490d0a060c44e836310220eec2f683a711d60b8c29182231fb223a4121871705fa0ce445b86b70bf90bf60c28189105e121c125852305c61db434b85db02f20e543e087f70fd626dc36487650c8e19da121c185031220bc1d385ed02fe23b41dd88eb05c6148c1118fd911d2092c3b685e3073a1d1c3a48685030622741b1809b02f21cb40cd863f0c8216c459182fb0f82203439b8649082e2daa111c18511d61db42f1839d0e8e1d243428697030622741b18189105e20440bc85ed074e183451c85ff0dee19f43fb88e904961f0419d8339115622dc0c0872d0c823f6c31741818bb60e5438b81e914d505fe0c18185113a0d8c0c4882f077617b4397833f030223ac17e872702fe18341118243047a092c45588b111d2197c59f42238e5e1c9c29182e30ed606142ed8179072a1f043da87f70fd61ebc37a86c90eca191c3138f9311d2197c11188b082ff1cbc171852305fa1c9c3b58185031220bc2ed81790bda0e9c1ca8fd911d2092c24387c10fee05fc37a8f930d92191c3b2417f900a06141d385ed1fb223a4397809b0306178c30788d502fe1cec37886990b122e4c470851b0d160f0c589872a85fb026c5cb41818e5e026c0c082498e4e2e5a0c0c72f0bd2176c1d1839503021d943b087030c721a1439541818306061444e83bb0db603d445f409b8bb606141ca870901361d840c086db0db2092417e83bb0712044c4728103117d0e260c1891101fa24d217ec183123e27fc08189d084931c242f1839d0e8e060c0c3824906020bf408a854e85fb060c0c2889101ea22ea124c183030a0bf20c0c09b0bc60e743848747030606140c0824905fb046408b870f1145092638485db072a1d8436487630312061432582fd04920e2408a882d090e11ec466865d11890926180852305c6178c1ce87090e8e01cc3b585450a7a06240bc81850bda0e9c12487db0c1a1fd47ec86f30e661efc28a8115105a092c46645158312060c41a824b12410bf638483010bb60e543b186470ec21b2428a82fc8c97060c0c28923022a233a039c183030a01ca28ac189030a0e2408a836b105a22bc243865f11990e260c48183106a121c23d89210cba2462180c183030a061c42b811510c50bf61c383890a8a14f40c18179030a17b41d3852304921f6c30687e91fb219dc49081151199060638485db072a026c3b186470bc60e743a38189030605e42f683a7030e06047ec86cb05fa247c4248a0910ea281c502876b068e0b8c12584870a2a05943e042fd8312060c0bc82fd06020eec089893b127a20e432589388d9706240bc8185030e232c47688eb105e217447482fd0602192e3b582e30496121c3e085158fd619da0c0c7090bb60e5404d87610d921d8c2f1839d0e8e060c0c2860d03020bf418085150c9623ac089893a8c970eec36481790eda0b8c29186f50fe61fdc3f287c10c9609240b386470312060c41c8513047a24e432f89048c97191c0c481830c4e044c41c851308f624e432e892e8c4f191c0c48185105e144c23d88e90cba237228ac3090bc60e743848747030606141f5881111da1cc45c78b230c7a07a21f5c1130b1a24f21ddc183030a061c433811310b909263b682e30a460eec37a41818c8e06240c18179030a061c48f88491412232c43a8a070ed6163417185230dea1fcc3fa87e50a26281432e89f30b5e11ec3ed409b8bc60e7438487470312060c0bc81850bda0e9c0c3819b0ed209244e7891f1092282446588750b62163432583eb0496091c502894d1fb2189c3148a0713ce148c24287d7030227340a0809a87d7061446585e3073a1c243a38a090b1a0d1c0c1891f0b620dbc0c38875031221243b481790bda0e9c1f5838d0f8220343ad86c90a2a28147ec86cb140e18944f384850a421efa365c1851196178c1ce87090e8e28242c68183123e16c40c38875031221243b481790d96148c4ff87db090a11ec4f389f307ba2d5a28ac1790f821fac0c38875031221242f483a3090e144c3df860d0a461c1450343eb8306247c2d8836f030e21d40c488490ed217a41d1817905be0b5c17182db129a) (ReplayFast.packedGroup 6 0x228c30681891056061c42983a3073a03641c488a1110e0b8c34d824703822234084818b017e0b0a04ec183030e061442985210a46224c06c88a0812f01cc0c1806b0232045c0c2880f0bda0e9c33e8fd90286228c19f876b0c8e0624415818710a6026c0bc85c908f6121444b889301be198406c819b111622841b2823d05c62c42039c06b013606240c18179030a0e742f685e3074e0c0404b8813112220d40b280c30c960b8c04e85c9090e11ec49089190cfa037c33083970c8e066c481807306da08f41a38b10813b01ac18080c30c96148c17181650306061404b88910b02062441a809b02f217b41d3809d0336169c3ed85d11016030433e86470e6e0e1c0a340c180d60c04061864b0a4605e40c18185012e22442c08165013a066c2d38180813b01ac18080c30c96148c17181650306061404b88910b02062441a81790bda0e9c06085d1013a19f40bf409d82ca01ac18080c30c96148c0c18185012e22442c08179018217443cc82ff0fb61fd41718189106a204c2f683a7037e3f6428d860d0286240c37b8073047a1a641b1809d1236051448a41bf8306025c0b2806b0602030c3258523030a22442c08179018206062e882e3031220d40bfc515028f1e6417f833a818301ac061864b0306061404b88910b020c0404d85a30a8614fc2d2891d1232037c4908147018205fc5cb817d8eba05f20bfc18307ba117448a860f16cd05f62f485db0a2103062918183030a224440985db073a178c1ca87650ec61b2436f81670c7e1cac2fe87490d6e1a5c35a8909136e246c06087ca82cf176c2f6846f0a0a2d8a0a3c097030601ac2d2891901be14542d1891d0602030c325852305c6062441a81851122204c2ed839d0bda178c1ca860d028e1d943b186c90dbe1bd43fa8223122a0f747c6863f03d21d2439541478c1a025c0c1892100d606144488581031220d4409809b0c8e050c28980730fc2407c0ea40df8bda0e9c32e867c818705940c18097102601ac0c280df028e030c2d185a7123a027c0cd41658306025c409809b030a0e742f685e3074e1dbc3b4876b14ee24840cd89251fb206043a441478306025c0c28891102601ac18085e90746147428c85211236247448a809f0336036428a8145028e1c143838a630dba1ab4484890d00e60d0c06082db06d205f20a3c0d90a2a060c06f8189106a183431588f705be02743c487a7037d05160c18189106a061444885ed0bc6014c02b8479122d03662f683a701b1037e0c18189106a17b41d38487090a248448a80d98c4a3f62061c06b0306061404b88910b0205e43ed85d110061e640358183030a025c44885810602026c1ce85e301861a5c3a481d500e5030e0c1818511220e742f189eb124a1d2435686af1236242416d80c2812f01ac079830080d7060c0c2806b123e037c502809706de0dac0cd851b1345025e0c2806b1196060c48f88190bda0e9c06f8a050cfa3f640a180d9068e1634323818710ea025c503852305c605fc0c48849013605e40a2819b0b621cdc405880d0fb61f0423d823d13e619844d141458bda0e9c33e81891092060c48f81790a3619744d189f3047a16bc23d87be82870e742f1833681bf061c0358875012e281c29182e302fe061446581891092060c48f81790496121c0b281470286051406f41658306059448f414782ce121c12587bf071a051c0508842812f05fc0358819030e21d40c288cb031221240c1891f013617a41d18179073a178c17e809705be0b5c16d894d13a226f43868545140a066c24385b104861d24381840701b21b244f3858d0a421b52121c18710ea06144658183123e05e434b86b30d5e27e406c85870a3a24ca0bfc06b1032060c48f809b030a0e742f685e3074e1dbc3b4876b14ee28140cd80d90e2e0cd47ec409780d60cf417e8097030e21d40c288cb0306247c04d8179073a178c1c68fd713c2407c121894d09f627e40bf874901b216340ea424380d60cf417e80970312212404d870d0486121c502433d9032060c48f818506de0d9c0cd854513a10bf60c2806b1196060c48f839d0bc60d041a389bd0a9e0362121c18710ea061446581891092060c48f85e902f20e347eb901f0446279c203817f13f2161c28e81670f7d088e4f080a10a420d8a0bfc6970d5a03642c68738812f06244248247049625343868a0480d7026c0c4818302f206141dd817f02260cf440a883900d6171c2e685cb0a3a14642908523126224d4494893b012e027c0cd822304861f04123824b11f20e2449c42438bd2060c16f82db11f2242c3598406844717a41d18183101a20143ab86c90e061a5c356853c813f17a42ed83a3072a1b643828a6b0e05025e0c18815030a0d7c1b289110a8a066a035c18302fe044c0c48839102a0cf41dd809b074605e40c2839d044623e412382df070a066c04b89390ede121c04f835f1222151449d861100d6037c04e80bf01821e244858fcb0f4e1bdc0e0869703160b0a035c2df048e060c0c2839d074e014c02a814104d6042410e8795031601ac0e0409f85be091c1c682fd0142090a04bc189030620e40bc85ed074e19f432e851b125e025c482847b06c229b404f438587760b7c0c48183022620e4123833d02f217b41d3876906ca0bf43e0838d02822034050809d0b92121c39b89390c8e19f2111c18302fe)))) (q (q (ReplayFast.packedGroup 6 0x1dc03d859f02b91b360348fdd0bd2142a34eca53077916964e181d3036a06dc13585a484e300142f882710d3a0d441a481f48d97010c21d807108a6109a364ccbb097a32d235cc489088d1ad621584270b6616442b946b388b610ea357c3510429017600a852b0a4e03a402e80348d5706140c480768d4f271c034427180c617c413889c703ea0d44161469d8166271c15d469b86a20d243ac4699817602d40314679860619de08282688ccf32bc25e8ca68cbf1a9c479465d87260e840e690068ca70e04373444183ea1104315844700fd11060fa862b00fe125403b443b88761102325c1b9133e06d2313c1d3036d0fbe1dd83ee8c230fec01a411986e2184208bc5f30c4d045637887e682270454089888d022e242a089c1190225045645989bd022a2422324c3ff07c518ae1a6815c8c4f13f44d684b08c4b0c0c30bc8ef04d118562158a590cf118461b981b881fb03f406445d18ba201a2307c5d30baa13c22ecc5df0bca13c22e8c2cd0b9b073c0db45cb9376242407b886c8b5b12c42d684b48b930dfc0bb45af830e16ba2e3c29119ad16be0c280e68b4b0f742d285ae8b63166c278458d8b1a30fc1478c908b5f0f7431a848d0cc219f22d6c58f09e116ae27e83fd07c5169e1c087628b4b094c31a4577817615da2d1c1f905f21d622c6c291052e30c22c4c2910afd161e0c883bf0c2a1a8a2c0c30304cd15fe0c881bb0af73d241324579816615de16882828a9f074c01c454598ce12f4630420d841a33022a1c0bb050514fe17c82428a7b13f41f145238dca25d437445218b1e165c214451d88ba3f9a28dc5f5102d13be4c684ee8a33250c21545158ace0cec34e842a8a27163c03844fb88020f8a277cf87077d13b6192886a890f13bc2ee84ec890b1a8c27982c50dde1ba2106c4bd19a1060610681808883110403844838bc611ee2b9806a88f30a44219c30704cd104622e840787c23f9c21380e308550fbe61b84c319890fae2f883b8877712f425f8c3e8773127c1e08539085a10a21d2c1c709050e7e1058808872f0dc44e2438d86f205da122c03f0489066e2cb819a8713071c4be41af8c0e06ba037c60900dd07960f681e4870f0fc43c843858eee06e20bec48902f905e6343817886df0b9c4e042ab803a0aaa1b6c6391f650dae11681b486d31e140dc4367844a25ba069c00d01a50d963028a4086c714c43ef43618c0a00742728fd486bf1a5480043478c72286213ac00304e90d0e0248a0e8683010c521433f85d2043a19ec7d911590cee31f86168673011c3674337808e1b3219ac68b0ca50c0611887a485ff1a545bb42fd80963f220dfc643037d0bee1bd8a6685c7012450942df8706291216dc6d1130d0b5e02586ea858314cc20342bf85ee0b02135c5290bb1033602580cc84c702ec355424b85ee0e92124c6431305091e34a8f5084871a5454d423d876610420e1c1b7037207140e1896684470c34151828083d3002c01a80b103ab0bcc08741c1891e02ba0dfc04f0851066e27485e508990606320879e82ff31f41188cd682fb177c2f2848b07ae0f5430284ea82f3135425880031fa9059e2bc85d30aed059634486c2828f1a442fe4113822622da0a2c0430851050e0ff819282130e541d182d481bf1cac393868b0ff1036634685050969030e2328a2c81831d3436b40a180aa230a035c183030a04dc0358af8813f17fc37c862c813b08c40da409b8bfe1be431740978a8e1052039c21f012101ae04d839d0bc602843a48249030a01ac03981190306045c2f1839d0e92228c19f857f013a06244158097113e121c3b7809b02f2027c3de901f0e75027e0c28183101e061c42985190a46226c04f88a0814302740c2806b00e604640c48183022e20ac04b889f090e092c3b7880f030e214c04d81790d2e0284451857f067e1ce440187db0a3a1464291889911362284359809f111a066c16d8432814302740c2806b00e604640c48183022e20ac04b889f090e092c3b7880f030e214c0bc839d0bc61d1c34280a10d5e1ae435b88a1113217f47d882e30a4615ec38b87db03360d941c682fb164502862f1839d0e8e06140358073023206240c181171056025c44f824b0ede061c42981790bda0e9c446833905b603040cd895706ca18fc320838d0142210c029844b0432225402c826a818306140c1888d0bc60e743a3880f030e214c38b84f5113203ac0628ad8813b01ac0398119030a060c08b880f030e214c2ed839d0bc60e542d185a70a8614fc2d2889b0336225c04e87650ec61b8c36f8167111e18fc2fe872b0e921ad435b8899111a03ac14080c504c62b2a04ec18500d601cc08b81190306203c1ce85e3013a0cfc19c88a3111a1d2435b82be813b01cc0358119022e060c0c285a70336169444b866711160d84323818710a6203c2d1889b013e228417181891056025c44f8487049605e47c9860f11260f740be83ab0371025e0358073022e04640c181850bda0e9c33e80970b4e16940cd865d112d025e03580730232045c04e80970306061440785ed074e19f47ec814311460cfc2bf876b0c1a06240c3809b02f21f6c2e887d510061eac3cc87c30e72030444983ef076e030c450870d0075030e34b8183030e061442985e90bc60b8c34c810913ae2262060c697013a060c0c2880f0bda0e9c33e8fd90286) (ReplayFast.packedGroup 6 0x2c46ce80b31d321e9472d80d58cf21fc2065c02d0196047c05b80d50e6a285c67440d5823e02dc0168005097e30ec6748769133a10b42188bbb0bc2028c39d85d3134e035208fc0cb005a126c05e811f0daa075c45f842d08621cd42d4c003000a30ec5dd873b014616a236ac0cb0e6a04fe61d87691a1d047e24d80bd005a000c00284bf19fa30ec3b48d0f117207e40ff8bbb033e028c2168fcf0826047c4ef40cb9c0a1bdc0658e990f4a05147ac86d4819734bc37b8cab005a000c002828f078210b42188c03014601e409f80ca91d7141c2338fe691af15b421445d1860609a4082849c862b08942e8402d91d600b418a80b30deb1cd469c4315901e3a8c73387351a7202c43128da481930a4c06480f904c900b62f8802d01660c5444f402d805a23a46468c790e6a189447c402d91da0c54059802c862b12fc085c8e9187500b624d84bf11f2044405e88e90be208346468ab10dea13dc229845b005a1284279810107c604741ff82f9060e01c44778cd4805b23a45588369044a08b427b8453076e17c400285390a9610a466a842d077a0f9c016831500d227240e7810b14c900b62f8800508520da427b84530be61cb446b8959005a113247cc8e911ef30ec0588c4c91df155c46b48eb8f4a23ac77a46d59c0a396c6018f0d03fe1b52475c8eb11db17c444f48eb8dee02c46ce80b31d32189472d481f903e01da2e8c22d0ba123a62f888e5800a0372470c3e508d6141c36c48cd919a35fc0598ce691bb028c03c45a58b4a13ea46ace9d016634ca467c7691909233605880b71a3123161f2846b047222b449f83ad005e0f82461cd09016235ca45fc49d09e6280a45dc401129122be10588ae916f13e43db46498a021922458c6f109f21f9a457c74f10360b14455c28904c9037617180dc914f02c462848a3800a1b4420848a188be0b8c27b4735897e2bc439a489f800a0ee244ec00507ca08e4456846b05f60262403cc65161e227237ac5f1000a11742088fe70bda176c2f486b50dea14323cdc76918b91ace1838e628303380c2ff8e08805b00142f88385044a08b427b85f3005a10a435985010df61e6c3748807059a060244ec45f09ed00b600285f10a32109c229845b01ae0e14116889b0059035e2f8800501ad226e29c8f6c8d971ba4358c37d100d146620c894287fb0b1c06040eb87fa14041f140d78a422b6a016c3e3000a17c4213845b08a610a420885f30006192436580d70aae01e43b1802d0dca1ac407540dd81ba117c28c48978bba179422385e09127224c05d80b31a85224e75480b51a351eae3d58d90911f0b143a747bd9d92182470847558eaa180c3de488d851e2014132488b91ea244a443cd770162343a441cc3d0162313a3cac7950c0a180479d486d889e0262431c8631a7121ae70780b91abd219e5e4819f18991fee3fd807a90c702c46d2485d9a7202d478d485399fa02d470c4849909202e405a8ce89093350c0588dac908736d40588d44907333f40588d64906b3524417c0b11b7920b66e986071cf920563fb80b91022181c6de48139ce202e46bb48119c3202e46b2480f8ed232da406cf1f101717fc7904809897a285a402c9cb0f3d200e5e7860917e91f6e3ed8d64900337d43028e268ff33aa405b8dac8fef3cbc3038e188feb1fd470e86091db11fd630386051be11fce3028bf48fd73b543028f2e8fd31da466047e58b8605ca3f0cc4d0ed235da3efc76919191f6e3048d908fb337943048e8c8faf0a5c757415b82b60d343eac35703e91f2e25f84bd1a911f0e3b48c628f83181c5e747bd8eaa182476f47bb86061dea3dcc75d0462193a3dac291051e34423d7c11101791eae3028dbc8d37071c5c3439f816a02ec105839f126e1a6c15e47a78ada10aa3d2c76919551e7e14781908f3717cc37d86e48f331bbc39586e91de11e5677285ff1dbd1e467298d9506063a4a3c4c1b905ce06d23c2c2d10e9d1df618181e08eef0b340dc476b8be2252a3b4c00506721d6e2f88757845e1df43e847559bea18047114613861600d2115c4bf0781051605980b71956051411586128e6b12fc1df46138db2174c2eb85d50bc2184c35cc0a300061cd2119c32703e908ae0a280b7016617c41158605046508ae0a280b7016602ec2f98ab3045508ce0018005014608cc35c80910b8605cc1c78393042a01ea35cc73b0912111c11c87388467001435c85c302e60dd404781f68457000c00280a3012208cc39d848904560f14069803705e6043c11c85d508dd08ae115860a84670014051809100061ae4119817d0e7211bc2f085d5078a1cd606981d583aa00da115c003000a028c048873b0912111c2ee87390b3e08ac03b82150732043c39a473b8146000c0028a7d033d1ae600280a3012208cc39c86b90bc11ce62e985df08dd1cde29a8032828b0514399c0bb1dfd1cc63028ed48db7208c3954145828a181436d471784a201a2387cd310f1634d2386c2d10fa11bde25f8d2e8db3001436c46f58bfe17c43ae8947068d051605986f50dee3c2c2f881451a5d1bde21f860a828b13040a246f58c021b6e36d8eba8de703ec06446eb897a12fc69946db816634bc00284bf07d5051657f81448303060403446d981463d4c049837f86fe05ca36ac2d111e514d60878535006d1b3e29284e882bb174c2ee850a80f7)) (q (ReplayFast.packedGroup 6 0x37040588d4c939b0c1450649518a8e2544496447b872a178c1ce833108f5272e25e89b2938b0c1430b49c18a8e3df24dec38b0d8526ee3b2872282ab0fec22381551f9d26de25f889e934712fc7ac499385a202f24c6c005146d168e0c985a304cd261e00282e308be23bc1f08fe707ce149c1de842d084a1564096807109320d0a4c2d00b03dd260e3c081bb0f3d25f622f8b0b0efd25d62a5896f86121e2a4b4c54b06121dfc080811c92cf0b4c034420b841602d405c8ce2919f117c7f347e7800a233a377c2650fce12dc377495987763d62084c005124a04243544957889e28824a6cd510162370a4a3cd550162371a4a1c72f0e2524f66dc80b11a8d229e4538c3e8d971b2c37243bb897a229c1dd493b8df2027c319825d146524e67d7862e926b31040588c528ddf1bbc4b44933837206dc22f88ef046a0f840b9802f068522a60168003115109d6004881304e924c610489928907000c4944275847a09d413e8482925f177c2eb84910ae61092494c6d10d4d2496118863d0709248e62280b1185924863e8878105a605cc0178336923f12fc55b491d8c7e3eca48dc6f90d851ad622e863b08223f9c2fe86b50bb617a481248f99b4e02c469e48ed9b5202c469f48cf8d6a3f9a45fc4bd1eb122e66b680b11a0522be32081f691471a4c7cc486b81622b4a416c003039206dc13681ac84eb09d411e481f87f219f221dc43b00e220562ac8424902718fc7d1480f8d263ec23fcc40115cd1a9e46c8b69038e0b740db81ad049a0de4353446b88d6270a3f0cb17039226123efc9c700491ac637486e50d623f9a3e1c3770ec91e962ce844c8f3711ac11c899911591da600283390ead1bde45c80d284f71b1435e82f10b9d09d613d82750412070a34dc5cf0d85104631d8410873f1cbc1cf4441858e2e6a1d2c303060e376a0a3c63f028d0e7e14486c4841734340588d748303060430386031e0d056e1498e08827f14141f1411f98c6181c668402d823e04fc72d813f005a1bdc05d88ce805b04fc016815b11f23bfa0adc15b081e0e7c3018607027e00b42f88003000a0edc0888f0b1dfe02d469784c305263d7c601820b088217742ef840d0d7232aa1cfc13f023e1a6c3cd8dcc82b7047c0ad413f823e1a6c09f8dd3027e1a6c3e1413f8dee02d408f813f0c0e0e941cf876919a10e7e08f86f701721f8437b811f073e0e9426182931ebe1da44578baa874b047c37b839f0d3600b4409882d09860a4c7af8bdd0f4a31e21cfc0bb0fbe38f208fc11f005a247208fc69b073e00b440a8625023d0e7e1cf811f823e1bdc05d869b1bc9047e37b80bb0172047c74c86251b39047e30386f70172047c1d286251b791e9605c80b5038e246c0db43a5823e0e7e26180c8823f047c37b80bb017202d40eb8003191a071c5b481b7046a246c5f3836f08620b542828a02823f1bdc08f80bb01721a6c2f88005073e0e9470285f1000a0374399c62518890e966ef80dd18b10e7e05d869b005a21ac3128de0823f1bdc1cf80bb0172367408f8e98873f1bdc30381d70be200141cf88a301ba02ec05a8003038e2da40db837904760e6c1d0824d057a069a1cfc0bb017236943128ea282b71bdc05a80b9005a1e943fc87e1103e056c4078e6682b7181c05d80b5017217c4001800511d21ccc5588c79191a334422d8453070a035c1b3829309860e7c0ad8bab12ca050445a819d138e14d41d2481f821621723fcc7a50d361fe463147a58f4a396a3fcc8e90ed2373a3f4c75b18b91bde45f86f711da00b440f87e91982247405f81c7036e0b144cd87f90222246c44b491d9126219e3128848903f1fa434b89108fd31a6c01687f68e6717c400286d1080d1bde01687e91ce11a6e34d802d0dee1ccc20780bb076e3304433881f112f245c60a481f816e02cc05d88971236207c4794915852e130c7af469b805a1bdc05d869b0dee02ec45f458583f216122c3c4c3052e161a488c3b71217169430547e9805a1fa247cc0b91b391bde37b88f9121624446468e9911d23a8c05a81111229246e00180a3134e246c0d8803700660ffc19f491b814600147a9809108d205ca48ac8e9122a24665f3891788621a7248ac18b076e035444b842d06161ae2488c7df1217223437b88f9121602d43128d0e921b0c0c506490b91f202d43b4888d1875242666385ff19a12416038817b09a212b2481cf050bfe3c2a47cc8f9005a3aa247cc6f7005a189443348f188d2116403848ef8a0e11a47f348ed917e00b434d48bf805a3bfa45cc52b0d711cee7f38a5f0be61cea40fc003000a07e40ff8c150d72028c0cf83fb103d219e3f48e708e77116c57146f78dee1cec3e5c0b50f0b33a44468d828e7700b405e80bf10911bde05c802d10922234754469b8be2001466080dd1e3517862df8092841b12f4148858683d307a401b40d5800a028c39d89a701221f947a9402d81aa13bc01640cb83f223c2016c0d501963d64786878501961e9472d8e99005a02c46ce811f86061a6a016c0cb01aa00b47ac8f0d1956000c1e084311806071c05181b700660b3429a40d58196181c016849b097a1f2c10680b301623abc6de876901aa39f2065c0cb005a256c08f40cb8bc2047c06580b1005a35946bb86d5917207e40ff8867085a1a722f0c11f019602c4016895b03ae1f8208fc02d0196) (q (ReplayFast.packedGroup 6 0xe7e3418f9e8387088c13a8e990f9e088c18382750a960444016849b017a1e3c0e188390bee26cc25b839f04cd070e13a854b0f1e00b44d984bd1c122d6c0e18f148f9f09d41118e99060e152c01687cf10c617dc4d984b7073e15fa431c2750f9e152c3c78839805a00241028f0c8f9f152c41c849e873f0e7c3894753845e1f3c3a94839860e09d424d87ef0ccd201e3e8878112ba267a3f7c7ef04d11f9e3c78cb08ea7162c3e8837106611d4631d867c84471d44111826104ea2332111c751044602cc13a8d3712d234223a8c275016e367413a84bf04fb127c2a58f0e8447088c13e43bb8a96152477e4223816e09d46ce8753097e02dc24d875102ce0eec34782d1036e06e40dd81ed044a08b403582810512271c03482230936127c2a581911f891d4e004802d1f160eea3a8c3bb0d1e00b411e43bb816e09d41dd86430ea21f9c40347518776190c13a89a304c21d421ddc27507761d4c403c0b31a691d4e1dd8753016e1f9e13a8da1097e09d450b8efa8ea70eec0598275136e34d23a8c8cd09f202cc3bf86771a811ad62a58efc8777268c13ec275016634ba13ac49b0ea200b4004800510721d4c05b880f10c609d41dd8643047a1ad43f3868904fa113c0fa81f703f2087c45088071fe2337466f866519ad201e450880718d219946354275801200b43a88753101e02dc1dd86430fce116c13a43bb8ea6218c41c80b7123e113c25f8f590775218e3a88753107202dc0598d4b19d230ec45086771a7120e63a887530e6a02cc16887d118751d4e06a87510ea63a8c4508c8c8ea31d444318735107202cc01680091a72204c6a6877f09e63f9c22f8c3a90c7256c3a888398e6a02dc0598ce88ea303543a88e3c8ff306d43b4c965006d1d4606a87690ea23a8c4b48c8d0ff23aca3a8c0d50ea120d62de875e8ed303543a9c95b0ea31cd4377cd830162346a06ac0d5111a1d4a084c6251ba103563a986ef005a0354084875100123cc4163826504d20a441838f2f09063cca3a9c02d0212000c4948e188ea3042437786251ce11bbe08488488ceb0e0c3b244838d0a3ec2084c73501aa218c2418589021219d43b486ef09f21dfc66a8769005a00242fe868519a11bbe06a876919a519d601685f70c8219d427c877f0dde3d0233ac64312b63c8a084c4830b1203541308109005a20e433a82c709f220d43b480c1110519d606a886a8ce719cc33a87530ea21efa41cc9cf0906162401680090c823ec43428769114d120e24180d51072221c71488e189f21dfa443c4831c561904241876918c5218e39a8863110e03542c486251cfe13e43bf8e81005a31e433b87f911c239a2472cf29118a32fa470c6850ddd221e43184831ba6120c06a830314e238a2431c48301aa20e44438589005a002447c85fd10c623944708685126a110447b48e192b22532431c02d0012162447c85fd11c21a1447684f910c523e601688358bee20d2476c8ed12a2251a41ac86b106a1bbe7ac82c709f21bba47bcc4301623152431c863139d23862c4883490c724b4431486b9a9602c46df486792622084034485d88b63f9a3fcc63f11c91fb631f885e8cef15243c745a980063e521ddcdbf0fda3c8a06ac0d509060eec4468e1887771cd406a426b90d62bca06ac0d504d60eec73888a119810eee135886681ab03541dd826b005a002442e8e710c323ccc183854d0b51070e00183671262070a06ac3bb04d6217424181d702221a7421684311982035460a4483805a120a1ddc84904d709ac1dd802d001217f434586830c4a000c33b88e5125233544708cd08cef19dc3fc88f710121da466847f99cfa11e47404677805a000c33b89290ff123de79284791e41238623c8c628cef120c70843bb8bee09ac1dd8625005a08f4004891d1d020c1c0888269058a24cc63c43bb84d60eec33b48a98a960c1c2d446778222059c33b8f25060e152c45488b984d20b143e88cb691533c94183811104c219140328e671152384465b88e1181a085c0ff897e8cef04444a488b911ee0c1c33b892c91ef33544778920917315242d48303113b0c1c74047f992a238aa0e1c1c31042259a1ddc5f7005a00247d883bb0ff2210e3128e668ff300b40048fb10a922524404864907f616a41818e7d18f215fc477849f05122c8c03884b70e7e1b122d4c26901fe04721ddc02d0006256c4948e1084d716a43fc826b005a00242fe868311ca0eec44f426b908600b41354843805a00242fe868b0162210c25e8ab7089e22743fe8da4913b24f4106889c908702c401680090bfa1a0c6de47f9908600b400187f89087210c2d4802d001217f43458683117200b400485fd0d0623e447288f691f300b44a888f9041a277a47bc02d000630fc494820d124522e66a98589117122760168003125235b236ac1d3170d09ae20084fb03a618cc0db86f904d516a62d480b10bee00b444e86d5139e23dc6bb823d12a2369247bc9cf03ae2e6c32282c51266313236ac5f7005a0024001891d1f6236946bb89290daa20e244ec5a90162227447b45a984c202f44eb85f7005a27842d489cf130e343c11e89511a71261e0eb89870c8916a60c585f7005a002448e8fb11a721a7421684310b51278646288f693bf000c4948cf8917300b400189291171275e0168003125233f24c3c9871875274625e84ee939f) (ReplayFast.packedGroup 6 0x148e4d987530939083604d8f05041a11e402480bd10c60ecc241820507d6124e25f800f1a5d120e72f800f0dd6174223cc479009e190c08383b3017a049462e4479809e190c083836b809e0ecc05e800b001a003c5d2836b1869041e11783390eee041a1cfc3470ce2124c4a2436b897e0a3c7af433d8cf21dfa19ac54b0fcd0b7619c85a285330a6416dc5ff0b49070e30187e08137070c04d849b05b616940e142db8bfe0a664e184fb0802074c2dd86330a5214320e1c09b03860a6427c877f05ba0b6c19a86850bfe13e413081d3036a189c1bc82d5138e1bfc4f286c2866b1fc477e42dd853213e4163877f0386026c16e82610cba17fc1d981d3036a189c1bc82d50dfe18cc317840b0ea205d47b38e6285bb0a640e182db858e0b6c4108a1f14e20c0c6e642998386026c730827d8c4e094e1628f668387070c13e8261022213e43bf82530bfe0a64241800705ba19dc65242dd8c820b7214cc7ad1965094e1d9864302ea094a13ec4f90efe09f450f8a7110ce0be4320858b05b6317213ec7ad195d094e1b58cb28387026c3d68cb08293010414c40eb8762403204fc011001e070c67b409b813e17fc075809b076228e430f409b8df217fc24d81d3036a06dc04d863304e60b14169849704a63ebc0a483350e821b3204fc5a5013e074c13e8781195509f60e981b7058a3d9c0c0c8091cbd05262ff88ab067903ae04f88bb013e03ac306880903020524341827d096e12fc48d839f1c1a0adc69b427d9366219a075c09f04fa05242ff868301d6285c25b891b05120e7c2c08e62873f17fc183886a81d709f40a486830bfe044413080eb0bf2001c1b5839f096e246c3e7835515520c543d8439f84c226cc441427d88f23c3a0a4cf17060e1b52075c6f90d06126c1cf827d096e246c3e783550e8e174c0ae8522813f0edc04f80eb0292188c30185ff1215188e1d886190c4619f41818b891c2119f616d8dce8ccf00440d646238b12202c2c483b106da3c8430fc9c3080224ea2d1c0470eb5052604f80eb1de9041e3c0822f12461dca075c107029203aa0f2c26504d20a441818c7c829317fc3018910820f183407586031206041c0a48e0482b3003c67b41499eb60c0c72d4107809e041c58387e8820f0a442d140eb8c7e0ecc7d9409f813e03ac0838f250be23c3c22e8fe707c2188c30d81b70dc619a2083c0eb013e191c08388e51df9041e31d8f0f08ba199a075c09f076e03ac30185ff020e242c33e41078bfe0792075c09f0c3e03ac18389b3096e21aa075c1110936059c183854b04c202f40a483b101d62abc47589b3097e12f45b88b731a7a01c43fc815900a60d1403288cb020e1c4a0a4cef90cfa10cc14482931a5607240a4461f876618ec10281e58c3e0792333c44907c23f9c37086df036e18a4334461f88ba270a0f2c63b03ca26cc25e89691cbd027e333809f0bfe3c3c7a090050be60f8c30f86b08ccf027c3068667136612f4406467d9bfe11e477c46678bfe180c1db890b017a126c4d9867d10c6199a0f2c11104c20dac4e58cae813f079425e86c909363c3c7a086830802027a364c1e5097a12fc25b80bd09360c1c41c886b1df234f41d887f9002a002c01e86c88ff3270c20081d3001e1fe2435c68312360a2413348398efe13cc27d883890c70ecc4ed48398efe13cc183854b097a12dc4318839195d218e1d984b7017a0124491800b0cfa1a0c37c891b0f9e1b941aa87630ba61d1a33ec4bd097e003c69941e58cfa26cc24e84f310d6218c0888261009e190c1b58a3b18d62afc1c2827303c919f624e84f30cfa26cc435c4fb1df919f64d9867d10c5219e16d8e0c90c713cc3a98fe708be19e464047538cf2398a33ec23d0d060984321811106d6013c1d980bd18863de444385a30522337a1b5c0470ea507960f2896c813f1be404f893b0c6609741f0867d0bae1794285852281bb012406e433d8d06282a190c33906790b7619c822f0b161e040f9832103a21c82103c8d90da2071c16e820706d51e9e31f88d684eb18fc3d340fd9eb2368405b8e9e817b09d405e80fd0445070e7058af51c1103f648e80fd0385088e74c80b71b39070e05e827511d902f60e180bd0c7e190413a8e5b0c4a09d477a8e990a9202cc5188d2e817b02f40e18275005a002411184bf097a3f8c46a4223801200b40e18fb31eb209d450b889f1df502f611180bd04ea3c341638f6710c520867b38e5e817b21ac47b81c304ea00b424d811104c202f40018005104229c417c88af0b1608941168aa910ce3172410cb5f1c1620841b3896d0642219a47bc1c3005a002430c486b838600b40048619125a09d447b886a925b00240168483038521ae78a8a7105f2162c6574223838600b40048fb28387070c43540fd897e0a3c24e80fd04c9070e11181c31239248e16982350371247613a802d000624a470247979cb6190c77a41c3923a070c147879704ea396c3218ef51243151c518491d8446070c446802d000624a425f8275136e127c2a38dfe8b4f06e437386e90b7a169a1b5c36b00d123e6319825d0cf923de148898c838709d40e188ed9b3a02c469748cd9b4202c469a48a79b3e02c469948878ea631aa441c1110ea632ca0e1c1c310d709d478741c38386088e11182751d31070e0e1862510c709d472d483992861f3e34186f90d79)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e6c19386930c820e742f18231046609c4168874915ad09c61438281036e067413842338762203c11983390c820e741d38607048208744988435154922ee45d8b30926b1a4c1938286926708c423a493183120614006807891d7060c0c288ea925f15a42b68904922314e40c48183030a0e741ca803f02660cbc2b688b9166a3d5c03e432d83fe068a16cc39d072a159c035832d12220b62496c04505b124762ed85e3009606f42ba491b917201f22d7c2bb0b5d1ea62f481890bda061c3d44911873a0e54026804f06590f361e684b2920b11ec0c18185073a0e54363832f11ef0134099447b8bb611ea475c0450269239646b82d90d8d235e2ed839d0bc60e5446b46c78bb60e742f18395065e15bc03542d9830606141ce839501720b6436348d7866615d403548d5831206140028a268f5300cc0e9840c8c27176c0c181850bc604d4099832b0add10d621684350006184a21ac8b9076e17b42f187a9073a0e9c10e88d51172013c1d9843491ab0edc465c5ed0bc6111a45dc0bd16f5091603585e90bb6060c1ce85ed072a091245cc6d1117109161978333016e091245cc39d074e0852309c189030e184a26ec4dd09c601c2457c3770665227e1798026910f165c27541c5838a06da441c5bb0a190596272860502c922062bc810e90f70d7c3cd85250b761442435c2d110cd1d163a287490aa616643cd45cf8e0a173c29784b090cf06dc12781b89087072c11381b4907308a40da825d133120b63a289790fc21d1a410c66b08ce1d8223ec76508fa16f41af42ef85de150a2bcc52b0a6212c20ccc68f0af106560ca81990d89204e292859900e1202e31c8a32901300fc021857485870de41b98391071e0b0c15c8689050d201e2748a4709d51fe618885ee8d6b1fe46cb86b51de51fe63f68f030a9a36623f6c5490a8e368a101c3b3040519be128866e8e2f0de438b47e98c1206aa3f3c25103e501b6036844c8fcb166c27547e189a21baa165c4c11ebd0a7e165829f05051f5607380ed0b36057a3e7c68905091f363e687cf0a92152c76847cf9dba153476247cd9b2a36342a38d8a8f731eb46b68d610a8e357a3d6cfc50a9a152c70743198c860ecc2c582dd0f9907de321804f063208b40fb47a7803e26023cdc695017612ca30ac5210c291e5e24686611f5d10662c884190ae91dde2c885748eb71a3c16886ec8eaf012c3ea81328ea735ac3a68d668ea32d54287473b816e04cc1bd82868e2702443f280948a871a542a146ff8b42057a37cc325009607ba375c68709651b8634384d50961185629286148dab163c29285b300e11b2636186bd06aa0ae233ec67d1fa91a9e1fd845307c11a0e4cb86c28cfb0f6c07184b28cf706ec0c846799faa0f5c29288808ce30fe4590862c8b7304cc2dc813a8c4710fc1eb41eb8bfe07aa30fc2b710f5183652c859f089917ae0078c2e887700fc21d45d18d2224122d4c82d0b51168e245892e8b031cec3e9405d8a4a01720a3c3b3028d15de1d988128a2b18fc28a438987420e22083c047020d15161da867a8a471a342bb42338c8208ca0bcc60502f1019e009806686cb1a1c1b244bd809a1e9a13ac04d04e9124e0a78132837b0ecc0de4479808e002c2fc809e87d70ec47a541db8086104204fc7d10f02162c0838371133d026e04d81db013d0ee63cd893f0687097434041db92b6210c05e81db0686190465b836b8672011c3ab434384c20d0c1d88197808e08bc3e8878100160b9c16a838f02320dec0f78337032e17aa1a1ccbd11c232fa0edc1db0c820ec47d982dd196d0cd632087b883cb0eac32741db9e4a0c1c45c415986960cb204fc1db013e0be4183830302b2396a0edc09b1de9056678786410b1632aa064c0470f2e041a04fc549023a0404250409b8192026c1db849b017a04440ac809f19a629a463c415987660374024845f119e18fc1f08527125e14342e985b31e9a047e2268424813f2284027809f1eb212fc1f58c3a813f2284669409b8766047c04d809f0c7e079204fc0c9023e026c04f815903b5079642f8e0482b303240ac41db876639846e684f90efe1fb4731409f876609843218807066a317442f8cb28137047c064809b017a076c04f886283b732c465488b1195d047e05e811f03ca18fc655852310c612fc0ed8e5a83cb32ac02483b3017a002c24983b883b70cf40078d3682b30c0c33c8a710efe3c6208fc0c904c2201c1b540c982b202f408883430192079405e81110686076c08f83b308f1047e06481db093602f408883430b02000463c85d1097a151408f8ab90d4d160624d83eb07de0ee2064c3b3017a190c0ed81110686032423cc697023e0812064c3b3017a013c005849b07d60fbc23c80c90022319a23cc01118590fae05e80ea83b702f408883430b46076c0f2c63f03ca0cf466a41e5915232020edc5a30b1202f408883430766076c10281e5008631e43dd8baa83cb02f41f584bf0b01076e05e8c7d060611e40218baf03fe0c0c0f2896303b511e6130847904cd168e05e81110686190c02780bd147616060758c3a88f303ac2c6434390c6117c477892307c205cc106c0230685056665580bd10c6083423c81590c7e148c25f8483801e004467b41598766083405e8863009211e41dc84bf097a120c102860702b108366558479017a218c106863f0926) (ReplayFast.packedGroup 6 0x60c0398093089e104c2188a8a80e7000455883390312061c01a83e711f606240c288b900fa2a2a035c07301fe01ac05084c9008210d2050c189030a246c53f406b80d6028446b80ff0312060c19b811b08622aaa08dcaab0bb6178c2ba8183030e2afc54e854d125603cc43c40a180d603fc03980a105ae2c742188aa105ae2c7405b88eb0a721052035c07300d602840c1818502360b5c05b86ab009a04d429c826b048a2a82135cb2d0bb60e8c1ce83a7072a1d8c593878b16560b443ad86cd05c63eac0dc411b80e6046c171818903060cdc58d42458092262a08dc073154201ac05085db0bc606fc41f85390ae62aa455f85db072a11743b18ab5125e1e2c55e40ff80e62c640c4833080e701cc0eb80a10312060c08d88d7168602dc07f8aa483b3091441340c58312060c0c288fd1112015c419407383ae01ac05081890306031408d88d703b22aac022807283b3075c46b88b90862076405b826b11d614e47fb426b83fe1b4454f41d98306061c0ec4245830a061c42a805710d1046e558806b0312060c024807380e6078a062c0a1018a29e454281d70312060c17188d7150e02dc07fc04511d6213c04940c583ae176c2f18245101210d2035c0a10bb6178c17c806b018a02ec07f88090236203c53c80a105f201ac06280bb02361aac4078539154a3fdc555411b81420be406280bb00d603fc000891d0bb6178c2ba804915422a741848abe81ff028417c80c501760ed480685db0bc60be40358183030a028406280bb026615d407f883f0492060c123824300d617a42ed81890bda061c19b81b1046211d408d83dd007503fe17c80a1018a060c0c280bb0266176c2f1806b0aea03fc098caef05c62a7208dc6950176098c2d68fe70d76108422440ff85f203140c18185017604cc2ed85e300d615d449e83090b5d031603585db030606142f185730ade02dc47b40a18bb6060c0c285ed0142031402584a701fe0be409984ab017213c207fc0a1018a03fc08d86ab0312060c19b8aaa823704c405080c5094e03fc13585390d8e012c309811b001e080a08dc189030628c408d46c7814206240c18337155904c605080c5094e03fc13585db0bda178c05c81310ade13c645d80d5049220fc19c893284d7012c0c18185037e04d405c80bd16c503fe07f80a1018a012c13584a6899306240c1833714f103fe05080ff058a06240c1833704d22a8a07fc4a70862060c0c384c901f203fc43244c98306061c48780f310dd12ae2ed8183030a178c03587930265129e0c480a10663060c198447b954a0b8c5a040c5814206240c180c506630cdc55240c5814206240c180c5066e2a8a062c395073a0cc405085db0bc601ac2ba8759009e11ec062868704d6014c11e839d074e1322062c395073a0cc405085db0bc601ac2ba80c5009e09ae19c843514f103160c48183018a0cdc55c40c5872a0e7419885db0bc601ac2ba847b018a0ce454e40c5876a031413580b5009e4032135c1890306046e19b8a98818b17a41d18185073a178c05f81410526130c15e84f1116902862f483a3030a0e742f183a7072a0cbc36384a709560af427880a104d61d240628b2d15ca2b2459483070f5103160c281871192046c57e8add0282231c42b80c51165046e464811b108a2b0208dc18502362b843d4c1410986231a3a4c185169a2c645768acd052623240a088b284d702842538189030a09ac5418b1915da01f40fc877c84d7028446b86c70bd2178c25584f1073a0e8c15e84a7072a0cbc3a4826b009210d43d48a8e8e9306240c28ac114f62b84563807d03f2068a135c8d7128a29e2050c6c70bd2178c25584f1073a0e8c15e84a704d624141ca832f00d6176c0c1818502661d244968809014229ec5478a830f532a4c4728a7e895709ac36384aa8b5f2afc1718b6089570e8c1ce86d1001e16ba08dc06b0a72061c0d1811b023a03cc02d8872894f09ac1ce8395065e2cc4253894311ad129e03585390e92244459a8ff7150109ae363839d072a0cbc03583a30006235413580b5017212ac25382bd0f5200b44488b3b167a2c545408ae91596130c184884713d922460c181871122232449d85cb15ba2b045708291034622945624891912229fa49dc06b0a72060c0c388c90b960a4c57e8f6f151d1ea61ce83a304d602d415e8395065e01ac25580b90306061c5988b4d16322b3446482930b9509ae1ce8395065e17a41d185e308f6139c45d811101620af41358b4d16322d445a28acd060a13043d4426b817a2e045c18b1f04d62396182884589861ea614989b88d8f211448286c7000606240c388e505c61ea401a48e5954a02f45564845873a0e54197806b0bb6060c0c285e311ca24ec0998749125a202453c8aa3014322e45508abf031206141828aa5155610c44bd80a110892516021843492872a8c1718b32927b2a841718b1a9277235c55882e316ad2396472802d1691239600288e5073a0e54197806b09561a1c1da85fd084228547f38aa891930c0c1828b02908f06240c2884700ae231a448c3a3030606141ce83a7072a061c5968ac915ca0c1c0a08857112203dc46446ab81721aaa21ac00d086a24c2497c5050eb51d260c18185009a24bc09a46ab830606143a44435886a1aaa407c183030a011409947498ad2013409a4271816e3fca119c3b1101e)) (q (ReplayFast.packedGroup 6 0x209e0248244904b12d4259881f8a06133c0384813938e01a2407c2d11ff91b0e2f885f70d85202600285f30962140c25981170ee615441f880708fd3122c24c80928fcf115421344038c020f8c1f084030c021ab23efc3e311060f823ebc5c3011e172202cc60509aa1a1c1e980591fa9119e2b484ae88af119c22b46d195121b441f047d58b2e01c23d4c2ad13d1094e12981b68f4f248c433806883330aa40cc437d8b6615d211bc2370c9e0df40dc40a5807a02923c9c691076a3e6215ec2d5071e0af20e2c2c9038900de0e980368e931a4c3a4477380020f5420e83e08a271a3c14fc29f03320b4443582870a2606e23b0c0030ebb141437fc4b509623f9c52f85b50b1e26b4038412b869a04ac37f475b8b6a122403847598c66207c31746ad8b760e1a120c601002613ec418812f138614942cb85bb080601c209fc3f5027d05f6304892881e318fc12040c582fa27da01bc1b5075e1024009883101e2031401b84950016020c03086ac8eaf2204298833f05dd1d261938249850a0924143472d93e227d41fa86d18b761b420b0c13d026a0d340b0472183fe077a124c2e504921d644ae80248e2f0b3416981dc8c3f006c30f439f8eba18e41cf46d1803a0f5c7ea84890709103631f868508910c7e0278244862700e40198499081907d609a8771027507ce02581f503e60c7c18986d08dab01342b688fe86c717cc2b4836309691b4611280688d9b13647d341e58462079435443638be617c42b4804d06c612ca07ac5f301ea12d22d0cfe714be03ea0afc567096504a61a785a102be0c8c09446c784ba0b9c034435b86b603ba18ec31d0e5a0df4143424d9fc209341c7823a8d770fdc1f046ad84a202ba355c5b508e519fe3028687149919f61c0876088e3133c33786150bba174c1ee8471149a1a34288467987261d82238c4cf0c2a19bc1ee85df0bba174c2f885f30c0212cc00284290a221ce423888ad04721b8c327466f87aa0f4c00186218be612ca30ac4ad095e17cc51e4613884610942f8800107b517b622e89f7099e132c03885030a3917a63008f6914560bd44ee89f08bc70dc40c145db869e01a22e8c68709b220ea2d7c25d0c5219fa12fc25f0cdd16b635687068b033b0c1828e448a9f17c446d45338b2e12440384357801a00f40cf835700f114667028e5b0a2b07fc601451386920dcc034401f803e06d40db87a70fd20de41cb44f780960cc2278c4cb00e1037e3218275079e15b419580de89d317c44f144e78a66122c03844dd8a0e3f9a264cd1d1a5a346404d8ce688af115c03844ab954e37c470e84c319f5129e675828f1b0911ee23d828f0fad11ee68d82911a91017e02f803288eb04d41a6832e870711d42e28383020e0c843b244758b8a0e0c21dc6410c7a1d8a192c325050d10d618987568823072c0e78068880f0f241b483e28807122420183d6879b16ec1eb8489070d015634384d500a9062600d818885db0e6417687d4874f36cc1828d80874718fc06e405580aa12c21a3c48b092e0d1a1cec287050604641a4806880ab015433e439780aa1f7a1cac0550e2d0e1e02a8678870b015426e436980aa204a1b1c0550c290ce602a86d4838701540e1433180aa249218ac0550875052602a814885d3015428c42e380aa101a16cc05506290b5e02a85d084df015447840d780aa035a135c0550b01091602a851483b701540ed423380aa1042107c05514c1077602a820e83b301541cb41af80aa26fa071c05501c5062602a81ae830f01544d7406f80aa01ba0c2c0550ee5060e02a872082f701541c3414180aa13da09cc05506d104c602a8384804b0154012411b80aa09ba082c05503b9040602a817a81ff015409c40fb80aa3fb2040c055010101c602a807080d3015403440f580aa3f9c2da8a5f0962045c28940f380aa01241ef86d508550316313854f05d20d8a061c0490185028605784c50fcd01f61d78605040901ce2828b7480d7004c431405b8d2212b202ac18700aa06240338b5680b3000c1e6405580b6015402c85ed0bc62514226405b9196015202cc05508f6232a02bc69509b20ab4362405580d606240c28187154a0ce445c807d00e62a0c079805500b2015c02d882680b306240c2818700aa215402c882480e701ac0c4818500fa0284541406b80d601cc25e813101fe0314029806b00e612f407d8001000a01240808aad01362a8c08280f50bd20e742f1818709d2139c15687d481eb17a42ed8183030a061c0748a990282216c44c80f501ee22f446f82d10a1904160c28187096e27f40748a98820318fc2ed81890bda061c16c85670fa6108c080847507ba00d2080c56708ba188443d40fb80d601cc19d80fb155a0b8c5a940fb80e601ac31f84290a72109c07f83a7072a026c07d82e308ba2a8c11d81b905a21e3c55e40fb8136046c27c8b5f1666060c0c3810501f604041688860823701cc035863f0f1a10a207fc06b00e612f42ed85ed037e013c41f83390ace2ab454e809b154608cc4998f9a818b01cc0628a7905c62a12062c073008624c2050c0a1018901560c2818710b206240c3886900aa20a2050c18903060614050889500aa20da050c1890306061402d8059105501ce558833900e606240c288b900fa061c58e8a870da22c240ff80c501e60762039c189030a2ac419c88b900fa) (q (ReplayFast.packedGroup 6 0x28603b85f11062038c22d80d711d2000c00283f707aa10fc21e80a1055601c2351c51f07a9022e04586ec8afb0b74655448787ba109c2dd883c88f714ac033442780ee17c4001800507aa0f841f189ad094a201c290821086eb01dc2f880050e7a240429c84f308520f141f14353887a01c21a5c0770c0a098423d857e85b716ec062847282ab0d2c09b408b8dca0b343834077917a00b475d808b016e121c058837500ee02e401681550fea37c40cfc88f1335055603b808b02aa235c05b848701620dd401685f30be2237c149899b09821cf413389b5058a127448386a50d4614e417c84f30e5e1e62045c2dd00ee00b472687db0c4a121c05d802d11b63b5203bc19f0afa121c05d80b711ae00b42f882dd00ee23944ad8d7080ef15f424380b3016e0dd405d802d00ee3634045829709821bcc24e408b8afa121c05b802d0f5601de2be8487017600b403b87310afa121c059802d017602dc0cf88d706ea109c14b814317e2028c45d844f0bc101de46b857d090e02cc1ba8549118e1cf42be8487016602dc0cf80bb005a17cc00180050f1e3bbc4778993037223cc0fc81ff17f21b6404582db00f601dc1a98280918f235c2a488c9118d232e3c78ef0919315f424380b3033e02ec05b802d0be623bc4c9892310d606e447982a103f207fc1408bf505b6022c36c48c7805a1e3c773457d805a15f446a857d118e235c01682dd12b635c405888ea8afb2234465888d06ea02c4016857d05221eaa2bec88d06ea02c401688d7118e3624207849b0afa1f3429c85f30be2050c1328267178a0b1416382f9014606dc6c9872b0bc2269c20886490e8609ba463c02d1192231c47548c991e2243446448f1805a17c447280b511d722341ba48e586d6392246fc8010c0e3b9246dc95b11af067c474802d1d91232e01688cb11ae23a416e86251c8d235e016862511ab0b7472248cb805a3aec4ad88c986ea02d401682dd0c4a3922463c0b1016a363245ec02d193d22ee0c98585082522e642780a3134d1fee05185e0890f00b47464375805a349216dc003000a1fea0aac15505b6067a048c0050146213c1ba8090833f00b475d4155805a327401688bb1d1622f44638e4b0606363c0588d23117205540fc88f504c9055601688bb1d1622f44638e4b0606363c0588d23117202e4769815517e6067c34b84c1090e1d540c581ff00c625da0cfc02d0f29055601688c71c963ae447488bb1d1622f41818d8f0162348c05c8ed302aa13043ca415581723b4c7ac8ee30012000c002819f014619240aa81e8917700b405d8ed3016e363c45d8ec70a922324059878f13263b8a464c5f3117a0be4140802d0372219c0db819d193a08d4150860a918f00b416e8c9c917b00b446388bd1c95231e01688c71da602ec2f8809f193922f601688c71da602e46c780b51a4602ec745890d117a2e1a463c02d1d7222ec76388c712b6363a463c02d016202dc6918e8b1172099a45ec1c71be522ee0168eb911d2327245cc293051e3b843038df2884f3a3c05d8ed881c70f842f880051fce10ac07184268bc300147f385e106fd18b647c862c916b1544038452f8d7e1b14297838a91671bc44b987b6914b204c143489986f605ca3abc22710d21e9a356c01315120fdc06286ad07c11a0e2d086ec85630ac421b44df89be1a0a0fac0b903e90af617282bc8e771a543ab40f388be03ca04fc047013d1b461fb86d086370c6c39d45a98c0616a202ec00500b916e62dc86748b0700542c1472d816e402233fc4d50cfd05f6009817c82bf1a440af45138166144a2d6c6010e590c9629785ac856f02dc1924189856e06220b2c2ad02c9188e00c8622883316d420c4829802224a22f1c2e70bc51d8605988288e3b0d3c38e475b8d1a1d8233ac5910eb50d8e05c83628a6714b429945c58b8a19d244ac6e90b7a1b9a280c50107c522461d78f708a5300440de431d8d260c744dd450b90c60ecc005803500863ef2201c00308050ce6285833882bb1bb4373815d0a1616fc2948070868304b41a04889851e3192198c0050661140644f8034835f06bc01a446f8b7601c4280846e9107149c24c807090e7140403841af80e214ac057825b035d056e4398d0e824f056c74e81271bbd21ee1a480e690f332dc64f8431175521ce67e81ff1775056e0ad828f052234ca0adc15b19ed21be1c083730e491f0e2de87c28b6f1cac2db87248abf16442d980708a4720942af8070848f148c16882468aeb16cc28885dd0ae921a616982cd00d121960078b6485430a84153806890c300341f5485b8c7e159c211485980061ab41f148578a0a116c27383e290ab012411944618bae18ec230484f807a028c38948478762035400548238ac60d022c1c14f1f9d07d62b4804d0b0610942fb845b08a612cc25a81f50a4a166c03845d582f60f6a201c3f508050dfe049837f01290156302805486b70d8400e83d50b3a2b0c1ad88228b7317542ee89a48a6f000401a40078012001c2dc446188c2252a17bc53705ee1c12422c0b3050d1c562a387148e8f16743a3471d8e3a25e2285c5d70bca142a2a7c71b0a9d20ee31f8422887310e40384837848e150a08fc04d0ab6175c2e9811e90671354375483188a627da415c283048f091c409c3490232219c4094829854a1fe2319c3a113ba17c4274825d0c65) (ReplayFast.packedGroup 6 0x117431d866907570eac3a7439383b608cc026834708c2013c0218e191ce230541c981ff034636b2185c42d06160f82230c45d0c763f9c1f084fd07ce11841b88423085a0ef2230c5d703b6117431d84970cda19a47f385050cf90dc62ad88b4868f0d1c23085ed0cf611741f082330a3a20241b883da88c3215464f439f8f220e7c18483051af90e7e7df8d7086e30dc40bd85bd08c10d1e42a8cc083b7076c002823283b711740ed863b07c2108c2ab85610a3a149c038885b068e14320edc45d1386076c1f0851d0a4e12441fb859702be25841cf850c8b2f0f841e183e10922165c226467b800208ca1c9c0530c2909667f0821904b219b21b8c45d13e908761bc837107260e3c10e81ee8c2b264460d435781460d5a0c3c5ff0d12061c51282c9059e01a41508285069e1b122d0c2ad0f9d15e67ea888707ad14d600881aa83db1a5405d83b1073a06e414381ed0bf9148639f860a85ff14842968070852700b42fa8f7a83e300b42f985f1061a07c211fc225061a01a20cfc39d059200b42f986f716d2071c008869f033e0aa415183950a69067e40d823f050903b60cf82930c2a03b45f38bcf090e0e7461182c505fe22dc60a42ff805a17cc37b8b69038e1a7c0db8579067e0aa417f823f1035150e39789d281eb00b407a44f18ab6154427882628527067c5f380ed0526300c0168487073a308c16287b709e613e407a8c1485270a4c1db85430d2e062c4858c028af7003c352447d8b421b92149cc1d0c022fd20cfc261005a17d40cf8bbb001e40341498bcf16d2071c34f821f036e0f141bc82d508fa30540948c0288fb06dc1628bcf1006026c5e4804b0e0e2f72149c0ed052219ec07682910af5067e076819f037611f20cfc0ed0526067c5e7447d836e0b144cd429381da0a4c0c840ed88fa03b4610470783be3e5c13246f7805a17d4092469f96d2071c1ec45db857e1c1c17a8312825300b434f40ed81da2f9c2ed81291775176e2ed80ed17ce244c3e045db81da2f9c40287c08253003c2ed8bab0d4a18945e440ed805a17cc24386f7055a0a1407684b709b21cc2076c00f0bfe00b42fa80ef01da04a417b86c08e6330547ac8c228e5f04343ef46f797761cbc60186f7096e12fc3988c148e5f300c37b848718461cbc3988f5918291cc61ce82c9059e0b142438c23005a03d408286f309e6309415380c10452307a397cc030f4226b41f187df0e3b140c26880708def0fec1f0845917551bce01685f3096617fc142871d09611bbe15083c888fb1fcc61043d9800200e4019808304a20f621a5c0bb071e0e6c188834b0e4e18e423e46ed81761d141aa87f88dbb13cc06046c787561b72114c5f100d220e411481b50d8e208236ec9531fcd0a961528a948db3262409d46ad809a02e412246a58bea276234fc50501e9185660e8603179d176e5d582dd17b9150e48485db101a1e5401685f51e9a150c48b89028bcf00340b445db8be2242406e89028a8730842ff8c1c896302ec34a84b10a861b0417586dd0b9d110e00c844307a9170e452828286e70dcc2ed435986b22b3a04cc04501310dd61c983748a7b10440da4493807e124a0b4c3b302d107c60f88081050914067ab807889ff17cc2f88ad4890f0b441ce44858de21b4a1cec867005a17cc1ce89c70505109e36886ac87931fe42f38353859201a21a5c693050e1cac142835505ca01a2155c02d087e04ba0b8c02d000a3dd4311898f0a4214b40a2c46300e1042e26684ff095903461f9853c81433d6470a40778be60a4c260899b090a2402016c0a100ee182463180a1005a01dc30480d119fa02c43ed88531c0a23a44ad8e1081a301dc05086091c0a00b440085f1000a02fc63180d11c32204405d87d914ea374c1a5813081a301dc30480a11c0a00b4304857d1001028605080d11d32028405d8eff014202cc06881450216088a0a2c0a11a5d042e05080770c1205143028f0b052e13047af8c0281430d4c05980b701a201dc0508ce911260fdc08589491a7102861a980bb016e034403b80a10d4a0aaa050c0770c0a02841e488e902e10f2603b83f700ee181405083e309e624044a48f2082e315f466840a186a602ec03b86051e5e0a5c1fb83c90142249c66040a1814201dc1a980bb1ce20fdc1f08a890b76000c05980c508e605c40a18c14879323a4660435381a201dc30283531d5e360c37780b90afa3aa2013c3c5004d0dd612d871286a703441ba80bf06a5034e2ee852b01a60b821a9cc8d11d20d4a1bac07707ee0f842278a8909e6034430280031d5e346c646890111d23aa47518413094a2a42050c33101410d2e03b800307ee05c41f089650a020f420b8c07707ee1bdc54440e38d3e05c42e18fe681430b740718cc1014202cc16e834b079201dc3028cd106ea30ea1e4c95b196d0f1617988e286a7224c4ad8ea281430b7405080e30f5e0d2a071c2dd00ee02d41e2883101c6116c1fb8a89084e13f41a943c580ee0b7435d80b500ee121c1f18a5f078a0f24355861486970d2c16e80d119190d2e05b80b319d20d2c05b807701761a966d6857d951213cc480434b81a20aae03b86051b7a02dc75740d180ee18141a58589105e162406880770c0a189473e40d186960b74198857d0143028403b800307ee2a241f085bb107a11cc1ea848f01a2019a06bc44507a9)))) (q (q (ReplayFast.packedGroup 6 0xfd44ea89f5039a17a42afc633101502a60548d9088a300f422840a9815236942af8d9c8ddf089c511466d8f160be44c2463183a61ec42d28401138617fc3cb86308c5b151c3c7455f817a0ec434e843117923d3462640a9815236b226fc88d109102a60548d65048e36743e586b2832f0b4449a40a99b5a36fc6ce80a91aca157c26f81970cda1e420cbc3b5032e31321a1c1e50c7a0274354823107c60d0c363866a89bf137c6b24337866e011c3ee87808abf11f405d86df058a13cc6e080c11b76231462641e58c7a07922abc59714e107c616782c9046202740f88228815302a46df453f85ba15120bac55309a502a6054854505ba3132054c175015235946ce84df9aee19b44c887911792218462640a9815236721d6c457107102a605d86df058a1a4437f84f301520a621aec2ad09b21bca14ccdb50f6e36f2054c69101761b7c37f86a50e62313428184fd00e219f411380a9075905d66ce8175053106360f182f9031905d66df81751aca0d742ab444389be361a1aec35d08861a540f6847d058a1b1c279853f0c5a0ec4118809d0c7a19ac30e85fc86bb1a1c1ae863d0abe18b433687910dfe13cc29f466d858e360a2afc35d0c7a07b423e82c509e6157c060862d83a61e04627455f83a61e0462a45578b4a0d7432281871b06153e2858a70830f2abc1ae85ab017611f438e818686bb1a1c1ae453f8182370226fca1f1b8912360ff81e10a7e064a0bacd9d02ea1692221cdbd143e360a0bacd651b7e36b46c8817509bd07362d585ff01763edc23e87470d4a140c1f08071091a18c40e686ee82eb0ec40ba89911792153c6c182c70f22110a2a7c3b1147217fc05d847d0dbe18b427982c51f41137e1d886850bfe3ec46bb4471858a03021fcc07107f219c222ac47313ca125a1e1c49d082610b425b8a5482171a3408586fb0a9d04061b285050d1a03441f18a5f1fce022c08083c308e21152221cf4f1899106600a83ea88133d5c1ed42b19b8a15f467741658d12181400e84e502ca0ab405984df05621c121f4c40906c1045e33684d7016a0f3454484970a3a045c281855f088601c2131c69509ae098c1f4417981760df202cc4d500b205e41e985b30eed0d1e1fa860109aa0d1c4fa841907a50df626a86e11066155c1be43cd80262a241fb83cd07c11186230810486cb1c1c1b245758f36098e2ba82628f2321244898d828ed710c420a8f55078114fe144853e8ebf00f43e346718ce20f8a3aecc491e9a2f0a3a3c0bb02351d161ce8fa2890f121c21347319f6e1bba397c4871f15194e43480690ca606e2347c68f05a2170a394c1b5036e087c162866510fa0302373c2a10f9d11de0dd81b5036e087c1628476870f004c1fb83e3018a141c1c3443b912a10ea33ac2cf06a510ee37383770e3e10ec45743658bae0d9406886751fcd1c1e282850309fa181426a855708c201c2372c9b100d119c633e83e08c5b19c4082862d096e1e8236fc69510551aee282847c8d671a343ae435d8bfe112210bc21706b91a962a987e08d3f204c1414429885229643d241d583aa00d234dc5310d35122624487d48d3714b401a467f911230f223ac475027919f627e826e8cf717043af4679860e311a337c53307c1142e285866f113a35da337c30506063702285ce3d1d660c246c1448b817a035475443f187f601c2097c013025e1aec1fb8a8907e200b422981a10a15115624580fa828b11540a243f18d762a2422d83f08cdb007426b894087e3007422983dd070a0f5212cc3f104b107d6026856903ea109223ec69501761bfa1ebc003005a0f5a1f9c3f3135a2952211c68d08f90fc626583f3077a045c1e9425987e220c4211837108b609621f8c3ab0be217dc51f84cb099e0f8c1f8885d00e10f0e346848901b212b401683c310b11886080805a8bdb1a5405d82488b2f165c71a86b31ae5165e2f6859706123a822f6cd7f060a368a2ebc4d50d0e12b2257c4b5095e1a1c30745bd8d1a215c3654597860e0c0c731457384f61d1c1cc83550d350eae2b9850309fa0eac22983dd103e0dc4337457393ee140c27e83ab103e0dc4309442390620dc421142ab982a07fc70c4019855600640b4425d84ba16bc5974561802e05a20fac45f03e9156e024837f11060f82069c0130a4e149406944058026101405380348aaf1814343827b0b3a164c33f451d80260fdc24b8a01077a0f5417085f304f1110e26786210a3902ae27e850307ee035c03884430156135c44f806681af006426780d68a3b133c4b5446187e211841e9449787e22954230c48913ed117656a87c3149510f6283887288730be439443bd800600b47ea434787ea0162021c043068d0eae21e8438872720fc0df845306e10bbe19f82ef021d0d1e28287c2861701243f3425988e201c2119c3f706c1076e1838d148387070c02181db08ba2154119851d09e61aec625877f194508ce02682328387010c22e81c30a3a18ec44d842283871174185404388ba010c1f083e70c76108c21683bd068d010e1c981db046601341a384610a3a16cc2b985df08ba0f8402780430cf618ec24b81c306860964301876b0cf21a021a1c629068509660d5887704b1070e1c981db046601341a384610a3a16cc2b985df08ba19ec31d83b3075617f436f81c312950eae30183ab0ed5125e1c981db0a3a) (ReplayFast.packedGroup 6 0x70c0cb416587d2059211fc22d047d1106265881e81a7179406943c99f6e0f2214fc0b3053d01b62cf806c87f302ec39d42078dee081a19cc4a306710d6e1de835a80af0d7402b43dd81661ea2180c0b30b410a0e05c844084fb1a1c28d86ff03e313f41fc4187830e18c40f88ccd081e09f401a8b050f0d09f61da80b918ee012c7bd41f184fa18c40f8818719160a0c2828ccd09e6332c1fe8cc88507103c7f38a5f08e61aac227840f18ee0a0c01a878719990a0e05c804b01d612ba13ec631030e0a0c2828c770602113c13e8ccc86031aa43638300850733347f3844f04fb103c63b84f70f0e00d20f8c1870c621a5405d83b50d661b7c13e8c770c7a07c42fe427d81761b7c162847d0d6613cc6668ccb018233220c3c18704f907ae2a6896e830f061c66341b18b260da43cd418781761acc36f86c708fa13f434a81eb030e0a0c0d883dd09ae198456844d787ba06d426b861d0cb2112226bc4e90cd506c61f081b10c3618a4224865b036906c64cc8669036217c431741eb83ae103c1da85a50c8a07aa220c5230aaa209213ec4d7081e110401a827d0a85110622084d68a87271466645378e062aec7da44418c6202e43598ccb0882333228dc0b90aaa1f8226bc6311915116622c89f6872300b41e640cb90c22ef203dc0a30e6e0e441cc8713019601ea253cf4d17c1124e4308c16890f34ec20c8c0e890b00b4001817888f315240bcc179093d11ae216899c88c31814734445d92b600d2225cef710c2303a221cefb10c23042201c5c50e490fe628183f8880310c41e0437d88d6270c200837c87eb011431b43c3801e01140a788dc874f2f944308e94870f2f6c4308e56870334b44308bb882371a9408d867086fb116434886710a0a04142a987e10b320ddc2af84e886ef1c8c3e1872a867f3adc19f8bee868f0cac1a383ce86b31f145808850868f214424985650b910cfe01f833e81af135c06b41758d2205d219fc3b1102d0b2e3688386852f0a5c1654331805a051a03ac4bd0daa01d406640df8ada0cac1e780cd06b2037c1c08726863b00b442c41e583ca1dd2185c0b101d50b9e62e81c318c90b8639e8df882e310fc185817084c700540b4425d8aee00b43a441e58eca0e3c1bb86da83c3122428886208383136424a81d48087057c3e986910ace18fc06c85030085065e0a3802d0fa6140c2b380d902be18fc1d9831d09ea1bb2021c45d0b321cac021872282f312dc204410183fe07840c982f9051217ba07dc2c71225035e24b8104806b00d46ce40a992461c343c0822f008e1c4c010802f0146029c23c83d7166e0ef202cc1e5151100d601a80a905c2369201ac0d7006a065c02c80a91b3a1a3414c833f01a21acc2828a2f0662297c045821101f500d60cb8da5006a07040cb803501ae01640548299074d00d606b8035032e02a40808d5d1b4205e41be80b5068d048e3c087d1045e011c17382d506f61ffc10e410181ae00d40cb805901520cfc12e826302460402131c33f143e040212ecd6d1ad6358c6b482c7116612140dd809d0ea505e650f8d9e806b360c01a81971b4a05e40e0cda104ba36620bcc197006a15d425b80a901ae098c0bc8d5d1b3e07046d0403581ae01640548299189202a402c8197053200d41d3c34305e30fdc54483e10fbe16ec41e83f2806b00d4054429985ba0f32141c70315760bc414141978152016414c80391aca0ebc30c802d032e35fc1db85890f550d1e4468ce6807302a46d2803900ba0b860558dac839b00b428d410184c2045c0e640599b3a01640548101079a04a46d6413f848e121a080cda501570fdc54483e109e6113c1e1405d827e040202ccdbf0532017402c85571afd016602c80a909360ebc00983cd07ee2a2401687df001617742f289ad07e614ac29b806105c1016614c805d068e0fd40558d7f00b211042214059853201741a380d7015635fc02c83a714e1016605486051afe0df434384d500b202d46d18305170e073c42586c881af00dc05440ab853201741a383f50152100c055846101a2112c00983f7151207541f08503091e207c03880d70a3911866d783a71eb5112e08b80a888070fd405483af1b020cfc0688d85022e339450d8bc30eba31241fb86b887eb35642208d6c868f0a6402e80a91aea35bc6b982c71aae0cfc4608d7885632234671425d8fda1e3a02ec05d1b3907066738297136a366a02ecda5053202a402e8dc7006a36c41fb834680bb369414c80a904ba070402e83f705620d1e4e083e080bb02a412e849b016622441fb8a8900ba1f7a12ec0a9015609741e68a89073a13cc16280351b5e1edc6d5425d815618042f489f50f2e06d412e865908921a546d6433f868e0d9214cc0391b390736253857e82470a44091405d8bba17941f9805d0895048e2bf8d6a807300e46b28d83015202ac09140399b3a02a401c849b038207346e182990afa33b214cc0b30ec23edc1fb84110a8507366de84f9039a2bd467441cd8d2616b40598299058a1a7c42241c1815202ae30283cc807336746d680a91aca00e405583651b06048e2c48dbc81571a44300865d080627544fa8461101613542f44039839a02a201ac0bb0dbe11f406883af0026045c1fb8123067e0f8401a803904b6021405581c0839b36b405d847d0dbe13cc0e682c506ca0a646df41cd8d26)) (q (ReplayFast.packedGroup 6 0x29c421c86d684530f9c1fd83bf096e0412000c00107c202140ea410b821608746fd8e910f762fea10eca691d19065601d86910dfe140c27e86a502f70fc433841758d2200ec05a81750dfe19c427e850307e1056674886251ca1042e0858e32807708a40ac80bb007615840c34159807603d41a1803a829b1a4442f814d0c3e1364072871b032903d600880f4822720c41d584f106bd01761d5825907c63f9c22d817a807700ec05d805d02261acc6344113845200ec089803b0d7600ec02e815900ba00ec11480bb0bce26445d84159848e31fa02ec05d04520b9c0e1803b08fa090c41b84f300e311c4635405d807608a402e811302b2070c05d8695043a31ec23e84fd0a061a9c038837109a61f8461e8cd70bce286c5d6421d81761a5410e878b0a720d7c27980c1047b0b142e1421d81761a5417c8287058a1b7423e415981761a5423e85c309e613f428182c5043a05643188ccc82b3070c0ac87e10d4e01c210ec47d09fa1a9c1b84197809e03aa089c6950176170c16485ed047e04e202ec229032e00ea021c77900b900ee021803b038632da021c0430002000c3ad811318b2323c01d8c87048a3254649872904aa06ec6368fc30bce2e82089c0430eb6044c0018001007632e41228c6519b20b1c66d821d173631ea10eccd9058e00ec65c814108a6116c11e86871182335a089c04302261d6c63482c70006000401d8c5f048a31ac5388b9b05f20c1c62b8c45027205042b487d70279044e114804302261d6c44685891882337400a80e50ba22ec417484fd13220e4c63f4113858e044c060826504d213cc1488307000600041f18fe70dfe297c22d85f70d0e0bfc2338c508227000c000824502260504229845b047a1a1c10e4113822600544468c4284ab04e44ab81408497162474141f586c607d42b486ff089212cc281841b0cdd08f637f84fd072609e403841c1851e10ca021c0431919044e64080e393222eca021cc630452010c0e0802d016a02e40718cd504aa141434686b1145e0dd411e84490496108403284ad09a2166c34c858d0b96044c1828c4684ab010c11481c1016a335405c8255111a310212ac2c7111a09a41838c2a83831acc0de820302d2070412a8bb118fe09ae0ff88f3058a2e6a12ac2c7138a19e413441c199c232045348c5482bf0c1c53840d997ca264471b404384520cc411486910ace18fc24d815f0fa6036427e850306ee0da4229883b008612440e042438ace18fc348849b07621124094802d04d6057c1bb84f5008508a601d8cb6830f067c4144115805a002a085ce4b1c9e045472840f581ea017e41481c716d207340db837905aa24dc1e2805e81eb071c1c48b691f1e06da056c30704d101ce16388b280b7182c32285fc8077016c23e84fd0c6202ec35980f500e60bbc085847d0a0613f405d87310d4a072c03883fb015a00ea085c10b00b602ec359847d0d2a170c16284f319a6333c0608cd481eb016c07a848082ff09540da41598f6e335c0608cde8217016c23e84fd0d2a02ec2e186310216056439886a50759056605d86b30d2a170c23e84fd07160b2416786c702b20e6c153868104860d3c29786c10be2134421d41598d6620b403482290d7a20e426884568217016c34a80bb0b860b2416786310762042c45184af0c1625c4372410b80b61a5405d85c30d660b24167847d0a0613f4085897100d20a8c2ae881a8217016c0c380f58d2a02ec2e182c508fa13cc3598cd30f6e3342039c4d90ba213f434a835d07ba0ab44de405d837206d416284d680b718c420783b102fe1a4407a85050d661d6c02e8a2f00e604a430c8a5f000a02d41b685fd08ee0844355810b07fa1a0c22382f300b60b3416983250e4e18ac0ac807f081e0174517844f10f2104a07ac17f0c620d146468cc719a60b1c07a8365003e334426bc1bb116503d614d8cc719a60b1c2078cd10de203d43e4847681eb334c663879301ea13cc08a434582fe18c464684d706ca0ec4348840f193e334c63182c7111a09a461d80b50d9a1dac01a8bab06060d1463c44d7991a33442c48c62895f1e4c56f802d01ea110408244818c62331a23bc6911fce297c37f84730d5602d4307805a82ff103c0bf86b3145e02e42278343006a1e1c66a43fd8b82198c2394343825220a20bfc631095e05fc646420b8de21d34350847709e63e1c5a7417f82fe082c14dc6071051082e1058cdf19c20b1c08a88b31336099427981bb18860a2407a829a8417334c10589c518f1082e1a18cd1199e0b1c7f4417f82fe335466983650d0e0ff4207849b138a31bc62b8a71111a0c1c2f5820b006a12043b58b9e87fb1a1c2078343058e29c41328307006a02e402586ff09e60ff4075867e82ff05fc635821d8b12337a0bfc17f18d2162466e417f881e2714163817f04ca13a463e417f82fe29c40dc8789060e0b5401a804b02d608720bfc2c709ae0994323823102fe13a61488c5689af087c26b844f1fce13cc08a83fd02fd135e163866504ca171c63244af8c6233340c38ccb1916071c3948cc9068612ba266c1c70e5112be5b4821f204e31da00bc0170901128e30483cc8877115c33440438386010a211c5f708750dd60e185bc868f02c41a342f38a0a108a127c24f06e90bb617982ec8363174c0d843e98a6e1c0206bc0b501ad042e266810a832f) (q (ReplayFast.packedGroup 6 0x1a341d881290bfa1acc05d80b5000a1d6c28288cf14be0f944778923108620a402186450d1a188416b87430b361224031808b11ba1c7c10b404390d210440db400180b6000405d803b00862134089851d07ee133c26583f904de101422083de80b700040218113022d010e01d800101760ec40218af7030d010e000847d0002016c05d869500760ec40f68781066e010c167841101c20bea082c1e3082e087c43640e1817601142aa830f02ae04ea06bc227049e06d202dc63100b501ee060894f0285016e00080bb0d2a00ec02d80430092117c2a882790849016e05d869500760ec423e883710860ee402182c9059e177c0d8806900f6016c2a9834a80f70a8426884b0800300ec000805d824601741b54073816a1a1c26c85cf0d8101762f88828803f19041b54017906a19ec7f34001800218c400b803b0772007c024845f01ba233c03d83e10be217dc27985030ab60dfc2a88425005e14cc2ce81b704f60b1479f8f390f6e3cf200fc03b0772007c00b8eac803f00ec1dc801700e601747938eeb003e3d1406b84c310ca353a06bc16b0802309a02ec01700e600ec1dc805d01c20b1c08282c701ad04165cd8eec81c304145ba850309e63e9c2b5803b008a0ec407084c70bb20da412240e180760ee408882c704d20be40a64073802e01ca068c23505a901ce01d83b900ba18946dd405d80760ee473d4017802e000602e80010075017e16a816d0279007e05c8072802f005c01d83b1003e011405c807b00be0384068815902ea131c0e48b8b162e0af410f8fef035105d602f8eb1003e0384068805f0076005c03d80b902b205d40e9872882eb00ec05c8deb132221845f541599c8638cc7208e371c7e1ca40dd81c91b92287468284190237245c5ea40e1803e00ec5b28011002e007c02f80e10236056403d8ea502d6076a0acc05f002e007c070811b00f600ec5b2816b05d20564394802907c60f84279844f0f3a03020acc16b05cd046e01d8b6501723a4c74880110762377439481bb1f86129a070c05f002e007c05c8e431c76390410580731c7d034605c827d0075017e00f805f00f702e401d80dd0bee07d202fc03b003e2d940088017003e017c73f8ee702d63c8c4e280d080bf005c00f82c700be01ec06bcb9b02d63c94068c917184901ee00f80b90076219403d80738d0e146c021405f802e0b1c7268b9b1dd1010e0ba86fe803f017c6c1801700be153c6df40178c8e017c07082430d2200ec00b80d101ae11641418d8306ca00d400f81bb19d236fc1638043133636da021c0731b79005e323805f01c2005c0ac80431d6103861218691007616ac32e80e1023600d2070c5ab0076180c07040439b063aac5ba81751f4e15ac05c803b008a1a942cd8eaf02760be4021411b808a02e45ba856b1f4e046c0f883e90b36166409d837701fe17c40e8875882b3017c00b81591b7e3e9c2b58b75017200ec02281750b3604ec17c861682eb140c27e817b007505663238a7105f205343488175048e00ec1d88158829b090c01d8035008a02e45ba856b1f4e04ec27e85030b3605ea00bce3d00be005c6bd803b16ca05340088dd8829b092c082cb750a0613f401d851b02f503860e485a90209005e16386470486017c13482f9002e0382082c75902360fa200bc3b10076005c1d8803b1aee011405c8b750ad63e9c263813b09fa16c200bc14d1aee011405c8b750ad6005c09d84f313120912070c03b006a011405c856b1f4e2d9409d84b701c2166c0ca87a10ce1017e02f81110076012422f80dd0746233c1f085f10bee140c2ad837f0aa2134c414802f036a08a410f850b03c5017e01d805f0003034408b83f7079a0004149407b9cfe0b1c13287b519e2266c6eb405f80f6096408286251d4a3a44008805f03b7245c5f4410580f61334082807b04b229a41798ea70022017c173407b820a00ec16980b503b601ec3128ea51d223ad42a68ff717d2036608880a30bc2113c3c3407b8076041416980b503b629a4192810500760b4c05a81db022229a403d830903d6078c06c821f117101ee0888ea705de02d400180050076028c2f089a7089e104c216807b06ae1042179ce9303d63a220edc1db1bb23904143c88d1a25076e088828703b638dc721854d082a105c218844f0ff62f520edc1db074a29c20edca71111a076a169c10500760ec412c82d30c4a3a947488eb50a9a3fdc7a68be885a70964082803b05a60bca192cdeb03d63782179c86105d207ac177cdeb13222faa174c0d91bc10b9e48b8bea85a729a412c42a788621422143c111073e29c471942599cfe041471e81110a9d08762a6878a820b041410e8247805a20a210ec691076204140ba803b02b32bdc37f802700222da40e383d9001504160ba8105048e18c4114849b02b208747148eb1121a352a10eca691d5e224c6f285871d55056610e8158848f044401d8631048e3f9c1f18a5f08d20ffc16b4247805a1a4401d8503094a09ec39f867d0ce2220c2f042299ba638f44468d0e832b372c683810b911a38ca082c175032a00ec34886ff09e621841be810b020a08a43128eb0845300ec4308a6912323a8a082c03b0d221bfc279886106fa042c0828e831bb2344c48a8bde820b00ec34886ff09e621841be810b00761a4437f84f3045219c42ef8553020a166471e8245858e) (ReplayFast.packedGroup 6 0x1bc08a801307ee0ec41b089d902ae07fc0d08cba82af016403780511b4a0ec406d800102e90456037801300a201646d280010762055c0d481150002342c213857d08c106a602c80511b4a01bc00983b1016222444ec804b18e5055e00980010762399408ac115084d01be02880591b4a01bc0ab81af035200041d881b101aa1cd425481c913222eda0e4c3b100020354254800f13b226445d341b183920ec400789d9193106a609e81a90762003c4ec8c5e835f055c037805100b236940d88def035e06a20d8c1b10e6a34e44c8857b076200b42548ba6836300b419f81ff0362222c68f41b18af632620d7c57b18bd055e037805100b236940ab81af00960c2c0d8804b06161bd4025830b0393223468f41b1835204f20d7c06f00a201646d283b11c8e1cd4685800f13b231ca0abc05100b236940378e6700960c2c0ab8def03531cd467c41578be228ec69c406f80b201ba08ac04b022902ae34d81e880b3055c0558058832b004c1fb823309b6075424a80af0742096c5a38200829b004c1fb8001151205341f0416b8762004c0008427005a002c1fb83e3018a07540138fbc82af01642518157032a05aa0d0c8f51181065600089911c31055e02c800102ae05ee016842682af014402c815700020ec4254817581da109a0b5c05100b2055c00983b102d6012c1c8800a82d70004738415782fa00d20a6c5bb0fbe179402d407786560f3c0668641159e10d43a0840280c70c143c5405980b20144414803500c601dc39a83b100020354254891707622eec007869d13b221e2098c36b0261044e25f8d0081eb245c5e740e1922e2ed44908bd2811b151c7fb407780c6014402c8829006a01dc04688291be902360b9808d0762036c070408d905237d404683b101ea254477440f58c3203d2046c3b10162003c07589d9009631ba03bc05100b220a401a8077105237d4414808d01c326445fa408d9bea0ec406d817280ef0144414803500ee372c0918c5a80ef20a403b80450616048c0ca407798de012c185888d1865018e000805900ee20a41d88051006a0354254806300ee20a40288035122e00041d880d509522ea41d8800101aa12a402280eb111a245c5dc407780a220a401a80011be200041d8888d1a4202c406d80eb17e2012c4c88e4880b301640468051022600b4430814d01c2237c3ed80450af61bdc03b8cfc81c300b443080ed05ba0382089c051193e00b41d88157006a071c0db814d058a1c5c0894157895205320a9c00f02a603ba07ac88d1a0d023602c808d005a218407a814d922e03b207ac05101ea1f6c02286f702d503d616e802d10c20532046c0f5076200b402c808d0952055c02580eb02d603b448b8173911a34920abc059011a055c0b5c3b1005a12a407689170eaa37ec458880082af0ec401684a9029b03b448b80e193223932046c05101ea00d202cc05101c202341d8802d008a002c008857b10c200040a68029036e0b1402c8cfb13361fda0a6c3b1005a0114005801110c200041f0844f00b237c47ff8bcc80b303b4000891700b103860a6808d076200b4254808507ce03b447d80e0810b02141f0414d806a0ec401684a9029904c6025813105b210d42e487d709b9053600080ed122e326a04ec04500023f9c049816f0ea102360008dac810b00445b481c70ed1018e48b8bcc80b714ac2ee81ae80b316243f5405180c63a8c0ab8013076201440a6805102ae0fdc046805b15120f84279850700b2115202dc05102ae000402c82f080a3055c02880630002016c06982cb0c12027202dc15707ee0144493808d0026018c08880010762062c06982cb0c9223bc54483e108b217c42f9802d0c0a13cc237800b109a02141e881d505da0e141ad83d50b22167c07782bb06921cac3bf805a81a70fdc00083e307c216ec069850c80a3055c046801307ee044400083b1084e0f8c1f0802d09e6002c02889e50b76004c1fb849707aa11cc222806108f6115a0abc06302ae3a8a0acc4bf1365055e046809b00c63b2209ec8291bdd02763128dce811b018c037c0011e35018e037806307ee2522037c00100c60fdc046806f124e3222037c063011a01bc02cc3cd0be2090402c86a9013a08dc19a899e80df018c1fb808d07c22b7c1f1806f0c4a00041e686051ba2162473a408d8116018c2518063011a04f20a6c391019d023600983f70002109c1f183e1005a034c227863704de023404281b900ce068427186a2827b018c009824107ee0444000842707c60f842f98605089e16ec10884730ae21794247861107a2272415f87df0396194c1c7813d0ec626a416284170a9a1eb44608f36827b13fc3a586e30372087c32b8cc282530ec406787810fa20cdc01482fb07c5018e4ad800100c63aa208bc03d0b22165446e406392b6018c08b80011052071c16e82531ce1045e031811100020ec408b88ef124605cc07080d510c20cdc73882ab0ef9045e000811701aa21840008896822f0004312805d1c91044e455881a81c3000476a408b80023aa2031c95b0002330201dc0471c6d00060008129105200ea02dce171cda1eec609403b8076000435980bb145e1414346812900b6151447783e50d960f8c00280b509ce018c160878080c71a3437e84d1095a164c36282b914b60d2411781ee80b7000428284fb000200ec517864904de))))) (q (q (q (ReplayFast.packedGroup 6 0x7d60508051108607d40fbc0b708b907d60288731154e3d6471440a180a233e46f784bf017a1a3c05040f9818e191c70280f903b70fdc0098a8905b60f8207cce05018e014409f80d2818f031c3238e05004e0e8c630863f00a207246168c691346316a063c6471c0a04240134019833603e40138e0500a200640ed87b9018d076e63586430392095463441c987621cba00cc19b18be38140cd801900a106c60278141106204c20cdc0f900a2381401388a1006a06c40cd802f808e08bc3c087d112920b3c017871283371c340cd41b19c0a0a6401340f9804e381407c8051016e02043478c6b0226066c1d8842f0c5a2f4448b8dfa833733e46f789a31c29044e05b81390c8607dc5248141044a0e5c3eb872d086a0d4a07cc0270096014405b8e0507623dea013c0271c3101c641883c7102a10f2013ce0500e2103c013845d00a202dc3478c6900a202dc27c8c6b0236030417c82c504fe06e41618faa804f01c42078e0508ba01c40288e05016e1a3c00b819b004e38c40898906804f02dc34784f90362151c3a687fd0182113c07c8fe70ea2009c2d9887e836313e468188d31bf9066e0cd805080e306c462f81b11c0a014403880bd18b6006609f801880e3014470281b10d1e0064634807100a1006600c814c80e313e40e480710b85072634484ab1eb106fe344823c8363381402881db03e202f40d88e171b9e00d43dc8def061204fc3c58e148363117c2f081f3036206fc0e441f388be0f84168802f036d06c605e81bf036237f20f8c68f03d2385c6e78e15006a1ee44b741e990c60374467845f0bee0f842e182fb0419076e0ca8cf9016e1a3c70a819b134637ba0cdc0b707e9065605b868f076209c422f83e10047008c04e4183805a15da040c22f010217dc17e415980023812097c331104d01460288e0500ba18fc06e8c62821320c40df83f70c7e109c1f183e10be616ec098841d0ee604bc20381b910de3eaa02dc033078a01a2028c05100b6000462e405b80a200046ef805b1aba18946e680011bbe383406fc3070fdd016e028800100b6317202ac01300a9016e028800119ee00046ef8e0d138a37341da80b91e9a2f2c1fa8ded03aa37fc2188ff7078214e425b84c30dd63822028c05b1bd601446ac8de31c0a31644be805c80b7060c0ca8e0500ba016c027814108a604c406f8c6080b738140c1819b032a017402d810918b605643128cf080b7004c1fb88310032016c544419b98d60656702805d1142381402e8183033606520dfc3cd005a01aa0cdc45f1fce13cc3bf8108832b017406e82050be20f320c1c0511ac904c61d883f7063a3dea06fc09b18b5031e67c8a311bdd02ae02c8e0e80a301440258e0500ba190c71580ab018e378c6ee80bd00960174321813905c604c410f844f03b5031e0288e051c56012c02e86430156031c6f880d50096190c09c82e30262087c22786651c3d031e0288e051c56017402586430156095406f80c71bea03542f340df99ea340406a8130818f012c32182e3089e04e410f865704aa02ac1d880c7093e28c425580df0225031e025864305c6114c09c822d015614e4388870b037e10a41348267089a066c162859f036e17340f9818313f6031c46840f391420172055c3b1002602ac1fb8831001603cc1de40af8b6a15ba028c0af081e014467b8e0d1c02151c48384b7097e13046f68e09002618142044113822637ea08ac11500bd02be0f481f103e902ae02683b31062004c1fb801900160ef41eb802d01560654057857904b614c410041f1842231740f88de319e61cd46ee41f1842e27140f8421799e2374439a8dca842301341d98c5d02f63dea0f8ce211bfa1cd468141e983d207c47078cf91bde12fc2778dfe83e308140f8845f1fce13cc10b8211008a00a44238df480530c1422f83e100522e1a10bcde319e6234c6ee421199e237444698dca83e307c4102ce0d1c4237f4681845f123d07d602e8dfe83d30fd401681e9084e07c66ef81ed938a37320f4c02d084e3832040c22f056e13b437c82cf01021e020edc6651bd10756321809e83a300b400184788397151c0bc40df8d2e237c102407580ea037a0e4cdcb017a37420d8cdfb12ea356a08fc569096612d429285110b76047a0d7c34d0665029e31382eb0f62074c4e48635014e3eba047c275011e06a602684bd0ada058209ac3390a2216fc09a41a188c6208a0bac2c507b905ae4c485c50e4d055e61980db1745017e022805e827b26445fe411b8a8e1e2a08ac56f0b2a04ca062c0b11121022e0008c1480b3103c1308058810b22346a1405d818a3a8c028c05d094601741c88051006a01741d88013001601140628c8c80bb0174123805d018a01441d88e8d1b0612a4414808507ce23ec076405d8116017406280bd1d1901760288035022a01741d884a9018a246406283b1094e26446ee405d8762014401a84a90116031408a811b07620114005805d07620b743c0861900520f8422787fd1d65046e08d8e32822b014401a83b10952031464189171741022e04580c580de128c02c80511b4a01bc1d8818b018a00440058045196d0316000802d01aa04f2037c06f076e016400080c50f7a109a062c06f00a201646d28001022a05ec00983b10952002c0228a8907ee000400980c500b70f842dd805b02d5045602c80511b4a) (ReplayFast.packedGroup 6 0x271c5088436812b1ce40574085851215fa02fc0810052008c022900d001e15ec2fd8843010a017c11a8475010e016c1cc815105aa04ec17c881306e63d6c07780e7096e0bdc35f849f1df2151c78b405b8822016a02fc1b90f12076402f4085808a189c0e987b1046a11d416a8087078a00ca040c023008a0ecc806402983da3832011c02300e203cc01440718102011c11787d10f021e24167824f030a01a42fb830d050a0d440f7402980460c840148d3100460c840148e0513063a6a014c0231c0a011c11780290fa21e0416281bb031e07e40f782f904d23462014c0190046260c74c4023804600a467d8d0d13220e02014c09500521a3c053802300e239940698387122e3922038c095118a00a4053802300e23cd470d8085006a0cb42494085814e3c741fa8ed7122e124a038c095118a00a40538023003201c401a81670d1e005c04c8085065a032c08ac54d06121d343c381e3089e193410f83e114ba16bc0da4099814e21844c88c0a80e31a3c03883f5010a026476d89170197218460c40998e9a1ca40c681bb058a063c0c880c10da607f40fd829509e61db428b8fe7089e105c20986650ca214ec2a0847f04422de43df408590c21852038c0a71e3500a604a88c500463cb400c8085004702544628023014e00a401a80710132256c68540998d1e256c69f8d3b12ea3502038c0950046029c0148035013201c44ad868f1cd623847364071806a23144ad868f00e2152c196844312de112a038c68f1e56268c0698ed08053025401180a70d1e0264462802900e2344c685862d1a2901c6053868f00e204541fa862d0196245c6934115822a34a448b8861177d04564268991177d01c63478d3f1a76350427c83f51a3e221406081bf1a7900a601180950d1e00a403881150a8e0fd43c7868f1242394208ace8513460fd472940718d1e029c73589a307ea391a014c023012a0264462802912a2231401483f50d1e01c47788861122e30a2038c9a310c204f2014c68f014e00a4069886100e23b2c4d18f2680e31a3c038807b93223042038c4f913462bd419f807b0d123b32014cf2b13460fd47684023812a017404a80230052233c2798d4d0efe33a2014c8cf08be218c27988d3005236443bf8ee8805313cc1f083cb078e1e343094023812a117c1f088cf09e601244318099004601c40148d0f0217234c0854029822a346c08c802910c504666a68115919e117c1f0804910c601c427981150052234c7464115919e012422f83e110c601c439a8ee88133025446280191c5e026434780a71c2623143168e2c814f06540f44099812a231400c8e2f1baa27146f3402388be0f840118862812b025434780991c023c0c72b8d2d139a3a5a04cc0950d1e029c70281151cc6342471a8099038200d204cc0a7022a39546848e630a8e28c404c4115814e02543478e05022a00d435a8597035e046469b8d190fe204740818b9a82331a3c108832d03820462108c90d1d4106be77e8d2b03823a5208ac0a7012a0454702411997c6213410b41158d1e045469b89c51a3104563478115037206dc10f81bb023206bc3908211109a409c10bc9211d0d06be0dc821f0e4230244268ec30456161447941198f3e3a5208ac68f058a045408c8547035e08444268a3112263a1a108c907097e0fd45f641af8a8e1a3c5cd83f51fee3a1a08cc9131d4104564898e94812b3bfc04a8e5a81330fd47224095814e04640d7809502ce1ad404c88ad059e00d411c8f0f06120cb407c877f09f2003460340f9909e2ffa04cc0a7012a00d40d788ad058a08447b38d18812b06bc49f81bb115a08e43c480a7023204541198d2f042e151c39e88ad059e011411c87890ffa113c04c809505be097c07c8f0a842f22b4167893f037608e43c48a1d042e3be2119c2cf1a6e287478b8217908603e20d7c0a70232085c0d780350d6a0c243878309065a0894184892104521e2c602884d1d7908a6603884d1d81089677b878b1df506be10b81af014e04641128d350c5a34aa112c2250a8e1e3c49083f51d81089677b8efb09f23d6425f84c11d6e3be4426868900f62ffa10bc0a71a6e3c6410b86b50f1d085e78c8f59097e0fd476141af814e06bc1088d311a6a3464695874d060a1c52108c1af014e04644e68e950c5a3a7a0d7c0a7023234dc4468ea08233382c706862d1bfd00367a6803d0146003440c8501023206ba0c6c1b9036e087c0dd818c822b029c021c2390f1222b4022884300860b540ec846d06f60452106cd09111a38d2102c5150cbd08061588d6e83eb34544468e4283b70a3c0a141a397f60cb4778419b9cb636740d18f0e810b021475440f983b21b9a053c0a710c63c24010c04908ca08e401040a7814e03861d98f4c814f006428c818f037606d410f81df1cb5028631381d30f62029c175840b127101461638f42808726ac04c4027869e1b62010c095004206d200cc1591c32191c02880270032381402186410d260c9c1d884490e8a0724318802d15ae148414286b71585010e05086471c0a010c0ed40a180a2009c00c8641064e162a021c051004e097400cc6470336009c70283b10032010c62d80bd085e0382021c6470032103c0cd81db1c09009e70c86471c0a009c06380f918c602840fa805110860b443478923101e02f4021803519ea0c441d4854905c1)) (q (ReplayFast.packedGroup 6 0xeec77e80311d2901ee0168003006a02c477a807b00fb072c750407b927e06ec016800303961e7c69b402b9c0a008c006802d00063c3c0158e551c6a01ec1838267051e0a446848e5f09ca0f6c216850880f738d444688c280573c3c011800d005a000c01581110776059c032803102f23a52018c309136612dc1de811d0efe03dc43a8031170d00ae78780231c0a00340168003005601ec0e58e9480f70c1477a85470f1e099c1478127119a191403e402b816200d2011c0230632003405e802b1d7501e605e8ec28057003400e8023005a3c3c03c8171087e3dd42fb802b096e26cc13080fc80f300340118519016e066a021c2d10372087c1f6402b85a2169c0db82f506ae1e9a011c1d5001a02f40218e450086008c006802d1eea00ac25b8e63136635ca021c00d017a3c3c02189c51d19010e7878023001a010c015802d1eea12dc4d98d82805700b43118f750a5a10fc00180050162068401587e509d601fc03c85df0ab2095c18a821501120552021c00d005a008c7ba84b71e1e26cc6ce8305016200ac09382668057068401686231eea14b400284e1041e05141a087e88047396c01580231c0a010c5f3832d1b05010e01580231c0a09ac04f8bc68057008c7028eb3184a07fc47982c50b2e09a2014ca691e31008e702800d01620834787800d1c0a300c088826b0445007611c88ad0186119431d87a3025a1d9c44c400d804600a4006802b08322314052807b025200d4040868f003a39e47398e6517b639dc2a680a71cea0c0417c8042814f14242188e49041616b4737401d8d1e005c0b38615061200744c88095982e045460c408d9c720164732407b80520034052803502ce00ac4628e2100be386c707868f00e2005c70f81151ba100ae0068efe803b1dec605400d8052008c0068419118a029401a801d011a01c4015895b0a9601c43478419017e03a4184807b0f162644243402b92b600aa046c00d014a017200ec029001a04a400680a5005200d44ad8029001a231405280af00b9003600e8029004602940b380950d1e01c40068239115a24fc01a82cf0a1e029c4278f0f015639540468bd8815706ec7e18c0709f2039a053c50f006a059c3dc8e0d1b9a382c27c80e7103a1142006c09500e21a3c01480a502ce007401180cb014e00d42a5810d0a9601c43478309018a003411240a78052025434780a50d6a02aa04ac023012a00a40528167003a008c03280a70d6a00d42cb8819022e114408c8e55054e2f6208cc1190c4a2f8a08cc26b1fee3a5208bc09b1d41029e01480a6821b398472e878b1ee60be41808e5e8197382c6ae8e071c1a25d46e640a79bbe357401bc6251b9900760148023003a01c401b8419014e00d4065810d022e256c08c411b8612068c08d877b17ed0466723832d17dd045e09e8e52821b1a3c06940e98f1e39aa065c029003a00dc053845d003a00dc05388c500e200a4057c1f11c2500de00e80710d1e00a401180a502ce381401a80af115a24fc28780370f9a3b0c7228ec109f220743af80e6806f24fc0dd88ad058a01c43478165109a032c0748e611cbe13e43db80371cb103a6426893f037622b47e180e709f208a2073c3090a9627fc2f185191329032e7318fc3181102be038868f015e3b0c75b8e451d7a07ac76040af80e21a3c42680af0a9603143c78e60818b152c3478309044a03143bd8c06818b0cb40f58c04815f0eec055c78f1e31029604c8022803b008c00e809900b900760118095004600a404c801d014a00d44548e34814b00d419e8e98813f1eec601401d8046007404ac0470129007673180230052007404c809f00ca059c01e884d002a002c1cf87cd1031027e01a8ea1060630240ff865e8133003c431401d8052008c702805d10c6233c00e84f31ab61dfc6fe40298046025c01440218042218a04bc045201a17ec42185c3054a19d2049c04501b600540a785fb0636170c15282c900d2089c0bf80a481033aa402c8f1a805300a402280950045017e0558de28053008c02280eb00523aa40228023108600a4062805f01460f0c2c1842d01021abc3e284b70781020672489c51db9017e7008f031cae09ac60040439ce61e2c73b4029804601140758028805739b44c88c128053008c0228029201a0ecc042802b00a60f0c2168ea1012e0e9a015ce351bbe26445f140298046011404a80450046403400783b300be00a405183c3022e16e4015402980be14e401180431246011480685fb0052031404c82390f62024c29e405f808a010c491847502de008c80688430bf6020411c88ad0a7a0b1402f4043808a008c80683b30052010c7888f130c5a3bda04cce5d1c0e3c4c1358c04805301140118029012b4034042c5f9013d00a60228023201a17ec0148843124603140428539012a02bc034809382a2003c24f8093096e0b1425080e901de13cc08682b50bb61ba204ac0850a72008c0148843001e248c139862700d20b140a8809384ca294424f4085808a008c80685fb0052210c491864708ea05bc040c76302ba0b14434805f82a21e0c09d402b812605bc2b74029808a008c323808100be02547c285390052031404c80af005605bc2b7858f010a054a015c0451f0a210c0158092815f003c1e289c7039e274c21b852d062500ae00782d500d206dc0a8802b10f604ca04cc62705aa) (q (ReplayFast.packedGroup 6 0x4070811e808702d414380b9016a08040af81f4807b0ed480682008073000474c40319322179c5f3401f876a007a017c62509bd007e31289910f0a11445e44015801a005476480090d0e0ed430285fd0246191200ac009005e00c400f800900920ed4806801480631a1c1da84d50c0a17f4018800314ae107c2b985d68063181426a868710661b8420f827b07a620b41aa852707321c14361402f8bfe00c200fc0b5002b05cc746400d801200047038e0d1bfe377c705801903aa03946e6853900c500260068009118a0e8c00f868b002a00bc021880f03920b4403d81b7050206ec090402f80be0a7c01740158012007c491800d0d1600541d183b100d600e401680bd1f660174407829f10d60b4403d8d25036e0a040dd82a1143a3b9201cc009001a0e8c00f868f00b9007e00a800d00120e8c00f8f1b1daa016448b8ea9011600f44308003016e035c05189a700b617841ab844f0a3d007e00a800d00120e8c0368059003e02f40fb8e8c803f002400a806d001a007c01c8e7f1c9a268c48b8d0f08322f7201cc00910c20024036806b001a0e8c00a805900fa01fc48b8c231346256c5dd8097007101fe080886117e901f6746891717ce106439a8d1a80db01ac00a800d00120e8c00f8e671d9202f44c88c0d08321bd2035c015001a002446283a31c2237d471280bd0032106407a40158012005409f8043801a00241d1805c802b003400483a301a50026006801f1dfe010c00a80b7016600b40048e05001a1a4c035892310d60b447c5807b036e0a040dd82a11e162874697406b9e1a010c00a80b7001a13e40c180350fe23bd2021c00d002a1a3c021806b1e1a18e411c864f0e9622b4162895480d7010c49f81bb002a00340368e048087396c00a868f00d6010c01a8ef50fe213e47864043801a005443882891c0a01f4049804280fb1a3c7868ffd058a0ca4347869309f212843d985390bf212a4015406b802a3814006868f07660124080806b1e1a3aec60189a30f8e34ba03dc2d1037206dc188842305ea1d5a03cc10101d901b637781210791005677f8e991cb60054702806d00f202f475d407980f2074477a4079806a02c4011406d802a02f475d8015005a0024006863f1f6638140b8851901e21df478682c7143e244c45340159dfe005474c4065943e397a00ac01500ca00d4036809b1d7501b642685190efa396a032ce5b1c0a223430b857f132234bc17c828906b2300a021c519032500c631387b101420342015c045027605ac7fd4027847226aa00bc62500690056702800d1d32218c00b80150047223469740179cb6146404c8017040a222c1818ce6802f210c024863f0ada06a4047801702da1e2429e868b01fe009c39540178352023c4d5400d8046005c190800d008602cc017822f000a1f443c082770376261200bc0231ce200340158043016e00c401188c5016600bc032803500da01ec03c8167002e3c6c48b80d9012901ee0118f3280db3b74762832d01b22fc2032c0310056003402180b7000a117c46783e10bc2168c0f980650ea1010e0068023006200ac2458ed4806300340168427005500be00c8e1a80573bfc011c00d000a02f401188c5005600c411788a10f0206ec02180b3016e1c3403680350f9a232c0178ecb0cda3b3a021c02301e600c601188c50086017401880798c8a0722018c00d017a008c0158031008600d403c895b1c8d01e600680bd004600ac02188c5006200d43e6805d0166232c036807901b2046a03cc0bd1d9625bc767406d803237da032c5d30b6626842124043801a00c401188cf09e600ac05e80430efe3642021c0bd1dd100c6011800d016e017400680b7016200ac01188c5017a117c46783e109e6149c7748031008623bc032831500f201b474640798216341a036c26b17e9019600287e9092204b42124043801a02f401188c5005602c401880b708be0f844678527000a3e1406e85f7005a192c04e850d010e12642e985630d9e10940368137065e0d241cc834f05aa1b140db81bb02e6345c50e8e8e8063031c6fb402b804605ec0064023801a02f4011802b016e059c01887cd00860c84386850f1d863adc75e80791d81010e00680bd004600ac05b80310f9a059c6f68ec31c8a00d4184832d17da010c760850f09f225bc4ff8ebd04720242018c023001a00ac05b802d000600c438686b502f2019203cc4f90e9a1ff4527844f0706052a032c78f1df500c6006802b016e008c01886b5090900c6006802b016e008c01a8dff1dfa39541968031047222b416780f88063008c006802b016e1ad477e80351caa00b40048ef712de3bec3228f8a8057003405e80311d0e00c40158023001a02f40328ded1306347405880df006901960188079001900c6011800d005a000c018807d1d2900c6702800d005600c40328547004601ec1838267052204443d7878f015200b40018f1509ca11ac1ed407b930623b2032c02b1c0a075c011800d130634ac05886b50f1e032477d4031804600344c18d3701621ad43c780a91e3100ae011800d017a00ac0188ec31c8a3a1c2c08eb70a8e019401a8f67023a040c3f84065817a16040588a0d1a3900c6015800d017a37b2015c00d1c0a00ac456893f058a06ec0188e351cc602b43cf88c28063008c0158e05001a00b4001807b02220eec0b3806502f2) (ReplayFast.packedGroup 6 0x64172822f0365001e0048013020e001c0064015800a005201cc321002500de414801280671bdc414402b8e6e086c01584c4800f02ec0384005831600240008e99000a062c00480470002001c4c18d2e8063070c02e400f801e0c0415680b300ae1364072812b01dd00be1518209151900ae2f2810e804f0a7447340238002300a010c1ab10ee084c019401f8bce017200eccab1e9a300a00cc389002500160c58004801b003400940098012004e631801d1982006405e80050d1e334c009801f196e18b466a401f803202f4002868f002632dc6698cab0032245c009800513461e3c4ad853918762eac51a80348027330400981c31955004e00c80bd000a1a3c00c8005002632c4656801f19661d3427c89a3110a1b5c61a8175195d007e05e874918e204042f38ba48027334c00c8013000a007c27c8021017a12744c884bf175a098c61e402189f202f47ac89a3110a264401086890b860b140608c4304c62eca010c3ef04c62eba00fc0190026001405e802119b631ec089801f189e1a242a58f7319ad008627c80bd00421a2400f85c308e23202010c4f90042221463e402184aa22fc66f4013800a004c05e874918f1007e2e182c9027208fc12440199956327c002813f029a0fdc2138a89039a1f7c1f9852b00c2019a009c0050aee00b42f38078800f0ed40034005800a31740028c59000a006402e80210026007a010c001004200b406a842718b5007e3998c568033001402e801903863892002c0051955001e05a900c800b323400389c5000e00141d88625111a315462180db01c5004e026830a800f001403780010386004c06a800718f6330c39a80211879001e009863118f200046608141089e04e410f800101aa007c010873518722a5c003401f8e6a000406a80211885004e64f81b118f1001e2bf84ef05160a3425d84b90caa195c3b78672800b32346558007002601bc00080d5005a0ec4002840d18b632843128291111a312c0a18156802701bc0038013003e189462640138002004a00fc5e7040615b413a84bd009a007c007845b0ee2058200fc63f0ada12f4026860d0275004e0eb802e800f001c6464005805a000c002863f10620b8c22d831d05fe1752003c007195600141c880010006211c64f400798c6004c003806f18e1001e00980071cb6000400f8d0f18ea1cd4637401f800200aa009c013003e050402784530262004c0038c3b0002330439a8c9e803f01bc009c01f00260ebc0278f7a8027001c00f83af1ef6004c217804b006a008c61a8ca7194a2e942a48297195e18140bc402380aa1624657401f800e007c69786411806010451d401f803e008c3208027009e28ea013c0750991008e00f858900463aec34280530c82009c01a83cf019a0cac11881f900ee0b6421a87410b6e0e344af81b6804f34bc1478f5f097e3bfa011cd331d7e3be478084310455007e18f8ef50d22014c0134007800e007400f8023005f0174015c1c30211008e638801f804232aa003c01d000e007c011802b00ba03ac2f3804d17ae026c5e0402b811a098c5ed4023803a001c638801f8042325c00781bd194e026c01a83471749001e0038c6f003e017400e80eb009a001c63a809b1aed007e6388007800e007c010c19700b9007e00781bd1949001e207806f003a001c64b840f00a6329c658809b117e00d465783cf0d0a08c403b4007992e103c320801f006a0f3c195822d00960b64806843502a2001c0bb401f8136329a00ec0011955005e024803a801b00240008e990012003400b802d0f2602d4004800100460052006c017001a14fc004400d8012000474c8017001a103c0048001003a08e4456893f0c721e2416281bb0f62007c01a80370f3e3d9c684819105120a4472f80210c9d007600480170d2200342078001076a3d3400e8035005600bc5ec80310ed63912018c0011cc20154032402f876a3d34000830304d21dec1638c06805700046e68a691c1500a60008e5a804f000475d876b180500761da8f4d00022dd47d3856b008a2d94432802b0a4a144409a83170ba60c8a00bc0170072002200bc123003a00240008017016a009c73080fb1a11009e00b800d081e002405c8035000a000418180290a9a04740b18104802f005c01388ad058a0034207801f006a22741344027801a103c0048001004e00d400b8e611cc639742cb821c802f00342078017004f00240008e5b0012009c02283b52019009e004801d076a009c1828a0d04d63d345dd4027803a22346a6401f927e08e4004804516ca009c3f1401d82b2002200ac0191c0d003600680090072002400085891c0900360068f2100120004024801d002a1a4431f8567067610ac52c846303c217740f240158012005405c80b5000238240ea8e9d003e22346884015801207540008e091d5e002402483b51cfa179c8068c2103b63522006c0090002003400a8ef48043039438c8072802b04bc004400d801a0074751800d003a0c8400a401d803a008200fc01f060a099c1478a711a95007e6e0830300a209a2006c00d02463a8c00ace67138a3c92006c00d002a00240ea801f0072126c0178042803f00240ea8687003e38f400486870062007e00483b703aa016400f8049007a00240ea888d00920ed402d830704d20b140db81bb031e40342f3815a80b740340fa40598012)))) (q (q (ReplayFast.packedGroup 5 0x39946858e47001e066473488bf1cd5001e003800100a9001e0008009000e005468540078002002400680071ae2256c722400d800200546864007800e34246b9800f0301001e4ad8ce30a26003c6bd88bf1af10006003800100a60ed400e4007801a000474c8007004612340008e05038a1a540028011038e00f40cf80210552016a00cc1c716d206dc1b78f8e80270994144802903bd00360068019004500360068001076a0164655400d80320034000801300962f2a00cc00d00020064702402b844e08d40344019905200340008e05000200643048eba8033001c00c86910002018c3128ef50d5a367200cc0010056001400c8e551cc600346e683b518e200440018d730a9a3fdc0be8e448033003400080050056373400c8c7080572714028402983f2206a00cc011009d003600280011cb600041da89910039001e0148005809200ac0058041008a00340038005038e006429a402b8022001200cc0190055003600685f505ba00fa006c00505ba00cc11681e7005e003440d874f05120b141328c84801b00cc116802f001a0172017c5f30be200141b381c5005e01a2019cb690009001e002801b000e01040264007800a006c01c8033008e001a019c03d0009001e00280070065011e0428044807300141b382af056601a4002822d16d10056154803c800f001400d83670032071c5b4822d03ce01a415981a6800b001400980610012000401c8014800b004c0238009017e018400385f90016000400284828007000c7f9404d8006013201dc003007500fe001803e803b000c00e406380061daa00fc003003d0186001807080bf000c347405b8006220202cc00315ed015e00183ea809f000c431404b8006012a022c003019d002e001800a801b190c0068006806b000c0b4400f80060c041ee818900120ed40078451002500b60018fd0804b000c0228fd0800700940018001048e3812001c0250002015c72d8025016a0004697818b005a013c01280b900060164486803480b300040a38f0e8007015c0278025000202d469780030172000438485971419015e0018004809f013c00080031d3101560be8008809f062c0044025848e0022001c0bb005a000c00481c5009e06ac0d6826d0366009411a8036809f071c004400d809e190c02a814900190156016852880a30004787404d8092002a025cf4d00930ed42fa88290011010e0e28395036900f60e381c5007a06dc40d819f059e077201bc013006e0e741678043038a061c0ee881a808700dc1ce82cf0026071415482a3034a067403481b504a21cda01fc125002500f60e38666807700fc420400d838e1bdc1038011035a) (ReplayFast.packedGroup 3 0xec401d8007003d00260048021003a00b4012804f002a00041db8da5001a026c00b4021802a1cd40004009802a007402b80250012256c5e04009922e00067268001004218240044021879a396a001c021006e017c00182610041009e39b82a300861d3a009c00100121d3c1628b69043e004a010c00100122da43a7821f058a008474c800100260022010c0051cb5000e00080090052008401580110092009c0018e9f0cee35fa015c0271d2900a60008ea9004f00040258009033e004401381c7001e236439b802b008606ca011c00100110086027801d800200440044015800239c2007c001002a0022006c0010012)) (q (ReplayFast.packedGroup 2 0xc40014007800a0004004801100320004004801f000500060078001000e006c0278c8c8013071400881c7004e00f2000c0130001001e02e80028003001472d80070046002400a8001001a070c14d818716d21d3c12682c51036274414482651c7d00360118007030e0172003c01500021cd4011801d006a) (q (ReplayFast.packedGroup 1 0x14001804b00020e841cc8219126d000600180010022012400581c716d2020c39b4003800a00040048011038e001c5b4874f06f20b3439b82510476) (ReplayFast.packedGroup 0 0x46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33758 : (runProg 6 (evenMask 217) (s33758,get4 s33758 0) p33758).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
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
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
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
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h53 h54 h57 h68 h75 h83 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u11 (R u3 (R u1 Z90 1) 3) 11)
  have u7 := (R u11 (R u3 (R u1 Z99 1) 3) 11)
  have u19 := (R u11 (R u3 (R u1 Z102 1) 3) 11)
  have u35 := (R u11 (R u3 (R u1 Z103 1) 3) 11)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s33758 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1112,Z5741,Z1112,Z1112⟩,⟨(R u68 Z1854 68),(R Z7002 u35 35),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2551 113),(R Z7532 u35 35),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z299,Z5053,Z299,Z299⟩,⟨(R Z1302 u81 81),Z6058,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2045 48),(R Z7117 u7 7),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2892 u118 118),(R (R Z7681 u54 54) u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u11 (R u3 Z530 3) 11),Z5221,(R u11 (R u3 Z530 3) 11),(R u11 (R u3 Z530 3) 11)⟩,⟨Z1482,Z6344,Z1482,Z1482⟩,⟨Z2223,Z7213,Z2223,Z2223⟩,⟨Z3099,(R Z7779 u35 35),Z3099,Z3099⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5460,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1607 96),Z6642,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2352 48),Z7437,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3339⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4720,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1163,Z5785,Z1163,Z1163⟩,⟨Z1911,(R (R Z7028 u54 54) u118 118),Z1911,Z1911⟩,⟨Z2669,Z7551,Z2669,Z2669⟩⟩,⟨⟨(R Z379 u4 4),Z5070,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1337,(R Z6122 u7 7),Z1337,Z1337⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7134 u7 7),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7704 u35 35),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z647,Z5264,Z647,Z647⟩,⟨Z1507,Z6472,Z1507,Z1507⟩,⟨(R u48 Z2260 48),Z7250,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3151,(R (R Z7809 u54 54) u118 118),Z3151,Z3151⟩⟩,⟨⟨Z926,Z5534,Z926,Z926⟩,⟨(R u96 Z1652 96),(R Z6890 u7 7),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),(R Z7459 u35 35),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4837,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1212 32),Z5842,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1959,(R Z7051 u7 7),Z1959,Z1959⟩,⟨(R u113 Z2725 113),Z7641,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z471,Z5137,Z471,Z471⟩,⟨Z1358,Z6174,Z1358,Z1358⟩,⟨Z2146,(R (R (R Z7153 u7 7) u54 54) u118 118),Z2146,Z2146⟩,⟨Z2995,(R Z7739 u35 35),Z2995,Z2995⟩⟩,⟨⟨Z676,Z5309,Z676,Z676⟩,⟨(R u32 Z1531 32),(R Z6534 u35 35),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2309,Z7271,Z2309,Z2309⟩,⟨Z3191,(R (R Z7847 u54 54) u118 118),Z3191,Z3191⟩⟩,⟨⟨(R Z1015 u4 4),Z5607,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6934,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2435 112),(R (R Z7482 u54 54) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3620⟩⟩,⟨⟨⟨Z277,Z4925,Z277,Z277⟩,⟨Z1254,Z5867,Z1254,Z1254⟩,⟨Z2017,(R Z7088 u7 7),Z2017,Z2017⟩,⟨Z2823,(R Z7658 u35 35),Z2823,Z2823⟩⟩,⟨⟨Z503,Z5173,Z503,Z503⟩,⟨(R u32 Z1431 32),Z6230,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,(R Z7172 u7 7),Z2179,Z2179⟩,⟨Z3041,Z7756,Z3041,Z3041⟩⟩,⟨⟨Z723,Z5410,Z723,Z723⟩,⟨(R u32 Z1574 32),(R Z6598 u35 35),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2335,Z7404,Z2335,Z2335⟩,Z3260⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5704,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6982,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2479 112),Z7514,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1126,Z5745,Z1126,Z1126⟩,⟨(R u68 Z1860 68),(R Z7008 u35 35),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2558 113),(R Z7536 u35 35),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z335,Z5058,Z335,Z335⟩,⟨Z1307,Z6080,Z1307,Z1307⟩,⟨(R u112 Z2058 112),(R Z7121 u7 7),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2928 113),Z7689,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z591 u4 4),Z5236,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1486,Z6370,Z1486,Z1486⟩,⟨Z2236,(R Z7229 u35 35),Z2236,Z2236⟩,⟨Z3105,(R (R (R Z7787 u35 35) u54 54) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5472,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1631 32),Z6668,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2362 48),(R Z7444 u35 35),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3394⟩⟩,⟨⟨⟨(R u68 Z183 68),Z4742,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u83 Z1181 83),Z5810,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z1922,Z7036,Z1922,Z1922⟩,⟨Z2673,(R (R Z7559 u54 54) u118 118),Z2673,Z2673⟩⟩,⟨⟨Z389,Z5087,Z389,Z389⟩,⟨Z1341,(R (R Z6134 u7 7) u35 35),Z1341,Z1341⟩,⟨Z2121,(R (R Z7139 u7 7) u35 35),Z2121,Z2121⟩,⟨Z2979,(R (R Z7713 u54 54) u118 118),Z2979,Z2979⟩⟩,⟨⟨Z652,Z5272,Z652,Z652⟩,⟨Z1511,Z6482,Z1511,Z1511⟩,⟨(R u112 Z2274 112),Z7256,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3155,Z7814,Z3155,Z3155⟩⟩,⟨⟨(R Z931 u81 81),Z5541,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1656 96),(R Z6894 u7 7),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2405 48),Z7466,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1219 32),Z5851,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1972,(R Z7071 u7 7),Z1972,Z1972⟩,⟨Z2795,Z7645,Z2795,Z2795⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5142,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u83 Z1388 83),Z6188,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2162,(R Z7159 u7 7),Z2162,Z2162⟩,⟨Z2999,(R (R Z7743 u54 54) u118 118),Z2999,Z2999⟩⟩,⟨⟨Z694,Z5339,Z694,Z694⟩,⟨(R u96 Z1546 96),(R (R Z6550 u54 54) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2313,(R (R Z7284 u54 54) u118 118),Z2313,Z2313⟩,(R Z3210 u118 118)⟩,⟨⟨(R u83 Z1019 83),Z5642,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1752,(R (R Z6941 u54 54) u118 118),Z1752,Z1752⟩,⟨(R u48 Z2458 48),Z7501,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3677⟩⟩,⟨⟨⟨Z285,Z4957,Z285,Z285⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5871,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2021,(R Z7093 u7 7),Z2021,Z2021⟩,⟨(R Z2834 u115 115),Z7664,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z507,Z5183,Z507,Z507⟩,⟨(R u96 Z1445 96),Z6306,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2184,(R (R Z7197 u54 54) u118 118),Z2184,Z2184⟩,⟨(R Z3049 u115 115),(R (R Z7762 u54 54) u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u11 Z743 11),Z5416,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R u32 Z1579 32),Z6608,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2339,Z7408,Z2339,Z2339⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z1072,Z5715,Z1072,Z1072⟩,⟨Z1832,Z6990,Z1832,Z1832⟩,⟨(R u112 Z2483 112),Z7520,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4172,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1138,Z5749,Z1138,Z1138⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z7014,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2646,(R (R Z7541 u54 54) u118 118),Z2646,Z2646⟩⟩,⟨⟨(R Z347 u67 67),Z5062,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1316,Z6092,Z1316,Z1316⟩,⟨(R u112 Z2067 112),(R Z7125 u7 7),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2936 113),Z7695,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z618,Z5253,Z618,Z618⟩,⟨Z1499,Z6398,Z1499,Z1499⟩,⟨(R Z2240 u75 75),Z7235,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3121,(R Z7792 u35 35),Z3121,Z3121⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5487,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1644 96),(R (R Z6680 u54 54) u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),(R (R Z7448 u54 54) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3433⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4767,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u83 Z1187 83),Z5814,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z1931,(R Z7042 u7 7),Z1931,Z1931⟩,⟨(R Z2677 u115 115),Z7566,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R u65 Z437 65),Z5110,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1349,(R (R (R Z6150 u7 7) u54 54) u118 118),Z1349,Z1349⟩,⟨Z2133,(R (R Z7143 u7 7) u35 35),Z2133,Z2133⟩,⟨Z2987,(R (R Z7725 u54 54) u118 118),Z2987,Z2987⟩⟩,⟨⟨Z663,Z5293,Z663,Z663⟩,⟨Z1515,Z6494,Z1515,Z1515⟩,⟨(R u112 Z2281 112),(R Z7261 u35 35),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3164,(R (R Z7825 u54 54) u118 118),Z3164,Z3164⟩⟩,⟨⟨(R u83 Z967 83),Z5583,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6899 u7 7),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2411 48),Z7472,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3564⟩⟩,⟨⟨⟨Z244,Z4903,Z244,Z244⟩,⟨(R u96 Z1235 96),Z5858,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1991,(R Z7079 u7 7),Z1991,Z1991⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7650,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z489,Z5146,Z489,Z489⟩,⟨(R u83 Z1401 83),(R Z6200 u35 35),(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2168,(R (R (R Z7164 u7 7) u54 54) u118 118),Z2168,Z2168⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7747,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z703,Z5372,Z703,Z703⟩,⟨(R u96 Z1556 96),Z6566,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2326,Z7290,Z2326,Z2326⟩,Z3225⟩,⟨⟨(R u83 Z1024 83),Z5658,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1758,Z6957,Z1758,Z1758⟩,⟨(R u48 Z2471 48),Z7505,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3733⟩⟩,⟨⟨⟨Z290,Z5001,Z290,Z290⟩,⟨Z1286,Z5930,Z1286,Z1286⟩,⟨Z2025,(R (R Z7109 u7 7) u35 35),Z2025,Z2025⟩,⟨(R Z2839 u115 115),(R (R Z7668 u54 54) u118 118),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z511,Z5189,Z511,Z511⟩,⟨(R u96 Z1452 96),Z6320,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2188,Z7203,Z2188,Z2188⟩,⟨Z3054,Z7768,Z3054,Z3054⟩⟩,⟨⟨(R Z772 u75 75),Z5427,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1599 96),Z6618,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2343,Z7424,Z2343,Z2343⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z1090 u81 81),Z5724,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1845,Z6994,Z1845,Z1845⟩,⟨(R u113 Z2507 113),Z7524,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4536,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1145 u118 118),Z5760,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1899,Z7020,Z1899,Z1899⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7547 u54 54) u118 118),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R Z352 u67 67),Z5066,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1329,(R Z6102 u7 7),Z1329,Z1329⟩,⟨(R u112 Z2074 112),(R Z7129 u7 7),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2958,(R (R (R Z7700 u35 35) u54 54) u118 118),Z2958,Z2958⟩⟩,⟨⟨Z634,Z5260,Z634,Z634⟩,⟨Z1503,Z6454,Z1503,Z1503⟩,⟨(R u48 Z2249 48),(R Z7239 u35 35),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3134,(R Z7796 u35 35),Z3134,Z3134⟩⟩,⟨⟨Z922,Z5502,Z922,Z922⟩,⟨(R u96 Z1648 96),(R (R Z6688 u54 54) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),(R Z7454 u35 35),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3439⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z4779,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨(R u83 Z1193 83),Z5832,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z1951,(R Z7047 u7 7),Z1951,Z1951⟩,⟨(R u113 Z2718 113),Z7636,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z450 65),Z5126,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1354,(R Z6158 u7 7),Z1354,Z1354⟩,⟨Z2138,(R Z7148 u7 7),Z2138,Z2138⟩,⟨Z2991,(R Z7735 u35 35),Z2991,Z2991⟩⟩,⟨⟨Z668,Z5303,Z668,Z668⟩,⟨(R u32 Z1520 32),(R (R Z6516 u54 54) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,(R (R Z7267 u54 54) u118 118),Z2295,Z2295⟩,⟨Z3181,(R (R Z7833 u54 54) u118 118),Z3181,Z3181⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5601,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1723,Z6910,Z1723,Z1723⟩,⟨(R u112 Z2431 112),Z7478,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3616⟩⟩,⟨⟨⟨Z263,Z4912,Z263,Z263⟩,⟨(R u96 Z1242 96),Z5863,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2010,(R Z7084 u7 7),Z2010,Z2010⟩,⟨Z2816,(R Z7654 u35 35),Z2816,Z2816⟩⟩,⟨⟨Z497,Z5160,Z497,Z497⟩,⟨(R u32 Z1420 32),(R (R Z6214 u54 54) u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2172,(R Z7168 u7 7),Z2172,Z2172⟩,⟨Z3031,Z7751,Z3031,Z3031⟩⟩,⟨⟨Z715,Z5388,Z715,Z715⟩,⟨(R u96 Z1560 96),(R (R (R Z6584 u35 35) u54 54) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2330,Z7400,Z2330,Z2330⟩,Z3235⟩,⟨⟨Z1044,Z5686,Z1044,Z1044⟩,⟨Z1762,(R Z6973 u35 35),Z1762,Z1762⟩,⟨(R u112 Z2475 112),Z7510,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3761⟩⟩,⟨⟨⟨Z295,Z5024,Z295,Z295⟩,⟨Z1293,(R Z6030 u7 7),Z1293,Z1293⟩,⟨(R u48 Z2035 48),(R (R (R Z7113 u7 7) u54 54) u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2865,Z7672,Z2865,Z2865⟩⟩,⟨⟨(R u11 (R u3 Z520 3) 11),Z5203,(R u11 (R u3 Z520 3) 11),(R u11 (R u3 Z520 3) 11)⟩,⟨Z1466,(R (R Z6330 u54 54) u118 118),Z1466,Z1466⟩,⟨(R u11 Z2205 11),Z7207,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3080,(R Z7773 u35 35),Z3080,Z3080⟩⟩,⟨⟨Z777,Z5453,Z777,Z777⟩,⟨(R u96 Z1603 96),(R (R Z6633 u54 54) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2347,Z7431,Z2347,Z2347⟩,Z3331⟩,⟨⟨Z1095,Z5733,Z1095,Z1095⟩,⟨Z1850,Z6998,Z1850,Z1850⟩,⟨(R u113 Z2516 113),Z7528,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1119 u54 54),Z5742,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1856,(R (R (R Z7004 u35 35) u54 54) u118 118),Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z7533 u35 35),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z329,Z5055,Z329,Z329⟩,⟨(R Z1304 u81 81),Z6062,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u48 Z2047 48),(R Z7118 u7 7),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2921 113),Z7685,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u11 Z531 11),Z5224,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨Z1483,Z6346,Z1483,Z1483⟩,⟨Z2226,Z7214,Z2226,Z2226⟩,⟨Z3101,(R Z7781 u35 35),Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5461,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1608 96),Z6650,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2359 48),(R (R Z7439 u54 54) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3341⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4732,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R (R Z1173 u7 7) u19 19),Z5787,(R (R Z1173 u7 7) u19 19),(R (R Z1173 u7 7) u19 19)⟩,⟨Z1918,(R (R Z7029 u54 54) u118 118),Z1918,Z1918⟩,⟨Z2670,(R (R Z7552 u54 54) u118 118),Z2670,Z2670⟩⟩,⟨⟨(R u68 Z380 68),Z5071,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1338,(R Z6126 u7 7),Z1338,Z1338⟩,⟨Z2110,(R Z7136 u7 7),Z2110,Z2110⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R Z7707 u54 54) u118 118),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z648,Z5265,Z648,Z648⟩,⟨Z1508,(R (R Z6474 u54 54) u118 118),Z1508,Z1508⟩,⟨(R u48 Z2261 48),Z7251,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3152,(R (R Z7810 u54 54) u118 118),Z3152,Z3152⟩⟩,⟨⟨Z927,Z5537,Z927,Z927⟩,⟨(R u96 Z1653 96),(R Z6891 u7 7),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),(R Z7460 u35 35),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4848,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1215 32),Z5846,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1963,(R Z7052 u7 7),Z1963,Z1963⟩,⟨(R u113 Z2726 113),Z7642,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z472,Z5139,Z472,Z472⟩,⟨Z1359,Z6176,Z1359,Z1359⟩,⟨Z2156,(R Z7154 u7 7),Z2156,Z2156⟩,⟨Z2996,(R Z7740 u35 35),Z2996,Z2996⟩⟩,⟨⟨Z677,Z5311,Z677,Z677⟩,⟨(R u32 Z1532 32),Z6538,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2310,(R (R Z7273 u54 54) u118 118),Z2310,Z2310⟩,⟨Z3194,(R (R Z7848 u54 54) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u83 Z1016 83),Z5624,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1749,Z6935,Z1749,Z1749⟩,⟨(R u112 Z2436 112),Z7486,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3654⟩⟩,⟨⟨⟨Z281,Z4926,Z281,Z281⟩,⟨Z1255,Z5868,Z1255,Z1255⟩,⟨Z2018,(R (R (R Z7090 u7 7) u54 54) u118 118),Z2018,Z2018⟩,⟨Z2827,(R Z7659 u35 35),Z2827,Z2827⟩⟩,⟨⟨Z504,Z5177,Z504,Z504⟩,⟨(R u32 Z1432 32),Z6296,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2180,Z7190,Z2180,Z2180⟩,⟨Z3044,Z7757,Z3044,Z3044⟩⟩,⟨⟨Z724,Z5411,Z724,Z724⟩,⟨(R u32 Z1575 32),Z6602,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2336,Z7405,Z2336,Z2336⟩,Z3261⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5706,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6983 u35 35),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2480 112),Z7515,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3885,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1127,Z5746,Z1127,Z1127⟩,⟨(R u68 Z1863 68),Z7009,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2574 u118 118),(R Z7537 u35 35),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z336,Z5059,Z336,Z336⟩,⟨Z1309,(R (R Z6082 u54 54) u118 118),Z1309,Z1309⟩,⟨(R u112 Z2061 112),(R Z7122 u7 7),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2930 113),Z7691,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u68 Z605 68),Z5242,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1491,Z6380,Z1491,Z1491⟩,⟨(R Z2237 u75 75),Z7230,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3108,(R (R (R Z7788 u35 35) u54 54) u118 118),Z3108,Z3108⟩⟩,⟨⟨Z883,Z5477,Z883,Z883⟩,⟨(R u32 Z1636 32),Z6672,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2363 48),Z7445,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3395⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4751,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1184,Z5811,Z1184,Z1184⟩,⟨Z1923,(R Z7038 u7 7),Z1923,Z1923⟩,⟨Z2674,(R (R Z7560 u54 54) u118 118),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z392 68),Z5097,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1342,(R Z6138 u7 7),Z1342,Z1342⟩,⟨Z2122,(R (R (R (R Z7140 u7 7) u35 35) u54 54) u118 118),Z2122,Z2122⟩,⟨Z2982,(R (R Z7718 u54 54) u118 118),Z2982,Z2982⟩⟩,⟨⟨Z654,Z5280,Z654,Z654⟩,⟨Z1512,Z6486,Z1512,Z1512⟩,⟨(R u112 Z2275 112),(R Z7257 u35 35),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3156,Z7817,Z3156,Z3156⟩⟩,⟨⟨(R Z932 u81 81),Z5563,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1657 96),(R (R (R Z6896 u7 7) u54 54) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),Z7468,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4858,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1221 32),Z5852,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1974 u118 118),(R Z7072 u7 7),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2796,Z7646,Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5143,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1390,Z6190,Z1390,Z1390⟩,⟨Z2164,(R Z7161 u7 7),Z2164,Z2164⟩,⟨Z3005,Z7744,Z3005,Z3005⟩⟩,⟨⟨Z695,Z5362,Z695,Z695⟩,⟨(R u96 Z1547 96),(R (R Z6552 u54 54) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2314,(R (R Z7285 u54 54) u118 118),Z2314,Z2314⟩,Z3211⟩,⟨⟨(R u83 (R u68 Z1021 68) 83),Z5649,(R u83 (R u68 Z1021 68) 83),(R u83 (R u68 Z1021 68) 83)⟩,⟨Z1753,(R Z6950 u35 35),Z1753,Z1753⟩,⟨(R u48 Z2461 48),Z7502,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3708⟩⟩,⟨⟨⟨Z287,Z4965,Z287,Z287⟩,⟨Z1281,Z5872,Z1281,Z1281⟩,⟨Z2022,(R Z7094 u7 7),Z2022,Z2022⟩,⟨(R Z2835 u115 115),Z7665,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z508,Z5184,Z508,Z508⟩,⟨(R u96 Z1446 96),Z6308,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2185,Z7199,Z2185,Z2185⟩,⟨(R Z3050 u115 115),Z7764,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z748 u7 7),Z5417,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R u32 Z1580 32),(R (R Z6610 u54 54) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2340,Z7409,Z2340,Z2340⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z1077,Z5716,Z1077,Z1077⟩,⟨(R Z1839 u35 35),Z6991,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2484 112),Z7521,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4212,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1142,Z5750,Z1142,Z1142⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7015,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2647,Z7542,Z2647,Z2647⟩⟩,⟨⟨(R Z348 u67 67),Z5063,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1317,Z6098,Z1317,Z1317⟩,⟨(R u112 Z2070 112),(R Z7126 u7 7),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2937 113),Z7696,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z621,Z5257,Z621,Z621⟩,⟨Z1500,Z6400,Z1500,Z1500⟩,⟨(R Z2241 u75 75),Z7236,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7793 u35 35),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5493,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1645 96),(R (R Z6682 u54 54) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z7451,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3434⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z4769,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨Z1190,Z5815,Z1190,Z1190⟩,⟨Z1937,(R Z7043 u7 7),Z1937,Z1937⟩,⟨(R Z2678 u115 115),Z7633,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R u65 Z440 65),Z5116,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,(R (R (R Z6152 u7 7) u54 54) u118 118),Z1350,Z1350⟩,⟨Z2134,(R (R Z7144 u7 7) u35 35),Z2134,Z2134⟩,⟨Z2988,(R (R Z7726 u54 54) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z665,Z5297,Z665,Z665⟩,⟨Z1516,(R Z6498 u35 35),Z1516,Z1516⟩,⟨(R u112 Z2285 112),(R Z7262 u35 35),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3165,(R (R Z7826 u54 54) u118 118),Z3165,Z3165⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5585,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6900 u7 7),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2428 112),Z7473,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3589⟩⟩,⟨⟨⟨Z247,Z4904,Z247,Z247⟩,⟨(R u96 Z1236 96),Z5859,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2004,(R Z7080 u7 7),Z2004,Z2004⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7651,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z491,Z5147,Z491,Z491⟩,⟨(R u83 Z1404 83),Z6206,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2169,(R (R (R Z7165 u7 7) u54 54) u118 118),Z2169,Z2169⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7748,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z704,Z5375,Z704,Z704⟩,⟨(R u96 Z1557 96),(R Z6574 u35 35),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2327,Z7291,Z2327,Z2327⟩,Z3226⟩,⟨⟨(R u83 (R u68 Z1025 68) 83),Z5662,(R u83 (R u68 Z1025 68) 83),(R u83 (R u68 Z1025 68) 83)⟩,⟨Z1759,Z6958,Z1759,Z1759⟩,⟨(R u112 Z2472 112),(R (R Z7507 u54 54) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3758⟩⟩,⟨⟨⟨Z292,Z5003,Z292,Z292⟩,⟨Z1287,(R (R Z5934 u54 54) u118 118),Z1287,Z1287⟩,⟨Z2027,(R Z7110 u7 7),Z2027,Z2027⟩,⟨Z2846,Z7669,Z2846,Z2846⟩⟩,⟨⟨(R u11 (R u3 Z517 3) 11),Z5191,(R u11 (R u3 Z517 3) 11),(R u11 (R u3 Z517 3) 11)⟩,⟨(R u96 Z1456 96),Z6322,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2189,Z7204,Z2189,Z2189⟩,⟨Z3075,(R Z7769 u35 35),Z3075,Z3075⟩⟩,⟨⟨(R Z773 u75 75),Z5430,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1600 96),Z6619,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2344,(R Z7425 u35 35),Z2344,Z2344⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z1091 u81 81),Z5727,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1846,Z6995,Z1846,Z1846⟩,⟨(R u113 Z2508 113),Z7525,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1146 u118 118),Z5770,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1900,Z7021,Z1900,Z1900⟩,⟨Z2666,Z7548,Z2666,Z2666⟩⟩,⟨⟨(R (R Z375 u4 4) u7 7),Z5067,(R (R Z375 u4 4) u7 7),(R (R Z375 u4 4) u7 7)⟩,⟨Z1333,(R Z6104 u7 7),Z1333,Z1333⟩,⟨Z2083,(R Z7130 u7 7),Z2083,Z2083⟩,⟨Z2959,(R Z7701 u35 35),Z2959,Z2959⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5261,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1504,(R Z6458 u35 35),Z1504,Z1504⟩,⟨(R u48 Z2254 48),(R (R Z7243 u54 54) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3139,(R (R Z7798 u54 54) u118 118),Z3139,Z3139⟩⟩,⟨⟨Z923,Z5505,Z923,Z923⟩,⟨(R u96 Z1649 96),Z6692,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),(R Z7455 u35 35),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3451⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4783,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1198,Z5834,Z1198,Z1198⟩,⟨Z1954,(R (R (R Z7048 u7 7) u54 54) u118 118),Z1954,Z1954⟩,⟨(R u113 Z2719 113),Z7637,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z452 65),Z5127,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,(R Z6160 u7 7),Z1355,Z1355⟩,⟨Z2141,(R Z7149 u7 7),Z2141,Z2141⟩,⟨Z2992,(R (R (R Z7736 u35 35) u54 54) u118 118),Z2992,Z2992⟩⟩,⟨⟨Z669,Z5304,Z669,Z669⟩,⟨(R u32 Z1521 32),Z6522,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2303,Z7268,Z2303,Z2303⟩,⟨(R Z3182 u54 54),(R (R Z7834 u54 54) u118 118),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z989,Z5602,Z989,Z989⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R Z6912 u54 54) u118 118),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2432 112),(R (R Z7479 u54 54) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3617⟩⟩,⟨⟨⟨Z267,Z4914,Z267,Z267⟩,⟨(R u96 Z1244 96),Z5864,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2014,(R Z7085 u7 7),Z2014,Z2014⟩,⟨Z2817,(R (R (R Z7655 u35 35) u54 54) u118 118),Z2817,Z2817⟩⟩,⟨⟨Z498,Z5164,Z498,Z498⟩,⟨(R u32 Z1425 32),(R (R Z6216 u54 54) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2176,(R Z7169 u7 7),Z2176,Z2176⟩,⟨Z3032,Z7752,Z3032,Z3032⟩⟩,⟨⟨Z718,Z5389,Z718,Z718⟩,⟨(R u96 Z1561 96),(R Z6590 u35 35),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2332,Z7401,Z2332,Z2332⟩,Z3236⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z5692,(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨Z1763,Z6975,Z1763,Z1763⟩,⟨(R u112 Z2476 112),Z7511,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3762⟩⟩,⟨⟨⟨Z296,Z5028,Z296,Z296⟩,⟨Z1296,Z6034,Z1296,Z1296⟩,⟨(R u48 Z2039 48),(R Z7114 u7 7),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2866 u54 54),(R (R Z7678 u54 54) u118 118),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u11 (R u3 Z521 3) 11),Z5211,(R u11 (R u3 Z521 3) 11),(R u11 (R u3 Z521 3) 11)⟩,⟨Z1474,(R (R Z6332 u54 54) u118 118),Z1474,Z1474⟩,⟨(R u11 Z2208 11),Z7208,(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3081,(R Z7774 u35 35),Z3081,Z3081⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5455,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1604 96),(R (R Z6634 u54 54) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),Z7432,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3333⟩,⟨⟨Z1096,Z5736,Z1096,Z1096⟩,⟨(R u68 Z1851 68),Z6999,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2518 113),Z7529,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1121 u54 54),Z5743,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u68 Z1857 68),(R Z7005 u35 35),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2556 113),(R (R (R Z7534 u35 35) u54 54) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z330,Z5056,Z330,Z330⟩,⟨(R Z1305 u81 81),(R Z6066 u35 35),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u48 Z2048 48),(R (R Z7119 u7 7) u35 35),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2924 113),Z7687,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u11 (R u3 Z532 3) 11),Z5230,(R u11 (R u3 Z532 3) 11),(R u11 (R u3 Z532 3) 11)⟩,⟨Z1484,Z6348,Z1484,Z1484⟩,⟨Z2229,Z7227,Z2229,Z2229⟩,⟨Z3103,(R (R (R Z7782 u35 35) u54 54) u118 118),Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5462,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1628 32),(R (R Z6656 u54 54) u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),Z7441,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3392⟩⟩,⟨⟨⟨(R u68 Z181 68),Z4733,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u83 Z1175 83),Z5788,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨Z1919,(R (R Z7030 u54 54) u118 118),Z1919,Z1919⟩,⟨Z2671,(R (R Z7557 u54 54) u118 118),Z2671,Z2671⟩⟩,⟨⟨Z382,Z5072,Z382,Z382⟩,⟨Z1339,(R Z6130 u7 7),Z1339,Z1339⟩,⟨Z2113,(R (R Z7137 u7 7) u35 35),Z2113,Z2113⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7710,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z650,Z5266,Z650,Z650⟩,⟨Z1509,(R (R Z6476 u54 54) u118 118),Z1509,Z1509⟩,⟨(R u112 Z2269 112),(R (R Z7252 u54 54) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3153,(R (R Z7811 u54 54) u118 118),Z3153,Z3153⟩⟩,⟨⟨Z929,Z5538,Z929,Z929⟩,⟨(R u96 Z1654 96),(R (R Z6892 u7 7) u35 35),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2403 48),(R (R Z7463 u54 54) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4850,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1216 32),Z5847,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1968,(R Z7068 u7 7),Z1968,Z1968⟩,⟨(R Z2731 u118 118),(R Z7643 u35 35),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z475,Z5140,Z475,Z475⟩,⟨Z1360,Z6178,Z1360,Z1360⟩,⟨Z2158,(R Z7155 u7 7),Z2158,Z2158⟩,⟨Z2997,Z7741,Z2997,Z2997⟩⟩,⟨⟨Z679,Z5312,Z679,Z679⟩,⟨(R u32 Z1534 32),Z6542,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2311,(R (R Z7278 u54 54) u118 118),Z2311,Z2311⟩,⟨(R Z3206 u118 118),Z7849,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u83 Z1017 83),Z5636,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1750,Z6936,Z1750,Z1750⟩,⟨(R u112 Z2437 112),Z7487,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3656⟩⟩,⟨⟨⟨Z282,Z4928,Z282,Z282⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5869,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2019,(R Z7091 u7 7),Z2019,Z2019⟩,⟨Z2829,Z7660,Z2829,Z2829⟩⟩,⟨⟨Z505,Z5178,Z505,Z505⟩,⟨(R u96 Z1440 96),Z6302,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2182,Z7191,Z2182,Z2182⟩,⟨(R Z3046 u115 115),(R (R Z7760 u54 54) u118 118),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u11 Z736 11),Z5412,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u32 Z1576 32),Z6604,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,(R (R Z7406 u54 54) u118 118),Z2337,Z2337⟩,Z3262⟩,⟨⟨Z1070,Z5707,Z1070,Z1070⟩,⟨(R (R Z1817 u67 67) u115 115),Z6984,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2481 112),(R (R Z7517 u54 54) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1129,Z5747,Z1129,Z1129⟩,⟨Z1865,(R (R Z7011 u54 54) u118 118),Z1865,Z1865⟩,⟨Z2628,(R Z7538 u35 35),Z2628,Z2628⟩⟩,⟨⟨Z342,Z5060,Z342,Z342⟩,⟨Z1312,(R (R Z6084 u54 54) u118 118),Z1312,Z1312⟩,⟨(R u112 Z2064 112),(R (R (R Z7123 u7 7) u54 54) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2933 113),(R (R Z7692 u54 54) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u68 Z606 68),Z5247,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1497,(R (R Z6384 u54 54) u118 118),Z1497,Z1497⟩,⟨(R Z2238 u75 75),Z7231,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3109,(R (R (R Z7789 u35 35) u54 54) u118 118),Z3109,Z3109⟩⟩,⟨⟨Z894,Z5480,Z894,Z894⟩,⟨(R u32 Z1642 32),(R (R Z6676 u54 54) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z7446,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3397⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4757,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u83 Z1185 83),Z5812,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨Z1924,(R Z7039 u7 7),Z1924,Z1924⟩,⟨(R Z2675 u115 115),Z7562,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R u68 Z398 68),Z5101,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1343,(R Z6142 u7 7),Z1343,Z1343⟩,⟨Z2130,(R (R Z7141 u7 7) u35 35),Z2130,Z2130⟩,⟨Z2984,(R (R Z7723 u54 54) u118 118),Z2984,Z2984⟩⟩,⟨⟨Z657,Z5284,Z657,Z657⟩,⟨Z1513,Z6490,Z1513,Z1513⟩,⟨(R u112 Z2279 112),(R Z7258 u35 35),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3157,(R (R Z7823 u54 54) u118 118),Z3157,Z3157⟩⟩,⟨⟨(R Z933 u81 81),Z5571,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1658 96),(R Z6897 u7 7),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),(R (R Z7469 u54 54) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4875,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1229 96),Z5855,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1976 u118 118),(R (R (R Z7077 u7 7) u54 54) u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2797,(R (R Z7647 u54 54) u118 118),Z2797,Z2797⟩⟩,⟨⟨Z486,Z5144,Z486,Z486⟩,⟨(R u83 Z1395 83),Z6194,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2165,(R Z7162 u7 7),Z2165,Z2165⟩,⟨Z3006,Z7745,Z3006,Z3006⟩⟩,⟨⟨Z697,Z5368,Z697,Z697⟩,⟨(R u96 Z1548 96),Z6558,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2315,(R (R Z7286 u54 54) u118 118),Z2315,Z2315⟩,Z3222⟩,⟨⟨(R u83 Z1022 83),Z5651,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1756,Z6952,Z1756,Z1756⟩,⟨(R u48 Z2466 48),(R Z7503 u35 35),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3710⟩⟩,⟨⟨⟨Z288,Z4980,Z288,Z288⟩,⟨Z1283,(R Z5883 u7 7),Z1283,Z1283⟩,⟨Z2023,(R Z7107 u7 7),Z2023,Z2023⟩,⟨(R Z2836 u115 115),Z7666,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z509,Z5185,Z509,Z509⟩,⟨(R u96 Z1450 96),Z6310,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2186,Z7200,Z2186,Z2186⟩,⟨(R Z3051 u115 115),Z7765,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z764,Z5422,Z764,Z764⟩,⟨(R u32 Z1581 32),(R (R Z6612 u54 54) u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2341,Z7410,Z2341,Z2341⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1083,Z5718,Z1083,Z1083⟩,⟨(R (R Z1843 u4 4) u35 35),(R Z6992 u35 35),(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,⟨(R u112 Z2485 112),(R Z7522 u35 35),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4236,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1143 u118 118),Z5751,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z7017 u54 54) u118 118),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2648,Z7544,Z2648,Z2648⟩⟩,⟨⟨(R Z349 u67 67),Z5064,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1321,Z6100,Z1321,Z1321⟩,⟨(R u112 Z2071 112),(R Z7127 u7 7),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2939 113),(R Z7697 u35 35),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z622,Z5258,Z622,Z622⟩,⟨Z1501,Z6450,Z1501,Z1501⟩,⟨(R u48 Z2243 48),Z7237,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7794 u35 35),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z920,Z5494,Z920,Z920⟩,⟨(R u96 Z1646 96),(R (R Z6684 u54 54) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z7452,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3436⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z4773,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R u83 Z1191 83),Z5816,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R Z1948 u54 54),(R (R Z7044 u7 7) u35 35),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2679 u115 115),(R Z7634 u35 35),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R u65 Z441 65),Z5120,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1352,(R Z6154 u7 7),Z1352,Z1352⟩,⟨Z2135,(R Z7145 u7 7),Z2135,Z2135⟩,⟨Z2989,Z7732,Z2989,Z2989⟩⟩,⟨⟨Z666,Z5298,Z666,Z666⟩,⟨Z1517,Z6502,Z1517,Z1517⟩,⟨(R u112 Z2286 112),(R Z7263 u35 35),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3179 u54 54),Z7829,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5586,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6903,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2429 112),(R (R Z7474 u54 54) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3614⟩⟩,⟨⟨⟨Z261,Z4906,Z261,Z261⟩,⟨(R u96 Z1238 96),Z5861,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2007,(R Z7081 u7 7),Z2007,Z2007⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7652 u35 35),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z492,Z5152,Z492,Z492⟩,⟨(R Z1409 u75 75),Z6208,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2170,(R (R (R Z7166 u7 7) u54 54) u118 118),Z2170,Z2170⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z7749 u54 54) u118 118),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z706,Z5381,Z706,Z706⟩,⟨(R u96 Z1558 96),(R Z6580 u35 35),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2328,Z7292,Z2328,Z2328⟩,Z3228⟩,⟨⟨(R u68 Z1031 68),Z5671,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1760,Z6971,Z1760,Z1760⟩,⟨(R u112 Z2473 112),Z7508,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3759⟩⟩,⟨⟨⟨Z293,Z5007,Z293,Z293⟩,⟨Z1290,Z5942,Z1290,Z1290⟩,⟨Z2028,(R Z7111 u7 7),Z2028,Z2028⟩,⟨Z2847,Z7670,Z2847,Z2847⟩⟩,⟨⟨(R u11 Z518 11),Z5192,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1457 96),Z6324,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u11 Z2193 11),Z7205,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3077,(R (R (R Z7771 u35 35) u54 54) u118 118),Z3077,Z3077⟩⟩,⟨⟨Z774,Z5432,Z774,Z774⟩,⟨(R u96 Z1601 96),Z6620,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2345,Z7427,Z2345,Z2345⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z1093 u81 81),Z5728,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1847,(R (R Z6996 u54 54) u118 118),Z1847,Z1847⟩,⟨(R u113 Z2509 113),(R (R Z7526 u54 54) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4676,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1147 u118 118),Z5771,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1901,(R (R Z7022 u54 54) u118 118),Z1901,Z1901⟩,⟨Z2667,Z7549,Z2667,Z2667⟩⟩,⟨⟨(R Z377 u7 7),Z5068,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨Z1335,(R Z6110 u7 7),Z1335,Z1335⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7131 u7 7),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2962,(R Z7702 u35 35),Z2962,Z2962⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5262,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1505,Z6462,Z1505,Z1505⟩,⟨(R u48 Z2255 48),(R Z7248 u35 35),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3141,Z7799,Z3141,Z3141⟩⟩,⟨⟨Z924,Z5508,Z924,Z924⟩,⟨(R u96 Z1650 96),Z6710,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7456 u35 35) u54 54) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4798,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1209 32),Z5836,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1955,(R Z7049 u7 7),Z1955,Z1955⟩,⟨(R u113 Z2720 113),(R (R Z7638 u54 54) u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z455 u75 75),Z5131,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1356,(R Z6162 u7 7),Z1356,Z1356⟩,⟨Z2144,(R Z7150 u7 7),Z2144,Z2144⟩,⟨Z2993,(R Z7737 u35 35),Z2993,Z2993⟩⟩,⟨⟨Z670,Z5305,Z670,Z670⟩,⟨(R u32 Z1522 32),Z6530,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2305,Z7269,Z2305,Z2305⟩,⟨(R Z3184 u54 54),(R (R Z7843 u54 54) u118 118),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z1010 u4 4) u19 19),Z5603,(R (R Z1010 u4 4) u19 19),(R (R Z1010 u4 4) u19 19)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6915,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2433 112),(R (R Z7480 u54 54) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3618⟩⟩,⟨⟨⟨Z275,Z4916,Z275,Z275⟩,⟨(R u96 Z1245 96),Z5865,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2015,(R (R Z7086 u7 7) u35 35),Z2015,Z2015⟩,⟨Z2821,(R Z7656 u35 35),Z2821,Z2821⟩⟩,⟨⟨Z500,Z5167,Z500,Z500⟩,⟨(R u32 Z1426 32),Z6222,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2177,(R Z7170 u7 7),Z2177,Z2177⟩,⟨Z3035,Z7753,Z3035,Z3035⟩⟩,⟨⟨Z720,Z5400,Z720,Z720⟩,⟨Z1570,(R Z6592 u35 35),Z1570,Z1570⟩,⟨Z2333,(R Z7402 u35 35),Z2333,Z2333⟩,Z3248⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5697,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1796,(R (R Z6977 u54 54) u118 118),Z1796,Z1796⟩,⟨(R u112 Z2477 112),Z7512,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3763⟩⟩,⟨⟨⟨Z297,Z5046,Z297,Z297⟩,⟨Z1299,Z6044,Z1299,Z1299⟩,⟨(R u48 Z2041 48),(R Z7115 u7 7),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2890 u118 118),(R (R Z7679 u54 54) u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u11 Z522 11),Z5213,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨Z1476,Z6338,Z1476,Z1476⟩,⟨Z2217,(R (R Z7210 u54 54) u118 118),Z2217,Z2217⟩,⟨Z3082,(R Z7775 u35 35),Z3082,Z3082⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5456,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1605 96),(R (R Z6636 u54 54) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),Z7434,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3335⟩,⟨⟨Z1100,Z5737,Z1100,Z1100⟩,⟨Z1852,Z7000,Z1852,Z1852⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z7530,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1122,Z5744,Z1122,Z1122⟩,⟨(R u68 Z1859 68),(R Z7007 u35 35),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2557 113),(R Z7535 u35 35),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z334,Z5057,Z334,Z334⟩,⟨(R Z1306 u81 81),Z6070,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u48 Z2050 48),(R Z7120 u7 7),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2927 113),(R Z7688 u35 35),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u11 Z569 11),Z5234,(R u11 Z569 11),(R u11 Z569 11)⟩,⟨Z1485,(R Z6366 u35 35),Z1485,Z1485⟩,⟨Z2232,Z7228,Z2232,Z2232⟩,⟨Z3104,(R Z7784 u35 35),Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5463,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1629 32),Z6664,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),Z7443,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3393⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4736,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u83 Z1180 83),Z5801,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1920,Z7032,Z1920,Z1920⟩,⟨Z2672,(R (R Z7558 u54 54) u118 118),Z2672,Z2672⟩⟩,⟨⟨(R u68 Z386 68),Z5083,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1340,(R Z6132 u7 7),Z1340,Z1340⟩,⟨Z2116,(R (R Z7138 u7 7) u35 35),Z2116,Z2116⟩,⟨Z2978,Z7711,Z2978,Z2978⟩⟩,⟨⟨Z651,Z5267,Z651,Z651⟩,⟨Z1510,Z6478,Z1510,Z1510⟩,⟨(R u112 Z2273 112),Z7255,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3154,Z7813,Z3154,Z3154⟩⟩,⟨⟨(R Z930 u81 81),Z5540,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1655 96),(R Z6893 u7 7),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2404 48),Z7465,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4852,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1218 32),Z5849,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1971 u118 118),(R Z7070 u7 7),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2787,Z7644,Z2787,Z2787⟩⟩,⟨⟨Z478,Z5141,Z478,Z478⟩,⟨(R u11 Z1376 11),Z6186,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨Z2159,(R (R (R Z7158 u7 7) u54 54) u118 118),Z2159,Z2159⟩,⟨Z2998,Z7742,Z2998,Z2998⟩⟩,⟨⟨Z680,Z5337,Z680,Z680⟩,⟨(R u32 Z1535 32),Z6548,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2312,Z7282,Z2312,Z2312⟩,(R Z3208 u118 118)⟩,⟨⟨(R u83 (R u68 Z1018 68) 83),Z5637,(R u83 (R u68 Z1018 68) 83),(R u83 (R u68 Z1018 68) 83)⟩,⟨Z1751,(R Z6937 u35 35),Z1751,Z1751⟩,⟨(R u48 Z2457 48),Z7488,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3672⟩⟩,⟨⟨⟨Z283,Z4932,Z283,Z283⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5870,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2020,(R Z7092 u7 7),Z2020,Z2020⟩,⟨Z2833,(R (R Z7662 u54 54) u118 118),Z2833,Z2833⟩⟩,⟨⟨Z506,Z5182,Z506,Z506⟩,⟨(R u96 Z1444 96),Z6304,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2183,(R Z7193 u35 35),Z2183,Z2183⟩,⟨(R Z3047 u115 115),(R (R Z7761 u54 54) u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u11 Z737 11),Z5414,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u32 Z1578 32),Z6606,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2338,Z7407,Z2338,Z2338⟩,Z3264⟩,⟨⟨Z1071,Z5712,Z1071,Z1071⟩,⟨Z1818,(R (R Z6987 u54 54) u118 118),Z1818,Z1818⟩,⟨(R u112 Z2482 112),Z7518,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4124,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1133,Z5748,Z1133,Z1133⟩,⟨Z1871,Z7012,Z1871,Z1871⟩,⟨Z2645,Z7539,Z2645,Z2645⟩⟩,⟨⟨Z346,Z5061,Z346,Z346⟩,⟨Z1315,Z6090,Z1315,Z1315⟩,⟨(R u112 Z2065 112),(R Z7124 u7 7),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2934 113),Z7694,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z614 u75 75),Z5249,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1498,Z6386,Z1498,Z1498⟩,⟨(R Z2239 u75 75),(R (R Z7233 u54 54) u118 118),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3115,(R (R (R Z7790 u35 35) u54 54) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5484,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1643 96),(R (R Z6678 u54 54) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),Z7447,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3399⟩⟩,⟨⟨⟨(R u68 Z186 68),Z4763,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u83 Z1186 83),Z5813,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z1929,(R Z7041 u7 7),Z1929,Z1929⟩,⟨(R Z2676 u115 115),Z7563,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z403,Z5104,Z403,Z403⟩,⟨Z1347,(R Z6148 u7 7),Z1347,Z1347⟩,⟨Z2131,(R (R Z7142 u7 7) u35 35),Z2131,Z2131⟩,⟨Z2985,(R (R Z7724 u54 54) u118 118),Z2985,Z2985⟩⟩,⟨⟨Z660,Z5287,Z660,Z660⟩,⟨Z1514,Z6492,Z1514,Z1514⟩,⟨(R u112 Z2280 112),(R (R (R Z7260 u35 35) u54 54) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3158,(R (R Z7824 u54 54) u118 118),Z3158,Z3158⟩⟩,⟨⟨(R Z934 u81 81),Z5581,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6898 u7 7),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2410 48),Z7471,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4900,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1232 96),Z5856,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1977,(R Z7078 u7 7),Z1977,Z1977⟩,⟨Z2807,Z7649,Z2807,Z2807⟩⟩,⟨⟨Z488,Z5145,Z488,Z488⟩,⟨(R u83 Z1397 83),Z6196,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨Z2167,(R (R (R Z7163 u7 7) u54 54) u118 118),Z2167,Z2167⟩,⟨Z3009,Z7746,Z3009,Z3009⟩⟩,⟨⟨Z702,Z5371,Z702,Z702⟩,⟨(R u96 Z1549 96),Z6560,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2319,Z7288,Z2319,Z2319⟩,Z3223⟩,⟨⟨(R u83 (R u68 Z1023 68) 83),Z5652,(R u83 (R u68 Z1023 68) 83),(R u83 (R u68 Z1023 68) 83)⟩,⟨Z1757,(R (R Z6954 u54 54) u118 118),Z1757,Z1757⟩,⟨(R u48 Z2467 48),Z7504,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3712⟩⟩,⟨⟨⟨Z289,Z4993,Z289,Z289⟩,⟨Z1284,Z5887,Z1284,Z1284⟩,⟨Z2024,(R Z7108 u7 7),Z2024,Z2024⟩,⟨(R Z2838 u115 115),Z7667,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z510,Z5186,Z510,Z510⟩,⟨(R u96 Z1451 96),(R Z6314 u35 35),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2187,Z7201,Z2187,Z2187⟩,⟨Z3052,Z7766,Z3052,Z3052⟩⟩,⟨⟨Z765,Z5423,Z765,Z765⟩,⟨(R u32 Z1582 32),Z6616,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2342,Z7423,Z2342,Z2342⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z1089 u81 81),Z5720,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1844 u4 4),Z6993,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2487 112),Z7523,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4512,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1144 u118 118),Z5752,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z7018,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7545,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R Z351 u67 67),Z5065,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1327,(R Z6101 u7 7),Z1327,Z1327⟩,⟨(R u112 Z2073 112),(R (R Z7128 u7 7) u35 35),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2946,(R Z7698 u35 35),Z2946,Z2946⟩⟩,⟨⟨Z628,Z5259,Z628,Z628⟩,⟨Z1502,Z6452,Z1502,Z1502⟩,⟨(R u48 Z2248 48),Z7238,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3133,(R Z7795 u35 35),Z3133,Z3133⟩⟩,⟨⟨Z921,Z5498,Z921,Z921⟩,⟨(R u96 Z1647 96),(R (R Z6686 u54 54) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),(R Z7453 u35 35),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3437⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z4775,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨(R u83 Z1192 83),Z5820,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R Z1950 u54 54),(R Z7046 u7 7),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2680,Z7635,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z449 65),Z5122,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1353,(R Z6156 u7 7),Z1353,Z1353⟩,⟨Z2136,(R (R (R Z7147 u7 7) u54 54) u118 118),Z2136,Z2136⟩,⟨Z2990,(R Z7733 u35 35),Z2990,Z2990⟩⟩,⟨⟨Z667,Z5302,Z667,Z667⟩,⟨Z1518,Z6512,Z1518,Z1518⟩,⟨(R u112 Z2287 112),(R Z7264 u35 35),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3180 u54 54),Z7831,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5597,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1712,Z6909,Z1712,Z1712⟩,⟨(R u112 Z2430 112),Z7476,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3615⟩⟩,⟨⟨⟨Z262,Z4910,Z262,Z262⟩,⟨(R u96 Z1241 96),Z5862,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2009,(R Z7083 u7 7),Z2009,Z2009⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7653 u35 35),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z495,Z5156,Z495,Z495⟩,⟨(R u32 Z1419 32),Z6212,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2171,(R Z7167 u7 7),Z2171,Z2171⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7750,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z707,Z5386,Z707,Z707⟩,⟨(R u96 Z1559 96),(R (R (R Z6582 u35 35) u54 54) u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2329,Z7399,Z2329,Z2329⟩,Z3234⟩,⟨⟨Z1042,Z5679,Z1042,Z1042⟩,⟨Z1761,Z6972,Z1761,Z1761⟩,⟨(R u112 Z2474 112),Z7509,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3760⟩⟩,⟨⟨⟨Z294,Z5011,Z294,Z294⟩,⟨Z1292,Z5951,Z1292,Z1292⟩,⟨(R u48 Z2032 48),(R Z7112 u7 7),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2864 u54 54),Z7671,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u11 Z519 11),Z5197,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u96 Z1458 96),Z6328,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u11 Z2202 11),(R Z7206 u35 35),(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3078,(R Z7772 u35 35),Z3078,Z3078⟩⟩,⟨⟨(R Z775 u75 75),Z5436,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1602 96),Z6632,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2346,(R (R Z7429 u54 54) u118 118),Z2346,Z2346⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z1094 u81 81),Z5731,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u68 Z1848 68),Z6997,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2515 113),Z7527,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4692,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,Z5778,Z1148,Z1148⟩,⟨Z1905,(R (R Z7027 u54 54) u118 118),Z1905,Z1905⟩,⟨Z2668,Z7550,Z2668,Z2668⟩⟩,⟨⟨(R (R Z378 u4 4) u7 7),Z5069,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨Z1336,(R Z6114 u7 7),Z1336,Z1336⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R Z7132 u7 7) u54 54) u118 118),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2965,(R Z7703 u35 35),Z2965,Z2965⟩⟩,⟨⟨Z645,Z5263,Z645,Z645⟩,⟨Z1506,Z6466,Z1506,Z1506⟩,⟨(R u48 Z2259 48),Z7249,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3146,(R (R Z7803 u54 54) u118 118),Z3146,Z3146⟩⟩,⟨⟨Z925,Z5520,Z925,Z925⟩,⟨(R u96 Z1651 96),(R Z6889 u7 7),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),(R Z7458 u35 35),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4812,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1210 32),Z5837,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1957,(R Z7050 u7 7),Z1957,Z1957⟩,⟨(R u113 Z2724 113),Z7640,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z459,Z5133,Z459,Z459⟩,⟨Z1357,(R Z6166 u7 7),Z1357,Z1357⟩,⟨Z2145,(R Z7151 u7 7),Z2145,Z2145⟩,⟨Z2994,(R Z7738 u35 35),Z2994,Z2994⟩⟩,⟨⟨Z671,Z5306,Z671,Z671⟩,⟨(R u32 Z1523 32),Z6532,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2308,Z7270,Z2308,Z2308⟩,⟨Z3190,(R (R Z7844 u54 54) u118 118),Z3190,Z3190⟩⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z5605,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6916,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2434 112),(R (R Z7481 u54 54) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3619⟩⟩,⟨⟨⟨Z276,Z4920,Z276,Z276⟩,⟨(R u96 Z1247 96),Z5866,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2016,(R Z7087 u7 7),Z2016,Z2016⟩,⟨Z2822,(R Z7657 u35 35),Z2822,Z2822⟩⟩,⟨⟨Z501,Z5172,Z501,Z501⟩,⟨(R u32 Z1430 32),Z6224,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2178,(R Z7171 u7 7),Z2178,Z2178⟩,⟨Z3037,(R (R Z7754 u54 54) u118 118),Z3037,Z3037⟩⟩,⟨⟨Z721,Z5407,Z721,Z721⟩,⟨(R u32 Z1573 32),(R Z6594 u35 35),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2334,Z7403,Z2334,Z2334⟩,Z3258⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5703,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R Z1812 u115 115),Z6980,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2478 112),(R Z7513 u35 35),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3764⟩⟩,⟨⟨⟨Z298,Z5050,Z298,Z298⟩,⟨(R Z1301 u81 81),Z6054,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2044 48),(R Z7116 u7 7),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2891,(R (R Z7680 u54 54) u118 118),Z2891,Z2891⟩⟩,⟨⟨(R u11 (R u3 Z529 3) 11),Z5217,(R u11 (R u3 Z529 3) 11),(R u11 (R u3 Z529 3) 11)⟩,⟨Z1479,Z6340,Z1479,Z1479⟩,⟨Z2218,Z7212,Z2218,Z2218⟩,⟨Z3093,(R (R (R Z7777 u35 35) u54 54) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5459,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),Z6640,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),(R Z7435 u35 35),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3337⟩,⟨⟨Z1101,Z5738,Z1101,Z1101⟩,⟨(R u68 Z1853 68),(R Z7001 u35 35),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2550 113),(R Z7531 u35 35),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33758 ok33758)
