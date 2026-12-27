import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s37855 : Store4 := (node (node (node (node (node (node (lf 1597573) (lf 3285391) (lf 6125057707475405668378) (lf 1597573)) (node (lf 12483674283) (lf 981902379597906006) (lf 12483674283) (lf 12483674283)) (node (lf 7822338331541218279556) (lf 9150422825756193669166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 778273) (lf 1098971778372239402) (lf 778273) (lf 778273))) (node (node (lf 113810124972175) (lf 3326251) (lf 7453232293481722200100) (lf 113810124972175)) (node (lf 7583703057) (lf 6641530511643681980440) (lf 7583703057) (lf 7583703057)) (node (lf 100949364644900102929432590) (lf 8043744296414825070664) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175112397) (lf 6272559594774731063308) (lf 16175112397) (lf 16175112397))) (node (node (lf 32437673631771) (lf 3473761) (lf 9076680881059448520742) (lf 32437673631771)) (node (lf 3825655833) (lf 6862945485923151052828) (lf 3825655833) (lf 3825655833)) (node (lf 121510330785941) (lf 1098966829160628236) (lf 121510330785941) (lf 121510330785941)) (node (lf 1675407238955171892) (lf 8559982882616152113166) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1319069) (lf 1135014318145765392) (lf 1098986069003124804) (lf 1319069)) (node (lf 1564735) (lf 7896044219945569435678) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 1157562553523453978) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827243499579) (lf 9224480000436622770190) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 10268844165) (lf 3457297) (lf 9002758790178584969242) (lf 10268844165)) (node (lf 97318390243469) (lf 7379382255796850196496) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 9372080992216517935150) (lf 14027399365) (lf 14027399365)) (node (lf 2105565) (lf 1157560357318737988) (lf 2105565) (lf 2105565))) (node (node (lf 14026940559) (lf 3375425) (lf 882795691616272420) (lf 14026940559)) (node (lf 16241836212) (lf 7600770210677578252312) (lf 16241836212) (lf 16241836212)) (node (lf 5436465225) (lf 8043744299713359953998) (lf 5436465225) (lf 5436465225)) (node (lf 62129856929871) (lf 7231871351402665394188) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 119859250970779) (lf 3285391) (lf 8781596026274342125606) (lf 119859250970779)) (node (lf 16711622825) (lf 7822239228152575868956) (lf 16711622825) (lf 16711622825)) (node (lf 65426915254343) (lf 1157540562485264398) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 7231871352502177021966) (lf 2023543) (lf 2023543))) (node (node (lf 1026919682631049348) (lf 963877533110681628) (lf 1044946171204288582) (lf 1026919682631049348)) (node (lf 12819292319) (lf 9371927861033094037534) (lf 12819292319) (lf 12819292319)) (node (lf 8191345281055680184474) (lf 1071946882073083940) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084797) (lf 9002749779680795328532) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 24740957921293) (lf 3277083) (lf 9076680874462378754074) (lf 24740957921293)) (node (lf 91277957943850287122137102) (lf 6641539514444890226704) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113263389532354) (lf 9298140897932261146678) (lf 113263389532354) (lf 113263389532354)) (node (lf 15638241445) (lf 137447611514950) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108525703317) (lf 3375433) (lf 8560199067492894195748) (lf 117108525703317)) (node (lf 12148056213) (lf 6862972505321892069400) (lf 12148056213) (lf 12148056213)) (node (lf 14027399313) (lf 9371927891819419615318) (lf 14027399313) (lf 14027399313)) (node (lf 1144046262788145326) (lf 9224254819355742208012) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 103914386137229) (lf 3408249) (lf 8560172049193664806954) (lf 103914386137229)) (node (lf 138001394393243) (lf 8043708243428550230044) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401625) (lf 882786895388745748) (lf 5973401625) (lf 5973401625)) (node (lf 140204310421687) (lf 9224137726864941989902) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 57728185999397) (lf 927848737299611694) (lf 1126035154961088582) (lf 57728185999397)) (node (lf 401441) (lf 8855337967672552390696) (lf 401441) (lf 401441)) (node (lf 14832853205) (lf 909818394999078950) (lf 14832853205) (lf 14832853205)) (node (lf 69827243663455) (lf 7748398204264028389396) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 112711552966797) (lf 3260709) (lf 9002956948562189631514) (lf 112711552966797)) (node (lf 131404458745999) (lf 9297996761853464100880) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432133) (lf 9150566947541339553850) (lf 14027432133) (lf 14027432133)) (node (lf 136905372803273) (lf 1157559260223012968) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12215107736) (lf 3195219) (lf 9224480012531250675748) (lf 12215107736)) (node (lf 1515703) (lf 9372080980121890029592) (lf 1515703) (lf 1515703)) (node (lf 64327403610195) (lf 137449759055994) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662547) (lf 9076743917160580661260) (lf 16443662547) (lf 16443662547))) (node (node (lf 86441664369572614550798350) (lf 3473789) (lf 8560235099588448108586) (lf 86441664369572614550798350)) (node (lf 4094074925) (lf 8043555122140730982430) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 747686059164614682) (lf 16711884953) (lf 16711884953)) (node (lf 136905775456473) (lf 8781559984283183562766) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15637749925) (lf 1135017070347386952) (lf 15637749925) (lf 15637749925)) (node (lf 2105521) (lf 9372026945722454507560) (lf 2105521) (lf 2105521)) (node (lf 8523604047) (lf 1157562554328760358) (lf 8523604047) (lf 8523604047)) (node (lf 9445881521099734106302) (lf 1107966880113016852) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1351813) (lf 3482023) (lf 7453223280784909303834) (lf 1351813)) (node (lf 24741897609229) (lf 1144034165206794330) (lf 24741897609229) (lf 24741897609229)) (node (lf 47834058006599) (lf 8855337970971087274030) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056857) (lf 1157562554597195818) (lf 1056857) (lf 1056857))) (node (node (lf 113260302041231) (lf 3506477) (lf 9002758795676143108132) (lf 113260302041231)) (node (lf 16174686383) (lf 7895909108658213191704) (lf 16174686383) (lf 16174686383)) (node (lf 131406606491851) (lf 9371909869724328706120) (lf 131406606491851) (lf 131406606491851)) (node (lf 16174915757) (lf 9076464693983683182604) (lf 16174915757) (lf 16174915757))) (node (node (lf 1270046982769180699) (lf 3162467) (lf 1044926379994955814) (lf 1270046982769180699)) (node (lf 8120639541) (lf 6862963500321660567580) (lf 8120639541) (lf 8120639541)) (node (lf 119311307415701) (lf 738678859104550926) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104933028021) (lf 9224065669270903930894) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29140078370853) (lf 878297595049787416) (lf 9002920942854914785348) (lf 29140078370853)) (node (lf 8523341883) (lf 9297996769550045495326) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139083) (lf 765702107411333156) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204713140467) (lf 693635711173345300) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 13490135173) (lf 3227925) (lf 765696603746287642) (lf 13490135173)) (node (lf 12684992677) (lf 8855121781696298680336) (lf 12684992677) (lf 12684992677)) (node (lf 15638077641) (lf 9371864822732938641460) (lf 15638077641) (lf 15638077641)) (node (lf 1777825) (lf 111059332055110) (lf 1777825) (lf 1777825))) (node (node (lf 7674638256168252850316) (lf 3506497) (lf 8781532974780047196196) (lf 7674638256168252850316)) (node (lf 64325255864357) (lf 8855148807692109463576) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448785) (lf 9371909873022863589454) (lf 5436448785) (lf 5436448785)) (node (lf 69826438324303) (lf 8560036924712169029644) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 51129237069845) (lf 3441009) (lf 9003056034351061729318) (lf 51129237069845)) (node (lf 67624059232283) (lf 7527109337371195686940) (lf 67624059232283) (lf 67624059232283)) (node (lf 12618104422856315822150) (lf 1098966829294845966) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 69826975031351) (lf 8560036925811680657422) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3691323431) (lf 878296495940796446) (lf 1126010965704917062) (lf 3691323431)) (node (lf 17114325151) (lf 7379481348182792060968) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956382669815962) (lf 765703198936973345) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227422780) (lf 7231871355800711905300) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1206988891270283277) (lf 3473693) (lf 1044919782925189146) (lf 1206988891270283277)) (node (lf 97318524477583) (lf 7822131135164449013776) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388921925) (lf 9372080996614564446262) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547845) (lf 1157555959674814538) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108525670533) (lf 3162443) (lf 9224281854147646013476) (lf 117108525670533)) (node (lf 134702591025317) (lf 6862999526919656341528) (lf 134702591025317) (lf 134702591025317)) (node (lf 1522266157846528083) (lf 9372062999808240975958) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 13577380161132323012656) (lf 1071933684510670860) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 6936696433977169445004) (lf 3506553) (lf 9224254835848416624682) (lf 6936696433977169445004)) (node (lf 138001528610987) (lf 9150566931048665137180) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 141297176854548) (lf 8120901705) (lf 8120901705)) (node (lf 1117028513516011702) (lf 8781532962685419290638) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 101716168335525) (lf 927848737836482614) (lf 9076897073632771997770) (lf 101716168335525)) (node (lf 1564857) (lf 8855364989270316662824) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 945847189870624806) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634747966) (lf 9076563777573532024852) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 918828892453732493) (lf 3211559) (lf 9003056027753991962650) (lf 918828892453732493)) (node (lf 8781505959783715651726) (lf 7600977371862391160848) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8117504253868195217548) (lf 9298276008120105762874) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117024664621449416) (lf 1157560360137310318) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 14362787998) (lf 3342675) (lf 7748398214159633039398) (lf 14362787998)) (node (lf 12819292327) (lf 6641539521041959993372) (lf 12819292327) (lf 12819292327)) (node (lf 64327135158293) (lf 765688905285771276) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023667) (lf 6051198666989325418510) (lf 2023667) (lf 2023667))) (node (node (lf 14966579355) (lf 3383707) (lf 9224317886243199926314) (lf 14966579355)) (node (lf 8389107757) (lf 7822203200455068467230) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978131) (lf 88521021374490) (lf 67626206978131) (lf 67626206978131)) (node (lf 136904835801273) (lf 8560235084195285319694) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1400875) (lf 1144026468625399884) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 7600842279266732589100) (lf 1663171) (lf 1663171)) (node (lf 14967070927) (lf 93469293461546) (lf 14967070927) (lf 14967070927)) (node (lf 2105473) (lf 9002920916466635718676) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 13221601413) (lf 3178765) (lf 9224110711864247484442) (lf 13221601413)) (node (lf 97318390292645) (lf 1144052856904466556) (lf 97318390292645) (lf 97318390292645)) (node (lf 1468220762757857351) (lf 7896134300734210031662) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 106390194915959185433296928) (lf 141300398080068) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1187857) (lf 3391797) (lf 765702101304426532) (lf 1187857)) (node (lf 11879653521) (lf 9297861658262689251352) (lf 11879653521) (lf 11879653521)) (node (lf 1071978771065200842) (lf 9372062992111659581512) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16980222125) (lf 7748326142271943819276) (lf 16980222125) (lf 16980222125))) (node (node (lf 102815008792731) (lf 3309923) (lf 1125991174495584294) (lf 102815008792731)) (node (lf 12416639157) (lf 9297933718055750565916) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406084) (lf 765700456868823054) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461525) (lf 738668408912248846) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99517413531813) (lf 981891931351760920) (lf 8781596042767016542276) (lf 99517413531813)) (node (lf 4228243487) (lf 7822338308443889827870) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066907) (lf 1157532867380150308) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578660539) (lf 9076491719979493965844) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 13490266257) (lf 3375385) (lf 9002776804577094483994) (lf 13490266257)) (node (lf 1433647) (lf 6420169578360718196752) (lf 1433647) (lf 1433647)) (node (lf 50033081294923) (lf 9372080995515052818484) (lf 50033081294923) (lf 50033081294923)) (node (lf 2900074) (lf 141302814277702) (lf 2900074) (lf 2900074))) (node (node (lf 46732801155093) (lf 3195205) (lf 909817289648947236) (lf 46732801155093)) (node (lf 11363716799950966136852) (lf 6862945483724127797272) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027448525) (lf 9372062995410194464846) (lf 14027448525) (lf 14027448525)) (node (lf 13503584176538449985582) (lf 9224119711366920847372) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 85837127663781805736280076) (lf 3539313) (lf 9076870032243798425638) (lf 85837127663781805736280076)) (node (lf 67623924883483) (lf 8855274910680699322396) (lf 67623924883483) (lf 67623924883483)) (node (lf 14967038163) (lf 1157562552718147598) (lf 14967038163) (lf 14967038163)) (node (lf 1684415537855774774) (lf 9224119712466432475150) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 100067236446375) (lf 918841536971112478) (lf 1108000964973576262) (lf 100067236446375)) (node (lf 516145) (lf 9150368779262130241576) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 882796797234806822) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245757) (lf 8560036929110215540756) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 86321394720901) (lf 3408159) (lf 1125984577425817626) (lf 86321394720901)) (node (lf 96218744414351) (lf 6420241635954756255760) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052440094493458500) (lf 7896134307331279798330) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 66528037642313) (lf 1157562556744679498) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 954848893111279748) (lf 3293515) (lf 9076743930354720194596) (lf 954848893111279748)) (node (lf 134702859460757) (lf 7896044216647034552344) (lf 134702859460757) (lf 134702859460757)) (node (lf 120410953392339) (lf 9298276025712291807322) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194321) (lf 7748542315054057996300) (lf 16175194321) (lf 16175194321))) (node (node (lf 8117414157133615890572) (lf 3244411) (lf 1071950177185087530) (lf 8117414157133615890572)) (node (lf 16845856923) (lf 9372080982320913285148) (lf 16845856923) (lf 16845856923)) (node (lf 14564384969) (lf 1157540562887917588) (lf 14564384969) (lf 14564384969)) (node (lf 66528306077753) (lf 909805195021041678) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 128104984289447) (lf 1144021519950659638) (lf 9224471030620763357266) (lf 128104984289447)) (node (lf 1548473) (lf 9150539916047970631720) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 1157555957258895398) (lf 14832738461) (lf 14832738461)) (node (lf 140204578889967) (lf 7748515297854340235284) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 25840603766799) (lf 3424553) (lf 9076870025646728658970) (lf 25840603766799)) (node (lf 3288719405) (lf 9298140877041540218896) (lf 3288719405) (lf 3288719405)) (node (lf 52232104534087) (lf 7896134315027861192776) (lf 52232104534087) (lf 52232104534087)) (node (lf 1117024664621220008) (lf 1126035157578367094) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1261056277933719577) (lf 3359063) (lf 9076563787469136674854) (lf 1261056277933719577)) (node (lf 16577388711) (lf 7526983236581629083676) (lf 16577388711) (lf 16577388711)) (node (lf 64327135043605) (lf 1157532865769537548) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 7748299121773691174926) (lf 2007157) (lf 2007157))) (node (node (lf 14966841503) (lf 3539327) (lf 9076870034442821681194) (lf 14966841503)) (node (lf 12685107357) (lf 7822230222052832739358) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 1157536165243994138) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445854496202495295672) (lf 9224317870850037137422) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10994736881380318609451) (lf 1117005970372755534) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1459212463857270853) (lf 8043618180232095678508) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587351) (lf 945849385739436065) (lf 17114587351) (lf 17114587351)) (node (lf 1056881) (lf 8781596016378737475604) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 319503) (lf 3326221) (lf 7453232287984164061210) (lf 319503)) (node (lf 11611234469) (lf 6346364587667236257808) (lf 11611234469) (lf 11611234469)) (node (lf 57729796874309) (lf 9371873826633658515502) (lf 57729796874309) (lf 57729796874309)) (node (lf 2105567) (lf 1157552660737228868) (lf 2105567) (lf 2105567))) (node (node (lf 10035389090458612408332) (lf 3359035) (lf 8781415881189735350308) (lf 10035389090458612408332)) (node (lf 16308953269) (lf 6641539518842936737816) (lf 16308953269) (lf 16308953269)) (node (lf 1071978771065200782) (lf 9298113888429124780108) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 138554572898476) (lf 6125057699778824273932) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 102265185861787) (lf 3260777) (lf 9002920926362240368678) (lf 102265185861787)) (node (lf 12416622761) (lf 8043564128240474112028) (lf 12416622761) (lf 12416622761)) (node (lf 9003002017000365523092) (lf 141296774201358) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618382004) (lf 9002749776382260445198) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 810742502202318980) (lf 900827138327379996) (lf 9224444001326417690692) (lf 810742502202318980)) (node (lf 12819325103) (lf 8043744273325080887326) (lf 12819325103) (lf 12819325103)) (node (lf 120410684874907) (lf 909817295487451172) (lf 120410684874907) (lf 120410684874907)) (node (lf 1135045111048782010) (lf 738671707447132180) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 109962438246532) (lf 3522841) (lf 7453367395972985421850) (lf 109962438246532)) (node (lf 61026049810471) (lf 8043483056850111528976) (lf 61026049810471) (lf 61026049810471)) (node (lf 1486246157188956235) (lf 7896134305132256542774) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16242213058) (lf 135250735710278) (lf 16242213058) (lf 16242213058))) (node (node (lf 1243039680132481045) (lf 3342661) (lf 1098968476817080356) (lf 1243039680132481045)) (node (lf 16443187381) (lf 7600833261072361553944) (lf 16443187381) (lf 16443187381)) (node (lf 14027432137) (lf 9372062998708729348180) (lf 14027432137) (lf 14027432137)) (node (lf 140203773255855) (lf 9076563773175485513740) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 121506572230805) (lf 3342709) (lf 9224480013630762303526) (lf 121506572230805)) (node (lf 12685107355) (lf 7822338307344378200092) (lf 12685107355) (lf 12685107355)) (node (lf 1777753) (lf 1157516373631746068) (lf 1777753) (lf 1777753)) (node (lf 140204444672215) (lf 7748398200965493506062) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1384489) (lf 1135014319085289502) (lf 1126027458379579462) (lf 1384489)) (node (lf 499745) (lf 8043618178033072422952) (lf 499745) (lf 499745)) (node (lf 6241820701) (lf 91270270205990) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345000124) (lf 9224119715764967358484) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 112711552868493) (lf 3522847) (lf 9076707896060143026202) (lf 112711552868493)) (node (lf 131403384971407) (lf 6862972500923845558288) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793849541) (lf 9150548933142830039098) (lf 121509793849541) (lf 121509793849541)) (node (lf 1621361844068098120) (lf 1126015363751493665) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 12282224793) (lf 3490125) (lf 9076870031144286797860) (lf 12282224793)) (node (lf 1396149973103861798) (lf 7822338305145354944536) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 1089990970819895490) (lf 9372081032898448162936) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 16175145137) (lf 9224281840953506480140) (lf 16175145137) (lf 16175145137))) (node (node (lf 52231030431771) (lf 3375485) (lf 7748542331546732412970) (lf 52231030431771)) (node (lf 4094124085) (lf 7379472335485979164702) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 1157559254585868308) (lf 16711885013) (lf 16711885013)) (node (lf 113643749955258445145505848) (lf 1098956382189174798) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11879653541) (lf 927851487487967304) (lf 11879653541) (lf 11879653541)) (node (lf 1515697) (lf 9150548923247225389096) (lf 1515697) (lf 1515697)) (node (lf 8523604059) (lf 1107976776456257574) (lf 8523604059) (lf 8523604059)) (node (lf 140204578693311) (lf 945837291111759892) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 5301854223) (lf 3195179) (lf 9224480007033692536858) (lf 5301854223)) (node (lf 3288702993) (lf 5829873772398985314328) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556239) (lf 7896161336625625464904) (lf 61028197556239) (lf 61028197556239)) (node (lf 8255266891) (lf 7231763265011608305676) (lf 8255266891) (lf 8255266891))) (node (node (lf 1777817) (lf 3318163) (lf 7748515307749944885286) (lf 1777817)) (node (lf 16577454263) (lf 8855148809891132719132) (lf 16577454263) (lf 16577454263)) (node (lf 134704738771155) (lf 141296639983628) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727329169461) (lf 6125012664882062114830) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 270365) (lf 927848735286345744) (lf 909834881834991684) (lf 270365)) (node (lf 16980091061) (lf 7379535385880762466334) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694811) (lf 1071945232335880218) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827377979451) (lf 9003083042754686468110) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 102816082665643) (lf 1080980471888609364) (lf 102816082665643) (lf 102816082665643)) (node (lf 178126521466949) (lf 9371873825534146887724) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587295) (lf 1157552658992398378) (lf 17114587295) (lf 17114587295)) (node (lf 2105585) (lf 9224416953340374351892) (lf 2105585) (lf 2105585)))))) (node (node (node (node (node (lf 1589380) (lf 3350935) (lf 6272631660065350516762) (lf 1589380)) (node (lf 1417261) (lf 1080981571400237142) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 9297996778346138517550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761945) (lf 1157559256062263338) (lf 761945) (lf 761945))) (node (node (lf 113811198713999) (lf 3391789) (lf 7748380198661611896868) (lf 113811198713999)) (node (lf 11879702701) (lf 6862891440528599253016) (lf 11879702701) (lf 11879702701)) (node (lf 131405666967755) (lf 8855401035659521736776) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175112365) (lf 666609715362562060) (lf 16175112365) (lf 16175112365))) (node (node (lf 50029859676187) (lf 3490145) (lf 9224254833649393369126) (lf 50029859676187)) (node (lf 8120639543) (lf 7822176177757792567324) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319301) (lf 1125988426924900364) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 8781343811501069385742) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1319065) (lf 878287699444989976) (lf 1107993268392083524) (lf 1319065)) (node (lf 4228341815) (lf 8043618172535514284062) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439179) (lf 747687708901818404) (lf 121510733439179) (lf 121510733439179)) (node (lf 13946306041455445885018) (lf 6051225691885624573972) (lf 13946306041455445885018) (lf 13946306041455445885018)))) (node (node (node (lf 11342585989) (lf 3490065) (lf 9076545766473557393434) (lf 11342585989)) (node (lf 11879686309) (lf 7822104113566684741648) (lf 11879686309) (lf 11879686309)) (node (lf 128107668906181) (lf 7822239241346715402292) (lf 128107668906181) (lf 128107668906181)) (node (lf 1810593) (lf 1157562556342026308) (lf 1810593) (lf 1810593))) (node (node (lf 11879456909) (lf 3408193) (lf 7453367401470543560740) (lf 11879456909)) (node (lf 16241868980) (lf 7822131139562495524888) (lf 16241868980) (lf 16241868980)) (node (lf 5436465169) (lf 8855401038958056620110) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574799) (lf 747674508655378444) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1286173) (lf 3309935) (lf 9002956955159259398182) (lf 1286173)) (node (lf 16711622809) (lf 8043600157037493141532) (lf 16711622809) (lf 16711622809)) (node (lf 65427317907539) (lf 1157552657113350158) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827109511255) (lf 747675608167006222) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1368103) (lf 981891931620196380) (lf 1071967769371164742) (lf 1368103)) (node (lf 17114325175) (lf 9372026940224896368670) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675162) (lf 1157555957124677668) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619420) (lf 9076536755975767752724) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 42333143965709) (lf 3293467) (lf 9224254827052323602458) (lf 42333143965709)) (node (lf 97318524510375) (lf 6862900443329807499280) (lf 97318524510375) (lf 97318524510375)) (node (lf 119860459299010) (lf 9371927874227233570870) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007269) (lf 141304022384710) (lf 2007269) (lf 2007269))) (node (node (lf 99516071190661) (lf 3424585) (lf 8781559996377811468324) (lf 99516071190661)) (node (lf 16443154597) (lf 7379481339386699038744) (lf 16443154597) (lf 16443154597)) (node (lf 16174948497) (lf 9150666042126304673878) (lf 16174948497) (lf 16174948497)) (node (lf 139654017433774) (lf 909804095509413900) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 121506572181645) (lf 3424633) (lf 8781532978078582079530) (lf 121506572181645)) (node (lf 12819325099) (lf 8043735265026314502172) (lf 12819325099) (lf 12819325099)) (node (lf 5973385289) (lf 882786899482673172) (lf 5973385289) (lf 5973385289)) (node (lf 140204310192311) (lf 882783596988366862) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10920724719606218145828) (lf 954870335063883822) (lf 9224317903835385970762) (lf 10920724719606218145828)) (node (lf 1056817) (lf 9371846801737359360040) (lf 1056817) (lf 1056817)) (node (lf 14832853197) (lf 1157536166049300518) (lf 14832853197) (lf 14832853197)) (node (lf 69827243663423) (lf 8560054943508725055508) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 774704907479523460) (lf 3309861) (lf 9076743924857162055706) (lf 774704907479523460)) (node (lf 7010555477762724118670) (lf 9371783738148436525072) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432077) (lf 9298140900131284402234) (lf 14027432077) (lf 14027432077)) (node (lf 136905372803241) (lf 1157560359734657128) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14362591384) (lf 3227987) (lf 7231889380094826070054) (lf 14362591384)) (node (lf 16577405111) (lf 6198817663272125448220) (lf 16577405111) (lf 16577405111)) (node (lf 64327672045651) (lf 725164211797442572) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007283) (lf 9224317869750525509644) (lf 2007283) (lf 2007283))) (node (node (lf 10551960982613844549646) (lf 3506557) (lf 8781596028473365381162) (lf 10551960982613844549646)) (node (lf 4094074909) (lf 6862972508620426952734) (lf 4094074909) (lf 4094074909)) (node (lf 9150562459341049888920) (lf 765700457674129434) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 136905775456441) (lf 9002920913168100835342) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15637815465) (lf 1144024269602144328) (lf 15637815465) (lf 15637815465)) (node (lf 2105505) (lf 9372062974519473537064) (lf 2105505) (lf 2105505)) (node (lf 6375989279) (lf 882798990016725025) (lf 6375989279) (lf 6375989279)) (node (lf 9445881521099733975230) (lf 1125981278890934292) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1613957) (lf 3514795) (lf 7748371185964799000602) (lf 1613957)) (node (lf 11068316686594672508964) (lf 1135039060579942512) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5302198343) (lf 9150485876150976970798) (lf 5302198343) (lf 5302198343)) (node (lf 729121) (lf 107756837699617) (lf 729121) (lf 729121))) (node (node (lf 113261375783055) (lf 3522861) (lf 9076545771971115532324) (lf 113261375783055)) (node (lf 11879686313) (lf 8043483061248158040088) (lf 11879686313) (lf 11879686313)) (node (lf 122609439694991) (lf 9150566955237920948296) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980418765) (lf 9224038646573628030988) (lf 16980418765) (lf 16980418765))) (node (node (lf 1270064574955225115) (lf 3195235) (lf 1071947978161831974) (lf 1270064574955225115)) (node (lf 3825541145) (lf 7527046286976412385308) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771093) (lf 747686058359308302) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641205973) (lf 6125057700878335901710) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 160531650773029) (lf 878304192119652376) (lf 9076707919149887209540) (lf 160531650773029)) (node (lf 4228309039) (lf 9371783745845017919518) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139035) (lf 1157518573728776228) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067032763) (lf 7453178241490100633620) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 13490266245) (lf 3277077) (lf 7748398207562563272730) (lf 13490266245)) (node (lf 11611185293) (lf 9150269686876188377104) (lf 11611185293) (lf 11611185293)) (node (lf 15638143177) (lf 9150539922645040398388) (lf 15638143177) (lf 15638143177)) (node (lf 2105553) (lf 141300800766022) (lf 2105553) (lf 2105553))) (node (node (lf 1220629) (lf 3522881) (lf 9002893903664964468772) (lf 1220629)) (node (lf 33538661720085) (lf 9150296712871999160344) (lf 33538661720085) (lf 33538661720085)) (node (lf 7583965257) (lf 9298140911126400680014) (lf 7583965257) (lf 7583965257)) (node (lf 69826438324271) (lf 8781397853597086302220) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 33537051025421) (lf 3457393) (lf 9076843010646034153510) (lf 33537051025421)) (node (lf 34638576050203) (lf 7600896313666168111132) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804250415315) (lf 1098956383061966862) (lf 135804250415315) (lf 135804250415315)) (node (lf 1684415537923154006) (lf 8781397854696597929998) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 3691372583) (lf 878297595452440606) (lf 1044950569250865222) (lf 3691372583)) (node (lf 9371806279240076607646) (lf 7822203205952626606120) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810525) (lf 765703206922960934) (lf 1810525) (lf 1810525)) (node (lf 14020102025498824769596) (lf 747678906701889556) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 1207006483456327693) (lf 3490077) (lf 1071941381092065306) (lf 1207006483456327693)) (node (lf 131403519221927) (lf 7895918111459421437968) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132458688581) (lf 8043681238323460374586) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443547813) (lf 1098989367538040865) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136348821) (lf 3195211) (lf 8560235096289913225252) (lf 117110136348821)) (node (lf 134702591025301) (lf 9371765728147973521432) (lf 134702591025301) (lf 134702591025301)) (node (lf 185823237144659) (lf 9372081014206750490710) (lf 185823237144659) (lf 185823237144659)) (node (lf 111225898279995991730552880) (lf 1098955282677547020) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 8117288054694580748428) (lf 3539321) (lf 909820588183830570) (lf 8117288054694580748428)) (node (lf 138001528610971) (lf 9298140883638609985564) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973286937) (lf 909808493555621908) (lf 5973286937) (lf 5973286937)) (node (lf 1144050111280234678) (lf 9002893891570336563214) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 11342766245) (lf 954870335600754742) (lf 9224480033421971603530) (lf 11342766245)) (node (lf 1564849) (lf 9150512894450206359592) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 1157540564095877158) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634616894) (lf 9224137730163476873236) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 918828892453707908) (lf 3227943) (lf 9076843004048964386842) (lf 918828892453707908)) (node (lf 8781505959783715618958) (lf 7822338300747308433424) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 9372062984415078187066) (lf 1695823) (lf 1695823)) (node (lf 1117024664621449384) (lf 1157562559160598638) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1253401) (lf 3391829) (lf 8560054953404329705510) (lf 1253401)) (node (lf 1564855) (lf 6715326497336932417564) (lf 1564855) (lf 1564855)) (node (lf 64327403610181) (lf 765700456734605324) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315731) (lf 6124985643284297842702) (lf 16846315731) (lf 16846315731))) (node (node (lf 105014032031887) (lf 3441023) (lf 8781695107665167712298) (lf 105014032031887)) (node (lf 8389107741) (lf 8043564129339985739806) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978123) (lf 84671052955674) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854497302812360888) (lf 8781596013080202592270) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 32438747504683) (lf 954876383787122766) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728707) (lf 8855220876281263800364) (lf 1728707) (lf 1728707)) (node (lf 17114587355) (lf 141298653249578) (lf 17114587355) (lf 17114587355)) (node (lf 1056895) (lf 9076707892761608142868) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 11074183301) (lf 3244301) (lf 6272640667264605274138) (lf 11074183301)) (node (lf 97318390292621) (lf 5756068777307456864272) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 8855364992568851546158) (lf 1646665) (lf 1646665)) (node (lf 1827037) (lf 1157536168062566468) (lf 1827037) (lf 1827037))) (node (node (lf 44531361898509) (lf 3424565) (lf 7453250307880231714852) (lf 44531361898509)) (node (lf 16174686377) (lf 6198817661073102192664) (lf 16174686377) (lf 16174686377)) (node (lf 999913480378728590) (lf 9372081006510169096264) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 138554573095116) (lf 8559982881516640485388) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 120407194837147) (lf 3342691) (lf 7748542329347709157414) (lf 120407194837147)) (node (lf 12416639145) (lf 6862972507520915324956) (lf 12416639145) (lf 12416639145)) (node (lf 8117540287063797563540) (lf 882794047180668942) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664330421) (lf 7453223274187839537166) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 125905692598437) (lf 1135014318682636312) (lf 9076743947946906239044) (lf 125905692598437)) (node (lf 8523341871) (lf 8043699237328807100446) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 90164651393057) (lf 138003676356811) (lf 138003676356811)) (node (lf 1144052860663513306) (lf 9224065672569438814228) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 13490266265) (lf 3408153) (lf 9076563780872066908186) (lf 13490266265)) (node (lf 26941189349391) (lf 6862891436130552741904) (lf 26941189349391) (lf 26941189349391)) (node (lf 58829979639883) (lf 8043618185729653817398) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990885) (lf 130852689133638) (lf 1990885) (lf 1990885))) (node (node (lf 46732801187861) (lf 3227973) (lf 945846087204782116) (lf 46732801187861)) (node (lf 93091568025198314593222676) (lf 6641602569237720039448) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448521) (lf 9150548947436481200212) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735759) (lf 7231889365801174908940) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85837127663781805736230924) (lf 3178869) (lf 9224443984833743274022) (lf 85837127663781805736230924)) (node (lf 11585104751533025091610) (lf 9150422815860589019164) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16577650899) (lf 725164212334313492) (lf 16577650899) (lf 16577650899)) (node (lf 140204444672243) (lf 7231889366900686536718) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11678318759) (lf 927848736225869854) (lf 1126015363751493702) (lf 11678318759)) (node (lf 516129) (lf 9297942731852075089960) (lf 516129) (lf 516129)) (node (lf 6241869853) (lf 882796795087323174) (lf 6241869853) (lf 6241869853)) (node (lf 16980599005) (lf 8781397857995132813332) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 112709673787525) (lf 3440927) (lf 7748542322750639390746) (lf 112709673787525)) (node (lf 131403384971431) (lf 7527046280379342618640) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249052440094493458444) (lf 8043708259921224646714) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66528037642281) (lf 1157552661676752978) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 954862087519273109) (lf 3342667) (lf 9224317882944665042980) (lf 954862087519273109)) (node (lf 134702322458773) (lf 8043618169236979400728) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929206034056162730178) (lf 9372063002007264231514) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194289) (lf 8560199054298754662412) (lf 16175194289) (lf 16175194289))) (node (node (lf 1302559) (lf 3277179) (lf 1098971775351963690) (lf 1302559)) (node (lf 138001260044443) (lf 6862945487022662680606) (lf 138001260044443) (lf 138001260044443)) (node (lf 16711885015) (lf 1157552657516003348) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445950943320) (lf 945833992576876558) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12416524455) (lf 900827140340645946) (lf 9224480037820018114642) (lf 12416524455)) (node (lf 1548465) (lf 9298113868637915480104) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 1157559255793827878) (lf 16980353181) (lf 16980353181)) (node (lf 140204578889919) (lf 9002893894868871446548) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 43432789811215) (lf 3506473) (lf 9224443978236673507354) (lf 43432789811215)) (node (lf 3288719401) (lf 9371927853336512643088) (lf 3288719401) (lf 3288719401)) (node (lf 61028197556295) (lf 8855365006862502707272) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255299691) (lf 1157562559697469558) (lf 8255299691) (lf 8255299691))) (node (node (lf 10330573028833030774804) (lf 3473751) (lf 9224137740059081523238) (lf 10330573028833030774804)) (node (lf 2023607) (lf 7600770212876601507868) (lf 2023607) (lf 2023607)) (node (lf 102762974726248130400632852) (lf 76970511835148) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867093) (lf 9002677718788222386190) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8191210140627843104910) (lf 878285499884830736) (lf 9224443987032766529578) (lf 8191210140627843104910)) (node (lf 16980091067) (lf 8043591150937750011934) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195803) (lf 945844442769276954) (lf 67626341195803) (lf 67626341195803)) (node (lf 2056315) (lf 9003056021156922195982) (lf 2056315) (lf 2056315))) (node (node (lf 1342130966160048171) (lf 1135020368882270286) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1459212463857270853) (lf 7822338316140471222316) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 945849388893880362) (lf 14967038111) (lf 14967038111)) (node (lf 2105599) (lf 9076743921558627172372) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 581647) (lf 3375377) (lf 7748380193164053757978) (lf 581647)) (node (lf 103915460059277) (lf 6420151563962208682000) (lf 103915460059277) (lf 103915460059277)) (node (lf 57730333745221) (lf 9298140893534214635566) (lf 57730333745221) (lf 57730333745221)) (node (lf 1826977) (lf 1157555959272161348) (lf 1826977) (lf 1826977))) (node (node (lf 9731956877) (lf 3473723) (lf 9002776810074652622884) (lf 9731956877)) (node (lf 16308986037) (lf 6862900447727854010392) (lf 16308986037) (lf 16308986037)) (node (lf 1071978770998050958) (lf 9372026965513663807564) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 138553767592108) (lf 6272631652368769122316) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 119857371906203) (lf 3309929) (lf 9076707902657212792870) (lf 119857371906203)) (node (lf 12416622745) (lf 6862999529118679597084) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834291348) (lf 909815644944941070) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9150688575524852891828) (lf 9076536752677232869390) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1026919682631073957) (lf 918841536836894748) (lf 9224471022924181962820) (lf 1026919682631073957)) (node (lf 12819325087) (lf 8855419026968287068190) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855771) (lf 1157536165915082788) (lf 138003407855771) (lf 138003407855771)) (node (lf 1144052310303523002) (lf 7453223277486374420500) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 109962438312068) (lf 3162395) (lf 7748515301152875118618) (lf 109962438312068)) (node (lf 34637770743823) (lf 6198817656675055681552) (lf 34637770743823) (lf 34637770743823)) (node (lf 1486246157188972619) (lf 9150512902146787754038) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1908965) (lf 141303753916486) (lf 1908965) (lf 1908965))) (node (node (lf 1243039680132513813) (lf 3211591) (lf 1107975676206039076) (lf 1243039680132513813)) (node (lf 12685058213) (lf 7822194189957278826520) (lf 12685058213) (lf 12685058213)) (node (lf 16174948557) (lf 9372081013107238862932) (lf 16174948557) (lf 16174948557)) (node (lf 139654084813006) (lf 882782497476739084) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 103914386186381) (lf 3211639) (lf 882798990151155754) (lf 103914386186381)) (node (lf 16845873339) (lf 8043699236229295472668) (lf 16845873339) (lf 16845873339)) (node (lf 5973401685) (lf 765693303332282388) (lf 5973401685) (lf 5973401685)) (node (lf 140204444672183) (lf 8560054940210190172174) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 26940786663461) (lf 954870334661230632) (lf 1099009158747635782) (lf 26940786663461)) (node (lf 466993) (lf 7600959370658021179432) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 91268122722342) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 7231889370199221420052) (lf 2089087) (lf 2089087)))) (node (node (node (lf 95118293049477) (lf 3178789) (lf 9224281848650087874586) (lf 95118293049477)) (node (lf 105015105872015) (lf 7527055287578597376016) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980293) (lf 9298122885732774887482) (lf 13758980293) (lf 13758980293)) (node (lf 1621361844068098088) (lf 1126015366369067090) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 14429708441) (lf 3539277) (lf 9224443983734231646244) (lf 14429708441)) (node (lf 11437512784544570728486) (lf 9298140881439586730008) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1089990970954113218) (lf 88520082333708) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9445818464106941382832) (lf 8560235083095773691916) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10551816850933027127310) (lf 3391869) (lf 8781559999676346351658) (lf 10551816850933027127310)) (node (lf 4094124077) (lf 7527046288075924013086) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 1125988427461771284) (lf 14564368537) (lf 14564368537)) (node (lf 113643749955257345633878072) (lf 1107963581578133518) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 128104984289445) (lf 981894683016511560) (lf 128104984289445) (lf 128104984289445)) (node (lf 1515681) (lf 9371909852132142661672) (lf 1515681) (lf 1515681)) (node (lf 6376087583) (lf 1157560355305472038) (lf 6376087583) (lf 6376087583)) (node (lf 140204310388959) (lf 1044916484390305812) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 5301985295) (lf 3244331) (lf 6272640672762163413028) (lf 5301985295)) (node (lf 7583703085) (lf 6198808653873847435288) (lf 7583703085) (lf 7583703085)) (node (lf 61028197523471) (lf 8855392028460266979400) (lf 61028197523471) (lf 61028197523471)) (node (lf 8255266859) (lf 639588117598289932) (lf 8255266859) (lf 8255266859))) (node (node (lf 12416393365) (lf 3375457) (lf 8560172046994641551398) (lf 12416393365)) (node (lf 16577388711) (lf 9150296715071022415900) (lf 16577388711) (lf 16577388711)) (node (lf 119311307530389) (lf 1044912086343491596) (lf 119311307530389) (lf 119311307530389)) (node (lf 1675407239156768852) (lf 7231817309306648477710) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 270361) (lf 954870333050617872) (lf 945863679390826564) (lf 270361)) (node (lf 12684992669) (lf 7527109338470707314718) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 1098966830100152346) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732002907) (lf 9224443971639603740686) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 102266259734699) (lf 1117009268907638868) (lf 102266259734699) (lf 102266259734699)) (node (lf 117111747322053) (lf 7600896323561772761134) (lf 117111747322053) (lf 117111747322053)) (node (lf 778333) (lf 1071950177184858145) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 9076870022348193775636) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 1155205) (lf 3416479) (lf 7231862351899992031258) (lf 1155205)) (node (lf 26941055131685) (lf 1135024766928781398) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670170696942895236) (lf 9371783754641110941742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 761937) (lf 1107978974740693025) (lf 761937) (lf 761937))) (node (node (lf 113811198828687) (lf 3440941) (lf 8560036937906308562980) (lf 113811198828687)) (node (lf 11879702697) (lf 7379400274593406222360) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300559) (lf 9150548940839411433544) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517069) (lf 7453151215494289850380) (lf 16980517069) (lf 16980517069))) (node (node (lf 50031738724379) (lf 3514795) (lf 909818389160575014) (lf 50031738724379)) (node (lf 3825639465) (lf 8043537106642709839900) (lf 3825639465) (lf 3825639465)) (node (lf 117112149942421) (lf 725164211931660302) (lf 117112149942421) (lf 117112149942421)) (node (lf 134706483601589) (lf 9002704740385986658318) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1319057) (lf 878288798956634136) (lf 1126007667170000964) (lf 1319057)) (node (lf 4228341807) (lf 8855274911780210950174) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139091) (lf 1157516374705487908) (lf 138003542139091) (lf 138003542139091)) (node (lf 13946297033705294348346) (lf 6125012668180596998164) (lf 13946297033705294348346) (lf 13946297033705294348346)))) (node (node (node (lf 13490069637) (lf 3522833) (lf 9224119719063502241818) (lf 13490069637)) (node (lf 11879686285) (lf 7895891089861657165840) (lf 11879686285) (lf 11879686285)) (node (lf 14564270277) (lf 9371765743541136310324) (lf 14564270277) (lf 14564270277)) (node (lf 1777873) (lf 111055641034785) (lf 1777873) (lf 1777873))) (node (node (lf 14026940557) (lf 3440961) (lf 7748515306650433257508) (lf 14026940557)) (node (lf 16241868982) (lf 7895918115857467949080) (lf 16241868982) (lf 16241868982)) (node (lf 5436448841) (lf 9150548944137946316878) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574767) (lf 7453232280287582666764) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 15944730714125) (lf 3342703) (lf 9076743931454231822374) (lf 15944730714125)) (node (lf 1531963) (lf 9371765730346996776988) (lf 1531963) (lf 1531963)) (node (lf 65426781003847) (lf 1157555955648282638) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511223) (lf 7453232281387094294542) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 30239724216359) (lf 1135014318951071772) (lf 1098989367538040902) (lf 30239724216359)) (node (lf 12819226783) (lf 9372080983420424912926) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029609626) (lf 1098968476816801825) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619388) (lf 9224110708565712601108) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 42334217707533) (lf 3326235) (lf 909811792090808346) (lf 42334217707533)) (node (lf 97318524510351) (lf 7379409277394614468624) (lf 97318524510351) (lf 97318524510351)) (node (lf 119860593516738) (lf 9372026953419035902006) (lf 119860593516738) (lf 119860593516738)) (node (lf 1876165) (lf 1157540566511796298) (lf 1876165) (lf 1876165))) (node (node (lf 117110136316053) (lf 3457353) (lf 9002920925262728740900) (lf 117110136316053)) (node (lf 16443154581) (lf 7527055291976643887128) (lf 16443154581) (lf 16443154581)) (node (lf 1728595) (lf 9372026971011221946454) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 945832893065248780) (lf 1974385) (lf 1974385))) (node (node (lf 121508719730837) (lf 3449251) (lf 9002893906963499352106) (lf 121508719730837)) (node (lf 12819325083) (lf 9298113862040845713436) (lf 12819325083) (lf 12819325083)) (node (lf 8120901717) (lf 81368558346260) (lf 8120901717) (lf 8120901717)) (node (lf 1144050661371822294) (lf 7453367389375915655182) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 10920940896786848227366) (lf 981891932828155950) (lf 9224416983027188301898) (lf 10920940896786848227366)) (node (lf 96718788214909369626001440) (lf 9371864816135868874792) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 945847186716147745) (lf 16980353243) (lf 16980353243)) (node (lf 69826975227999) (lf 8781415872393642328084) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 918820095555379332) (lf 3326245) (lf 9224317877447106904090) (lf 918820095555379332)) (node (lf 8781505959783715651750) (lf 7600959357463881646096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758931085) (lf 9371927876426256826426) (lf 13758931085) (lf 13758931085)) (node (lf 132506789159081) (lf 1157562558757945448) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14362787992) (lf 3277139) (lf 765703200816054310) (lf 14362787992)) (node (lf 12416639143) (lf 6346391615862070296604) (lf 12416639143) (lf 12416639143)) (node (lf 64327135158341) (lf 747686058225090572) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846348531) (lf 9076870017950147264524) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671579279) (lf 3539325) (lf 9002956957358282653738) (lf 10671579279)) (node (lf 8389107765) (lf 7379481342685233922078) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 882794047985975322) (lf 1794139) (lf 1794139)) (node (lf 136905641238745) (lf 9076707889463073259534) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15637881001) (lf 927853686511222860) (lf 15637881001) (lf 15637881001)) (node (lf 9445588753034933305504) (lf 9372080988917983051816) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523603999) (lf 1157532867782803498) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099197104318) (lf 8560199058696801173524) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 10000375941) (lf 3547567) (lf 9002749782979330211866) (lf 10000375941)) (node (lf 11068316686594672508940) (lf 1144046259834699888) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5839069255) (lf 9371846805035894243374) (lf 5839069255) (lf 5839069255)) (node (lf 1056849) (lf 107762944622660) (lf 1056849) (lf 1056849))) (node (node (lf 927837191354318991) (lf 3359023) (lf 9224119724561060380708) (lf 927837191354318991)) (node (lf 11879686289) (lf 8855139800492854706200) (lf 11879686289) (lf 11879686289)) (node (lf 131405532717199) (lf 9372026963314640552008) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980418733) (lf 6125012663782550487052) (lf 16980418733) (lf 16980418733))) (node (node (lf 1270064576834273307) (lf 3228003) (lf 1098969576328708134) (lf 1270064576834273307)) (node (lf 8120639529) (lf 7822194192156302082076) (lf 8120639529) (lf 8120639529)) (node (lf 121510330671253) (lf 1157516373229092878) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641205941) (lf 6272631653468280750094) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 160532187643941) (lf 927848735823216664) (lf 9224281871739832057924) (lf 160532187643941)) (node (lf 4228309023) (lf 8043681222930297585694) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066955) (lf 882795691481792545) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578857179) (lf 8559982885914686996500) (lf 140204578857179) (lf 140204578857179)))) (node (node (node (lf 11342651537) (lf 3293461) (lf 8560054946807259938842) (lf 11342651537)) (node (lf 12684992653) (lf 9297843639466133225488) (lf 12684992653) (lf 12684992653)) (node (lf 1044953874766045380) (lf 9371900851529957670964) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1712289) (lf 141301337702470) (lf 1712289) (lf 1712289))) (node (node (lf 29139004497941) (lf 3547567) (lf 9076680879959936892964) (lf 29139004497941)) (node (lf 64325524299813) (lf 9297870665461944008728) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436416017) (lf 9371927887421373104206) (lf 5436416017) (lf 5436416017)) (node (lf 69826438094895) (lf 9002758782482003574796) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 51129237069837) (lf 3482023) (lf 9224416963235979001894) (lf 51129237069837)) (node (lf 67624193450027) (lf 7822257242551085383708) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564384979) (lf 1157559254183215118) (lf 14564384979) (lf 14564384979)) (node (lf 1684415537923153974) (lf 9002758783581515202574) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1324087980348211239) (lf 878304192522305566) (lf 1071972167417741382) (lf 1324087980348211239)) (node (lf 516157) (lf 8043564134837543878696) (lf 516157) (lf 516157)) (node (lf 6241869909) (lf 1157518573862993958) (lf 6241869909) (lf 6241869909)) (node (lf 16980599029) (lf 7453232284685629177876) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1207006484530069517) (lf 3522845) (lf 1098962979258941466) (lf 1207006484530069517)) (node (lf 131403519221903) (lf 8043492064049366286352) (lf 131403519221903) (lf 131403519221903)) (node (lf 42336231399437) (lf 7822338323837052616762) (lf 42336231399437) (lf 42336231399437)) (node (lf 15369543845) (lf 1157559258209747018) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136283269) (lf 3244363) (lf 8781596025174830497828) (lf 117110136283269)) (node (lf 103915996881045) (lf 7379535382582227583000) (lf 103915996881045) (lf 103915996881045)) (node (lf 185823505580115) (lf 9298239996915272777818) (lf 185823505580115) (lf 185823505580115)) (node (lf 13577380161131920359472) (lf 1107962482066505740) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 8117414157133615939732) (lf 3187075) (lf 945849385739665450) (lf 8117414157133615939732)) (node (lf 12550758555) (lf 9371927859933582409756) (lf 12550758555) (lf 12550758555)) (node (lf 8120901657) (lf 1157536164841340948) (lf 8120901657) (lf 8120901657)) (node (lf 2039929) (lf 9076680867865308987406) (lf 2039929) (lf 2039929))) (node (node (lf 128104447402149) (lf 981891933365026870) (lf 9224416987425234813010) (lf 128104447402149)) (node (lf 1564833) (lf 9371873823335123632168) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 1157552658723962918) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186097745982) (lf 882786895523250196) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1171471) (lf 3260711) (lf 9224416956638909235226) (lf 1171471)) (node (lf 8781505959233624260750) (lf 9150503874056812068880) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523139655) (lf 9372080998813587701818) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080992018976014504) (lf 1157560360539963508) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1261038684137005076) (lf 3424597) (lf 8781415882289246978086) (lf 1261038684137005076)) (node (lf 16577454263) (lf 6862900449926877265948) (lf 16577454263) (lf 16577454263)) (node (lf 48933972254741) (lf 882782497342234636) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056435) (lf 666610814874189838) (lf 2056435) (lf 2056435))) (node (node (lf 122606218076303) (lf 3473791) (lf 9076843012845057409066) (lf 122606218076303)) (node (lf 12685107381) (lf 9297942726354516951070) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195859) (lf 141297579507738) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445854497302812229816) (lf 9002956941965119864846) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 58827831877675) (lf 963883583041880142) (lf 58827831877675) (lf 58827831877675)) (node (lf 1613893) (lf 9371729710346070769708) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 909820588183601185) (lf 14967070879) (lf 14967070879)) (node (lf 1056893) (lf 9224281845351552991252) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 13221666949) (lf 3260685) (lf 7231871359099246788634) (lf 13221666949)) (node (lf 11879686315) (lf 5829855753602429288464) (lf 11879686315) (lf 11879686315)) (node (lf 48933166964805) (lf 9150512897748741242926) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827033) (lf 945863679390810145) (lf 1827033) (lf 1827033))) (node (node (lf 82209907429036952849072140) (lf 3359031) (lf 7748398213060121411620) (lf 82209907429036952849072140)) (node (lf 16174686353) (lf 6346391613663047041048) (lf 16174686353) (lf 16174686353)) (node (lf 1071971074416656526) (lf 8043735291414593568844) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 138554573095084) (lf 9002704739286475030540) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 120409073885339) (lf 3178857) (lf 8560199068592405823526) (lf 120409073885339)) (node (lf 12416639129) (lf 7527055294175667142684) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406036) (lf 1157532865903755278) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298276040563618513108) (lf 7748371179367729233934) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 99517145063557) (lf 878288799225069596) (lf 9224317900536851087428) (lf 99517145063557)) (node (lf 8523341855) (lf 8043708244528061857822) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356763) (lf 90170758578212) (lf 138003676356763) (lf 138003676356763)) (node (lf 1144052860663513274) (lf 6125057704176870785044) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 92369178460292) (lf 3424537) (lf 9224137733462011756570) (lf 92369178460292)) (node (lf 34637770743847) (lf 7600761199080276983824) (lf 34637770743847) (lf 34637770743847)) (node (lf 1486237360290627659) (lf 7822320307239519846454) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1876163) (lf 141303216980038) (lf 1876163) (lf 1876163))) (node (node (lf 1243022086335823893) (lf 3260741) (lf 1044925280483328036) (lf 1243022086335823893)) (node (lf 12416622757) (lf 7379472332187444281368) (lf 12416622757) (lf 12416622757)) (node (lf 16174948559) (lf 9150666041026793046100) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735727) (lf 765688907164893196) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86322065875085) (lf 3277173) (lf 9076897053841562697766) (lf 86322065875085)) (node (lf 94905178124558541550600218) (lf 9297996768450533867548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577716439) (lf 738671705165406228) (lf 16577716439) (lf 16577716439)) (node (lf 136905775538391) (lf 765690006676520974) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12215189671) (lf 954870333990141982) (lf 1071984262045827142) (lf 12215189671)) (node (lf 499769) (lf 9371729708147047514152) (lf 499769) (lf 499769)) (node (lf 6241820749) (lf 1157532867514368038) (lf 6241820749) (lf 6241820749)) (node (lf 16980598973) (lf 9002758786880050085908) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 95118293082253) (lf 3473695) (lf 8560199061995336056858) (lf 95118293082253)) (node (lf 105015105904783) (lf 7600833256674315042832) (lf 105015105904783) (lf 105015105904783)) (node (lf 12249052440094493409292) (lf 8043735281518988918842) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 62129453998121) (lf 1157555960211685458) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 954862087250813060) (lf 3391821) (lf 8781695104366632828964) (lf 954862087250813060)) (node (lf 9002857885867424645268) (lf 9297996766251510611992) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 981902380739748034) (lf 9372063014101892137072) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 132507192074417) (lf 8781559983183671934988) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 34636696870927) (lf 3309947) (lf 1107978974740922410) (lf 34636696870927)) (node (lf 9224227824150619963546) (lf 8043537107742221467678) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564384921) (lf 1157555956050935828) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955258445950943288) (lf 1044913185855422478) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 128105521160359) (lf 954870335869190202) (lf 9224444021117626990696) (lf 128105521160359)) (node (lf 1548449) (lf 9371900844932887904296) (lf 1548449) (lf 1548449)) (node (lf 6376087639) (lf 1107976775717404705) (lf 6376087639) (lf 6376087639)) (node (lf 140204578824415) (lf 9224254823753788719124) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 43433863553039) (lf 3522857) (lf 9076897047244492931098) (lf 43433863553039)) (node (lf 3288719377) (lf 9372026932528314974224) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 9150512912042392404040) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449960523) (lf 6051171644292049518604) (lf 7449960523) (lf 7449960523))) (node (node (lf 1253525) (lf 3359067) (lf 882796791127900198) (lf 1253525)) (node (lf 12819292327) (lf 7822131141761518780444) (lf 12819292327) (lf 12819292327)) (node (lf 102762974726248130400518164) (lf 88520081850380) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727597867061) (lf 9076464695083194810382) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1318945) (lf 878288798419763216) (lf 9224471008630530801706) (lf 1318945)) (node (lf 12685058221) (lf 6863008537417445982238) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 1157540563290570778) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827377979499) (lf 9076842997451894620174) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1342130966965354539) (lf 1144027568137027662) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 178125984563269) (lf 9150503889449974857772) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587343) (lf 1157540564364312618) (lf 17114587343) (lf 17114587343)) (node (lf 2105597) (lf 9224317874148572020756) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 581671) (lf 3408145) (lf 8560036932408750424090) (lf 581671)) (node (lf 12684992683) (lf 6641512492847125954576) (lf 12684992683) (lf 12684992683)) (node (lf 12101532535098593321030) (lf 9371927869829187059758) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1810649) (lf 1098986069003108385) (lf 1810649) (lf 1810649))) (node (node (lf 97316511015053) (lf 3506491) (lf 9076563786369625047076) (lf 97316511015053)) (node (lf 16308986039) (lf 7379409281792660979736) (lf 16308986039) (lf 16308986039)) (node (lf 1712209) (lf 9372062994310682837068) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 738667309400621068) (lf 1957999) (lf 1957999))) (node (node (lf 981886983952629915) (lf 3211631) (lf 9224281855247157641254) (lf 981886983952629915)) (node (lf 16711622837) (lf 8043591149838238384156) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 1157536164438687758) (lf 1761367) (lf 1761367)) (node (lf 9298262528114529304756) (lf 9224110705267177717774) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1026915284316102788) (lf 927848736091652124) (lf 9224480030123436720196) (lf 1026915284316102788)) (node (lf 17114325179) (lf 9150566932148176764958) (lf 17114325179) (lf 17114325179)) (node (lf 138003407790235) (lf 945846087204503585) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 7748371182666264117268) (lf 2072701) (lf 2072701)))) (node (node (node (lf 109962438312080) (lf 3195163) (lf 8560172040397571784730) (lf 109962438312080)) (node (lf 61026049810447) (lf 6346391609265000529936) (lf 61026049810447) (lf 61026049810447)) (node (lf 120410416455883) (lf 9150539923744552026166) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443580645) (lf 137447141326881) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321931657349) (lf 3227975) (lf 1125990074983956516) (lf 86321931657349)) (node (lf 12685058197) (lf 7895981166252251250712) (lf 12685058197) (lf 12685058197)) (node (lf 14027432081) (lf 9150566962934502342742) (lf 14027432081) (lf 14027432081)) (node (lf 139654084812974) (lf 7748515293456293724172) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 121506572230797) (lf 3252619) (lf 7453367404769078444074) (lf 121506572230797)) (node (lf 103916399583387) (lf 9150503880653881835548) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973401673) (lf 765700457271476244) (lf 5973401673) (lf 5973401673)) (node (lf 136905775308983) (lf 9002776797980024717326) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 57727112241189) (lf 1080971124227833896) (lf 1126030756914511942) (lf 57727112241189)) (node (lf 466977) (lf 7822320299542938452008) (lf 466977) (lf 466977)) (node (lf 6241755165) (lf 141298384814118) (lf 6241755165) (lf 6241755165)) (node (lf 69827243729007) (lf 765693305211404308) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 112710479093893) (lf 3195173) (lf 8560235090792355086362) (lf 112710479093893)) (node (lf 131404458746023) (lf 9297942718657935556624) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832738507) (lf 9371909862027747311674) (lf 14832738507) (lf 14832738507)) (node (lf 1621361843598065704) (lf 1157562557281550418) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 14429905049) (lf 3457359) (lf 9076897052742051069988) (lf 14429905049)) (node (lf 11437512784544570728486) (lf 9371927857734559154200) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1744981) (lf 88521021857818) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 8781596011980690964492) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960966121102983182) (lf 3416479) (lf 9076707904856236048426) (lf 10551960966121102983182)) (node (lf 4094124061) (lf 7822194193255813709854) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 738675003700289562) (lf 16711885001) (lf 16711885001)) (node (lf 136905775554793) (lf 1125977980356050958) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416524453) (lf 1080973874818842696) (lf 12416524453) (lf 12416524453)) (node (lf 2105529) (lf 9371927866530652176424) (lf 2105529) (lf 2105529)) (node (lf 6376054863) (lf 1125991174495322145) (lf 6376054863) (lf 6376054863)) (node (lf 140204310388927) (lf 1071938082557181972) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 43433863667727) (lf 3260715) (lf 7231871364596804927524) (lf 43433863667727)) (node (lf 3288670225) (lf 6346382606463792283672) (lf 3288670225) (lf 3288670225)) (node (lf 61029271330831) (lf 9150539933640156676168) (lf 61029271330831) (lf 61029271330831)) (node (lf 7181262891) (lf 7453124193896525578252) (lf 7181262891) (lf 7181262891))) (node (node (lf 14564139161) (lf 3408225) (lf 8781532975879558823974) (lf 14564139161)) (node (lf 1515577) (lf 9297870667660967264284) (lf 1515577) (lf 1515577)) (node (lf 121510330785989) (lf 1157552656979132428) (lf 121510330785989) (lf 121510330785989)) (node (lf 1675407239156768820) (lf 693632412638461966) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 270353) (lf 963877532305375248) (lf 1044942872669372484) (lf 270353)) (node (lf 16980091053) (lf 7600896314765679738910) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357961290) (lf 1107974029354909722) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727731871803) (lf 9076897040647423164430) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 11678351531) (lf 1135023667417153620) (lf 11678351531) (lf 11678351531)) (node (lf 117111747289221) (lf 8043618181331607306286) (lf 117111747289221) (lf 117111747289221)) (node (lf 778329) (lf 1157555957527330858) (lf 778329) (lf 778329)) (node (lf 3219847) (lf 9224443974938138624020) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 1220741) (lf 3449251) (lf 738675005982015514) (lf 1220741)) (node (lf 33538124898341) (lf 1135026965952036954) (lf 33538124898341) (lf 33538124898341)) (node (lf 8412670172895966150788) (lf 7600959373956556062766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 761889) (lf 1157560355573907498) (lf 761889) (lf 761889))) (node (node (lf 95668115996815) (lf 3457325) (lf 8781397866791225835556) (lf 95668115996815)) (node (lf 11879702673) (lf 7600761203478323494936) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967695) (lf 9298122893429356281928) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980517037) (lf 7748299120674179547148) (lf 16980517037) (lf 16980517037))) (node (node (lf 50031738740763) (lf 3539297) (lf 945847186716409894) (lf 50031738740763)) (node (lf 3825639449) (lf 6641602571436743295004) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319253) (lf 738668406630522894) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028053) (lf 9076491716680959082510) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1351717) (lf 878296495538143256) (lf 7748542345840383574084) (lf 1351717)) (node (lf 4228341791) (lf 9150422816960100646942) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439131) (lf 765702099425329185) (lf 121510733439131) (lf 121510733439131)) (node (lf 13946306040904549089338) (lf 6272586620770541846548) (lf 13946306040904549089338) (lf 13946306040904549089338)))) (node (node (node (lf 11342651525) (lf 3178773) (lf 7231889373497756303386) (lf 11342651525)) (node (lf 103915460010125) (lf 8043465042451602014224) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012101) (lf 8043618184630142189620) (lf 15638012101) (lf 15638012101)) (node (lf 2105561) (lf 111061479538758) (lf 2105561) (lf 2105561))) (node (node (lf 14027202705) (lf 3473729) (lf 8560172045895129923620) (lf 14027202705)) (node (lf 1482805) (lf 8043492068447412797464) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 9298122896727891165262) (lf 7583965261) (lf 7583965261)) (node (lf 62129856700463) (lf 7748380185467472363532) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 33537051025429) (lf 3408241) (lf 9224317884044176670758) (lf 33537051025429)) (node (lf 67624059232299) (lf 7379535384781250838556) (lf 67624059232299) (lf 67624059232299)) (node (lf 65427317907527) (lf 1098956382188871694) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528440148023) (lf 7748380186566983991310) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3154452519) (lf 1144021518205829148) (lf 1107996566926999622) (lf 3154452519)) (node (lf 17114325167) (lf 8043555127638289121320) (lf 17114325167) (lf 17114325167)) (node (lf 9224362949183415074970) (lf 1125990074983677985) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 114852675792889672658288700) (lf 6272640663966070390804) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 42334217805837) (lf 3391773) (lf 945840589646643226) (lf 42334217805837)) (node (lf 131403519221931) (lf 7526983229984559317008) (lf 131403519221931) (lf 131403519221931)) (node (lf 1679437) (lf 9372062982216054931510) (lf 1679437) (lf 1679437)) (node (lf 1876133) (lf 1157552661139882058) (lf 1876133) (lf 1876133))) (node (node (lf 99516339626117) (lf 3490121) (lf 9076707901557701165092) (lf 99516339626117)) (node (lf 101716973625493) (lf 7822203197156533583896) (lf 101716973625493) (lf 101716973625493)) (node (lf 50033618231379) (lf 9298276023513268551766) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323209264) (lf 1044912086343794700) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 121508719730829) (lf 3473785) (lf 9076680883258471776298) (lf 121508719730829)) (node (lf 16845889723) (lf 8855419025868775440412) (lf 16845889723) (lf 16845889723)) (node (lf 5973385241) (lf 88520618721300) (lf 5973385241) (lf 5973385241)) (node (lf 1144050661371822262) (lf 7748515294555805351950) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 10920940896786848227364) (lf 1080971124630487086) (lf 9224444004624952574026) (lf 10920940896786848227364)) (node (lf 1564861) (lf 7896134297435675148328) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 945847192018108454) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711704186634747998) (lf 9002776801278559600660) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 918828891648401540) (lf 3162407) (lf 8781695098869074690074) (lf 918828891648401540)) (node (lf 8781442908838841073806) (lf 7896107262643771342864) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832738445) (lf 9298239979323086733370) (lf 14832738445) (lf 14832738445)) (node (lf 136904835670185) (lf 1157559260625666158) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117659959279768) (lf 3293523) (lf 7453250308979743342630) (lf 117659959279768)) (node (lf 16577405111) (lf 6420178592157042720796) (lf 16577405111) (lf 16577405111)) (node (lf 46734814781461) (lf 747674512614801420) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 9224443970540092112908) (lf 16577880275) (lf 16577880275))) (node (node (lf 12819095707) (lf 3359103) (lf 9076743933653255077930) (lf 12819095707)) (node (lf 4094009373) (lf 7527055295275178770462) (lf 4094009373) (lf 4094009373)) (node (lf 51133398278219) (lf 84667093229594) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641107641) (lf 9224281842053018107918) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8560118009301034123428) (lf 954875284275494988) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1614019) (lf 7527055302971760164908) (lf 1614019) (lf 1614019)) (node (lf 14967070935) (lf 93463186325537) (lf 14967070935) (lf 14967070935)) (node (lf 9445881518900173848766) (lf 8781559987581718446100) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 11074117765) (lf 3358983) (lf 9076536759274302636058) (lf 11074117765)) (node (lf 11068316686594672459788) (lf 1144050657881211000) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5839118407) (lf 8855355985369596788782) (lf 5839118407) (lf 5839118407)) (node (lf 663585) (lf 107760797139012) (lf 663585) (lf 663585))) (node (node (lf 113261375897743) (lf 3522863) (lf 7231889378995314442276) (lf 113261375897743)) (node (lf 16174686381) (lf 9150287705672744402968) (lf 16174686381) (lf 16174686381)) (node (lf 131406606491791) (lf 9298276015816687157320) (lf 131406606491791) (lf 131406606491791)) (node (lf 15369609389) (lf 693631313126834188) (lf 15369609389) (lf 15369609389))) (node (node (lf 1270064576834289691) (lf 3260771) (lf 1107976775717666854) (lf 1270064576834289691)) (node (lf 8120639513) (lf 8043555121041219354652) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206549) (lf 765690004797399054) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641074869) (lf 7231862345302922264590) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 160532187676709) (lf 954870333587488792) (lf 8560235113882099269700) (lf 160532187676709)) (node (lf 8523341879) (lf 7600977379558972555294) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356819) (lf 882795697723179044) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578857147) (lf 8781343814799604269076) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 13490135185) (lf 3326229) (lf 8781415875692177211418) (lf 13490135185)) (node (lf 6936768500368374268044) (lf 5829873768000938803216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 9372026952319524274228) (lf 1663051) (lf 1663051)) (node (lf 9445732885817342951584) (lf 127550328717345) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 46731190542357) (lf 3178821) (lf 9224254832549881741348) (lf 46731190542357)) (node (lf 64324987297813) (lf 9371657641756916432920) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965201) (lf 9150666037728258162766) (lf 7583965201) (lf 7583965201)) (node (lf 13503521126143666798638) (lf 9076545758776975998988) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 85837127663781805736280084) (lf 3506545) (lf 9003083055948826001446) (lf 85837127663781805736280084)) (node (lf 67624193450011) (lf 8043618171436002656284) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804653068499) (lf 1157560353694859278) (lf 135804653068499) (lf 135804653068499)) (node (lf 1684412239320891446) (lf 9076545759876487626766) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 100617059377319) (lf 900827138461597726) (lf 1098993765584617542) (lf 100617059377319)) (node (lf 516153) (lf 8855220874082240544808) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 882796790993436705) (lf 6241869901) (lf 6241869901)) (node (lf 139105067245789) (lf 7748380189865518874644) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1207006484530167821) (lf 3359007) (lf 1107970178647900186) (lf 1207006484530167821)) (node (lf 105015105904807) (lf 9297870661063897497616) (lf 105015105904807) (lf 105015105904807)) (node (lf 51132458688525) (lf 8043699252721969889338) (lf 51132458688525) (lf 51132458688525)) (node (lf 1908841) (lf 1157560357721391178) (lf 1908841) (lf 1908841))) (node (node (lf 810733705035423876) (lf 3260747) (lf 9002956954059747770404) (lf 810733705035423876)) (node (lf 134702859460773) (lf 7600896311467144855576) (lf 134702859460773) (lf 134702859460773)) (node (lf 185823505596499) (lf 9372026973210245202010) (lf 185823505596499) (lf 185823505596499)) (node (lf 16175194345) (lf 1125976880844423180) (lf 16175194345) (lf 16175194345))) (node (node (lf 8117414157133615939724) (lf 3219847) (lf 1044928579018211370) (lf 8117414157133615939724)) (node (lf 16845856939) (lf 9372026939125384740892) (lf 16845856939) (lf 16845856939)) (node (lf 14564384981) (lf 945837291111456788) (lf 14564384981) (lf 14564384981)) (node (lf 66528440393833) (lf 9224254820455253835790) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11879653543) (lf 1080971125167358006) (lf 9224444009022999085138) (lf 11879653543)) (node (lf 2105535) (lf 8043735271623384268840) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 1071947981584711718) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711701987074490430) (lf 7453367392674450538516) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 2080514063) (lf 3408169) (lf 9003083049351756234778) (lf 2080514063)) (node (lf 1450033) (lf 8043735258429244735504) (lf 1450033) (lf 1450033)) (node (lf 44535523139599) (lf 9371864833728054919240) (lf 44535523139599) (lf 44535523139599)) (node (lf 1117020815994978472) (lf 1157562559563251828) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10330573028833030774804) (lf 3539285) (lf 9002776811174164250662) (lf 10330573028833030774804)) (node (lf 1499303) (lf 7379409283991684235292) (lf 1499303) (lf 1499303)) (node (lf 64327672045637) (lf 882794047046451212) (lf 64327672045637) (lf 64327672045637)) (node (lf 1990867) (lf 7453151216593801478158) (lf 1990867) (lf 1990867))) (node (node (lf 12819095695) (lf 3506559) (lf 9224416965435002257450) (lf 12819095695)) (node (lf 12685107373) (lf 6862999530218191224862) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195851) (lf 909815645750247450) (lf 67626341195851) (lf 67626341195851)) (node (lf 9445854497302006923448) (lf 9076743918260092289038) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1342104577880981547) (lf 981897981551394894) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 46734412161093) (lf 7822230229749414133804) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038159) (lf 1157536166317735978) (lf 14967038159) (lf 14967038159)) (node (lf 1056889) (lf 8560235087493820203028) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 13221798021) (lf 3293453) (lf 747682205236772890) (lf 13221798021)) (node (lf 95119232770189) (lf 6198790635077291409424) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 9298086850338686091310) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827025) (lf 1157540566109143108) (lf 1827025) (lf 1827025))) (node (node (lf 10035389090458612408334) (lf 3424567) (lf 8560054952304818077732) (lf 10035389090458612408334)) (node (lf 12550856885) (lf 6420178589958019465240) (lf 12550856885) (lf 12550856885)) (node (lf 8781650092566125297806) (lf 9150539935839179931724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131956697825452) (lf 9224065668171392303116) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 120409073901723) (lf 3211625) (lf 8781559997477323096102) (lf 120409073901723)) (node (lf 16711622839) (lf 7600842270470639566876) (lf 16711622839) (lf 16711622839)) (node (lf 9002984002601856041108) (lf 88520216068110) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298276040563618513076) (lf 8781388847497343172622) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 125906229436549) (lf 878304192388087836) (lf 9224416979728653418564) (lf 125906229436549)) (node (lf 12819325111) (lf 8043735266125826129950) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855819) (lf 141298250596388) (lf 138003407855819) (lf 138003407855819)) (node (lf 1144052860663316666) (lf 7231862348601457147924) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 109961364504708) (lf 3490073) (lf 882790194058133530) (lf 109961364504708)) (node (lf 25841409253391) (lf 7822122127965194256400) (lf 25841409253391) (lf 25841409253391)) (node (lf 1486246156383649867) (lf 9371846809433940754486) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1990851) (lf 141303619682374) (lf 1990851) (lf 1990851))) (node (node (lf 1243039678521868309) (lf 3293509) (lf 1071946878650204196) (lf 1243039678521868309)) (node (lf 12416622741) (lf 7527046284777389129752) (lf 12416622741) (lf 12416622741)) (node (lf 14027448465) (lf 9372026969911710318676) (lf 14027448465) (lf 14027448465)) (node (lf 132507191861423) (lf 7748398199865981878284) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 103914386186389) (lf 3309941) (lf 9224471006431507546150) (lf 103914386186389)) (node (lf 12685107371) (lf 9371783744745506291740) (lf 12685107371) (lf 12685107371)) (node (lf 1108007568621101266) (lf 747686058761961492) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905775538359) (lf 7453250295785603809294) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12215238823) (lf 981891931754414110) (lf 1099005860212703302) (lf 12215238823)) (node (lf 499761) (lf 9371765736944066543656) (lf 499761) (lf 499761)) (node (lf 8389369941) (lf 91264163037217) (lf 8389369941) (lf 8389369941)) (node (lf 16980549853) (lf 9076545763175022510100) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 112710479126669) (lf 3490079) (lf 9002920919765170602010) (lf 112710479126669)) (node (lf 131404458746027) (lf 7822194185559232315408) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027432139) (lf 8043744288718243676218) (lf 14027432139) (lf 14027432139)) (node (lf 66527500509225) (lf 1098993765584617505) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 954862087519248516) (lf 3457357) (lf 9003083054849314373668) (lf 954862087519248516)) (node (lf 1499191) (lf 9371783742546483036184) (lf 1499191) (lf 1499191)) (node (lf 1089988771796639938) (lf 9372081028500401651824) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 16175145169) (lf 9076707888363561631756) (lf 16175145169) (lf 16175145169))) (node (node (lf 52228882915343) (lf 3342715) (lf 1125993373518839850) (lf 52228882915343)) (node (lf 1548349) (lf 6862963501421172195358) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 1098959680723755028) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955258445950812216) (lf 1071934784022298638) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15637749927) (lf 981891933633462330) (lf 9224480053213180903534) (lf 15637749927)) (node (lf 2105533) (lf 8855401018067335692328) (lf 2105533) (lf 2105533)) (node (lf 6376087631) (lf 1107976778603741222) (lf 6376087631) (lf 6376087631)) (node (lf 140204578824383) (lf 909808493555925012) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 3154370575) (lf 3162411) (lf 9224470999834437779482) (lf 3154370575)) (node (lf 3288703017) (lf 9372080975723843518480) (lf 3288703017) (lf 3288703017)) (node (lf 52232104534031) (lf 9371873840927309676616) (lf 52232104534031) (lf 52232104534031)) (node (lf 7449960491) (lf 6124958620587021942796) (lf 7449960491) (lf 7449960491))) (node (node (lf 1515673) (lf 3391835) (lf 7453367402570055188518) (lf 1515673)) (node (lf 135802505322663) (lf 8043492070646436053020) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530437) (lf 76974471561228) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528305913909) (lf 6051225688587089690638) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 270367) (lf 900827137522073616) (lf 9224480015829785559082) (lf 270367)) (node (lf 12685058205) (lf 8043600158137004769310) (lf 12685058205) (lf 12685058205)) (node (lf 50033349713947) (lf 1044923634571608090) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827377979483) (lf 9224416950041839468558) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1342130966965370923) (lf 981901280086278228) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 178126521434181) (lf 8855364991469339918380) (lf 178126521434181) (lf 178126521434181)) (node (lf 14966972575) (lf 1044928579017981985) (lf 14966972575) (lf 14966972575)) (node (lf 2105593) (lf 9003056024455457079316) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 144040721170446) (lf 3440913) (lf 8781397861293667696666) (lf 144040721170446)) (node (lf 11611234445) (lf 6862873421732043227152) (lf 11611234445) (lf 11611234445)) (node (lf 12101532535098593321028) (lf 9150666020136072118318) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1810641) (lf 1157559257807093828) (lf 1810641) (lf 1810641))) (node (node (lf 11879456911) (lf 3350935) (lf 9224137738959569895460) (lf 11879456911)) (node (lf 12483739828) (lf 7526983234382605828120) (lf 12483739828) (lf 12483739828)) (node (lf 5436465229) (lf 9372081008709192351820) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574827) (lf 6272640659568023879692) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 119859250954395) (lf 3244399) (lf 8560235097389424853030) (lf 119859250954395)) (node (lf 12416524441) (lf 6863008536317934354460) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254355) (lf 945844441963970574) (lf 65426915254355) (lf 65426915254355)) (node (lf 9298276040562678857908) (lf 6272640660667535507470) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1026919682362613892) (lf 954870333855924252) (lf 945866977925742662) (lf 1026919682362613892)) (node (lf 12819292335) (lf 9298140884738121613342) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675210) (lf 1157552658589745188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084829) (lf 8781388850795878055956) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1155085) (lf 3244315) (lf 8781532969282489057306) (lf 1155085)) (node (lf 61026049777679) (lf 6420178585559972954128) (lf 61026049777679) (lf 61026049777679)) (node (lf 981897982156300482) (lf 9371900852629469298742) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15638241477) (lf 137449758998598) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516339658901) (lf 3293511) (lf 7748542328248197529636) (lf 99516339658901)) (node (lf 16443220149) (lf 8043555118842196099096) (lf 16443220149) (lf 16443220149)) (node (lf 16174948553) (lf 9298140915524447191126) (lf 16174948553) (lf 16174948553)) (node (lf 131957436039342) (lf 9076680866765797359628) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 121508719730843) (lf 3277175) (lf 7748515309948968140842) (lf 121508719730843)) (node (lf 138001394393259) (lf 9298077833243826683932) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901719) (lf 1157518572655034388) (lf 8120901719) (lf 8120901719)) (node (lf 140204310421719) (lf 9076563774274997141518) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 57727649128485) (lf 954870334929666092) (lf 1126034055449444422) (lf 57727649128485)) (node (lf 1056825) (lf 7896107275837910876200) (lf 1056825) (lf 1056825)) (node (lf 8389369885) (lf 909818389160312865) (lf 8389369885) (lf 8389369885)) (node (lf 69827243728959) (lf 7453250299084138692628) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 112711552835717) (lf 3227941) (lf 8781596019677272358938) (lf 112711552835717)) (node (lf 131403384938639) (lf 8043618164838932889616) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980237) (lf 8855419042361449857082) (lf 13758980237) (lf 13758980237)) (node (lf 128108474212521) (lf 1157555961688080488) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14429905055) (lf 3162451) (lf 9224471005331995918372) (lf 14429905055)) (node (lf 12416639143) (lf 9372026936926361485336) (lf 12416639143) (lf 12416639143)) (node (lf 48933972369477) (lf 134151224172660) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846332147) (lf 9002956940865608237068) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551960982613844549658) (lf 3441021) (lf 9224281857446180896810) (lf 10551960982613844549658)) (node (lf 8389107771) (lf 7895981169550786134046) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 738678859909857306) (lf 14564270233) (lf 14564270233)) (node (lf 136905775554777) (lf 7748542316153569624078) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 128105521160357) (lf 1117002671837872200) (lf 128105521160357) (lf 128105521160357)) (node (lf 1450145) (lf 9150666016837537234984) (lf 1450145) (lf 1450145)) (node (lf 8523604055) (lf 1125991177113255974) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106334) (lf 1098959680724058132) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 96217938927759) (lf 3309867) (lf 747687702794911780) (lf 96217938927759)) (node (lf 7583703081) (lf 6420169582758764707864) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644900102929465358) (lf 9371900862525073948744) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980517093) (lf 6124985642184786214924) (lf 16980517093) (lf 16980517093))) (node (node (lf 1269787) (lf 3440993) (lf 9002893904764476096550) (lf 1269787)) (node (lf 3825655849) (lf 9371657643955939688476) (lf 3825655849) (lf 3825655849)) (node (lf 134705007206611) (lf 1157555955514064908) (lf 134705007206611) (lf 134705007206611)) (node (lf 1675405039931916340) (lf 7748326143371455447054) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1319071) (lf 981891930814890000) (lf 1071964470836248644) (lf 1319071)) (node (lf 16980091037) (lf 7822257243650597011486) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357961242) (lf 1125988427864424474) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827243630683) (lf 9224470993237368012814) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 12483657899) (lf 1144030866671910996) (lf 12483657899) (lf 12483657899)) (node (lf 8412670172896167502018) (lf 8855274920576303972398) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778321) (lf 1098971775351734305) (lf 778321) (lf 778321)) (node (lf 3252619) (lf 9224480003735157653524) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p37855 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd462487e9176f16fc1b587ab260a256c1dd830d061e20145db8acb124e1b3401984ab186d4c1e3f987f7188e1fd462486270c421bc43798515187d4c161b585bf0eb61eac981c941260325744ad52ff9252201c43881c6a5fb4bf41fc52478c62491c48452fd917223940c74d859b2e00746c252fb9b6a007470852f990c6494e47c88b690cb219492983f8a5ef1fcc4e892f58dde18e2979c6e10c71224e44992f1928a257a977c7f30ff231143fb8c470ca230dc32992ef176d20e64068838a5df2744976c02b00054bae0068002a5d320cc07952e780b6000a972c3f525c718c445792e1929a242296fc00700054b7607a80e0a5b7212c40589630f554b3e37592cea5b31bb41a882a4a5af390c2398e6aa427192c3719212a5ab0d4408c52d382ca046a968d1f511c548162269204a59f1fd43f987930b361aaa966c2af031d4b2e10191eaa5931fe43fa8692a58f1fcc2fa862ea58b198c3b84b11a58a0d7c1ad8b10a58b2c241b48b34a5434a8409952c3879e18640b9529f8c224a7c27a52c18c221f2c4b388faa57706042e392baa57f06041b8839707c94af6320819ea57717a431752b98aae145295bc3e7096617a495992ab0c5e10f42ab840699df33bc67883e4a56b0fec2e48468a56717042e18406a563228c1e252af8cee47ae31891eb03e54ab615186ef0dc61452955c4b309254aa61f38404a52b4a541e252a78c6e000a952c80d120d4a8e4038942a5431844423895d11f9220e4ae8882a53f23f4475c95d11d5240e40589030c214a6e1b4929aa53b1854249529b8b76083c22a92999112236648288d8a52f221c4968960a52b22844b3c96912cd4a4e21e85a0a523434c2bb90c891232574448528f821e4a36471883f927a20fa6c7cd911b1e0f92945c63f08094a261a382e9250f1bb415252858cce1dc2941caad0dea2aaa940c28b06ea0644117527f928a224a93ec6e50c7136b631d86389a730dd414583e49a6f34dc69c83e49b5736ac6d683e4a4cb0b1c0e4819e9a7f0f9c9324d3d9a7a34fc1f2527b886e39b673681f4a4f30e641aa5277919a238a93ac84312ab23e44aa526d86d649b2939c3e9088949c63e8874a913325a444c526f869e08023e7c7eb0f9d49b63f685bf078a04cc451926b92ba211a934c7f10d96499e1e2892b125a229a932c50509b1498e4719261927a254292fc64b0c714976374863891e325a4478490b921618c245fc8f9117d496e3fb86270c421bc428d84f118f94966235920aa4af054c0874bd38ff21fdc5e9480390062202929c80311711aae00e86ab0fea1fcc3768795069e0c943c9856503461fe41f083cf0d761af4235823104c612347158deb249b19f48efc43b23b739b40fb4d8b8016000a661c01300052f561f5863897a7195432b8cc2921f1fe43f986ba919b24f446646ab8fea1fcc35586ed0f251ff60fc86948d571fd43f985650ffa493492986330f2a0d3c355890e8fff21ec0c587ff10bd2eae2729234921f395470d81a30fee1fd4313862107c20f7432186470c7614447338da303ce397c27281bd17a62f4426686f511d20634472c80310c91aae0d183250d5637d48ed88018cee47da355c3250c42189c32185110c8e068c1e783e104ca15943f983dd0c76079c4728e031bca362c272880117aa1aac5d548e58cee2006318890d121e1ffc400887b11ca477c2668e0309ca37923fdc4cd11be1fec457869324ab111c1fc52538c4218643fe85a124a30fa4927c6ed0c71493631086190ffa1684924c6452491492e3228638a4931fe43fa922aa48f1fec42d818e90ef487443b524589ca490e266924187f248fe90188dea45f1fe43fa922ea47b049408680bb1076209e4a68826a47704940865239819a000a473c8f911cd48ce9198630a46f1be491ac631099a48ce487923192422392917c2190d2921a60d6863110d2253c485522d802a000a915c45b0d2548a600b8002a44f06f40c647fd8fea1fcc37585970f2a0d3c3fe52259cd211cc71d5223824a02ea910c019003a346290fc90f0c6148764a6885a90232534408521ba3d2233290cd1ed03e9485e2238bb4a42b1c9c65852138fee1fd41618716a417482c21d52118c6211cc488920f97be10ea3fec32507d618e43fe920ea40b10e48ffd20507e939b643f8bdf91f223425dad20b08712ece00880028ffb068c1e783e104ca190c32286470c7647fc3fe8d8b10f319dc8f747fd87ba0f840d181e717be1ff471092111c3d1ff61ee83e10346079c5ef87f90fea1ff47038e6d1cc619dc11c91df175e2ecc43b86510de61fec45783f68ffb2f7c3f992111c0619dc11c91df176a21e439287fd10d206b2908c74f1c8e37e433a91ee97bf1fe43fb87f317c62f7c3528bb0a41f0fac31c85650ff21fd46fe8e490cfa191c31d8da31cbe06f43188909121a1fec3ff885b119a062c21c920d8406111c34c520ba3e62332904c439240f0fe4902c8c92407253445752018136022a8ffc7f70fe614cc3a251fd824a013a8fdc005000547e600e8dea9177253c45d51f78c6247ac0fb51f5927a21ea8f9c7ff23e3243431851efa3be47b631891eb90f647a649e890ca3cf253c43451e58ff21fcc12986bca3c708e48f0c67703ed477e11c81f69b1737e40de8d8aa3bb37e411c8e5ea3b7395411c8dcaa3b30f841ee81af03cd) (ReplayFast.packedGroup 6 0xc0c2a6830f19ae2d42181c15f0c56189c21687f30fea1bc43fb8cd9019a1fa464984ab0ca215241818be504fe0c343ad8943128a24a436643038fe61fd45708a112689057e3f987f516a205e465b86f10fee336406687e907da2e8c2a28c93095619442a48d531ca6231420f83af07760c0c186830f1182231c4618c4917ca2b844b48905128a00b44278949103e29dc06e80d90ea602646658ba5024a148c0af45458fe61fd45a887f50fe61fdc66c8545061a0c3c5f2803315c115165d18cb70de21fd43f987f719b203343f4875515c21534933865317ca00c453b8281095e20dc3ab8545193e0fec65d80af1aa233546a4454582f2010c2a24837819a12bc14087f50fe61fdc66c854d02f2250c4a48945120a207c41b809901e6010c0578c9f07f632ea933c7f50fe61fdc66c875515c2153466bc1790de21fa43ad8949120a20dc0784755974605e432186f10fea1fcc3fb8cd9019a1fa4017803314ee2f9414084af0ca6394c7188cd51cc61d5436e89430e2a25141fd881f193e010c04c4cd58fea1fcc31386190e42331629285371995231625586510a92231265bc7f50fe6284496f4c8d8dba30be31e863897c316fc96d930a9747192499c4b4f92c6212e482884a95ff1b7431c4adf8dc618e253ac16504d5283632486388a7f14fc5a68b37020e2bfa29fc53f1716040c632495b8c8618e2451c025000521663fa87f30f2d20364068858900b499c366453f820a04045d0415b866207d2066c3d7265e18841f187f30ff203345a78151000e4caa066c7f50fe61fe466b85bf02b620141ee853f0fd21fdc66a895b25de30bc1eb836b0f561bc416a86f3196e033499544058c9a101229fc0092659056e3f987f902f21fdc66a883302b62b7c2a6830f01e1056e3f987f70ff233540ad830d11462f820adc7f30ff23234617815b198a03d43f987f90fd225043fb8cd50a7e0f741eb932d00124d0416a86f10eb5228e3f987f9141a4d120adc7f30ff2228c3fa8cd706d605e43fb8cd50fd2036c06e8ba3018a0c0c1c683c501ea1fcc3fc885102f24cbc3fb8cd50c560f8c1f0933f268e29d401680a9268619c40368d5319fa04940ad53478ff21fcc506827d17c24d160138002a67f1fe43f9802f006629d413e8be0991b214441987f30ff205e499787f719aa18ac1f183e1267e2b7c9a285fd0a7e331406d80dd174603141c6816300da02a453a87f30ff21fdc66a93450a92323429f8cc510664cfc56f830911461fd466b836b02f21fa406d80dd174603141c683c504fa00cc5f053458fe61fe43fb8cd510664cfc56f83090fea335c37a8941141a1fa43ad934100054d0e016802f17854d06014802717854cfe18481790a9a02b4077533d82f616fc056930aa6771fdc3f982f10dd21d1a989c17b26254ce63fb87f50a061b8438a5337878a03c44528835928a20d299ac8a507894cce0bd80f301324cc641a8945103d4cbe002932d8ff21fcc995ca0d000522564b48894a64f241441b51dda64e4ca420b91dd1b994ca66de8deb047238d2993cde51c3608e46da53178ff21fcc12f86bca61b38c472384731cbd4c2e1b58132a5df1bd49854a0f941e1bcc98d84dd0fe618ac313800725de10b49868e611c3e38dc20b89e300054c36003930d00054bbe31d92ef0c764c5c71b53258ff21fd490dc6430d292f0e3fc87f31786194490d4bc38ff21fcc5e18c8ca6471fe43fb8acaa64318440b0931d11f5283e00387f30fee283c001531f8c22208641a894511fd20264048820a63b25a442752f1a5e223b298dc01526330f9c0015317988600746e95315802a101a989c0f3108e04ca49dc94f12754c363fb87f50c6a18dc38a53098dc60b14983c2ef0541224e44982b0a5f303d407252f7881a0fda977c7f70fea1b8c1628716a5d34be41fb521b8cae2f8264ec64b033d2f0e3298bc29937109c2014c6f87f2311e97c818c98871fe43fb81d70cd5209640688248d571e541a986aa987f4b8c1fc4c37921218c2614c631243610da612c3f5178b4be40c5402b80561fcc4f48002908f211c4ae8832976f2024495402b80121fdc3f98c9d0fea327c3fc8c9b259218ec3218bb718521bd473086510ca631bc0158bc4976f0f741eb800705a92c963fc87f70cd600cc33448c58eb6107c4a3871f925a231238cc71f0c661c62565c63b0cd12746007800290eb0024001480b8156146a403c80d10e9151604c881f100e20d407840c58fe61fdc62387f518922744313862125de0314322863b0c86398437986f5187e309491c851a818b1fcc3fb8c470ff21fd431386210d264bdc06285450a92153461f8c3715960fec07a8512818b4bdc3fc87f50d261fcc3fb8c4718921fa431386210c324c1c055880b0de21bcc37a8c3f184a144406280cb08b62b2c592817b0b7e0dac5db8805108e256c09787a901fe16846218579188b15ec7224bb78fe61fdc623830f02f64ba2405d2ef0fe61fdc62387f9188a1fd462487e910162edc592480ba60e02ac97787f30fee311c3f493090eb625044a488051016256c41b930d15964c460bd80f2a61f0a0425786cca61b1fd43f98c490fd2030405f8c3f184a16dc985c3650f554c261878309159602fc6125307a5ee1fe43fa86930d2a1fcc31083e307ae4c1c9848b2500c20542984d2ef0fe61fdc62387f9188a)) (q (ReplayFast.packedGroup 6 0x28061a685a293b7305c72a87730c4218642cf8e4918ae2f642ba8d251402094431c829d036d1aae3fa87f313b618cc657801d0d56390a657c7f713b618cc3f9801d195e38c460b8e3513b6068c315862707c20f7471d87bd106e19140f3842d1785398e33986791c9135b660b8bc893b7276c622c7f70fe6398a4edc9db14eb0fac97a49db834618ac3138d6d07ce10b41f48c170c4218641f083cf1916167c4ed834d024229d410049db8c4218641f4859f0fe6276c71a8e3b1c861ef46228a0893b7188430c83e90b3e18ac24886270a6e49ec62289db13de10245004d6d8c72305c3fb87f30c42186464586e31ada484431386190a6e068c60b83e1079e080413581650232038c05e8002a42318e460b87f70fe6188430c8c8b069a1b8c6b6c5a3003a38d471d8e311c8635b47168e370f7a1d3c2bc8cd29cc71ba4657c2f30e8d305e8f287f30ff21af412c8c1700324d5a645c7f50fe61bb49084c3b9bd637e420b8de48e47009c07040c58fee1fcc391921501891c8e3918729187531d63fb87f5191e1ddc6454c738e9e1cba479c8dd125a23ca5ddc7f9177631d432b865318e531d63fc87f7195e195463a4ca98b321112653c7f50fe6165c3c9493f924224fa4a9c92112a531463fc87f70fea1fcc6288ca3195232946538bc70ca61de47324c39987232a25ebcbd71cd1372e60893591cd52ea63fb8ba897771fe43fb8bba9ae32f4c7034ca19c8635c47394c0b9b96376a5d8ce311cc614947294bafa5c2328471a4ba9975e302c5d8865117514d663fa87f30c4218646548ca718ba1de42d1834d18a1372e6de85251b952f4e6fa85251bd52efe3fb8bd3177d4d5e00d8dbca5c311e423d8e2aa4230d3c3ca4d718a4a39725ecc6190c5601b424c8e6b1c6a39245eb847518b92f5e71a85251ca92f4e3fb8bd717a62f62650c4751c91321633a9210977f2f5c6428653177d322631892e110b5321e1538716988b321c6228d74990f15e42ba8d708e4f1fdc3f987bd0e4e334a640c565099d30ae3fc87f3185531763fa87f3194e32a43bb8ca098b71fd43f98c8919021ddc6434c578fea1fcc62b932b18ba1ddc62d53558aee32829a9c6730f7a15e48f953518ce61ef48f948af915e253441d534f8f7a1e1a9a6c57b241532fe33c857b0875315e3fa87f3197e315a8f9c78723e6254205ec00507c618841eb80bca68315e49a14baf8ff21fdc5d74c118ff21fcc9a08c10a69708240fa4c3998721c946524bd78ff22f5a641c2ef01d12f8e11891f697af2f5c5e98c8297871fdc3f980cd17862f8c32a8c90a6931e1c93184ce9817194c32a8c0a983f00746e64baf983e2ebc32b8c0897b7059407449578fee1fcc0668cc90ca62f6a0a8c165024102f605e8150910322043c3889f12ad4d1e2929343a466133a8efc67b23ed306600e8e30982f48846864c15979238d25e5c67d0fea1fcc60c8c170ef21ddc8ef4bc9803a37425ddcbc9179619445dd4be38fee1fcc5e18be298271ef43584c078ff21fdc60a8c130ca2301a9a0cca90d4a328a99fc165011d4ce61018694923b253c48e532f88d610ea5ecc65117b132fe65f877919814cb619291f69227244c318532b8f021df40af51f9a3f236aa965d2cb0d294c7633e8c28a61719f49854ba7837a2e9a93dc01d1bc12fae33e927a97d32fac3518be8a617111c6144a69882e0fd2353c6ad0d4e033252dca5b14d201f452352db839637426cdc07300ea2daa6a6c57b0cf22ed2615cc0718ee1a9463947118c42189c28d83dd07ae0b543fb8d4d1c8e393c7098d9b1c9a0abc278874f185503ce0bc80af061603ca381c7030e2218e295ec0c906f632da13fc7f104fe19543665267851a02a2357c6750d5e10dc491cbdf124548be2f587e6a45b17c429b4d5985d60a941cd80e09aa30014003814a99af12e42e1862e8d971fc43654cd5898202a2665c7130b961ee265dc7f5063a1c243b64cb78302054264fc3e5056a08ba64dc6e909b5324e1b587a898934c744ac4c31801618fc64d4bc58c8a100a5a8c645080d2c962a885ef096618ba4a1c17906ba0414097482180264af2099c17d008616f4099475382f20d9c0208132861b1fb42db86f90f550c0e37083eb0a0e1362077c30f0a9a184441080ee82bf0f5c1ee86210c4e0f8c3f987f51422057c1868cb70a360c0c3a98cbb02a22d440598c3110ea0b523a9c30d02be1fd43f98a111ab2000c0048752918b397c11c8dcc8eab109c334430d8eaa109c3aa863f06191d563fa87f30fee336450880cd0eaa19443298c9325da2f923aac7f50fe6284446292290ea923163fa87f3142248b2461c251040123065e283f6909f08bc23486988eab057c7308d9f0fea1fcc1ee83d70ea920de323922e90471fe43fb863b0cd51fa605785b926251d566a982d5055e30c23a9c15f0fea1fcc3fb8cd90c4e18841ee83d705aa146c61886f7197515264978545920a208a20fc281095e02520afc15f0c9e190c37887f50fe61fdc66c87f90fd2107c2a48ae1061e15343ad8943128a24a42a2864f019a1fd43f987e9261e29da2a4c15f0c862c922a2c0310cd50c363fb830c883f1fdc0af8643061b1fe4334415f87ae32dc31083e302be0544181c7f50fe628448fd415f82be1fcc3fa87f719b203343158627060619442168c9286071fd43f987f719b2) (q (ReplayFast.packedGroup 6 0x1fac3e447578fde1d5a3d2c7ed0f4902660be8098812b05f404a46c78fe21b1a366c7f10d9903b60bd80ec81e305ec07847a78fda1e9a3d5c7ed0f551e8e3f687a28f531fb43d446c98fe21b22447c8ad111d222e456888a909b22b4426489f920a231a42bc90510ad211644f8844905f227c4174819913e2062421c8f9108520b647c882c902f23e440b48dd925a237246bc92d11ad221e496888691db25144764897928a225a47bc95d11ed23564ae88d4803f25a400f48f592d223d2488c921126921064908840905724844154813927a204a483c94f122d24064a6893291ff253448a4631922218c2308c9070c2123f6480861091f723fc30848a991fa1842453c8fb0c210f1645483c4901f229c1e2401f901e007a255c3e7176505760bb815c82c305dc0b0409782fa025a0b1c17702c509fe255827e994b06046a84ca380b64af2650c7f3245d326e3fa8cca98ef06149334c59830a3352628c3eb1935101600b8404978b0f9c5e2430d86ca0c325a8c3e716a1107e0be841e928716cc4a14c398fe24c3a618c3e72629305e1f392b2982312e495a4c0b87ce4a2a5d7c01324c905360c0814c88070f9c20140a9830a02a20a5c181029505260c08148829f06040a7444187d2110236dc7f90db510061f38400880f0f9c20344d787d6135a26ac3eb09a9134e1f584d2959719f421c43ff87ce0ffa26cc3eb09b1136e1f584da887f0fa421f444387d2110a3b8c7f70ee11f9e3f987e68edf1fdc3b7476d8fee1db23b5c7f70ed505ce0bf81728fcb1fcc3f247e38fe61f8a3f0c7f30fc11f7e3f987de8f731fd43dc4a0f87ce30c2500c0bd1bd522960e283c5114a21c64a2887091570f1430892a51155228645083c493b70f1445688aa92af0594044490d8136019a484c56502a121ee36286bc90b718c44868909127a253443d885b12a307cc0d3818a923f026c043488d8a4a21a62ba843b24ee133a24dc63123d2247a24ac23f047a4392136c49b0c2e1252133c267079609b241bc6eb1b590f8e3398c12817b02f41f1882387d61bbc6d6472792d222321f1cc8b188a02f4222883707c636f460b8e431c6a38ec3de86270c3214dc71686730fe618ac31084911c56167c2ba8cc1195a1c9c3538823037221a2411c82301790f8e62283e2925714749a148b7895e1844480892d12564c3a355c1d703690f8e05e83e3088b18ec62143e38d56305c1e783e104d6186431584990c420f8c1f48445140208021f1c6ab182e0f3c1f0826b0c3218ac24c86270a6e0f8c7358ca1199230421f1c3e31ad91aae355883787d202f43fc87f710464bb456546ab97b2188430c859f182e35b41f18c0b0d530d340a843e38c3218ac60b8491003a276a0afce4f0a4a391205ecc8b017a1aac6de933b017a1aa468c86190c56305c24c8e351c8619cc0af83eb1c62189c71d87bd106e365c1f18baf0882111422d8565085a2f0c31881b9121a242449e894d12a2216c3c3818b064a080c0ff43e39c621fdc3f9862b0c4e32c463b874f07c610b2354c6ab017a36f412881b3037207f41018c171c6a390c33988371b2e1a86644818a87c72e8c71b40cd8d521a84066415f817a38b460b8e350d5636f4315861919164cec7218e3b0ce61ef40af8631122223e445b83e3093234644ab83e90882111c22d8e1107f2139c5078d4892af390c71687f30c421864715859f175e15d465643e3817a1aac5ec8dbc817b311405e40c58dbe256a05ec95707d202f43558c1707c618ac30c83cf1916378465e86ab017a322c6f08c171cd618ac30c8bd9093234c423d80c4978f006c69840c58c4e186429b87f90fee39cc7328ca1018a32946088ca30ca606bc5e34c0b8c5618642488e5125ae331a4abc6ab017a255c62c80bd191639cc60586ab12ae18ac60b86190922189c29b8c39199232846e58cc7018a06bc1a68c50998f186431085a10c4e14dc7288e5d19424d546c04c398c4e186429b862b182e1244128926f1ca2328496b8dca981702f460b8c8b1cd5255e6458de092ab159490540c5818a1fdc3f98c38817b255c4aa8c0b017a0fac60b83e30c5618641e78cbd97b21264654817305de000c39181b498ef1fdc3f980cd1962194463b4c0b8d5618ac31383e107ba37346ed87bd106e079c5e19249085925564ab80bd07d61aac60b862b0c3212446638cbd199225545e6c01b1a4525566058bcc91a31e1c4aa88d0979b1fdc3f98bcd019931663778c589a3b087c0ff4cc9975e11cc68e4cc78fee1fcc31586271b9a376c6e187bd08e60334658874f0ca2374c63b8ba30859255e60b86ab1ba2255c5ecc2ef17b1316662c8cae997b094404581b30046000a62cc3eb07c618641e7834d05de2f640da8173268a0382605c7bd18152f3665886530ca22f349768c769817006c69749db8c4218643b9859f0c4e14dc6058dc308e631724abc01b1a4902f631386190a6e276c4ab80bd07d20bbc62c4caf85de0a9262cc0e5268a06d25ecc251036d02f631386190a6e1dcc1f186210b3e0bbc0db80e901ca0944961834d023e0a9405e92a692af189c30c85370d560f841ee8dcd1bb6302c3de8bd912ae1d3c0f392131ba5276e31386190a6e1aac60b8dd11cbe39a45eb8bd90e9e399c371864313b6315e1f4863897b31dcc3fb87f50fe6188430c8cc719921de43bb8c59197a) (ReplayFast.packedGroup 6 0x213a482c0bd283a1fe43fa83e107ae49245e18bc1120a191c606822f0d32111c3528e5f1b4636d45f4c1bd037206cc6e846a587ae02f41f0822f0c4e18ac21687f90fe630244998bf717f208243528be917d92fe61f083dd07ae0f3c6cf8d8f082e365a5fbc3e107ba0f5c1e78cfd19f2105c67746a58d4e1fe43f98bf70d4a2fe26dac0bd1bfa386c71a8e5f1b4633fc1048c2b882e3092606c45f08812eee0d9894c920b2f0c4824ba997521a9c5dd4c098ff21fcc61586a718121a8c6064c19817a47c431891f524a607cc6f2893307e92f0e05e87f90fee1fd41f083d70c761a54349866b08be07841174bc1a83a11ac92480bd0ff21fd43f983e107ae506c5e081b9120a18cc32386431786307c1178699087a1e4c60c8cf91b2e36f45004c19983239946fc8cfd1b3e19cc3504c1987c20f741eb83cf1b6a39a460c8cee9cd330646f28dbd8cee1a8610486a09b6b0f841ee83d7079e30646c74c1f87d247ea60cc4170fee1fcc1fa88b11176241c208865d0a3a1d1460c874f182a380a60ccc151c0d2f0e3fb87f31c3638d472f8e67082e0fd445888bb120e104432e851d0e9e1d147344905a4922f04a0e80bd0ff21fd41f083d70d2a1a4c22f822f120a38d400e92da920b0f5c05e87f90fea1a541f0869308be08bca0e92491782080ca0d8bc3039630645008905255d306605e8c19082e00746da4c1987c20f741eb83cf003a36d46d58c158cee4b925e1c0bd0fea1fe4349845f249238c434a8bc107ae0f8411781cb183d2f06a0e81b3284230546de8c190c4e18ac21687f917522f0c4a686a5178150860d9941d182a36f460c86270c5610b40d38ba89b7b02f40d9941b07c20f741eb83cf1b6a36ac6e68dbd0cee507e20b92e4a833026ca0c541d8ff21fcc35e541b817a1fe43fa84470d320f841eb83e90d26191ca0b5419800a00e2a0bd1fb045d505635c87e6a8270c5c3b75411850e503e8fd80a8a81b052c0a7837701a9502e2e6940986e2053aa03c5c10b49501637682c10545500e00b8402a803099c134828503694ffe1d281729a2b344c68a862ea7fb1bac2cd84d88cb71d3c32d53fb801206829fcc473086d4fde40c88d2a7eb4c0495853f389ba159426c53f18a3a137426b53ef8b364e329f6c01d1d754fae00e8f42a7d3006c87a4cc187d633029f3c3eb00054f961ba828307c91bf63ce86fc9aeb00748d74d739aea35cc1f253e38e9e19729f0c56515954f7e36f87130f314f760f0864127b700240ce53d989ca1c0237ec74f0df94f5e29b80e2a7ab13947da52d78dda0aec96b53d3803a46b29e8d2a30eb5247e0b2891ea79f0d440a853cd81ea03529e5c20303e94f2623a8436a78f007482553c584060b040d053c3839a06ca9e0d2950f994efe16182a0a77b0f9c91453bb858e067a9dcc2c919394ede091804ea76b111c2035373a6e6234a492c80312494db6213936ca767111c21c53b180363c3a9d7c7990f2a0e8c65053ad800a00ea9d5c3170ed94ea600d90b2a74f0b5c39653a5803a42829d1c01d21654e862b284d909ba0fe29cfc01b1e154e7628084d8a73700748bf539983ca1db29cbc01d22f51c7e38f88fca72b002c2035393801610022c7c5850b1e18ba9c8c09d01154e3e28184d6a71b1bac26d538b83aa0b940da5389827604629c3c47318514e1640b804ea70710ec9c0d27709994dfe12f81d70365074612581d103654df608d8181027a18ba9bdc4e909954de636f8c2ea4cf15dc93353778aee48d29bac81911714dce40181f2a6e30c3c455536f847a07ca9b6c00b18154dae2238a0ea6d311cc208536790ae0f129b2c6ed26bd4d8e00c8f1091bb237447e5361888e1374203535f87ce18fc31c535d81ea4d6e003803aa6b300748244d518e5e1cac3f5838f1aa21f329abc4dd09914d569708404a68b0b5c994c1b903694c563a786fea61f060c0bf80e299ab33543185305839606d2977c165010d4b8626e84caa5af0cec15152c58396067295ac34125691ec636f879b0f321f5c3d883e4a587193466452bd846247aa95ac34b07c949a62579268a5671e2431c52a58ba60dfc65b52a1864a07d24a0c94126021e9a945c1cb03314a160e581b2a4f70b14692526da3e247d40f98231186e48740d981b90315499e21d927717a549960fa8be1831e0c945f0525f91ce218a92dc25f036548be0db81b5046206e49095215846206da909c7ff03e5484636f87af0f3147a62738cc6a3bb0bbc0db4caf8dda32ba6f5c2ef25b1376e0c581f30372374e11881b2941b0f9c36f8a0c9b971d3c485893b0e5d35c627284ca9adb03d40684d51920625ba6a4c2d70e5d34e619281f69a5f193400b84069a4b1bb41a882a299ab239c2654ccba4662f4a664c0170341331e92084ca99831b7c92f4cbd826a047a658c7bb0e5532b61539246993f1bb41514c9388d630ee2bb843a97c30a9c1514bd38aee133a5d9c6c9176e23f24b4c375193d25760bc92a081df05ec077494f82f22f824a6c0bd23b925163f69304927b02ac92d47e98a8e1fa249ac17924d924ce05e8c3a925b02f46b84921817a2f4a079c54701e5245e3f68c92922b1fbc9774905817a4ca247cc7f72589231e18c8d38915b1fdc942475b8fde1d6a3acc7ef0eb104c60bc8130825f05e409747cb8fd61f2a3e6c7eb0f991f1e3f587c68f93)))) (q (q (ReplayFast.packedGroup 6 0x188430c874f191e32443ba877918ea244c2cf88030dde07dc3fb89df017a03341f083dd07ae0f3c6f2893d1a7a488473440cd8fee1fd43f9862b0c4e492460a80bd178610b470880cd0ee62fdc6c8867b1bf2381c3a78c8f0eea3242066ce1119e2189c3159249178610b460a86f10c42186446280cd1cca329c2888537176233bc63c40cda49230545e18cf11c2223145e68bf7019a02f43a88ca71c2e12345e347c792da1b223a8c8c517ee384401580bd1a2a068c313862b24922f0c2168c150de21fe43fb87f30c421864288853717a231e463f8c7d18f6177c3a787510d3e194c3e38bbd12d606bc44b8c35071e0b725e8ce11249230545e18cf1118a2f345fb80cd017a13946fa86771caa123400d8d20979b189c315842d0de21fdc3108e431c6238ec653874f0a22306471648c59c2200ac05e8d1519e22f0c60a86f124921fe43fb87f30c4e188430c88c5194e144429b8bcd1c6238b471d84e50e9e32d465c8cb30caa1ca45e88c3d039647625e6d249182a2f0c6788e1117ee0334499867717ae123420b8bcc819b189c315842d121e0334499867717af397c20b8e34819b243c05e86f10c4e188430c8e17194e144429b80cd1caa2f5c5fc40cd8c32189c29b8677019a24b46384e179c1219dc7354e11805602f499d8d149b2324cc33d88c49a2b1fe43f983e1079e0994131848d0d7530662728c7c97f3139463c4bf7a4922f0c01582310ff21fd45fb86470d261a54223820318312fde6789249178600ac11887f90fea345434c844708be364461b920307ea2fdc5fc82091831364649992e49a2b02f41f483e107ae505a678d249017a00ac11887f90fea0f841eb8de51c2e33c434c8203045e30348f580bd1bca384431586270c42186433b8e1b091a006c68a4cf19c2e388431992491b222f0c05e8de5005608c43fa87f3088e117c6788209284a388c3c9843d2842243c33b8e1aa84b02f46f2867b1831388605e87f90fea0f841eb86930d2a117c1174e17a4922f0c70c80bd1bca3844313862b085a0fa401582310ff21fd43f9861907c20f3c32392210d261a542238203183219dc33d8e1b1c461aec2468ca70dca098c70b85371c4214940e58bbea8471d3c3954ca78dd6329aa10d249005608c43fa87f31226200ca1086330f2a0c940fb8c8b1bc950863fc87f507c20f5c349869508be322c117541d8ce618c2a0dc67b03e5399e0dc82030315220644081f690fb254c43e4c15982a34b63718d2c9c6f0fa496f4d2d8c86315a60ac7f90fe602f47018c151cce1aec2468d2d003638da70fc44707e9216601587f90fea1fcc34c869303f218cc3ca47fd80561fe43fa87f30f26216431987fc982b492470f8bc31c6e398420b8677005608c43fc87f523e230548fa920ea7972fb434c4d399a721e529a1c4e519a94b6e27284c8a597087c0fe52af810200f2936c44d18511a9e3fc87f523ea233421d8acb0d4e483a910c6470c711ffe3ff81f4a41f48340f94e69a5d6213a731d3011151392661c8549083d384e08c8051010d374626e8dc3a5c60fda6decd190e6136d6907887e9b47111c26e8d2e9b2f15d42674d8f8aea4d0a6aac63117be244c40187f90fea30a421d844726564f2c34c4d238e5a346649f921e9a1b19d47318e5099ff0d4c1004cf997fa1de460d4cef9ca613947304c0f869a0802604c6751851301e02f800297934c9c07849058e9e19f4222c90b120e1972015c02b283a38d42228bc8805700ac31d87f90fee19a44828c07084e1fdc3fc863b0cd602f40f0884e980f2414315941d0c3212449009221005618ec222862b283a186448284912402301c33a80bd07c20f741eb83cf1b56343411e894c888b11140154c07920a00ac715863b003a310c6e14bed840607ca5f4c23923d52f06104926c92db2edc4b6402b80562eee1f38d8a9753235422a494d8ff21fd4965402b8c56507430c89050922189c2168bc1181200ac352ce471c56105c709402b9782189c315842d283a18644828491181224cc33b87f90fea00ac223869904061a94239894d1c3211345fb920117d247aa4a6c6270c5610b4a0e8619120a12445e08c09017a2ea4603894d17762fa2352c6270c5610b4a0e8619120a12445e08c091c6238445f68c07089a11e45fb92011a3100ae313862b085a507430c890509222f0460489330cee1fe43fa87f300562314352920117d247b40fb81f3064a080c3ca86330d292fa6313862b085a507430c890509222f0460489330c4208f45f68d15082e348a352cbc10c56507430c890509221fe43fa862108d21a945e5c6470d2523167218e23082e3992015c6270c5610b4a0e8619120a12445e08c0912661fe43108be9118a2fb45e584791a324804234802b0d46303a5f6c6270c5610b4a0e8619120a12445e08e311752302449980bd047a253468c8bbb83962fb2462c6270c5610b4a0e8619120a12445e08c09126602f42398417179623145dd823d0396348c5f6d201109d2fa6313862b085a30244998677270e38425e0c905017a50746fe8e1b1c9238d472f841717d2368c5e087f90fea111c2268699045633fa5f4d41d1c3638d420b80bd1bfa2414724867d030e213c5f68be919121fe43fa933903152fb633e86350c86399c97183f709e24bac6aa4bc18cfa4b92427c7f90fea18ac31083e107ae) (ReplayFast.packedGroup 6 0x48d24a6c94d173d30160818b349807300c602877717f930661fc8937a4a624da60ac701099a2fe6473893697ef497c2664bed988e0fda5ebc09b00c52f462749234979b17941ca92c097970e543e64bc789e231ba5e1c6eb0c712c2e59d8b930202313a499c93316152d5e5728b61020a2d5a5dfc09b006d2ef61a981fe9763241c49d865d268a1cba4a3cbb7128d2e8e47384cc94030cc40fb494d98c604045a5493382062d6a496c2ef01c12436002890c921f2f7c43148599912063242ac5770999213e27283f6819b346406647f9826a01aa3fbc4e7187d1fd631a80028fe7003409a80d68eeb1ef49a447558b32110a3a8d20307f11cae3bb8b8a8e23149466a462ba65a32ba310c217001e06721f8c7210f950f860e580dd03690f5e00a8402879f00240e5803a83e30024962415f800a4f9a066c7bd0e5502f64808c36805702f406683cf0fea1fcc3888e51125a0c9406683cf0e2239443fc87f507e218cc31b86eb0d261a540af8203079e03347228def03e2104c01582310c5618841f083d703de1d4443f8469045e239c9aa415f988a0f3c066815e87e30fc4352c3e724950fc61e780cd07e21a940f84711819a0f3c6f7867b005608c43fc87f523e247d49e580cd079e37bc33d87f90fea18ac31087110ea211a432286948ea303341f883cf03e211943524711840603341e78def257a00aa30cd1db086d0f764048854879f02f41e786350ee90f3e0158231079e280433e894c879f0f3c05e83dd121e0fc40f88413019a1864986840908e6105c70d875108ca002c01583e1017a0f7448781f108261fe43fa83d70d2a08bc0e5884f007603745df4619977a0f3c1ee890f017a0fc40f8841312661d442238c091bf90f76066862b0c32124498b8492879f02f401582310ff21fd41f083dd07ae0f3c132890f25921a5423584470406189c8fc43f183e2104c99141f18ff21fdc1f886450eaa07c2353c2af031907c606681f11c8e02f46fc867d07e21a9c5d18e530c8a00ac11887f90fea4c943498a0d0406111c73281f30aea21fc5ef8aca8d4f07c473080cd03e2391c1f883e7017a1c446fc86a710be000c00b8011002a367c67e8d530ffb082496646a78cfa00ac11887f90fea47d446681f3241a10da1f8c1f107e21a9c6fc80cd1c8e2ef4388c0cd08d6243c98646a78ff21fdc3fa863b0cd606e462181e125921a5422382030d4e30946c246a798864bea1f8c0cd0ff21fd4315862107e218ec34a86930d47087c23443f183e2386435183f524060fc461b46a3819a391c3fc87f5088e113434c821f19f90fc60668e470cea19e472f8e6523ca1ff49678dcc83e3311406687f50fe6188430c86a3098a07c41f886df10b10fc605e87110d4607c45d883f10cea37f4487802b0d4e0334315861909251a9e1f083dd07ae0f3c12f91f887e3380c3fc87f507c20f5c35386950d26111c1f883e708ca48a411743f19c06379427292e307e11a9e3228de509ca370a313c67d0c4d07c6353890f08d607c4388802b177a38248f282591bc200646984bbd805608c43fc87f50cfa244c6148803241d25b617781b48d4f07c435380bd1c111a9e0f886a30e2200ac1f083cf03d209a40668e6b1a1a188426286190b3e08c448991f110061a9c0fb8577064a05446c046a383e225b472e86a31cde24f6370893c8d4707c44b68e730e2200ac11887f90fea1d3c05e8e090cfa47c448591f5120e24ec0f9865d0cb2080c0dc8699088e30a4235890f1cd6213c35193a692db1c444b68bb1017a37d25d8c02b04621fd43f9867d129a47c431991f51a7125b664586eb07d618e43bac64523f61dd249ec3eb12b51c46066893d03e23944327896d1c8a0fac37592210c72190c38889df87d64b7a4b6c0cd0fea1fcc3108619098a1bb442cc7950f260d442d047fd819a18ac310861910b21ff423485a106a6347249ec0cd03e22314728492d8dda1e52462c3e70c8a493a0f8c8c503e219ec322802b04622532313d373086d07c60f886270c56193c21648c5817a2312490ccd10ef23182462c1f10c9e03346f78e07118a380c49689211bf9126e24d83e292431dcc31586270c4218642168a0109222e8c239859f0a6e248462e492d8c864b2422387f30ff21aec23580cd1bde19e461448c5819a37bc33c802b0ff21fcc3158619118a1ef46fe86bb125a097c249492d87c20f741eb83cf23f123163a783e107ba0f5c1e7921f121624fc483872d0cba0b5c0dc81b5035236aa427c3e1079e06d41324775819a1fe43fa862b0c4211a45e5884e8ea319143fc87f507c20f5c34c9403178a004411741f1817a1d4432283e7019a1dcc3fb87f30c42186446281f11c0e1d3c6488c7525ea167a0f8c751118a1914066802b04621fe43fb87f50fe619ec3ba89131c9e200c3a78c8f19221de499c81f0918b03343b986270c42186446287751c9a2e8c2cf853702be316a3bac67b0c62244c5ef88030ee9057e0af8e2a918b02f43b986270c4218647018ba30b3e14dc4968c5a8ea3033405e8751118a37bc6f28e030cf2190c3fb87f50dc6374438a48c58cf6033401582310c62244c5ef88030eea39345f693248eeb19ec01582310ff21fd40f981f704064cac9d986988ea302f406687f90fe61d447278e070cf2355423586bb24491d460668773005608c43fb87f50fe6)) (q (ReplayFast.packedGroup 6 0xf3439d876f292a4eaaa67c61b079a53363f387e529971b943cc54c98f4e2e7aa63c4ad298b4c44a61c12501314cd613e93348e870a943a18c50a9831c3c5a154bf8cc200f2a5ec17f0302041c082877d15f952ee0c2817f14860a045c254b982fe06045c38103166530160bf8181180952de0c2817f148612bc2518b850d662df2541c17f0302060c541810315352d2e20f812526212d260c281750302060c5978b4b169228e45458b4706520cbc3f6830f296b0a0425789db12621b225cecb4902022e72a59c1010b7e2e7aa58c17f0302060c5538101151552be04b8809101d52b618094aba6ce058aa54c17f03021e043bc894ca94f05fc0c08777180b30145c454a58dd6165c9398e6b0f35528e292937aa423170c9084fa19f2e3e8427390aa9aa7171c6a94f9789ca13a47cb54a186720a8aa4fc209031552760bc817d0091526e12881b2a933044ca4bc5c7029d52569bc87e2a75b4eb4054549380c24adaa48c31d0e1e1dc2a47c45b0885523612c8200a9170bec8f554898dba256aa43c37d290b0a0c11754838dca1e6aa40c443096249caa3fc6df0f5a1e62a3ec90710b951ee25a86daa8f30fac3709220a8ef139c1fb88b5246251b2a3ac34d03fd51ce2729314a8e319dc3184ca987d232a2a37c255048a0f9271ac2a306220a926e6c397034238d464e4c8b89621bac64586eb271a373426c546d89ce1332a35c4fb0a5a1352202c3e7080951a61049223031e519e4158860a4c713349318784a8cb34542f48442a8c7095404d83e501f600d2a30c7d10d75517e01e80370012079a91fc4e5247e4b6aa2ec51d01c5516e3398774a8b3139c92154578ce6487aa2ac6290c460ffc20180150a29514e0c2817f011151463ae8716a89f06140bf80869cdb2b2c33e8e6ca66b4c4441a9334a89b0eb41d79312a8970dac3d354498406063aa23c6e3054151160c28183037200f2a21c46b0111510605780ad17d950fe00e8cf4810712dc041543d86320c440da543b801e08ac0d0482185822082a1cc579099d50de0b28151286b0464a19c5c7196d50c601a803b098231daa17c0e901c2155429b86ef285b0a841b682a4a8570c44a14c647033d509e01d80350aa2130431753f98cea4fe2a12c291050a022aa10c2850512335a365c281095e1b2aa0bc3e90d6612d42485331861e15340789331012d50561f583e90bde124c3128536a7cb0f9c316862908594f2e30f842ca787154429b52ab87d24aaa9d9c3e70c2e185421653a78dde4ecc152839b02e614c49d353b38dde0e8406f8173274f17b426d53838af213329bec70f0cd14dce0db81b505420a941cc828506320afc1f253558452088c1f242218442089c1f25345899648fe91f83f6a677494c48d5339a60221ba995d1f90db6130c01c5325891a1102991c2f5036d4c5e41788b8a61b072c00486412786067c0f881b5073e0c4401546218c9a067a1e7c0090c4200d462c83ce832b06540d94621862a06d210bc21703fa07fc653862081070a1c04180a8a5f70e9c1ce8200a5eb0e7c1cb8200a59f0e9c73552c98bea0e8c3f14e538bce394a962c44d07e94aee10c86470d3548962f993fe8c43003c10b8621244a4aec0d052c18aea4e0a95fc57509994aee1b692baa57b07fc0fe839925770a141f252b78ba232da95ac009251707740ce524b899a49265fc9314a45300240ee819ea44b085c007862106320682907c5f302e5483642288d2a3f312fc36d51e58012072c8f251eb84be06da8f2c19d06ea067a8edc36d03414766004928a9ce71d1c3a585530ee139be2fa87e49cd717d4a0a4e69863e0382732c5e90bde136a730c41707ed38ee1288e3b1185397e29292669cbb165c9c64e5584020dbc0fe4e538aa231e2728c4790875393e18b94130ee21cdc4ad4e4d843a0cfc0ff4e478b8611a2722c21f1a3a01a40338371022a00340a64e43840238ee0d981fd072e38d61898e2a9c63080471581fc9c5b094c1004e2b85160dbc1f24e238af61e1a710c4f107ed386e2668e19905e23a2708c18503060024708492d82fe060c4964e1782fe06041a681189c23072c01a4e09830a05fc12880869c0f48fc2664e038302060c0684dfd8c5206143118183006a002c00385129bf31bbc26b4df58d2a1a5c1bc85cf8b9e1ee26f7c4b50d6e0a2436d4de589761b6a6f0c253036d374600386450a0a30c495484d709b210942f38c789b9b153c6cfc5ef0c5d36463e887449b0b165c2214d818dda0a826aac09b000a24340328d5386f6053269ec6bb01061af269cc31727561dc439b8dac9a631cf49d54d218aa61dba456c5330dce135a441c32111591d5e2df930124d6220c3d4813106620832184c3090dea1d5a13dc27b0d91345622d84408cbf197c31c4d0d800e001465b4cfd828233c600680ce908f211c988409390ae240c049816099df15843b84cd78c6a19aa65cc597196b1bac26c4cb384a64b2a653c1fd073207fa648c6cf191e0e9c35d4c8f8d9e1afa645c5c30b92136263fc6cf0d2d00ae01593e48f6300ac3d84c7d80564df22c7c02b0b1d31ee01592b498f300ac66b4b2580562c924b4c02b12d131d601592b698e300ac95d48c78056231a62ec02b257d18be015862e87cb00ac1f24c5b800a03e45df4c478a4a1042622c6db0512310e10a81fc987b11ac2204c3589ba) (q (ReplayFast.packedGroup 6 0x188c60087b9064d2146a4487e2864f05fc0c0811d1afe1f04097861b030a0f341938a610fc6214452c877d14b90c9e3e0812f02fe060408e8d7f0c360f6c0c283d507be0f3419387e310a2215c682808d091a225c6b786e729dd215e3748bff19ba18a41ed817f1b5a1dc442b877d00de2db242bc69d02fe05d40c0818316c62b0458985db00e616cc5fd86b317c921460bf8181023a215c44b8d05046e214244bc17f030204741ed818507aa0f7c1e6808d091a35bc2ba87431ae5215e0bf8183112d1f0e0388d04864f1a743e1817f030204746bd8cdd0c520f6c50383270ee20cb636786bc864f09d40bf8175030625bc19683270efa2b845d28cd90bb601c442b816092df09d40bf817503062e2c56b8c6d18d6176c038839102c21e8442bc30f26cd1f0e0bf8181023a35ec31483db0f761e042ec877718062e241c9807102c2215c4b787cf0e421db456a47c1825e05fc0c0811d1afe186c1ea8623079a1f9453089910f721f043e18c030f02281a3e1c7c31af1281e601877d18411f060bf8181023a35e43e08d7d0f7a30743e1c23d29c234123e0c17f030204746bd817f030204746bc86e90f82307411c82a505e235823e0c17f030204746bc87c1047a33e23e0c17f030204746bc87c10f8633740ba8183140e300c5c18ad318c609d411c87a1295a35841788c32940f05fc0c0811d1af21de460d823910a3214c6b0412f83d205fc0c0811d1afe0f5431183df079a214453089910f7231045048781140e35e413487bd00da04ba503c3d50c4621444c887b9188205fc0c0811d1afe298450487810ef2281c31483db14e633443b6877115b71ba46d64a738d3a0f54311885113221ee4620817f030204746bf8a6114121e040c1877915b60c9c1968cdd02ea0c3c53994b5199929ce0bf83d50c4621444c887b91882060408e8d7f14c228243c08779173e35ec35b86cf195635dc039874f025f04bc6be4a09864e0cb40bf8181023a35ec31483db02ea060c5048d7d0eda29cc3be879f0e562b74669874f0a9a0c3c6bb8bdd0d3a1b3c667828124d12f76118867b03d233740ba83df079a35e4134849b00da178c251932094e705fc0c0811d1afa18a430d83db07aa0f7c1e68cd90e9e29cc3778d73198a35a2539cd77142236b2504c17f030204743748a0910a628441ed83df1ac236b49108d7703ce29cc6af4a098dd205fc0c0811d07b60f7c3be8a09054a0bc46b08dad244235dc0f38d5f037a2f72620c17f030204746208d7e966b12349394ad582fe060408e8d7919ba05d40c18c63166a2b5463485b30e9e15346bb8bb30d9e319a620c23123bd21460f4861b07be0f343f1885110a6098a44bc73f0e82039a429c6e928f121460bf8181023a186c1e687e504be0b6ea748d60825f1c840f4817f030204746bf83d50c460f7c1e681830f7629844c887b9025e0cb43bc8adb173e17940b0885310ae225c4b787cf0d3a09940d182f118820c0416d412f82fe060408e8d7b0c52188c0c18b83165e2b4c63183950bca16fc3d0816110a249ac0978131015602bc020804318aa2fc462785150d1e4dc63748bd493231b8c4c84c9b85021b224c8cc010c864dc4600864302fe060408e8d7f07aa060ca7187790c7226444d18a0705460b1464d8d33015e27daa71c643141218e2a3cc2f105494dc64eb86389803190c0bf8181023a35fc371863917ff0f6c1ea83df079a0fa41f594e497cb2ffc600854d17670a042578bb294e706f45f24a718a9a4dc2537c7bd0e61298e22f844294c305fc0c0811d1afe06141ea862314de29843dc86e305460a9c1ea862302fe060408e8d7f030a29bc53087b914c619ec16192471abd29be0bf8181023a35fc0c283d50c46060c51c8a2714be29cc3bc8a710f721b8c1518c9b058a538c5374a63840605fc0c0811d1afe0f6c0c283d50c460f7c1e68a610f72298c6af820919c601a422f8d6f0aea35cc37082a319361362531c3d50c4605fc0c0811d1afe061453087b902fe060408e8a631ade1b8c53bc3e92441298e0bf8181023a0f6c1ea83df079a15d4a3c8d7294c329843be877714c52986530878114ed53860c2817f29c153be2ba8d72a9db18f43ae8668913b0e1c049889d066953ae2ba8bb4a9d300746b44c2b837a30aaa73c2370c4d2e8623c823d0c4d1cae395877d0ef22e82395c72b170553966b985751add537e118818502fe11aca6f54e3815e34caa6fc08d29bd53861188086a9bf01d468254dda6021ea2a6dcd17003a342aa62c839104a5312a6cc61b0c5a12424a4c9490eb5535e3088825012d2f2e2f28bca928325043ad4b4b82aa4cc220fc41f095e0a0445583c502524c9c988441f8502107a077c2810a9a0c3c1b580ef083f05640ab83c50a8a4c9c5a540ef86d616fc25782810a9a0c3c455861102aa209420f812501dd53564eb817f170606041ca838d0a7e534461954c7a64e15142a594c6a9a718a40bf830b060e2d545b9870f1105532631483db02fe25c44b287cb0e421db4378870729915256314861b07b60f3439c876f292a1db2a61c17f136e06041c1838916ee4cd6a68853e9ce30c2c13e83c5266a1514a6147c582fe060408089b729a214fc0c28a4d095e0d7431483db02ea32ec3b793ab29662e7c3cb864f0de239c43d3896112c62edc48187c50d955346314861b07b6) (ReplayFast.packedGroup 6 0x60c56980930c520f6c0ba877129aa23e43308bb918960c2ca6383c482b31bc40c28a5f10922fc413c80ef18be18a41ed8c4f02b20b6c3b888f90cc251145dc4159830a297c254884917e2010413c86f10256060c569817f1706024c31483db07aa188c37a86f30a9a0c3c6138c5502b202ac16a851b030e0fb494d41598b7e1fb449a815912b92126378812b030a297c0c18ad30c520f6c1ea836310a616fc1da83bb04fa0a045dc8c5f11f21a2416d8c4f0dea15340218c2703220b540559312876b0d8c42985bf030a297c0bf8b830c3618b40778c5f0d12313c2548043076a202446b809508a601b40388073085e2ff462986b7092d0ed60c28a5f06c6214c0778c5f0d12313c341812b03062b4c3148623109204cc05580af18aa29d428a40ef8b7e1fb4095818514be060c569817f1706275c049862907b605d40c080ef095e0b6c3b894d50c9e30e44978931176e15144ed892106022ee4097888329a2312c29f854b0bca23f21b1c3d50c461ee434689d7249d04ae04983b5076e0d9c0958363024e0dac5f88c2718c61a1c62f818514be12bc0c18ad30c52026499985450a8e15344978c5505b61b34327949094db1eac2548e62900b0a04257880494c306040c28a39165e024c13c8281161e1a1c4f34a5d8c360f3457f87e294b31a14a534a098952010c503c8a911aa114a477c17f0302024ca3f8891112e040c2d98a830de2060c383870901a62dfc5b78547015e0c1c477489781262244541947f0de205fc0c08183132e214429f88970e0e1c240698b2d163616b42a38307016223be6ad857909e623bc41c9310912f05fc0c08aed072a176c0c28a330c520f6c0c18c05294e16c43d1895912c2259c5db87cb0e421dbc3278c39112e2cc2448d47f0de2024c31483db030a05fc0c08183020a041c517899510a214fc3c085d90712224457e835f0f4a25644b08967176e1f2c390876f0c9e30e444b8af8912305fc0c1818114f21c1c38480d315ea2ba40588d5a856305fc0c0809328fe268c428853f15ee0e1ca5886f102ea0ca4a5487070e122d0c58e830701624ac444882b093cf05fc0c08b4702022e6a4a6caff1139248618580990256276a44ec62907b61dbc0c28183112f198ca5f48518c360f3442842db81260b6c6304853812605fc0c0894c83f708640fd42db82fe06045ce412f812605fc0c08c3316ea040c58f409382fe060408e809319c604bc42986e50f320b6ca3f889711390b6e0c2818100020b6a44ec6e524421b9431483db07aa188c64f82d5001a380c31c86450a21225e299938c90a705fc0c0811d0126338c68e8d63025e298c6b7867d28fe35ec6be896f07d61bac3cd87bb271a14746d68d771a32508a2b3cc3712021c0216dc0630d220192049c12f0c5a188c01f8897012611a41f386ed1241024e0bf8181023a225c6b782db025e51fc6bd83db07aa0f7c1e6818313ce281c31986eb0dca35cc6be809328aa159ca2e8413099623844298a0f1aed214e3a78bb08acf13742748c311a65024e1ed8629025e51fc0bf8181023a225c6b789e7140e1b943b683cd07aa0f7c3758d731af61dcc66e818502ea188c0c18d650a2211344298c4d192a29ac59c8b9115b20fe464b835d0bb6159c02083870a9a22cc1878093113a47d41e2867d04ea07ca4f3cd7b0c52188c1f383eb1aca1444226885313cd281e097879902fe060408e88971ade51fc6bd862907b606145038d7d0eda36b431c8d770c8a1a343a78d65089a2fd453680411679281e097879b02fe060408e88971ade51fc6bd87d11af218e433a86451aca11344298c3e912f225c22149918412491a4b7c6290c3605fc0c193d6912f0fa40bf8181023a04bca3f8d7b088e116c6b2885307f222d4918889712431e64345879a912f0f6c0bf83d507be0f340c186eb1ae65174265468b8d164aca42bc7990f2e1b94735485387b60f541ef83cd09ba139465a8d728f8319dc5f447438c761b3c6d6832d0f121a4a16dc17f0302047416d412f82fe060408e812f0f823582097c17f030204740978d630e861f0e11882008e8705fc0c0811d025e358c4618e2d02fe060408e8d051af21f0c0bf8181023a1d0c6be849b1afd1f0e235847924e635ba3e0c17f030204740c280191a0a510c0bf8181023a04bc6b18d7f0e8635f4a468d79040208c424dc67309351d0e0bf8181023a04bc6b187430f8209641298d05003235823e0c17f030204743e08d0502fe060408e812f1ac6230c16d47c1879a1d0c1ef806d10a609aa3a1c17f0302047409782011ac50c9e373853309b504be0bf8181023a186c1e6812f064e1f0c3a1885113211d0e0bf8181023a04bc19387c30f8235fc314861b07b60f5431183cd0f7235ec3a18d7d0fc61db41968d770e9e248466947c3830a05fc4db89c512fe021c3e147438f821c840bf8181023a35ec1ea86230f720c9c6bf812f0d3a337431483db07be215c3a18a610d7a09d43678d770ee2225c0f586e910a6488431c8d6103ce357c3418ba6912f05fc0ba818317062b4c6318c6518c20e542f287a10f9e0c3c94a474382fe060408e8d7b0c520f6c1ea862307be0f3437488530e8648846d686391ac235cc6af8d7703ce19140de8d650a2213945e7485782fe060408e83db07be1ba442992211b5a35846af8d7703ce06f45d6432787aa))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc57b8185147201cc5a080711632024c1ae853f041e02340998b2f0d3a1adc5e587c713cd0d760c0817f01de2bdc0c28a3906ba2d0423e807116321ae4a67447d81de0604429820f02fe17ec597835f0fda2bdc1c381831516268c0ba94ad1646534423bc2db061e52aa1aec18101de214c107817f0bf62cbc1af87ed02662bdc1c381831516061451c89a302ea01cca568b2329a20b6c18794ae811b214c0bf818101de2bdc0c28a39165e268c049861b079a1dcc19887790f3e04ac29f8b410fca1f8c03994891a52380412c808c841f06040778b2f10a60d7c3f6813302fe2bdc1c381831516061451c89a3012605d410787790a7e04ac5a080730bc652b45388b2329a20b6a095c7730c360f340bf81810126214c0778b2f0ef214fc3f187e50d3a268c31483db025652245a487710e6636b2107c18101de2cbc1af87ed026605fc57b838703062a2c4d180930c520f6c0ba87a912b2258c4b2896713b60c04187830716460b6c58e94d10a7e17943e589030e42151ca60876c826706040778b2f02fe2bdc1c381831516061451c89a3012618a40ba860d0c0a12a425784a31616279c5a086890d0a214c588812b0f5225944ed830b06020c3c5828b2305b6198c727412b8126186c0bf8181079a1dcc3bc81018a7e1acc3f240ef812605fc07794b1020204cc107812b075e0cbca6182db0a9a0d7442994b3122e107e4af883501e10d7604980ef29620404099820f0256530c16d854d02fe06041c4853f070a2dac1958185149a0d7430d81750c5a11f44f384af0a822d5c348868d1726010c2de841f125e151446c8903012a114c23b806d085e2e5435c8496883f06140bf8a4d095e26dc30d83cd19361a7420f4541895e010410688890a8a026223ec17f136e186c1e6867f0d6a107e3f2927d0fcd083e0c2817f012603bc0808a4d03021fc43f689e7173e1a143438b9300d2010c66d4133830a05fc04980ef0202293430d8181079a09e413a828116ae2dac4f3868702661ad4a664133830a05fc04980ef0202293414089e7030209e45ab86891726010c34394b310a61a0c4db835d29620f6c1ea87970e56245c68189630456212c099933d0c7202ac5b986e305a904ae0bf809301de04044db835d296205d40c083d50c4604ac2fe86030a82151c2a6854b17322e5c16d8b8d292a534c29f89db29921dcca5487070f7104ae0bf809301de04044db94b1030204ac180830f060e2ddc16d8b7329a214fc0ac8853296652a448b896312b2259c10785df17321cf444e87c513cd083e0c2817f012603bc0808a4d02ea240c25787cb13ce1c8444e41598c520f543118cbb0e12520c3dc412b830a05fc04980ef020229341ae94b102ea203c4ed92b1078a221c46b8bb712ca49ac99394c702b239c4095820f115604a4988420f812603bc080817f16aa2e340c28a4d06ba18b41ef85fb083e1b244f386650db6083c42987a90e561acc35a8d9b1729083e0c2817f012603bc0808a4d06ba52c40c086870d0a2d5c5c98041041e1d4ca208454883f01b40bf809301de040430d862d0d3a11f424c8b94825705d4077835d256205644ed8965101e2edc404818502fe024c0808a4d0c3606041e6812b012a17ec020804316ae2c2c348868910a6279c3d48c9b0ee61cac34e87e482b306140bf809301de0404526835d030212a42578b0b13ce1a14344885316ae01043ab40ef93ae03bc096c64315bd04ae40788ab101204b404a40ef83062b4c30482db0a9a1fbc0ac812b030a297c0bf8b83012605d40778c5f050212bc5a5841e81df05fc5c189d70126186c0c0862d07be0f340778395072214fc5fe86b50db60ed63f287e706c71b946d640ef83062b4c30482db0a9a1fbc0ac80ef0256061452f8175030218b41ef86f30c9e1b6c1b189db076a25945f880411a0201a434288530deb16fc3d5436383062b4c30482db0a9a1fbc077812b030a297c0bf8b83012605d40c0827904ea2fc45fe83630d121ad44298c4f0a7e16fc3d584a90bca398a379c7ef128a1d6c631894b0d0e276c13c8bf08c130564077812b030a297c0c180930c520f6c0ba94d50c12337c3b8864f100a317c47c94be8c13024ca6a815901de04ac0c28a5f03062b4c0bf8b8313ae05d40c0864328fe297429f87eb0c12317c140841f13b6180c2a3896518aa1eac3838c628c13190c4eb894c82b303bc095818514be060c569817f1706275c049817503020efc180830f060e04bc16d8c2729a214fc2f281590e121c3c4298c550b7e151c05787ab129e258c020804312062fc458584af0d12317a0acc18315a60c3c16d8301025e275c3148d3881df060c56989d70c521bc40778301061e04bc69c82da81df0f5431186f101de318c3dc818315a6275c3148159015602bc62a851b0a2a19145e14159830a297c4248bf104f204ac0c18ad3012605d40ac86090c0615343a982db109653541e24159830a297c4248bf1008209e40c18ad302b218149994159830a297c0c18ad310922fc4423875281df061452f884917e2010413c818315a616fc07782db0a9a0c3c0ac80ab289a24d20acc0ef05b61bcc62a86f5184e060c569830f02b2061452f884917e2010413c86f10256024c31483db07aa188c16a851b030e0fec1078c4b298e2222077c6f1030a297c4248bf104f203bc62f87ed0256) (ReplayFast.packedGroup 6 0x4be0c28181146605d430284a916521a243428b11180a276c4b287a881db039c049808d15060c3c2a68629030a05fc0c0862314862bb42d980ed0a7e07140aa84a9095e2dec5c286890d0a2d5c3cb83670082340c3f4931308ca202c5bf40ed82fe03b45a981851486039c04680930c360f3409784a9095e52dc5bd8b850fce1f9434294ca825f2a0c0bf8185148609f40c08aed0b6626b4187854d0fde05d41ea8623298a259449886110ae6175c48b8b7d180a1ee43c480f3170a36b407740f38ca630e2076c17f135a06145218093030218b41ef80ed297609e413a8b5716c61a245bd84a9038a04cc35a86da81db02340bf818115da16cc0c28a4301ce024c541830f0a9a1fbc0ba80ed0a7e17640798b79025e05540e284a9095e128c5bd8b8516fa1a243428def16ae30145b183670f520e4c9fa41c5812602340bf81810a7e05542ec8aed0b66039c541854d0fde05d41ea86231206258c48b8c050f721bb43cd415587aa188c3b987b9294d04be0bf8185148605d4327866502a903ce25680f281db02340bf818115da16cc4d681851486039c0498a83061e15343f7817501da04bc327813302ab22dc5c241338c360f3436783b4825f05fc0c08aed030a290c0ba862d07be04bc5c286db296e03ca097c175025712bc079d4c50c2103b60bf89ad0126023454180e70c360f342ff85d70baa2df45c080ed01de2e1407987e70fca536439f81330f3103ce0bf818115da0614521830f0a9a1a7464d94c5126103be31683df0d661b6a076c17f0baa2e042ff89ad0c360f3432780ed0d9a2e1436787e70e7e36b2076c64f02fe175c5be857303022bb42d989ad15060c3c2a6861b07aa188c1e6892712524c0495189170eb2301439087b90d1639ac3a187e681cf0234049862907b606140bf81750302060c07681030b6604145218a9b135a2e1c07380f311061dc447c8b790c9e03bc5c294bb0a961fc461c892f298e240c18085d9266a04ba079c0e7011a024c076810302fe04145c389ad0b66060431683df0de2190ca3f8a5d11de14fc60285d9294e0dac3d5895912ce03cc1d894bb0f9a198c34e86da81e71bc40768093011a0414081817f170e23bc602836b0b661eac4b08bb712b2259c0c0864328fe26b452e853f294e17640738185148618a41ed80f3075e1f2c390876f0c9e198c07786cd170903ce37880ed01260234082810302fe2e1c4778c0506d616cc3d5896512c60604321947f135a297429f87eb01ce05d44ed80f3071e04ba079c17f135a060c54d8185148618a4a638b790cce393a073c08d012603b4081817f020a2e1c4d68183153616cc0c08b5301ce1bc4321947f14ba23bc29f8c05294e0dac3d5895f106a03cc5bf870f16de02b46ad83031bf9039e049808d01da04140c1817f02062e1c4d6862907b61db43b88dad0e6e1cd407340ef895e12b45c2866116f103b604680930c520f6c0c281810256225c3b880ef038a2a0c51980ed02aa12bc2568b310cc22c9a0aac185030228cc580827d041e025a076c185030228cc580827d061605fc57683db0c521dc4327817507aa01b4039815516560ac459887f1187220144978931264e201c07681c70156061c15582d516350ac630d862d0d9e1262107c185030228cc580827d07b618a43b8864f0306151449786cd297e2cc20e2c3db0c52023444b87710c9e024c0c2817f0302060c0838ae3038a52fc57c41c582fe060c0c08093011a041c53c8185145e09f418584af187224bc4988545100e025c00c81c481df024c046812b07b618a444b87710c9e03bc441820f030a05fc0c08a3315da2cc414084af187224bc2a2806f012d083e1ed8629011a225c3b8864f012606140bf81810306041c5178a7915f22bbc14084af1872152c4978545113e025c00d841c825705fc0c094b9020e2bea077c08d0c520f6c0c080ef1666225c47c40ef811a024c31483db02fe06040838afb112223e2046c0930c520f6c0c2818101de268c5978a39011a09e413e8281161e2c144f3868302560b6c47c866315fe1dba095c0ef011a06041dd81831516153407880ef011a29844298181030a28e413c8b0f01262cbc14089e70d122cec2dd84a9076e0f0c0bf8af702ea20cc41a930111f61ea42f1812b1681055e0ab931f01e105662a6830f266d04ce3458442811b06040c280ef147205fc57b806f011a06040778b2f012605fc57b838703062a2c4d1817507aa188c099877306521ee43218a5d0a7e1fac2f282b108ed04ce0468133030203bc597817f15ee0e1c0c28a390c520f6c0ba80970a8a056418382db0eda083c65d947f163a33841ac83c4860f06040c280ef147204cc0c19331151505660c0818501de28e409980970a8a060c545815926620b6a0acc08d030203bc597817f15ee0e1c4d18175041e0c1c1e2835b06b22c3c58e868d02b21ccc31c4307830203bc59789a3012605fc3f887eb19c2279c29f87890cfe18e2107c183030203bc54589a306020c1c5918b1d29a20562046c133030203bc597809302fe2bdc1c381851472083c2fd808d06ba14fc23e80971036125c4b383f0892f083c046818101de2cbc429835f0fda05fc57b838703062a2c31483db02ea20742a29301078a1e9418786f10eda0b6a23ec17f030203bc57b81851472186c316806d00e62d0424c80ef0302)) (q (ReplayFast.packedGroup 6 0x11dea528200879f072c1e7441f8c9637321fdc0690f6104ae258812a87e31b849c743c5862650aa1e1c45b28c90eee12781b2876f390c0db43b5800a2efa1d8c5bf28950ebe37784da875b00343fc43919c7647aa1c7c6e524e10e263728d9087070d3409043618cfa10da1afc5bf122d039e32380e6811b0e74046435d86f6524a1adc55929210cae2fa9416861f191ca1d430b9c224c32183c32319dd0b762a98d3085b71bbc15242b18c9a500a155c6ef054509f62e68ca284eb159428e84da841f08649fd41c5896e02a20abc6cf0cd504ce177813302ab50f4150413385de0a84152812f86da0b52095c61f0c4a12cc20184010c921452083c33728dd040e2d486130b4d040612581b681e70bec0db40f18dd20bcc15040ef8b8a1ee2076c28304c5039e007822b03390266142839f035e098a049c0f105ba2254418408d8f2217ac3f240698c3605fc0c083cd0126023404c8105020e03bc29f810101da17ec2ff85d715e601a457e835f0f5225845db94cd030206140bf8a2f0d3a1acc64d8af880d305fc0c0809301de14fc0468099020e041408080ed0ae217fc2fd80e7030629e41878185145e26543f7817501e61e24345863915e21a345ab8069008a114c0ff88db19d60cac08140f387aa188c079410182fe06040828107132a0f543118773297a03ce42887b881db05fc0c0809301de14fc073808d013204140c1810714f215340c28a2f0fde186c0ba83cd02020eb41c28ae7025e03b457e87a912c6240c25784a315f22bcc35a88570fc903b607387ef0126023404c8105020e05fc0c1818114f2153408083ad01de14fc1c18aeb070a2b9c097813311160cac1d88185145e265430d8175079a03b447e8bb701e62bc40aa812b16ad0556022820c81e703b40bf81810d0a1a440798af8825f05fc0c0899507aa188c2d885af0b5a2bf45788af50d161c0c3dc40f3830206140bf8a2f07be0f3407986c915c61a740d781ff04c904060bf8181012603bc29f80e7011a02640828183020e29e42a68185145e26543f7861b079a0404498812f16ae0d6c13c81330c0a16c42d78afd15e21a1457c86c90d3a1a2c3f2413392ca05fc0ba81810c221ea40768afc825f06040c2817f145e05d40978611095212bc578868915f104be0bf8181025d04060738093011a0264082817f030606040838a79061e061451787ef02ea040c5ab8101025f16c42d78afd0d222bc2080c093030205fc0468099020e05d407387ef020a0614517818314f20c3c0818b5701de14fc2a689950c360f340808afd02571a1c3468af917661a7495987e482070d6c13c89da8203039c049808d013204140bf81830302041c53c830f0a9a061451787ef02ea0d7c3d489db12c60a0413c890315f22d5c254868915e103be0738093011a0264082817f030606040838a79061e15340c28a2f0fde05d43c085d9071203bc57e85b106be1ea44b189651206276c25484af04f22bc457c868916ad03be04c8389011a039c049810502fe060c0c0810714f20c3c0c28a2f0fde18a40ba862d01de16bc2d68af115ea1a143488af916ae0d6c402864f0ca22bbc1fd842c81df024c0468099020a041c07685d901ce05fc0c1818114f20c3c2a687ef02ea184441c817f030606040788a7881db06040c2817f145e12a42578af10d0a2be204cc08d02fe060404980990c8651fc0768103135a297429f85d9030a290c2d980e7150615343f7817501de28242bd857725e6396a077c08d012603b4081817f03020264321947f135a297429f85d9030a290c2d980e715060c3c2a687ef16f603bc3448b5706ce010498980ad16de1fa431c870516fd03be0bf8185148605d45c294bb025503b60bf818101260264321947f132e297429f808d15da176c0c28a330de2039c541830f0a9a1fbc0ba80ed01de2cc408083b704f22c243448687165229b46024101830205d45418185146605fc57685db01de2cc41ca8133095204bc52c8b2881df0a04257813281db05fc0c08aed01260264321947f132e297429f8395011a06145198a8301ce1fbc0ba85b10b5e16b40e28c0516522cb459886910e260a045848b1b06c2056204cc093011a03bc0768103030216bc59485ad165a061451980991662039c541806f030a060451984af05020c3c2a686290c46025c40f8545106a24bc9888c390156194428d83fb164d03be0c28181011a024c07681031466026459884af0502176c0738a83061e15343f78175026502660c28181011a024c07681031466176c0738a83061e15343f7861b02fe05d41e681c502022c0407786111206209441c896302ae2c2413c809916521a140aa8c0516221dcc3bb88ab0a7e0e443f286b51625055e0e2818115060c3c2a683db07aa1a1c60289151636064416a80ab262102660c28181146609e4022809882ab07140c086890d0a2c443d48c0481df023404980ed020606040808b01030a28cc0738a83061e1fbc0bf84a9094612b45948b2b164e1a243328b0901de09e429f839502aa04ba080c093011a040c0e28185030228cc2ed80e715060c3c2a687ef0c3605fc0ba83cd02ae12a42518b2916561a14602820f0ee61ddc080420f820606040c28a3302ea2a0c2ed81c502ae12a45948685180a1a24588841f0f5107160c085b10b5e30143428b2882af09f4099c15729ad) (q (ReplayFast.packedGroup 6 0x1d343374cf982f233e2680c4e7193533e60bd80b699df139c2ed42f780363be212dc2f704b606da675cead061e42221ddc3bb07c9338e29284ca99c3123466fc01b1e61337600c8f5c99b73dec33a8f6699b30a9c05d4cd38a4a516a668c48d17f915ce30e8572999f15e45d54ccd8dba1d7438a4cc5889a2ed265ac42b0cd132ae3748c56994707840734c9b986e335490192f6992f325c8d4867d22ad325e33d86792295325664a91bd0cee455a64ac67b0ce64542644c5790aee46a2636c52508e6499a635c579235131a600e8fe098cf1494a1c4c658cf248ca631d10b0ce64442630c7ad0d25317e8648673218531563de8782979f2f3c33c907298a7087419e81fe989f111c34d4c4d8be21f7a625c7bd08f93106919946c98730b0c1874c338d9e19b2613c67912252eb63d68bac984b159491d4c2189e24c5260ec0191e35306e1d487e6975b1c7438b867f1759301610f845f0d2d300e339934e972f19cc5cb4c01a51a48ea5c2c7ad170a51fa5fec4e7088249cc223856517f92ffe3d6871c97fb4904a364bfb9c32132a5fccbf922d219cc8b14bf98cf619dc8e74bf597e2456433c916897e319ec33e91c297d317143494be5a2be19cc8ad4bdd8ce619e47f34bcf8cea19cc82d4bcd889a08247364997854e265c38d4bcb845624325dfc679177315d45d547078af21c1a5d9c57722392ec62729382975b15642894921924206325d3c5f10fc92e962738540973f15e45cec33126a12e6e3ce87849733053c0694b97a43e24fc537481b9c22206a5cac253076d2e4636e8b909727058c406897097231d7438d4b8d899e159421f4b8b8eba1d125c4c57b08711ebe38d87170f5e144a40dd1e5250a072c0f881b5033e0a0c1cf881a970f50f40154b858f262e0e1ce87e69703006468f4b7d859e06825bbc71d0e2a0c746904b758826387a5b9c0191dd92dbe00c8efc96db18ec8a74b6b8c76468258ecb1d0c9619048db4b63891a4d8a5abc0191ea12d5611c921282b31fbc0ac46b9874e1ae47374b5385ca1cda5a5c37102912146231885096930abc27888da968f190c89148db889a236a5a1c4f124452d062788fc0967b08f48f04b3b8c86454a599c6430c7646da598c675165f11e49054b2d8b3a110a595c2af24452ca63219118964f026c03248a5860a2292591c39f04c52c7e94784cc8a830fe42a084cc963b42d431e90b8963713a42664b19862e1dc2589c44712192c46235808e961f30dc585d20314b12c2620b8b0589ce370a580c72704812bfe0bc817b01692bf6321863b22512bee20583f495f315dc318920b11ce2bde2078bd295eb096496548db91b6488a578c01d21012bbe40b886295db00747d64aeb803a4062574c01b1e292b9e00e90828e0b13c43824ae3a6ea013a570cc8925992b763e8879a95b30abc7d44ad784e6229256ac1bd293d2b4e2a8803a951708249174a83829229d61b88a7386f607fa538c03518b200ea536c01d210928e62738a3894c3006c7744a5f84a64a1252ec63b1d5129662728e60947313947e34a338c7640b2504c01d21fd279e2ce927293b7007484349a3888e507a4cbc74d0cb9259e00d801d1e41259604785ed0b451e46246948d04b249cc3c886c292c7007483e494f813600d24a6c2fb2609220e44184429297159491a4945854e063249ac0eb01711c1e2728706926300dc01a841303723092493c2fb0369240e15784e912052486a3380b8922f497c35349038172519c35348fd91ca1a9a47dc34f03fd23e62bb870691df184c30f849091b74c5c1fc48d989e230fa45bc5ed0111227614383e4912f3f749a88fe0912313942738fde9117080c486488984b24802441c44714d122062a7851290b3018c03385d10299214e10981fe90a3119c317484b8cfa30da424c447187d211e09a80d090730bcc07248358c660d0c152839f040120ce19b837503fd20c693984410bce170c2d14825863a1dc2301c6031ece19ec79b481f83020614031481ba87a0f92407c67b186d202e2a7851a901315dc304480783720632402c1bd10b11fe617992d88f970e7c0154143801a119c0a1806a8f8f19dc48947c5a43e482c918840f099d086e00681410436018a3e1c1150f111ec61d387468f570e5c1f245a98a9616a23d2c3970ea51e261b8814c8eef1e2c1b987b88eb349cca408d9e8eaf0b9473481b48ea70e640db47438c26185428d473f8c3e189428d473d8fa21e4a39bc1d303691cd6032837b00cd1cce0c18181019d1cae24985e90bde0eba384c22d044a0f92383ce0707ed1c1690e9203120206341fb86570dfd1bce994818c8d930bc415046b38662478a346c32505551a2e1a78d1c8cff17042e484428ccb19f421d4663801a0352330c52d09ad17f62fe8f108ca3165c6c28c8b24e518362098dc28a330d3415145178a32187428b4609a70210e22ffc5ff0e01181626e88ac8c0719e433e8f408bff244443045fd803a3c2a2fdc01d1e59178e20b8dc28bb715d433c92348bb306f420b8bec8b670c943e145b18c6a47ea2d6cbf90dfd16a677884f11ed9169e2358c0c8ae718542d14571888249cc22385652485152e27284e71de5151e91a8545987e15062b28447088514fe0de8f54895b05eca5640cd8ce603320acc17b02b1128e31d937c892f05dc5e6447d8cf62202107c647041d) (ReplayFast.packedGroup 6 0x5dc53c860f0c160f041de85d30d0e053c5548cff0d9a1ee449486f127a11e5e0bd817702fa28544c283c1077a0ee40c4820b110a21c40e387798cae228c54e433582f629d40bc817714f20dc40be8a1507820ef41dc8175007e026c051805518ba1eac54a831315320c3c1068a93110a06244388d070032070a184c77902fa29d40bb817b142a05d49fd817914f24bd410082871536182c30383bd077234740ff8e1d062e0c441898aab15260c243b98335155a4a0c4a0864f0cae194c54e8aa9004a1ad4995430982ee05ec54c8aab02fa2854041817914f2182c30383bd0f2e2ab4941891512be4a8c3ad83090ca61c8455486b50fc11e5e1bd85d324d61a443dc8d0d196e048422080d50bd63bca3bcc17d14ea05dc0bd8a1502ea4fec0bc8a7925ea2a6c307860b07820ef45578d1d03fe38741bd8219062e0c441898aab15322a4c3cb87790ba61a1c3dc8aa90de2194c36689470eb51de60bb817b06262a4c18b8aab0622182c30383bd07722ab494187791282369c0de82e51bb91e5e0bd817902ee29e41bd8a9b0c0e0ee41d98773066a2ab43cb8915292e256407f8d04866b05ec0bc817714f20dec30783c107720ecc2e98687029e2aa407f86530d9a226c19a4a75a7f603d453a544b851a50c614381fc9c3b08040ff828706f60f9253ac0d9062a05e40bb8e1d14ea50aca259430a483130c9204e2f881238baa25c5cd2896028c02a8c5d03fd512e0a58cb706e229ca53ad33d0b9a29d270ec0dd02fa05dc70e800b000a00a4010933d1492292c5228a832896353c26a9433022a29caa25c17d02ee292499e800b14ea171c8f2944094eb29d4686544182fa05dc2e885c7148e293470ac3ef098e385270ec1771c3a50ee4da80029c3b1fd4a1d93e71a9e4aa4017942a9aaf03740a585c709a9353e6ab8e151a9e13c472b4d579aae35042748e1c9aaf13942738d56a877190c0bc8177286229d4a20943b288632dc2e99445a54e1c72a1dc17902ee50c418a943b288a317468e54458426028c033544182ea0c5414b944328820bac42983e4a88705e40bb9430a8830524a198120842308440ec819ca8774c640bc817d02ee50ec001899500ae25d2a1dcd7f02f205dca1584bd08d21744a18c995000550ae0be8177282f25d4001540389ba001c16280d4a5db4bb401a53fb85de4f5a9fbc16528b94fd64c28002883f1b8c161841ea5db05ec0be92eca7af36a400e8de6a5db00dc4b992eca71f0dec1f2828b271d4f5698d8de2a71f0a3401a5387a7ee012a9bec00927cd4dd632381a0a6e703d4998536781ea033a941c17b02ee4a0c54c40cb852e0ebc99380cb023b037c08e534f86ee32da27fc4ff23c94cf60bd817902fa05dc53c8021145d1eae18887aaa52f1b8c9b94e1b8da637d23e5c4e91c36488a380c31111f61f2c93743698f5a51fc3ca85eb0b8216821afc4e90d4e4b3491180bb0e0209dc1b4820d252e0d7a99bc2e3056e0a8212ec25d26454cd631b82a105460c4c62e5333800e03d4a185331819e03542e6814ea6531b8c15152918b8217ac31740a7814e078c214803c9bfb095c6fe5187a522461c2bb85792319461e8ca857b230d4a46821903b0aea40e2804d2912022402c2ba9008a5234a442bd8579217d40661a1824f0401188600b862097672ecc893901b0af6444a5d9cbb30af215d480c4bb397664092993c6ef09b1456e33f915a915f22bc91d53218b86169298fc2c30c96066a98bc2f30e954c4e299931185e603a2958d2b102054c36465891d07c5226e5db889a94e729cc08c52f7a5e643e487f84e91f514bce97993d51f5d4bce27884e722454ace170831b01c14ac62d1929b8b86110294cc11907420a92450c35911414a5637782a0a51f1ba415252858dd21bb43f052718b9a0532935c5d31a3a053a934c5d1029d228618288a0a4cf0bbc0d84971817e0532447c88f12e1490614a80a8a4270d0c1a787e2883f107c15151e58dc213628f0c39f05120f926b9c63b1ae5477e34b869306fa172c3dc515b8a9e1d62839c5c10a9e179c317505ba50219b272dce5b25513bce283859e9de3113421c4e71897e1a4a737c0f901c939ae00d90e48f0715d433c87829cd30c4418b87169ccf19d49c347398be21ce429b4e5b880e394c26c4e438d9e1aea71dc01b1e3d38b68a1823f21c5327611b823d22412d062728b4095bf18f456f482183c22082169c2d31939387e1538bad8c862eb2256c05d018e4ada229d29908a50e361c684ac892f1fac24b4bcf885e2f3a70cc3e924f90f3e1ec83ce9afb18f46be415b8cf6056a666c63d19992f0e1f58bc2940319ec5004e118dce1b220abc63b02ad382600294629c0f0e941354e03826a0462700ce67121937f612383e49b9b1eb43c94d9f889a3b3a6cdc00700123e626c8c1e111d300240cf454191d222e42a04d7f87d2000a6bec6dd28a135ee2928d798cea11cc3188cd5117e4da41f78c289aef1eb434d4d738d9e19a26b7c42b18b535962ad803a932319dc4c84d638396039a5d6c6df1759358600e907a872338241c84d5f8cea2be26adc4171a7314949a241d59c120944461949b03fa0d240ea8e2a9a531e746944d3391d222e4698c4e50a8134a6101869a8777479470881cb03e208441dd4807854e201a68fc2a728d1346626e871c9a0b226419a4d038826)))) (q (q (ReplayFast.packedGroup 6 0xfee65b837b0eb5037606e85d10b8e04fc26a83fb0afb0a3411743fb82ee2d7c5ac8b5b16c238545ae4333828a030418a817506ee4adc17583e5051a066614a8698829f0514017802d0042030418a81c70406053c1bb934f256e17349c9819905671fd40ce419982ea05dc34382eb052e0f9414382b2829f05140108051029e051406081c7196e4adc2e6819885671de415983ef07f509ee4ac88990665053e95394a0828b030418a8051038e05f40bb8145147e053c09f837b06e20dfc1bb8a3d04f6156c956445183864ce43d4427b82ee05f44ba800302ee05f45208a4f14921be40058009004e1a1c51d81891a6a369427386431b3a1b8438e420b8c0e18043be84c70afd053e1cf8175196e4adc8f083e50ba60a0c34c4145818203740e3817d02ee053c0a28a45005250aa0a2ccb70b9a4adc20993930289053e1bd8371147a07ac521414582ee05f45258cb72866173452484d528810306002817d02ee505c02883150182051409d81c702ea05dc0518c5d07ca0e7c8fd89ad03d626aa0a2c177135247ea060c17d02ee015435a405182fa05dc02880c1028a053c002809b010e28f4118828306f61b320a7c1c703d203040a2814f02fa05dc0a4837b147a26a40108002829f05dc00380bf0eb650ac1bd828d00aa00b4a14822e828b030402881c703d205ec0be8177130a285454a8055013e0dec0a48cc3045d0306028817b02fa05dc10180c106ee05144c28a1501364b7c0a4414586ee02fc4b881490ba22432060c0510182001404d942a8183053c13d814f038e17342e8820b028a0664060420b8ba217340a781c702fa05dc06e8d57033225d45248a4b0006002c0149441148906661018177004200b4017819908021a1c105943b07de26c4001420b935e000a0a7c051038e05ec0be8177142a2a6404f8789153607ac54b839f0106053c22885cd0ba22a8c1058a9e88a305dc0bd898525be052a105c17702f60dfc5568985061a25644b088f511ae082c223817702f60dfc5568aa10c1e181c30081450b8e10fc55384310efa352c2be84e708a1053e0bb817b154205f450a81750d0a525c0a783e5153e10fc55385cd0ba60c5c21887192506392a3c4c3710ca51de65bc81eb16c91a1e67682091b190fee5bf81eb16d10ace5b381eb16f509ee07a814a8183182c30383bd077205f40bb8149029e02ac05f80c10ba2174c5208a49148e293c37c830d12be49fc47682b309ea06241f78a3b006629120a3c64d0339014602880f500a20fec010827b038e1a1c0518147062a31740bb877903d626b4001477982ee1d6a0a3c3fb0d0e028c02880210d9a0ddc0a3475b9352000a0a3c3fb0d0e014401080a3028e1b3618a817502ee0f941cf875a828f01441fd80210d0e015c017837f028e1b323adc9ab00051b36366855b0b62000c20183eb0a251b360bb84010d9a4f9c6a7943a8d9b16c4a2246878292052c1e9861f01510fee13d8051062a071c0f4817d02ee28f4366868701ba05240a58a4b078e0f4c1b8837f06ee17342e38a43149e29045248d57149a07ac37c84c70efa28fc72c8e5707f609a2366c17d02ee1ad64ba91fa8d0f03d4028427b80a2071c0be817706f609ec4ba92e703d2181c1de83b902fa05dc0a49497029e02ac05f80c1149a174c5208a49149e1be435a8a43072e0d543b986868d6b1be430383bd07721df4343c8930f4d01460bd817d02ee2854028827b86f60154343861f029d01460be817702f628540e381e90c1e0f041de83b30c0205d454a8051153607ac54b8099073e0a1c134826315261a740d182df07ca0ddc54c8189038621c48ec8d5d12d624a419887cd04f62abc35a8aa880a305dc0bd817d142a26141b882970ca60144001468780aa31da329c65302911a1602b9268866b174c34c43098226171c105cca50005071e53a817b02fa0c241d093fb038e347410081ff043a0a0c0ba83e506260c5c105833512e6526418880df25be00d465b800b04fa174c32bc71909aa353c511433580fe31dc30f9333196d082e141817b02f205f4509807f18b2082a0e3d3fb061229d40bd817902ea05f40e3821d043e08543d58657066a284a32bc1111506194ea05800701a90cd618483a127f6071c10a8175043a0f9418983170f56086453a817b02f2260c5408a8f14f60cd406f86870102000c0bc817b150e2a24307860b077a001c0128a850cae10246a2841d1b260abc44f8948866b0d349fd420b82f205ec5478a7b150a195c06f9241038a2a243388e2f150d071e9fd8309074229d41e083bd077205ec0bc817503fa0cd4329807f0d0a260c53e868718a61eac1f28a81062e0c4c5478a7b0312082c4428871038e195c4518a848d0f0e840b98617281d1a1603f83a102220dc462e8173062e0c4c17286130c2e4eb41358d0d02ae4ecc001465394ea181c1e083bd077205ec0bc817502fa284c50c811106e231743d58317062628745158a170312082c442888710e225840e389150ca628b451485d30d0a3434033814e866b05ec0bc817d050e09144b98a13022205cc96f86130f110c2653a93fb02f605f40bb8a150612512c19a817b14ea05e40bb8a7906e205f450a898527f605d462e87ab062e0c4c54c8aab15261e5c54a81f90ef205ec0bb8aab1532182c30383bd0d0e2ab4941891526061d6a343c17b02f2) (q (ReplayFast.packedGroup 6 0x10f449683db07aa0f7c1e680070d1e15fca2983e90c721bbc5fe855a80df06140c08125009e2054420810b00de01e451a460b8a2a0fb431686230d45181e372873c8ba71d043f145158a2a174a300c48d04c9174e31483ed07be0f541178009030a18b40c185d3006a078421645d3801216060c28183006d15fe69b801d1a8d145611585148ab72e046e3451580be1454223845f0ab514561f68203088e186c3168623085e11a4115821f0d12017c2bf85151b1236542e985811a12124c23a862704621afa2e9c61b030a05fc31680870112097c248457f8c4618b41f6842f08d2017c344821f0456080c22383cd0ba6180407686bf08d615fc6c18d8929ce3422300c18502fe0224223862d0c460fb421784690456087c02f820308d6513c11886270afe36222e9c18502fe0f7c1e68265010e080c2bf85819b1236845d08d088aff080c28a455b8406366428ac185030624c2286c5090a1a18ba261c6411b21120637482a088a3054c084441d8dc64efa1fdc5c90a2907260e481b4878318fc33743bd81ea35621dcc2e5036e0e941f243b3889a48221bfc34525310dee2ae93aa866b17ac1d7433385e20b92186c76f1a420c262ac84d685cb06d414281b6851b0dcc1aa427f8aaa156c26b427d8aa6209213dc6e90d91082e216800b16a1071e2a8842c832706440c9871c838b153c2e5862e83330e7c1cc83c9078e0b540c4c6e3054905d61d080e4829f0de43dc413f8676327a06fc0dd208a31ac8cf40dd818246cc2bd9046818315dc2ba905080a322a447b8580803f007c06c805080af102420e405588121202028c051267a510a00fc1c700a2007c0bc817b02ee29e406f8a8900aa260c001405582f205ec0be8a130c1e182c0028023004a490453d8a85151a195402a8a7d029e082467d863b0cd901569208a8d0caa0a340e28a8704fe1024497889f0839007e0bc817b00a205f4509817714f2260c0e381e900da026c03f808114fe2a1c06f92df00062a240048023004a29ec542840919e635146c9820914fa52742be881506fa0dd44158a91150233e40d3801f12b20c32028c05700a20e840e3817b02ea0304188837707ca0a5c06e828d05ca01441d080c106ee05d418883e501ba0a541468055000e343495b833481bb037402b805106ee05ec0be81c7052e0e840ba831107ca194c9c7820a81bb015c028805506ee52640bd817d144e0c4430383b9076600240038d0d052e0b540a485d3143e1bc407f8a2d0efa09ec3d340c180ae014430383c1077a0ee40bd817d027e03740d1819906e20dfc19980c112e6287450c8a1f142e28b40c483090386289c437877d29b9030613e819906e2014406f816501810cce0cc837101ba04fc02b81c702f605f40d7833284fb06641bf837107a604fc06e81a300ae071c0f4817b02fa09f404c83338416008c199427d80a2015c02a860707820ef41dc817b02fa29c400083090afe287450c8a1f144e285c51681890efa114206ec05700aa01441bd83fb06f6015c028817b02fa0dc41bf80df02ca03044b9830900064b7c0058ca50b9a135426140c1827e015c02a8051038e05ec03f80810666000400580090046329401285cd0ba20304184843f01b903060bd80c104fa2b021bdc13f00ae01540e381e902f605f40cc83d306e20dfc591857f0415066602880df0c0204fc02b80550742071c0bd817529320dec1f282e50016001c68692b70b9a174c26a8199098705ec0be8a27143e28945118a2d098e353c3be947f1cb10b9626182e5050e194e14280348c03015c02a805102f605f41ec83d1062e0c4ca4c83fb01be29c400580071a1a187c2e685d30152195a1fdc1650292001c998437b8222194a199c4c305cb1804001427d82f61a1c0f58ac515860fbc563420b943628640f58a1e827f015c02a80510742071c0f4817506f604fc9c78175038e07a402883a100aa015c1bd813f293205ec0be83e5051a289c30383b9000e09f468681491446174c07f8111145a287c3be87a901be256451288f5041504fe1ec822f00120f1202bc0d900a1015602880d9000a05ec0be8055013604fa02ac051074205d419980550146015c17283e506fe16c434d42e5838e07a4028833301460fec02a8005074205ec26180030c020b941314601930e07ac4c444c39316000a1fdc2e118b90cce00292ec827f25cc00140dd82f62afc55c8abd156e2ad421884091c4903060bd81eb159a2ac45648ad1159e0624342405182f603040bb8051000a4fd2028c05100120cca028c1c700a203040bb817b03d2180409f8a9501ba4fd209fc37b045d03760bb817b02fa28540118a93004a2a74003800b02ea1a1c1fd813f06e20ddc54d8121153207ac0c48a971a6a053c0418aa91542130c06e8aa320e62a94342c4091b2503760be817702f628541f784e7153e36742cc80dc87f705ec0bb817d142a009454e80071a1a4adc1fd460182fa05dc0bd80c1142a071c1e9828d152a0ccc0058007004a343434392b7153a0fee2e68a9f07de2a8a199c17702f64fd4060c0f50181053e1e083bd0caa4bfc13f4145873e227206ec4bd08d1030606092a5028a00b401080c1029e0ccc1fd942901b90fee0bb85cd07f515fe0549241097a1a6206ec333029e05140178021018201440e381e901ba4e4c95492b70c66528206ec17701ba) (ReplayFast.packedGroup 6 0x59407148eda62614cc3058117075d235e104818e918f17b42f983ae914735cc9558c8e913f0d34152433d867a29ca21dc67308f24c3421d447d8f7a0cc411c847c913b03d4071489b839e074c1f248998dca2b72449c6e10a06207a41bc3eb106d221e95382a4910b153c29b48718aea482a437c01d10d3006479a481f903e135a25fc4b3097e5182432c2a505421e94428c36d07c9107e31d909680bf017c20f483d80be4a5a40fc05f1cb5205602f8b86828b017c0a247f580be37f2286c05f0a19071602f81c48f9b017c8f047ab80be456a3acc05f0eb11c0602f87008f4f017c948479780be1eaa1dcc05f07711e3e02f88508eff017c5ca421780be085a328c05f0ca11c2602f8708820f017c083422180be08823adc05f26a91cce02f94268e63017ca37472b80be3822385c05f1ca51c0e02f8c8a8d9b017c6e8465f80be38c232bc05f257918be02f8e2a876f017c1db402b80be00aa2c7c05f0b1d18b602f8c7a8c53017c63c462780be2c92311c05f12d1186e02f8c748c33017c963460f80be231a304c05f0c5d0f9602f83e4860f139430442e78e161564183877105ce0392305c2f3251d051e00b81470c820ac4344866c8ba702a463b943089a71bac269458188e632fa2bfc5750871156e5d488a888ef06e4a4f43fd84060f6e3218d7687ab19f430c43cd889a2b2a159c67910d1061619282a72651060e35b869682ff08240f9412984320aca03ec6ed069e0a92034c34f05b5017e03485d3030605fc071807d003a006402f81850cae38fc68b9453010e09642358231093638ca034c05f069e327c034841307b60f542c080010012001c3074127a43a1a9a03ec92d00d2182c6eb818302fe038c02f86290c3606141e68db90a6e006c2058d0b28a6021c03e848d08ed01be0948127115501a603480050afd01a6314861b02fe060c30580e30a6e0fac6c5818302fe03842ad8cf500d20a5c366855b00be0d3c71f818302fe03841928e0d0c52186c30580e30a6e1bbc71c851d05ae385c6b48d4700de136426e83f7116222cc929893b107e18c4398877f247501be71f805f1c2e35a44968db90c36188c2b285a52476006441e8d171276514c2468a6f1c6501a6314861b0c16060c0bf80e30a6e1bbc1f58cf500be385c1ed83d50c4601a4155806f0b4a35fc96f800912b60b52037c5651c1a18a430d860b030605fc07185370dde0fac02f8e171ad218b42cb83fd00fa1cac71380071a2e113447d8d47040601ba307c0c505a9180627393448aff017c10f881e8ab7006c305896f0c1624b402f818502fe0f3400e8d0b1bae514c043807d091a11ac23bc2311b9e126c6ef834f08ed0ff631481850c5a060c2c080350cbe10b21efc0091afd065e0058d7e830319d461d407d80be186c0c2817f0c5a514c04382590921017e0c1817f01c6182c496805f0c52186c29b83eb000600142bf405f87fa065c03486290c3606140bf86230306017c07180e10eb6156c305829d28a6021c96787930a6e0fac99392df00061c0c005851a80bf017c30083db030a0f7c0c1800b0b0200d4213892d03cd017e1ef83cd125a098c311862d07fa00fc234860100be065c0348325030a05fc0c0807d1a12344468d8d1304122f342268a5317ce24cc5f5811b29bd01f61fe83df079a24b413186230c5a00fc234805f0c36124c03e460180be065c034817f03060384004829726e90ff60cb806902fe060c071860b079a24b41f486290c3606041ea811b00060d542218537264e4b7c1fe86290c5a188c28d9379038e1cca0cbc18502fe0f7c1e6892d032e189c04386010111174e314861b261e182c29b4043961a010c52b407d830a05fc0c0807d14b6174c5f380411629174e0388075171d065e30d817f0302188c0cb85a125aa167a0cbc92d0c1e065c1e683db07aa24b41ef85d2832f0fac3c7819723f633d20cbc78f0c4e19f437783eb0aca06140bf80870112000c118846b0876493431c88d3064a200c1518685032e08246ca478f803a0fac496878f23f633923c7c92d0c4e1bbc1f58565289e514c118867d08d610ec92680030c72234c192880305461a140cb82091b051e2616b832505b5189e49694db125a189a3bec6450d3502c65838a7d01622c323bcc20924311d6e0bf818102351d0622d8bc48e7b0ff426c473387b606141ef818328bd1be600380d08d9b001c39946c983721a9a32bc5331c71182e0bf81830cad01f60c2817f0c161b243668047147a01f452846cd830a05fc0c08a3100fa28ba364c17f03020114039804315c9182e36480430c151b260c2818114aa011c51a46b58dca4882351c4790d1f08f424d468788f208f460946858cfa07ca32bc2f301c119562238e6c8c4f006400d8db880bf18a430d817f0306038407182f30a6e0fac02f45d38ba636aa02fc6ef00bd183e713801d1b81182e0bf8181162e01c457945d3803a37a22bfd43f19c9156e30d83d50c460f341aa85a500d11456376922080bf488402f41f98cee4dba03ccdb503e5017e02f83df07aa08bc0c28181000a019202fc07907be0f54117846500be06140c181f9006e00d40eb93e5000507e66d8801d1c1901e628a860b07d218b430d818502fe0f340c1807900d249cc0fc80e1010e1a3c34484990d7a18e43c785d2887b4b34278886480f3182c1f480030c16))) (q (ReplayFast.packedGroup 6 0x99205bc013016d26b617782e5135a0f920a3c1e1084e051a54dc13500c5224e3d6921a8d631e0435845bf8c92224a2dec5bd0b7e16dc2dc8b3e8b7f16f459c85bf193116f62da85bb0b7a2d12040c3e90102124a455c2f9071d079e14981e68bbf1fac9e043238ac20c8c3b743938fd60e4c2ef88aa926341f4842841720fd24be84a909b09ca423a256c931125e45921d8c377095904c61d8813090531bbc1778828927315442a98d7291fb0abc98a81bd11fa24e254bc82f1271284e30486150c2e163c3758a1294cf105c7104a65882e1802522c6df0c862ffa512d40505822a046c0435b8ab20d6ca0982a085bb0fac1c494890c720b741c74a218bd217b40474a158dbe3732509c53109b526262c68a3e90e3140c8f2482985420c260be82da85bb18ec31a863305ba0c2472747498e921d1c1ce8ba682fb0db43d282e502f91d4e15e813e8e7b04d4678411589a2045406940bd817a4c52386c4e9055e3052212c0651aa6019a0bed43d07c905ee17892d8823b4ff426e859b27de34941a892d9054e02ec091811c82ef18cc3a4870d0541052e242844080ff192428186e107fe1cf495440319bce01fc674803102be37c203fc4251bc600c46f8817d007e007400d8da91a1e007c35591eb1bee37ec20b814b1bda35fc03f875302ca05dc070414b82f205f4226938727f101fe00f86210d560fac0be92df00061d4c0bb80e1029601fc01181b0829705ec0bc817d142628849e5814a82ef05f40bb802901b60084522475381d2039401480270042299c0d8840f010a2992310c52d1cdd10960188df1080b002c9f3435da5a605441b88cb68063379c0188a9a82c319e4438403b802a4be407a8161131225a49e192a8806300c469d803b27a902de5d782ef05821d4a018c35d016e209c46f92e1016e20a4409803b1bc600c46c3864d07ce05e40be8d2f088e012c6748c0703e102de0188d8719f2137401d8de3015602dc202403192da0d743108a9709ba00ec6f184c502f605f40bb81b9120637fc324800b255200cc0188425144a17cc50a462185f606d40dc8aa086bb379c2928e0527ae249c0dc835d1a7618845508d868c434f5c6f38525129a38121aecde70a4a38149eb82fb0a3a4be205bc64d02f605e40be8aff016e0a9c26e862119924e54019803106ba284a550c17b02f22a840c6946701692a8615380f0953f0ddc09f4a9782f605e45fd80b6930f19e423a88708077007c6f38a97007613742728dff15360b2e00380f501aa0b4416589868077007c54b92f90a3a132c46f9203152e001c07a8de707ee104c20b803b1bee075c54d4a9d858a03c254bcd3b1bce139c54b882b116a007c1fb84171bee1aac54dc01d1b512a661629446952f139c67c4a9589ca356a4c5c633036a067c0d9898b03392a4e16093069523179c2d24a8f83b606720e4c2df03912a36312929c94e717b453985a30206021494d4a898cea3942539c5ed27fd0cce3768a7284f70b8415b829e813b059404e83e50c5a4e2204ec24d013a021a0b0c6e9266e09ec1788333054a26ac0db4095812a0f740b0479786da1e5a543c5e909621822542c55d0ed92a061cb81a1033e0c4c3174a7f8c9a206a37ac16318921bd253ec249036129ee2328a0e94f30f1c1e9826294eb0fa49754a73869e294e1518a53054929c69658c051bde3032295c6e709b2135c2c1852b0c11296e27d866094af048408d8371256d04ae5318c0d0bd2117c00887410c8a04ac5a88557182e1822222c74f08892956104868494a70c4410081ff25ea00aa14cc29705324eba169c01305a504a610c812903fe07f40d0928b050a26aa528c45b26490bd699182f5074a0382527c00701ea130601d8035098210b2526d47d0cb9292e31985330e9129262b29208948f4fc46394a43817a1bfa068d40d01a1262607a863313124c1a520c663173128fe1d78a3d8f564c9a51dc8ed274e4c4a51ac29f0c1e07fa518c2a31c6a00aa517c6ed25b21c0428c4a2d852628ae18983e4911f1f4435e4055894201523e7c7cf111e09021b5c3470f360e8c15241318b7e0dac0984a29878e0f4c1344a27874e1f8a365c4fd0d964e52511c693290e1a5a365c4fd0c6613622a4c3970c5d12be1b983e4883b1b2c2a484ae80bf017c20e4a1f8c6a19b43348285143b0c841f24a1b8dc2141c26b46f586d61bd20b9c7650c1105861c38160816717b40b940ad815a2acc0578bee815b02cc0568aba9433172425c860891ef1584191876c80ab177402a44af895e23da297c6e70a5e136a50bcf27193a43a24d6c1b7074a0f1c172943d13560a9437181b501c203d40e582d493570db41cc83e493530bbc41e47538342067c14f87530c5d262e1cf8814931350f417782bd130f0ee4070461b9a2a1914a47861b0e81215e4f38cff0b3a0d4c42b498588e608e492649838c7630ca4b9c55d096618224b8c8030f8d25be0b280e092d7154c07245f38be614da4b4c5f301c1257e07b80e0903b007400c8f5a895312a42dd80950f524c0440e495ba5d2063a4a4c4b100cd05d60ba8172928f007474e49418cfa2eaa499cfa1214a433c2788f9c92632d0489f84e91f7524be51c9144925b21fc421810c88ff127c218847e925300747ef4915879608ba1d8cb4f076123ee0b2811891ef0a0404b40cb8b364b640658d2491eb) (q (ReplayFast.packedGroup 6 0x19e4a7547f18cf24b023f4c67318a91f66374931686d71bb41b547cf8cf222323e4c3e913a102062fb80808f5f003454d47a98dba2e2a3d1c00b14fd04a632381288f1f191491541c78966071a108c00904211dde004881a8ebf18f45c845498626152239dc5c3150d1ce62ab8a188e6717143bb46c78bf2306a333c6df0f5d18663e3880303f102de05b86331525185e2a986088be319f488e45ed84ce0a1c653826a8b7b0e941cf80e08b7700748a745b98bde17c436140a9815200da2dbc5ef0be21aea2d5c4b50d85162e10487c088c7118c033457d8bde124223fc47f1e9113d601680e0892f1554070447f84723cca234c5550aa200da1dfc417037a241203cc67d00f1053607a814c822f02242478116815318242aa80a88717139c38840a981520a44399434b803a3f720d2c5d703490cae1d28264852712344f3426f87a6099202bc53d00ad069623f85af11b9064e2dd87f11cc61ea20b9c01d2121045e2438608803f007c06241138be22e0a057c4b1150e186450a4061873200aa00fca45003e1b7c32187ad0e2a0c741f483e707d601840578117022605ca0c8c61d0c4a11a20b9c7990f2a17ac2d0861d0c3e170c3b786930fa204c614786da822f2ae425c8e7082271b7c3d68a450c861c5418e801f022600041ba811707361d6c3078292822f02bc36f87ad148a190c38a831d003e044c030800106ea1bc43b9819103264a040b981490d2616f414783e50f2e26ac1c0839d0f4a0384191932b00721c8434e924100da0694137813105b228444f1811713d10b662f28b930f9106964ff89cb136a270c4dd85e5034a09cc3e7426f84de26544cc89a71336150c252849684df0fac1f3826f05b2049419584e7003a3b12195c3e727d90b6616c82ff803a40da16cc4e7052b0074823426f87d60f9c13781252036139c80a426f87d60f9c75084e71d4d05ce36f87ad063a044c0c9928107d60f9c00083e906ea09bc50a839d0eb605ca137c5c30b42185c2344193868e1c220c8c2c5148904c64da89b9136226bc08bc54307de13d2057c6df0c861eb438a80af0d9e1d9466683eb022e1e643ca93af0bd648b460d80e8822f007c05787ad00c229141ba86df0c861c5418e828f07ca1d9466683eb07d20e741cd8797142a045c55b85a0822f0fac309853701d102be36f87ad148a190c38a831d003e044c1f383e90d2602bc0c9875b01ce19b425c84690b8648441ce8a1482270dd410a83e506921e5414a8200815f1eb432186930dbe1c543b28ccd07ce0fa400f8a45063a02bc089866d0852045c38484690c26170c5c241178dbe190c3d687150d260fac522831d003e1d94089866d08521ce40008375079608bc23380590f1e00d442887d90f2a1e5c5594113803e1eb432186930dbe1c543b283eb0002291418e866705164a04233846300b21e3c39c803710a2286c55940af8f5a190c3498375022615f405741138e1208943c78c910bd22142057c69d0f5a190c327800106ea1bc43b9822f250209bc141866d006a1af464784b30faa4aac30c806d010e16ac19580d90f4625644b08895176e1b1c4e789bd138e0bfc0d2838b05b101861f383e9148a007c1ba86df0c861eb438a831d015e1a4c0898117052a33fc0c8813100c21c24234835124210cae505841d130106461ba860f0322018214ac3a700550a4e38481738afa00e2098c2d30eb6039c95b839d07520462030c3cb073a0ea411780610231045e1f383e90f5a1b7c3ca8a150696170c384846882271eb432186df0e2a291418e801f06ea02bc3498001097a118c25c81130f2a0d4c940803882271a4c25c8463097a189400081130c1e00e2089c31d0fa60e9c3b78cff20b502be3d686df051e18b41f287990f2a1f5c3ec87d30b1602bc31286d70edd02be0b986da803f1b7c32187ad0e2a291418e86f10ee60f6c34a84bb018a0fa41f383eb0e721cec08b832b0bf20ea41498799242211a430485a1007e14e42b0855d0ebe03fc08980e519421b4c1f2801f06ae0a5409889e113fa27cc50289930fd216e42ee84a1015e0efc4ae4295933e26944d08999133a1fb42db87a30bba128473142938e760f6c06283e907d6045c1d486430f5a1a5436f871509760f9c0008a45063a0db41f286d905260a5455c8038822f1eb436f8795142a170c2f681170b411cee36f86430f5a1c541ed8695097603141f58739148a1eb436f80e901c6158455783a30e76504c50d86cf0fcd1ce62a98abb0e72285255dc5c30bce182255cc55d0859214650a947f0fb2214255bc5e701d113d62db84f525e21e8a55ac5c30bd24a4a559c56101d217b43044ab18db20f9250dc7ad0dbe286c2f58aaf852e1e5250dc29728fd1a3e23d868e811b0bcc3058533011a286a184ce1105e20c2250dc6ef0e9520ce188829710661fd41004663869a303c51881fe81870bbc0b2875701c204dc061834507ca29f41248291010d030e14f80c3110d04de09b833902310c0e15c82bf07c904562cd93fd1a4a0d449ef40d3858a4ca450d85070606034c33181150b8e5022556c597087d2aae22d86450e82155c20343d78c8a116c68a83c307ad2aa62bc8c01270524b60ad833112591c363868d2915510f5e61883d709661432554cbf725992a9e3238216954b113457d8c2895471ba4550c34d14a506be142839f035e) (ReplayFast.packedGroup 6 0x1eac6284b4fa4ee4afa5a2c4e51485231e463940696331d1458c874a967f1a6c59f86988a571b9c295858d09b109be1cc826f06a9266621f848313312d0625a8d14967f18ec6f74b398c92140c1f8862707fd03be322878f291e03bc34b49a18c8a477a242c48513412cce34b869301df0df40774b25964a08fc11e90e6964b3c9411c8f36964751ec68a4b178aae15446fc46cb8b061b2a58ac4410886120c4ac458f802e04a2269c58f09a52c363778a52960f04944964a05897210b232bc6ef14a6281419b83430c5e195a3c9c6490dc22ddc2e2887082271e64089879295ff21fc40b91fc88c3179c2f7843e88431184210800b17892bf6209844495f739dc00d8ea295e708649614ae58dd61a922b3c4f10acd2b8e005881e95bb27a464786cf192209643ad8a2281a703d40694a49915a14cc26e8a4918a12b461508a8f8c6e4b7a4acc58d12b12a1e22e84570c1129ae57183f494bb205407648a3951e0f92190c3210fea1f6e3b181e502ad0c8619687db0fba4aac45183e50642260a51bc20911ca200c6ed4a1d87f24bf445982a723ea4a84155496b858a4ca2253c18f25fa218c26e8bdf27c24c9a201c8f712d5064e253819287f74aa41fd8402808b0a2c50e4041808228dc0228b38808301040238a6a94970d0c1f24965a64a2cd424685c3267e2592504ca092301291e881857521f1266e3198e64928f091412a802b135607fa478c0e1241e0392453c0d9010d2096502899a8ee30074761470789ba178a37fc93b10b9090e121833707c916b627285ad1ae11be62f7808884fb09f43a346bb883218d431992210d76284474c46bb8c6a18cc9108419128d1a7e27888fc8cbb03d437c465b8e9e1bfc32e441b89ca34e220cca1108321c1c41286450c863ab420d8ea71d463a8420b86330d3e196c757874f0dfe1aec32e46ff8c66246c48c9253127e291c1fb46bb8c9e24da32dc6430c8a1a7c3278633266e296c3b8865a8d3f3a847568e7f09e2299c15788b51222308437f8eaf0e9a196e1798a4a88373a8c75084e514b222e445a882f2462106c73f82af29464dec05c8eaf0a3a03ac41c441b882e03d49a28ce30a3a20e47574419904a1c1c31a81bd003a190c765865b1d8a106443186a70d3d10663218ecb0c8a3aec2728cf319ee18d492988e7109e0fe46b884cd083610642ea85af114e23c429488fd0d3f4b7c741465b8d3e06f40d682310cb60a9c0c6921d0d763ad457d829704011aee4078ae51d9d196e11886431d9618cc94a82a301e20bac1708ecd10f63ad411c8ec90d76196c767487b866e21b662183e48cb719ec407886511fe1eec43d865a8d7718cc15186431d960d3c09f86511d6a0f9476186d30cfa2b4435e469f8c863b2c0de863310ce21b48f3921d11fe24fc353818b031a3a0c10182a705461a7c0788ecc8d3f190c76586330e9e31cc32d872d1216147436287bb0d3e37e426d8ec909f61ccc35d873b0d311c1e383882594ba18ec543470785ae18cc56e8ea30542190c32287071d3e3a8c75084171d5a0a9c5798eb1104a3a9c2728c9b268a19dc28e85251d560e3c7574825854e3ab45798eb11d463a8420b864f0c6619443108ea5104a19f45258eaf088a178c0dc84f1152639fa579cea31d42193c319867b101e13ac90e87051d4e063473f893783722a4a383c6451d42105c3218ead0c660a8415382a50c9e18d4331834f1d1a3ac43838ea70c42209496f8a4b1cfe3abc533893718412b7616b81bd15ba190c579801d15f718cc15282a1069e0a9c767818d243a30dc33986791d923b0c3418ac095e706f416b8633003a06ac7658eb5054a0a8419282a7031a217c90e88e523ea203c0fb8ecf0cfa3b0c3288d331d892b9661b86510cfa3b0a341c48d0d052b7632293ec95a31eec4324acf88d64c72566c01d1d952b263198a92958f18d443a4ac5800e2b0e16293cc93730c0c4dc4ac18032007473d4abf8dda1e621d8c3511a4a2cb42ce83b1023d2af628e8bda95770d34a464ab98a4a4d0255bc1cf14f92abe15e94a0953711d43e74a9394b6293a543c01d1d8d1fbe2ce81208d0709640fe86830d7d13ae2728c9a882b13ac20a83f68fdb1fb43f786fa94ff18ec80e4a4589ba4f3250dc0d52816033a50ccb331422007457e4a1185de0552331c633106a198a37ec2a70dfa0a6244ac895054112be1cc84ae94170c644d54a0586260c6494a49fd8c861c7434d89f389ba49524f4c63b18fd278622f9324939f226c0d949cb8c660c5418d82a08cab018c03282030ca9271e323863b216926f623c823d249921963a78d2282ab0b94319815510c926e609f8d8105be0f924dac6ed054a1e64151837906220f924d8c75307ca0adc4d3c2e11b012696a40844308ba18224d0c48b0c11267e00e9006933b0074845499b83c60f924ccc4890c112656353925f26f503363a780cc932719ec33e918c930315dc59849618c8e423a48bc917163525761578990873715dc58d42d98736021a10dc2d90136086a23fd2fb0fc908de11b847f1e4108de7168237047a43f24acc5830c11241626e801f0959237638b871d0ab2504a44ac17d05491b5636a866a911b155c3d348518bde124a395c283050e21621cac2fb01d10da600a850518150c061b4801e81270c0404942d9848a1caa058c39505b102b605680b09037)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19e437783f11f0a0abc05e84dd0c8a207a03fc3ff00ae04cc03f901b26ca1414812407f87fe015c9b684dd084e18fc8008133106e0da403f90251f0a408433c82af1486309c3a688e50d920f02200c575186a4db21ffcb9908960ffc4cf80570266169443882ad0cf215d490f92310016148c4d681bd1036111c5588bd1088a3e24209852526ae10024d6cf8d2092528c8344523984e2394291818d16ee176a291c679243e48c40de8523209121c632482ad001620f640d93610bb5169602b83ff089604cc15685058bb6140e26e936c87ff015c202829487e31bbc00a85051a7e37e429885a50b8e35b203fc50300fe0fc41ff85e726411f3e23987ce8f27140c1f888710f262a42225c8c500ad0cee4c193991ae501a61538ad080af2e844d68069067604cc02b902502871c7c80b4057975201a419d813300ae0ab433c8575186e1c7c90f8631243a41249188bdf244e51b477882a71f123a3c0068a452469015e09982ad0aea19e490f923128da1c7c3188bdf1de2254c61b920300ae3a3c7c485750cf218ec225821f1a3a41340a18337060e1ee4627471f8cf220f2291c5251b2d112e3718f891d1e25ac162821f064a2e6c4fe40578cf218c45ef921f246230dc90185750c9e2f1400e8d6b1ace40a48268acb0cca4b6c42784490896148c28f871f00ad2f165e285750cf2487c918946d179b00747c44bc5953225ac1628007072e0d541b89366976f323c964832c975301a419d8133202219e4803883d8a4a363a1a7c67917550cee0348133107a409480d867907d60d3c19d901c869f20f41a74b7593062dd44f4483d852a01a4099883d02660fac377865b174f18e48fd86ba96f7113461f483d8cf20ab22efc44d11b10cee80b941f089a0cea1dfc44d14d10d3e411901a867747ec74642ad803a4142154c6790cfa40d2034cba1135a0efc19d8069107a0d3c0998ba716f60b5c3b98ba9037a2d6c33e890b1226479c472801d035a489c0c5904d1ace09c411c823505520ab46e588650a46177a5d4d02d20d219f400c84e51e0230fc223844d1d260bac170870912190efe4d68069067604cc5d3834f077d196e2268bb527e630fa1dfc83d05ae0efc80d902120264074375867d1b96147426b84dd0bc6405a1dfc2d717521bb431c8ba9077e196c33e8bb68cb740b48189029037a105c32d4bb7922623945ad9359003a2b545d7d1fb1d1d2ea61f583bfa0ba40ac82383bf20c11a36153868c974f1b7c3d680c50c8623741f5829706011c061f580c4867701a4380833b17430bfc80a433b867626b25ccc01d209d2ac600e904c867704cc19d8ab1069f1bb41a74ab195622dee80b902120262bae292867d26852ac65ad867d003a18ec82684e5187e111c22682eb05c23a3c384869b0d2e1ed4558483d933e4002380c83d0a9320dc80d434f869e1c04151433b8c7620dc36f801f0f5a0c041cb8e6906760f9436c88930d2615243848c110cd92a0626e8565264d01a603489ada09e007481142cb803e41d2034c1330596405480b8a81203a105c034901b083626b481040698dd60fac80b9015203a105c034929520260a9c33e80c52042111405e84f103722a4c7c24a81906e406c80086ed00fa36041529013054e0d1c33e891311ca36b400d818d031e2da477c81b9041240847468a8108350b2e0998aeb133e01f46c082a7003a4124165902895d72bac5bd82fe972b111c1fe4b7b82661bb403e8d81054a36b41538325068e2da400e9029209a19f42728b4523ee370c3a68239082635cc8254b69803e0ae4181870f0db2224c66b870925012bae17f883d0266267c5758b7b07d63604823905d20c20a9c5b44b7b8dda2bac03e86391b020a9c5bd867d122623940c7820923f610625bdd02d205240c45b4c1bd082e2da2575c0c507d60a52540c413283120f641b8294859719f44024133950220f417d813315021e8c165483d82664c14540415582aa493a099cbbb107a0b2c0998a80907b0b2c54082fb107a2a02165d05915d60b2a5bbc4dd16f52bae1778a80935b356c4cbc4dd003d0b2e81c8a8116ee26b41659057208a106c20b899685972ddc81c8a8115d64154822852514ca3e2c6ad84dd05952e4e070922501c926b60da8a8082671ba40788133056e0af44d649b9a51226e24cbc1d720a90bc637482f1112923fe4898c371b86239447f84dd132e06325c8c4e50e210dee4c1837b02ad2e3e1819328971705bc04343fb81f20fea5c3c947040121ee083834310f52e1605181e300692e0e427933b27c52e06004805e96ff0bbc98248c780260b043cb438f875e37e404682f326260e3c4634b7b854e4f325bcc3eb0dc230ba5bbca811052414a571c6e10c92140c5714b69a7c651f40c64aeb8d562a065759044814f284c4d880f5014d1f4e0dc8d028c1b13743064797a52a2a0415542c7858e48a23a3c8370c76386437287ad0eba53b41808d7d0cde1b643cb836d06321d1c3e983e496cf35cc721874d19612d962928dca96c306e42224b5fa4ce291e118880082fb05f415048819102409455190f291031fe4809834f0c151346268888091e71d8465a40558a7a015230bc5e70c2d14a6239926c82db05b40444409948e43da02ac5dd08120154479852896bb413c8e0857923612d6e00e902882eb05d4071494f81ea253a5acc6e709b2) (ReplayFast.packedGroup 6 0x51b415184e7020a3362468c3ed098a3ad47de890511a220bc91182a7055e2eb48a9461b8016186a4a2c7ad05a9234619983ed098a0fa42a092df1209230e00c8f528f1b00647a143f1a4a218ec3c6865123560fc4440c33322990fc61f4867707e21ede10488c28f1b1edc44091ad00323d4c59a848d07d218ec31c878d1c85220641b87b78f6e19448d68881229a00643c88f5291030fa400c8f53264a111c44088c3a3f63b12440cad50412218c40b91fd25be3f62438c0191ead13f627e8998900f06f400c8ac10316082479a47b7a36a46ac2cb8b3500323d523b6c25903f901fe26e807e88770b84150423f847e10ea364cb011141183610481f5031e141e19282a7193d131e11884afa60e201c933443186f20b521fdc507003d0f0633e8209089a28721c8c02b04010d2643d8b8705550cfe3db8a90806700cc1fd42ff8eda4eac18e82a0859712bc154c6cf0d290756177889483a30bbc8f540c1837225b202bcbbb01820bc402b40c18d92131409980c1067e074482085251102461c8218c65099d0746099805703a2075483c81330aea19e4318920b11ce103c6cb41d58036075433c82a9179e0e4478441d58a4a18c4388934311ce139c6cb8f93261241da0e8c1d100ad074e20b941f0862311a0e8c13303a2074c33a867d20e240cc1c882fe83a70b2c835813303a6075483842cb8bc62c3c26e82ca83ab075c92d82fe83a711cc6bc8c9b098e482a0e8c1d10692006c0ea8bd91e02105c6ad841b03a5075633a81d50efe3c0a1a4c5250c62239c5ec801b09964d0c0e9c4dd003e3c120e8c52503a619f430683c104ba356c8168a33198e4e2c0e886cf088e0f943da869283a71494318891311ce006c6bd83490e224d0c26e83c1003e28dc8348f0520de3a54a0f925b04ba074c1c7c70916250d26265934309ba007c782937f20dd0cfe06086c900ae04cc802900f067e1c7c808433f871e400c00d8ef7118609441a4833f139d0e3e33e838f0e21030636480570266413c81b888120a20304468867910e2412c6598cc51d1d21c633c941d26a22f7c1928ef110e1234682886790182206c2ed8bab089a1374273904d1d1e3e24006896b058a2a641cb835506e2035a440c17d00ad0ff6180832507f91e4e23c81608f07080c11886848e0f1bb46d646c980ae04cc364900b02fa419433c904700363bfc5ec902b05de06dc0da91eb046206e4302905e82fb1bb4177817d195d1ac633c89131006242c48e823d167a2cc423c86b08b0b16149ce46c99052015a346c37b036918fe5f181b68c0b1f1c2d2d1f711ca129e192818d054e0a7a225c44d041247b40fa868d094d0c8617786aa85ff006c783428d8cf2234433240578266015c17f8321051a112c2d29025204215d433c8bd110363e1422380150a9330d45a8428d82660bfc19090250cf2400402b9015051a15242ba863f202a19e436e9017082e178ca0f84e7089a190c7c28e8d003623fc0068ef90372253a2a4d01b202a409480b81330cf218142f1428d85fe40540998321204a19e402b85490aea0a3431fcbab20410a3680a901d202e18fc81286791a020a347c2454985fe406c02b86e707d60bfc53f86388643015c37286a508960bfc19080570ee6220480a81330cfa405c2a48b0f204115260999015202e19f4383801e88970bfc364901a86430bfc80e80570dca0c84352901486431b940998549089640842728dad202e326c33a867d203e0c84809444b8c7a49f409987832026112c1908675203d1e0e33e844a8bb311cc0b045a58dba1a9217fcbbb05fd0da695982d4869f17ac58c42ff85fe0da402b8133069e4014821903d0cf206f461b921d128a03c21a7c0570dd20bfc2d2836902661e0c1a785d90cf215d4305827d064a1eec8f945d9a0da41dc27280f1054e1764828434f898a04cc8089009069e40323c1c2ff0b4a015c1b481330f060ab433c8575186e487c90e923128da03c415382c5244e3e323c1c6e9098a04cc80890090c8619e431891f111ce4984a368f83058a25ac19287850f3a346491a42ff85fe0da42d2805702661e0c3c982ac90e334747474793826615d433c88708f070ab433c863123e2239c93085db1b2e137428e8ccd0f521e743dd87828c7f1d7437480f10c1618fc15f82b906861e4c0ab487197562ac240fc6e90c7d1e4e3fa865e8d93050c02b463f8c160bcc3a445a580ae050c14a4523854e51246fa428d92d60b1454c8d7d05da0a321b4c36905fd0fc60de8b5486d30fc402b8369133e0ccc09985230dca16943e8827c8b4b1834078860b054e0c942d2460d8cea19f481745a5986e4874913902d23de419a291c4c50dca0c04192813316b619f41fec01f09ba47c461f91f5088e0ff40fa43f180ae0da41f8899e864339343e88e43065a0964123832087e30ccc09983f10cfa2d6a225c01f0c1a1d1a1f8c6e51b5a131409983f10032007448988e50c62494c8268efd09ca213c61f8413088e113474783ff9c0250621f8c63b0dca1d743d683010e2e0d1c5b443c189ba139400f9030871f1374272801f20190da61b4829484fb03c4179827d0fb10da617f805706660fac0998b5b0cfa00745d7844d1491050e299838e80af04cc1ff80572036112c8128143204501fe90b840680af0ffc03f900100ae2b940058793204240748118133204a)) (q (ReplayFast.packedGroup 6 0x183633e865a8b5f454475a86750cb5133608282070b5d12a6153866688cf1494665420785da081c116c0070dda03d46ac89b103c6027c01a4207803a081a112cc8f0f0627a2103c467040e089433e810500ae1bb411686a50cfa15dc31888e7073613344cb9180845b08b47e64467840e041400e936522f1081e0828057044a081c00e85770cfa31042334425800a026c8fd8d55084a01942e689f688cf15dc33e86ed07fb13145d583fd1fbd0c0633e8ef11192234c90e88030c19081e00e810505da015c18083ed098a193c03687731fae3b0c27385b1013647ec2338517234a25ec1578e4913f21b3c8d186770f8230fc2b38207040a12a2233c2ed1ade1bb408283ed098a1b648d1801f0f5a1b3c28984670d251b6633b83fc86030fb437684c50c9e3f5c2739469054e0abc5b58d81027e469400f87ad05d60b8438b83e50ab21b6428985c90d2508960828057044a0c044c84503889a4912180c301003a0ccc9b2913a86030ccc00e83010aee454c922844d0a923ad2180ca9905d626c431e86f10aee1abc3d686d909ba1fea112c7a9135a18ec00e810500ae0894199913b07ce493a116c50326d62022112c3330aee193c2739243088e113400e8b6d0dda131475a870d22a60f6c180822d044a0d1c18189a707c926b608289918666212e00e914a8f530ccc00e8fbc8dfb159464246c5841219f448986a11006069c34245af906e467a028d25311ce0fe41fb84cb099a17542d7853d094a0142357c01f22a51196a1a812086f70f6c44984470d8a1aba176c2ed06f60064082846500ae349415387a9037a063400e921d10961bf23d4c0190e1700747aa4595803a2d5a218d20706c10bfe31d87ad0f522854a76870b0d250bb6082846500ae0d4496c8d25145e1bb40d182ed003a04142328057145e349496c835113ce006418882a70dda1bf47ab89911cf6182c2a48431275d0bb66d686cf135a0bfc1768899111e51842ca8a792556287a4f3c6ed0f5a26b464693ae85ff026417f49ad8dda2da43d683a30f2923762cd81151a4a4b641a880cb157e1f5618887b505a90dee00e89e6813302641bd418188e60602232c01d0faa277c23247d588ca101400c8f430032119408287d50e0203fc7768f551eb213c447e81431eb51f5641b846483ef360415282a7064a063443b81f68b5719f40fb43898fa216ac44742e787d649f429988ad05ce0e222c2c6eb0b091a2e25a849284fb2a6413e4465803a11922cec6ed0c860b1454c87ad11b90bfe3768dad065a323c3ea8a8d25560bfc6b9446588ca230a2a4c6ed000a03d46ac8b85136111962ce868b020a167400c89ad01fe279c2bb8f551e6a06f433e84651e862eac4fe86df1eb1119600884650a9127f633e8bab1eb2007c18084dd064a490c5ca87fe93cf04145ab49ad8d1626b453d8f42935b3d4479a867d0aee03fc3768f3517560ff47ac4999a5be3bb22cec8c50b39253e36f83008b3b16743c64857855e1f2a381c4e709ca3fa22cec10500322b047a88f53089a15dc9228f59132e490a2c4c67d0c190d4e2269458845f3b1452a919e820b1944082822f274504162c4810506a60fa42ce805d16590d4e1a981050b3a279c59687030b120a4c117801d1d8a162c8d64353820a16744f38b2d0e060d4c1178295803a4532082c651020a08bc14a4589803a08bc2c4859d13ce2cb438188c28b1304145b745639cba2ab42968531150d0176001805d25a50d061fa83f9082613742b1422f983e00742c483e9045e2cb42ce800302a24b4c1a085d11a1916262c493628d23116c596422f845e401c2c4c19707d24b7c2c486910b3a2cb40b28a568d2308bc348801d1d1d1a4600e8589045e1a4481b820907d24b7c7c48bfd0f8212348254691845e1a423f3c1e326b9162600e85888dfb28bc79a4691866640a21a9c59d165a0d4c5de81210d22059c42b43b187d20ec4001458987d2000c11783b116dd08be262801d129e04141178197214108be60f81052166041411783e9216e123496f8bfd1f3108be082858907d2000c11786fd1d3a42ec30580f1064a0a9c8f1887f105a366c27392228dfb162411c86770d3a1bb41f48721100230dc1928901054a327c37e80c5217108be082822f216916261999090845f041485981050c9e0fa4117924f216e2c74251c48d133108be0828333212219dc11c822f21764cb4305422f820a0ccc84882390cee1a7407f872107d2000c19990910dda366c5fe848b045e0dac3f3932d0f3508be1f492df06660fb42b28589156a2eac24290b908560f6c00f8bad057e08bc14784a2925f137400f892e929f00744a7499f89ca02f24b6c3030da6224a4a7c10526c51b5e36b849891a31bb417683470549041600e810483df03c430582a7064a063c43b81ee87e3001c1f8480780724904338441981f205d21f8c753058a4dca082c33307d247ec403896d07e2494437684190c8a253c08288d0900f307c928864507e225b4403499989ca15c24b6c3e90e0d253e4a7819707d245fc89d917d264a082456a844710c6205c96f91fd1f99253e1f4894f22a246d456a88e50a824b7c2738fdc929f0fa4246857109ba007c96f8890900f1e341f4801900063d5440388e50a82001c2738eec91a3162c89d410587d24b7c46882390cee1f04a3891f7041220b447383251d06) (q (ReplayFast.packedGroup 6 0x2e2236cc2851415020625b80808d5f171c3e1469f8dd24cda02ac18700a905e6274870c80df05e4037403b85de00ea30bc61715650b7637382dc8ccf0abc27880ba8b5f19e433a91328b3b15ec5ce4507868a0c0a27fc58709fd133633e934c8953007c86b43fd889a507a1e0d1ff06c10bb600e805526c509f68fd8e8283ef00748cf41a7a3f63aca02ac01d00a903262cd93fd013f03244c84055895201541f592df013e069c13e88dd020a0fac8fd8e8303ee2b9475d41f782863b34380869f1d95069e04f83eb034e07dc8fd8ec683ef069c1e0409f86660fac04f91fb1d69027e19981a711ba04140a1805707d6027c96f8fbc813f1bac572913b1692454c3578b3b0f5a13741ad8c8711b5015625481f70db201541768105013e015c1fe8921099a45ea04fc055034e46ac0de82ed0a0e027c762800d0dda03d404d8d59006a26c4a12828b08d64c2c486450781fe46ac0de867d013e3b14002809b0cce080c3ff8325193e4a1c18882eb0e1107de08281f700ae237428341f7895219d42ce81bd03ee141c25483330dd60fac34e85af1f7a47ec75a86a522762d2406291528b5f0ccc37583eb25d63ad435285af2275141e2ce81bd095219d436c81f78dda08e40fb82d7035a219c435921d23ea063428391e28db30154440459d8952069c199914f0b3a0fac8fd8ec707830f04572917c8b3b069c02a91aa89530414254833322961b642ce80568db303fc08287530db21d4c1f581bd020a47ec7618ad5041221744318861120e205c48889df1fae47f42238701234a0abc47e8c2127c613748bc841327251d4e02a8105233d1b660a191a68b3b015408288dd233d155e92b808e8aa315dc03fc07f2469034607a8007149e4d7430e85510aae23d406844a9834e04148d04425a3f63b4a1fed31b12a1015600e80548603210c43140558666015213ec1bd013f19f43504055918a0154082913b22f20bb408285b10d8a0ff202ac09f060212a413e86c50cfa1b9439084e70156069c176806d020a1fe417980f10b62015c1539243088e10940de922703ee2fb4431823917be239c61d8055099110962128ec684fb139c0d382ed020a46840de87f901e2015c153946917da09f476144a9820a452c2ce84e7034e0bb48a78eb501e206f415387fa8603027c18082ed095219f42738105246a16c62b28577279e015a254c1a70602139c26282ed020a469c8d088fd234a1d4c76191a1234e23f48d281bd01561b6404d80050b62199c10188c108260ed44158c5b064612a23a9c6ed015600fc3d48057003e1eb4321946906b6321a2cec4e701560bb4082803f089a490c2bb899686031bb427381a705da04148a59155229e23f40de91530d5e2cec1ad87ad0e2e0a9c4028bed1d6a09f6209882a813f09f404f8301227619f40d382ed020a45f40de87f90c16015c19285770ffe08241fec9a71d750c0604f827d1f9a44ec33e81a705da45f48c181bd01ea1a8475d859d076a2bf48c0409f860209f41fe885b0ff2069c176810500ae15dc362867d0dca4cdc3a988d107ca0bcc0788a99054e027c0de922703ee2eac43182311d962f7c6499200813f3b1c003809f01ea4be41da8035038e509242dc2ed020a1b9499b875311a20f94390894b01ea0bcc003809f00ae00dc0728a990aee104c28e923f22a50ff67de82ed020a1fe402b85770d8a269c741430184fa0c041fe43f1837a1a82180c1a705da0c041f88d2506a20a9c162885b0cfa24d47638ecd133e3b2a42dc9351d690fc6180885b0cfa041402b857705da2eac1f889a78cfa2ed4489888b888e222c11743f187e23b2a42dc301034e0bb48aa914f1d6a03d40de83b508262e0c2ce91528603069c1808d25099a0a9c402c44d229e216c0de8c6e8603113408280570aee0c0442d924287fb09f40d386ed1f7a19f41fe8d25054e20147ed43fd820a015c2bb8fbd0cfa0ff24cbc7a900ad09f60829179034e04144cb8fd722961b948d0827d037a0bcc33b823903ed09f637291a305e61f4413e4997834e0bb4082899700ae269c7eb8351126a3b0a4d3c03f0f52452c1048d25054e0b140c788611222469c8d094732349265e0828fd7132e469c0d382ed020a3b0c8d081bd01ea0ed42098b830b3a46924cbc0ff007e069c08287532296468456a88611222469c00380f507e24cc48d282a728e506be00e9178834f069c51781ae8193000c06492d293234b4c2e6835c92a312ac3d4494ba5b20bcc8aa493582ca380a490cec50f0646b2469c01d2275216e26e84e50d5d20de2e4851290570ed4a0c80eb03722482266c20906a2113426645298cea14a20d7c2ed045a0bb40d781a68ff706345f68863082620b449a83b4835f4b64692831102ca0bac3d4809d01361fec0d78086899b0c042668565102e4edc08f47fb81360d44a0c842b085205940a8895718e24b523d4c3511a4a0594a1b837725a91b661a8919f22963b0c27386d90f074b64692831105d6027236cd1a30cee252c0a841a79776069a2c4c82b243d133643f88630b11081e2c28a12834f00740d38207106e45ea0d3c333020a015c266820705da20dc8a6867d045a3f640d3809b000a199c101885a845f23944018950834f3b14117844d0412069c8fe8aef0315199e0318a9f10b108be762822f089a082457f43c187822a0418045af8b5e) (ReplayFast.packedGroup 6 0x2e209bcbbb019a02a41598a6f000e03d4239800302ca007433288f50c6e04dc96e88bd0a3a3564170936907ca104c3f38930856702a44b182b30a1235ec60e908a856711cc0b2866505ea1fe4988851d05662ab217ac8e3003a2c42054c42f0152357c02b40a985de0bc417a845101ea001c06192f925ba25a42f988852786189442380a888a319d42178d0115690bd66f582f105e9055633a8710819b2eec06690a321262bc433b82ef0d564304a38925314b234048628a991f35033606684511ac22eec84783e905de006c7868a6102aa268a066c0cd08a30bc456d8788819b2eec0668bbb14fa307c37c867707d200745378e9920021d746bf908d25be207c3768b111f2a0b5c15288e3024a09a4192883f08a1207e60f86f90cee0fa496f899d0a4a207c9a1801d1d3240045888f952112237c27388271c3e488a53ecbbb0df20ec46bf8007133a207c53782d701a1207e00e8b11211a238449d881e8df319dc1f48a6125be1be2530c2ef07d235fc55b826925be05bc3918fa119351c8e18194468df319dc6808a6081a3059413440cd819a0bc44b140cd92c642b460f867705de1aac85386f921560334388801b0dda4a247cb8f0f285a226c06846f985de511c00d8f0f1afe2adc134816f06050bd617786ab214e0334a2386e305720afc15283450036226c1f28a7d1e1d09a607080e901f2008437c853681e70bec07989270e460b9401382f502ca09a2391c2fb0e46249a332d1f5119a19942b28151064a0d442d58239210615d48464b39987a104256dc3e915b52c9e16b881e963b2a640974b119f2a422c2738ce2961f04149cf4b018cea11cc178909d0f9e397c84f8deb20052bce6e991f6937b1bb4579403b85de0bc401d49858cee11cc72f899c8a13182c3fc8325137a261400d85751e3900ee01d92dd25f214242f94aff8f9e3c72579c05721a640243de828d86620a324decf0b211a15d44de4ab585e211cc7d187cf1cbe3e946f5805694df00749cf43d788b63612095c3d7025521e62429272903f1494537477590f20a923aed0012106422c2bc83310a4a1dd2097c81f01e2182c3b1875d025d2ab600e908c915f006c78b467f8c8a19fa0a4c37702911f7e22d84590fbd1e263c488af216241fc08290bd0cf619cc84890b7155a2ad41f480ab1b36000a55ad0a1156a42cc7cc8b6317f92ad649a8b0d147e160c803832506860cdc2b2858d10da2b745798f990ece42e455a84f11d3a48f415382e125291d9e3778766955b116c9929362915f2bc43c48aad003a4214457908315fe38dc83e8f9517fa12349cf4aff88b64c949cf48af8dde24d4800840520fa1944846867b20f62c3451f8343066e15942c1858d10da2b745798f95115e1d9e32184f905721d9c38d48af864a422455a8a67115e3a6257ecab51a392bce377827f09f60adc520486d8fea21b2577cc0d2596117c10f8b3e95bb2a1c58a4aad803a421c33b867320f60ccc846467f88b6523c1e185a30cfe4e524d1c9a321b619dc84f49a38cf619cc84c47898f12268c55690b0957f1ba43524aad957e2ab48594ad5a43e48c42a2c4e70a8a51b2568c3e9115a48e407841778a660bcc0bb4abfa0fe24d48038105217a2afc5688e371f312b4690f884107d200647888b350aca48ec8fd8e9c957f0c941988b0d2121268e3c489a315e12ad6606845f2596298c10f8a6d8e662cfa4f3c2e313cd268e536801d032e41f400d8f0b13464c92559c4fb0a551f7e59c8d148f131e243ef8a90956347d450047df8f121f7c00e8aad832e428431888e724a635fc5d28d9a819b42bc85690ab0a4a033254fc2f317b51f7e3c48a910fbe1e2449a93a28fbf1e243ef8a91803a42c23efc789152242cc80390b70fbe023485d47df820a42f48f891f50d661f7c8484a91803a1e22546c485150e11023c4d0810f12420c0cb907f20fa0fa46808a81a5be3e523c4c651032e421c498907d0f1202363778533011a136a3c4d08d2116370c26e8df9264e14742b28b970f124d4253fcff7003e3fe2324c64900fd293e2728b7a94931cc410049fd8aea27f230cc44d103504a600481288aab082430c40a98aaa18740544a33854e2bca513c1230cb9287e2b28ba2943b4d0c88c4a1388f23022505c5c30b8e2c9a4fec44d2485279e15c82a0939f47dc9058231162117c633d85f0936b113461f8a811769159e1578566889719f4225482b9056317a2d7c5af222e19cc88e49b1a20619cc87e49ad991e289c72149a790a2424a4d0c7bd1c45267e0ec93da932f19f44604991944625462e786948aaf08c42358556929711346a64921a3ee487c4208077021d23064608be50cee471a3efcb0d124228fa19acc4d066a1f7a49ac599147d2486192856526a1236e235849a91a319ec5e0466b950a19aa460c67b17c9220600c8f4490f30a84a16886b85aa0f241aa4867843207f2430c67d0cf2452242ec32510f1216e33e86750cf245ca428c67d0cf2427a402c42f100920ae33a867921b5201633c8cda84970f9412589ce8fff196c73b47fb8cfa19e4879470d889a1c32343c67b0d0d1f0e31d8adc834b127c0d2477d88b62682077c45b01dd1cae1b589b48e0b0abc382424f87a61caa121c24f04850eee56383ba89a31704268414391da050a365c45b0ef9116622c86ca8ea712cc428470d8cf2)))) (q (q (ReplayFast.packedGroup 6 0x1a740548249212242f41f582df20fe08e41bc8269214223b485d91fb00423a74235844d04d509a611c869d0152092437784ab013e0594476856504d242ea1bcc2490d3a02a402e90b085bf20a4124c69d0491009e2548d7f076e0bbc5c98027036909ae1f1892306c1066617791dd28021e940cc829e8493141c19981cf21660924283826b20fe42449b190b1047219d47cc85b10b0d09ae0e78249216219d428390b31f3209ac85084e705e20b7c9bb900685bf1bb496c83511a4a0b7c9d7835b86f22512135c2490a0e073c7cc83e7216219d437690b309560bc474e86450e0e37ac803857717a242e44a7801f0f5a0c9426e835b190e48f2124c5070666073c283909104923c4411e8677020a18ac83f4249839e424433b90b31f32092456a90a08493073c28390b31f32041483f90910cee4a24a47856517a242e44dc826b05de32bc12481b10f1618bc3654685977642822c3cbbb214251b447191f5119a1a147788acb04062c4c74e4581803241fa28ccef1241a48ea284d23b24ea300a283c1cf217a073c8598f990a0e42c45dd8cef2141141e0e790b31f322eec850867315a90c0e2f4859e84873e54273907c8043000c99f8957050e00842de8264839f0c0c054c0a90666141c06680a90a124e9c53786ef05de1d5c16d942d0686090c0e783e48a131bbc44f82ef14dd141e0548507085e033404688290a12031c02b801d0b02233c4a988cb123a19d4239908b134216cc1f140c787d6000c377834d0a32059471a81510232031c2c3934f06ee1cc4709450990522ab2283c5070a122bc2332c3c904d51426066808d0a1119862ac87448a13141c28445ed947e16342c18a8d0ece0d22284c99d019a02a45868325147e15949a88aac8487499c3ab82428a0f20a406644d5824a113453543bd8af6321219ec7df03d503360668303815200748438bd9115d033606680a9077a2ba2135c3d905c21c8a066c26b067a02a4199882b019a1ba4179889f00ae40245d58af905e60bc48628b1d0f11033619980cd09aa0c0c02b8bd9003a420472f908a86070ccc1a6816502a204642b285c71756167c2f48303218a43743e790de89ab0ccc23584732192431c2929343218a1b8c1818057201250e4a2d88e1064a24ec59382a486071b8c44f851912ae4cfc1758287060509ae00d826a8953303ca3a834d20320bbc40a829e84d70cf413580a906663c74339842f07d212a478d8aa31dee15e45d58f19191a0bc43c444a986663c74339852526863c643718a5315420c9477b857919a509ae21780a917b21e2419983e904d64b7c097426b867a02a41998bd90952016c5ec8333003a423484590010f7a14942bc934926860c941359088819b006c06644a98ce62ab224cca63043e117c96585ed1c890ef65ec8ae6867b2eec9d88bbb01522f644b1405b87d2000c1a6947502ca303c08c833d00b650dc13d873086f70c94135c6e314a508b63718aa083d734541e180ef1682126209bc3c707a609ac72a40cd9e362bfc78940a9819a02a441489da819b033405488291ac1017602e813707790526370811389f21982066c0cd095229ba066c11308e610bc05483eb1776052437781431052135446e8057003a033422693f91192233c4089203108229a4842822d1f2a47f410183350aca48ec19281eb05b60aac9d7837b0fa91356217814308e613541f591fb0dde1bf404f44d580ae0074846828d21150cd6375938d066a13620a4c11308e610bc0548bbb0dde050c856814900ae0074146907d215e0bbc9448caf285a226c1928b5e851b1ef42bd828c829305244b1411382262bc4254c829015109a66258325286e0aac1bb8118813f0fac04f84d88293277c0b286ef05de1d5c98382db285a2adc28382d481930fac06441138152307c0a48935274e044c53793a70dde0bbc9838269003603841538e751dd23bdc07581250f8e20bc05a4113811a1bbc2cb8cb91cba2c3c089853105de4c1c3ab8713285e4b7416a43358226172c3d6880a8293307c05483eb0ca24b7c1de808d066a20a44ce8aad0f7a19dc1f58149064a007406690011f2a28fc2b284a882930fac155801d019a40047ca81250662052459b44a98f0e49d491d44518f56136a1dec59902ca295c3aa40c78556031c08c42f586e20d52134c6ef05de0b6ca1683bd06a904e626e856523c901761f5859900b904de1f58599013e4b4ca3584d502721d6202ec05d0ea902a60548bbb213204dc866867d04d2276a159c57724ad09a685482ef05e21aac86c90d50a4a487c3189231117e074c26741378152430c4ed80a9177642a486682ef05e21aac86c90d5082e09a44d181371a7109a686682f12152006c5308f16826f137427284a8819b47ec74c40a981522b9c0549095019a402c33b82ef05e2434409b90bf08e616744de90d3054a50b4944832511362bca09bc0a9212a19dc5dd8e37214a0bbc35590cb082e04dc574818185e20bbc6bf8ab704d205bc3914137a14a24cc6e140cd815242545dd90a5019a2b9c1778deb0d56434c865841728e21ac445f8f15157a4da2066c0a9212a42fc57383b121a635fc17782f121a203443478f14815303340548b011ac102a6066842f177602a409b8057030215dc4c288c9119e03c4179860b104e21041538325003a043c83e815325ba03847ca80eb09ce) (q (ReplayFast.packedGroup 6 0xca419882f104d646b476280df0a3246c2135c33105e209ac14682fb26950a3676e828d1dc10bee4018c2684d71de4768425b87c645a41948bc11dc5033603f81d1060501fe0e88bd905e2030c2c3807f00460334079825b00ae15e4135846706522f6407983b684d72f6407982f11572170c1948bd901e609aa12dc07f0046030c5ec80cd0b0e03cc02b825b01be2eac98491be84b72f6412d82fb06530ca497542fb97b203cc17882fa8957252c75a4467a2aa45449a88bab064a25ac8a940cd9346033480390bd0af22eac1778a99217101fe06180230b0e16c402b81d117b20bc4079807f08ce12ac8bc913b22fe16748c144ab97b20bc419484ab25d609aa255c5072279119e8c2918d233231b48ce407f97b203cc17880150956119c2bc83b70c0a01fc8a546059572170e8ae85d922e10ede2bc82f1066209ac1db85c30ef23b322e1c5c30b3a3b222e1c3310af24d2c43f884311ce043ca1c81530a3a320a135c2f10b8609ac55c85d91dc9170e1988ab90ef23b5a233c0f308ce0bec12d4467a352322403fca1100fd0bee2e1857708ce0bea2e1cbc11db116c6061858717b20bc480485b103a2015c5ec82f1019a42dc84890bb0b3a42c22d8d0c921c242f442893468b0f38dc0114519a69621f46014507a2861f3c8a3426b86624d2c135887e8187030c01143e397f22fd4054c0a91afd0d7633d82091226239440192648607033485940f390b62302068c8ef0605008e5ec82f1004603cc1ae91b3229a46c4068805701be0cc49a881d123590d761ae80f30046452c7de915719de0e565dd913a86bb074401180f306ba0e54068805701be0cc444b833103020edc1988cef07c64d4476484ab22fd0f8e76684ab23050ede8d19351234d0e5601180f3192e46a47f180d101be2f448df86e305de0a94a16832506aa05bc4e7435d83a20eda079c2f101e509ae5ef88e715ee32fa12dd15f1abe45ca079c0f3004609ac02b825b22b245a41de81d122c5096e01180f304d6015c5fa810304b60d740e88395066215ec1f18507051a3fcc0c08ee08a0f3fc40c08edc87c747ec04d800513ae19543d282f4872b473c17781b7036a08c40dc8604851b11cc146435da3860cc4177863e84d703cc011826b00ae07441ae885b08ce45c42ec917686bb45748af88c1157109ae0e8802301e6096c4cb826b00ae15dc233835d0bb23fec0c08ee506f30ca48fd435d8aee0bee64291d684d704cc13591cb1fd615e45e889a9239109ae55c91c71fda0bbc50886ab04d612ac00587c71db21c4440c820909ba4ed48fe425b83a20332079c02301a2522c12d816505f6249c0798395113613d429a8089092223bc258859f0e6a0d72068c2ef01a20cbe00183298c6e0752135d1c5239646347f6852514c9097e2e1859e8367026c002803480470bc4011418987d252220c0c209160d008e1358d7f0152008c64a83b7030246cc8a69047236246b43de83310f8e47cc401856502b608245318ec4830335fc0548c95030246f47ee904b0af219fc91a84e722fd06066bf80a9192a06048ab90291f7a45543de857923e62f44192915305de06220c0cd7f015232540c08b5d1fc219fc91a84e7230506066bf80a9192a19fc61b921f240648c40c08b9f1f122e9481b41819fc62e948c2402384d635fc05481cf00462fe40c0905f22c6473c8f891f502b6082460f8edc830335fc054802317f2073c135818120c6459c8e991f123ea056c1048c1f1dc106066bf80a900462fe419081970366458489f85e3030212b20d9c1971afe02a4190802317f2073c13583e9186e06cc8fd8c37240647c48fa825f0662056c9a882090aca3b6c4418ebc84bf2f0474841b3a32a3fd48e6870503024742011cd7f0152073c190826b032e008c12f917123ae19ec0d9425f8a4a141c12f832f14ca0de2011c1971afe02a40e7832104d6008c0d986730cee45da0d9c3e307d206cc8fd91f123ea0ca464d84e71d120b7c7ff43299d7e467416fc20902b506ce835904116123e42011c52506521494135802303662ae416f41b38a4a40b47c38a65204d008e292921f2462008c6408a62804709ac6bf80a9039e149490f923123e2204c48980230a32133c388856509ba110c22381b31ae2139ca0f8a7e83673f54760820923f9008e5cb82d7036a06dc011823111b606ca28cca371d2d141e283871109ce466455c903e8a0f3ff455c8f8e87c73f248b68b09228d0ede28390b686f33f1433d8ffc865f45ac33d91d4865319cc33b82df9f9645bc532914884d70bc46bf82ef01a109a6335866c84bf466433d91428153123412f80a884932adc1f241b3811202d653992728153022c01181b28043008419982490d3a02a401082df20fe04148588f9911ba401c84886770dde0fac8fd8e9d02862b9485083350aca146419282db05564ebc188835a80431a7405480211e220b7c2c0402184921a7405490bd0ce63e641f5802123f62eec74e90a117b2031c803812504d215ec2268ef10a32232c464832506520cbc49d8811104e0b6c155804b23fa0b5c17982a704f242ec05a87bd02b21cb2134c69d01521bbc858826914a628fc85d83250aca1422134d0b10f12193c4e38caa8043092434e80a9217a3e641f590910042401c19882df20fe1acc43f884323f63a7491d85650af60ebc51e90b08043) (ReplayFast.packedGroup 6 0x1c8c78c803b17a23ba2019c027275203040138033032e37ac129868d05de0974080803b0e46006c0ccd0bd21623e6485c857517a100ce060800b05de284412e8101007606d40db872300662e4a060c027039e3c4401381cf033242cc85b8303214203048038e37216212a428c90908183009c71b80c08333009c0e7803b060503064c090b080fb49e425740518d7618e2013c829004e01440608f5f05de066403e8f6b1bc205f40da81b71e722fd47b881b904621694613407d85e23dbc177847300fa3dc490a849a80fb0bbc3768caf00fa0c9423b8f38833303040288f528307028c3d740c18036014420d8051004e05f48cf91b305de19e406091ad0efe22548a686370f6e48ba060d1b30cf21a8c5978383229902ce3d78fd880a303040be80510166060c0cc85cb05e215d433c82ef19de2eac77a8a991ef9066638f81990aaa2bac2d341998e3e35ec7bd418381820144013817d1ece0bbc1788f6503063cdc3018a8b06f239f20c1c77f095219ac36b40c180a205f47ae80c10d2e3cd2060c05105e23d6c059802702fa3d447ae85750cf21dfc7ab935119de2eac1928eed12d63d62028c01b0182009c0be8051192e0bbc44a922f0c6e082434b832880a302cc01380c100a205f464b914b22ae0bbc12e81010aea22540da87230c6e06e48a9891709ca3ef41d983e28183006c3bf8051833202cc013817d0772014417784a9243e22540db8b9300ae48c437180f511224e0a028c4530771009e0598051004e060c06082f11edd03067a9877f1e72075c177825d020205f460f87230181075e39083e915be075a0c1c01b03050306263867b11a23b6c76f841701821112263d1cd23a23b8c17784170e9e08240da81b9149a062a0c1c4c7004e01440be91b30cf60bbc508922f036e080c1048ec5181a117c0c144c780a2009c00d877f229911de33b84c70f8d106e17891b080a302cc013817d00a211dc2b8841b0b7e13942e5867b0bc60bbc17886ab1ee9172e1788f808b7f0bbc178825d02021c8c7be441b8a4a16fc20d84170b9619ec9a145cb86423dda2dfc6970b4f26a47bf45718ae20bc43bf8f3e8ae315c420d841705de1dfc3558f3a8ae30bbc12e877f02021c8c79e45558efe3d0223bc01b00a305f401380b300a23d743bf8f350cf60bbc12e8101036a1c8c0dc8f591a66239451b86a71cf629d4776405182fa009c05985710aaa169c27280510cf60bbc0db81b5046206e42d28d3280a310bc71e8e4100a20bbc60f8863036a11dc76745a78b4e19ec177825d020248bc3918209183e3b2a2d3c9a9237d15562aa84e501fe169c198857927062c7c47180771561169e17781b7036a2e4c0dc80eb01ea240c7f145558aaa1b8c5088c568aab15548df457182fa009c059877f05de284412e8101036a06dc39181b922a613948ab83e90b4e40a4699857111ca120c35b818d03161a9ca0882a704063ef414f87af067226422d3c0ff0af22e4c48b85be898f47dc47284c6894f0c949a94027804e0662059c0b317761b2c2d38bbb01661ac42e58f450de63d240be8f4f0cf20bbc3bf81b7036a129c79946f38cea11cc3e78e5f1e9e37ac77d46d79572015a129c253181d169e5dd80b30b4e1b2e00d8f468b4f2eec05986b10b4e172e1788f4c8b4f05f47a785cb05de1dfc0db81b50b4e3cca2e5c17d1e9e14947a48673172e1b2c16b8f331516172a365cab909523bea358c01b016516c6198810e816702cc7a185b11e6a23147ae86978cf60bbc0da81b7094f06e411884a68b631dfc1788f570b623d743398f5b1ea6065c7a88575186e4d4490e832505de0a7c15386f28b631bb41998f350f8e239465784af064a291a059c0b302fa2eec8c282ef0efe06dc0da913b0b4f08c40dc867b094d026604c8bb6894f30dc8fb921d094d155633d83310af22482059c2f102fa02cc5dd918522fe45e43c9917a88a719cc33c91a2877346f48d48b310707159406f8383069a0bbc0b38a35036902ce0be8197230a45fc8bd9183016644ec11e85550936169c75d40b3a30a45fc2d8923123061ef41f490190fc247ec80c83e91d76114c25492df206e2a0c2bc812528722d3428e80b3190506668ee82ef0e6e28a41dc819882631e3c5a081308d1b21444d3867b2191082e210820a8d0f082421e467f8cf22be2335c80519b619cc7b045cb983e39e227ec1b927c5082e2e587411556116c105895909f9172e1eb87df0e822aac22d81310416172c3dc877d07a62c8a285c42100161d04555845b0262142c10587b325710bfe36782fe8ccf080c4ad46498c761a5c4f486d68c7f15ec91d43b987724b72315c59908a118163248f588b874c6c7de44518dc211448f245bf81ea3ef22d8d45722fd16766108a971685114e96f8fcc83f307e44928686841b114c106458794e2190c57e41d783ae1a3228cc23d1662284c4008565089a0c9465e8e9c8a1f00442df450b88421eb4098450782820f92233c0211f3d0b461688cfc87c74bac75a43b788d62552194d1fb1d9d0c0e01090b685f70494333428d888e0f02135c61d1481096e1e982d483a315940bc402382fa008a0adc01f0a16143c546859310f104c636581310f1d03365898aca81872f7c997407fa7064b440ad402397b20334061807f0b0e015c01181d104b609ac8a69163077a4562135c25b07c6))) (q (ReplayFast.packedGroup 6 0xcae4ab8089049e0caa247c221133e09920b6c09b091e05b209ccc3f02722ed21fec1dd27710f8e5ee8ffc833316340cc43b986ee2f5a1dbc3eb13a10aee04d8151076e255a079c0f3056b191c1fe81f925ae1982108d2f51455083e00785ca83b719040ed819d051e09a20fdc85d0c1507e61a382eb250d053e00e8fd681e7053c07982c3041d053e0a780f283af191c15a875d1be9053e3238219001208441fe93dd03420aec6fa8661029e0d0c12b81fa82d70d3408f415d803a2dca0abc01d19b903ce1ef80f310962e040ab80f30cd64df45dd84ad0bb60f8a0abc0f326fa055c5fa916502ba3adc3358fc122ca08ac46c84470032243479c415d8cd64df42ef8fc082af03cc5dd914917024df489f866b095a176c89e40f39702055c5dd866b02ba075c0fc870301e63f5c7f486d70c62494c6e18a5908263f940f0801928323bba079c157177605740eb866b03f21c0c0798c97234a389471491a9007e4d0c5d586cb1b86175429e8569094a281a079c1f902ae0574680800f0cd603cc323830f0456386c15d82b507ca00640b5860283f34df45dd815702ba075c33586b122f23f3c8c484e917a21c4466a91872316147454f888083af19ac0eb81f9003a3f7c3378fe283f30074273867d19de003c61f8019088e08ac033809b1eb9075e33581d71f9a19ac6a18d411faa3f4c01f81f909c2138c40d8161093e11c42ad41f98bb63f520ebc1d70b4905ae04d826102d5075e27481d70bb646120ebc4e926fa19f40eb8711246a33548ce91870a3a00641798bdb1e9d05760ab8bbb0cd607e43c9815d1fae3fa436b84ea82bb2eec0ab81f90772055c3358bbb03f21e4c381937d0a2e0f3c33d88d9101e48d466a8dc3104e24042b685690032129429e8cf90fda184440692350af204cc2b684eb1ea205740b2800928751e4e5dd8157035e07e633581f90f2624a45df87a5803a3f8a3c9c79307061bf456647938cfa13ac3c7c4e70bb6367c61f41f98cd607e400e8fcc83f307e42d2c01d230107e627485db0d2d055e5dd815726fa19ac0fc81de87fb0ad491441f9a6fa35d49be8bf10f1e328c9be845311b2203c223920303f2299c115890d118507e61158019121a3da20b5c08702d621620abd37d03ee4df4229866b26fa055c0efc01d1fb1055e1fe937d177635d49ee820309860a9c9be8bf102ae13c446c8dc314861f0422684130e9a35cc76e4157a7ba080c335937d1d7a055c81d9187160d055e00481df27ba1d6c10183450b4a182c7a3919302ae07e48c8478fa6fa4e5a2d2c1df0c82000c31b878f286e0d142d241df8c820ad40ef819e87fb19ac9be8bbb17e20ff43c9845287fb3f6474383fd1fa11e4e9be8d7526fa1e4c76d85df231d1e4e9be880f24064e5c46c8a67089a3b121fec3fd1fdd198632386608f1f0aeca50478b8dde315a3c3c2eb01d11dfe1a7852e8efb19345ea4767889a19e446c475d851226aa3acc6790af64812330c3e50eb6267a28dc3990ead134626886610a351d5e1f28221133d1d561a282a48ea348ec9468854879b47c431888cd24a60f323a2c01d22a51d062ba8b1a8e6f4654671919c8e5b13c42f14713803a3ad237ec44d0df3139c5a784768de7165c19346db832220da36bc67b0cfa3fb2365c80f09e21d42360c48d135919ae33583eb1985055e0f081568d6321844c9913c8d5711d423c917e829f1b6c6f2861f029e4aea1a7c6150bce0d3a351c1e1130519ae009805f0cd5089e00982cd044e068234bc01d23091a3617583e48cdf15d44a0466ba6360b1e16082c6844b11ac11245fda4a62f7c1e6c44d27420f320abc983150a055a2fac01927d517ae0098a248b9b113435d45cb84420672163c647058e03d4323801303420c3c06780d504521d6c99885cd0a22153c0b380e28b7f09845c545a7a666067221fc43f08c217dc44e45a58eb6228a2c0c01d118515c633788f70079157600e91bc8aab323c2fa832c8a33007476744c794f252144c84131826247e41e987b8895f007464a44a9803a325a23bc5751595114e00e91b288371fd436043e3803a455a1e7c01d23510ee600e91a4870700748df4303839e0c0a1bcc6dd13cd0d7e56881428653001450542f197b200ca172c3cf006509760e790b684a7008c8414027830e009a011c0230065092e157835e80d30fac3778068807700ec01985fc83af13a42ed41b795be1e220dac1b509121b3c31d8157130615744b98a8717d226920dad273135a17ac7214199891249ca0bec00b0415040636780ee8183323c196848925f61f8a034cdad0f1100ee019801b0b0100ce5dd8027006600ec4148f14807700cc013801b105242ca019c2f1098a009c06080331e1e00ec77b802702fa1dfc1778f1d1e1a225433d8ccf0dc63c6201dc0270066131406082531e1a3c3c78d8deb04ba0bbc1728f1d0e4619ec78c84e50e22009c7888033804e00cc00d90ba8067006c26280330182009c0be806904a61a3412e82ef16a600ec172824b0a3a1c8c19c829f057a3e8466a4069898a03043bf8027098a00cc0be868d0182402449580270d1a00ee12e82ef05ca4be439181988067006c0be80c10066009c85e90a10efe424433d82ef04ba04043558723216a42e43a78ad5168a01a47cc40338182009c0198f15032e3c4c4628f1d0aea19e4177825d0202) (q (ReplayFast.packedGroup 6 0x3cc43792df06d102ce059842f01e61ba4550805701ba15dc318884311ce133c30582f30a3a0c9415980e881bb014c059842f0dd22a8402a801d026a043c06f920b01ba160209ac42f01e61ba45508057157e007402a810f1d8a45ec4a591b2821f10bc0a140dd88d62222059c05300aa1ba400680b3157e037400e80190ab63cd206ec05511a6007475a861922ad02ce006842f003a050c8a640538dd2003407981a30076014c3c480b304b203cc01d8c8f091a2a42059d09307d202ca061c76319ad014e02980f30076003406e8af5001a030a06ec0f30076030c12c926f1776007474e90a10c3242f2061c0f302e5014e006805301e600ec0619095217e09640828964818703cc0d180688167193c20f863880a710bc079801d028642ca028c24d2721004604d80050af60cc4061400d80a60074008800d00a20fa48fd8913016618c447383e925be151474140b3841208ba047c24d0d7d01460068053003a014460f80191226200c318884300aa08bc1048ec51d9e39ec3158a3f1d1e159435983311402043c764823102a612340474051801a307c0068e3700a60044006801d122630dc1f4822f04123b2c7628e830dde04d2006c01100a600740288055235202cc37181e901ba467c00c835d1ea23b0c0a084dd09ce3f5c54c82c512d60e5c00641419226239461f8dc3088e104c1ff40dd80aa0fac0c191fb1d850146008801d00a601440bf80b31226131402a81e9045e080c0fd8a99058a25ac1cb800d09ba30fc91a8447075a0372006c00d0fe6050406b41fb80aa07ec0ab8fe3121a139c42441fb99de206c589815c82ff02cc02a878f0d8a3b3c74185db01ea500a028c011003a014c02880b30de2057c00c8f53013601548d98913045e05fc1019047121a255c2238ace82ff47c49308913100618c442183310af6280408691f3021e1e1411a85e50de901460088053003a1b140288ec4816707ec0bf8913003208bc10180b3234a467c7a884e510922432059c913045e080c00c8055016646bc8df8f591626206a059c913045e080c401863117be210c02a80b3175613942ba8c3f1626055a059d1b30b02026c48684ff088e411c46c80b283f705fc02a8913045e08247658ec51d9e2efc76140518dde0fac225805083071bbc32d818282ff0fac0bf91a5089647ec765417f87d647ec377805502fe3b0c0c1c35d235105fe37783eb089630dc09a89df1d0504d63828dad1d8d014e0798011003a04d485980f300a60fa496f803b060633447cc405381e642c40bf803b030642e40fd81f90cca007c38484dd07b6111c404900724f6014c18141fb81e642c40c190b902fe00ec74e844d003e1374404900724f61ea20c1c17f01e6293c74e803b175615dc8038351057505fe07990bd177242e40bf8e9d0cca1b8c0f48183153225ac07a80cd05d60b441aa41838076026c85e81e906063e642b686f905d60e3a0bfc0f3177242e42ba86fd1de23e6446782c52462366c52292be828305041aa4135803a004409a80f3020a42c437783eb23f60f3474e413581e6007485e801107d61bbc01d81e9034604d4217878925be2624181853d06d21b0209ac0f307d642c48fd8e9d089a04d409c90b8826b03cc858844d0d96277c7cc412b8662275a068c87f10c608245f0934a819b033415b80fb0e79014e3c187a88023014c2fa801100a60064079803b003a0344095845b1cf60fc45078f5481a3007437780f300764d7c5718f551eb20fc40688e7a8023014c00885f4819b2abc09a837f07ca1c240c1401180a6007406680191ea23d4c0bf8e7b00224c6c77680f3007601547ae857517a218120bfc0f3007601547ae8f5107e210047aa40cd8032033473d850f1eb20346079803b26363bb448988e50d4e29ec29f40cd9ea203cc362803a81871954091810d125a210410188cf0199014e2708bbb0ad2007406183e900a645fc2c591fb1d75014e00e80c300aa461424693251afe259411891ed140240dc4ab805302fe3aea061c01d22f601548c281e9034645e42ba80c3230607ec8bf823908fa312c81b832502ca054447d80d10b8e255c99f859f050e179c3c3826483f700748bd917903f601548c28c271116206a0fdc01d00aa46148bd91791d760fc40fd917c8aff50b415280e917b605bc1aa42258d9e16820fdc5751036309c905844710060892061c01d018607ec8bf40c38dd200748bd805522f207a4061855b85e6182ca16857e81871ba402a91850aea07a475d820907e245f407882f30c1650b4192855b1cda4d2c18d844710fe030c3e145a593960f922d0c9390b6e14da2b6c56d05491646081832902da167a2b6d42d0ad915fe04d856d8afe156c07b856c8aff098416c456d86aa0f9412692ee8ad303cc5dd93a48ab735644b7835486d303c4305836906da21aa1b4c0f10c1605941b683688aaf2a342c189a489ff15ec1988cbf0aae280204fc4ff0dc2027c0b285910226028630480a1022d138637783eb177636b41f591fb09c2015437793ed07e20d748cb453d885e03cc0d18c2f0f11138e00e8ec889c303cc9d242cb801e0ff4325822116fa1d5a123c247059512b600e8fda859f1104221858309090b2633c857e84570e7c3d841d98dbe192c3d6801f061e039c1158cc10d36172416782c903b2144c3ab86150fae28543ca862d0b41) (ReplayFast.packedGroup 6 0x27633e85f1013a2b9487b409d8cfa17c433d80eb013a0b7488d409d8cf619f42f8809d07d61bac6d681330d3a47ec752810101920312080c67d220a0fac2f886eb1b5a445420b867b013a03ac26b84dd07ee22d448888b3107e204c458890723f63a9426d856502660404062c0c52231040633e91050a42149c88a841707da17c43758dbf0cf61d3c9f186fb262a19640dc83651526064c7d691fd03da48ea075c09d026614cc88d851d07d61bac6d6869d23f63a940648b29178503268829115082e0fb43758dbf01924f8c0dc8a931f5a167415782b5210103263a784171236246445f9253127e10441fb8a69082a508c24f84ef0bc2354204ed10507d647ec0648238812f012c33d824b012e02740758101202e406c2cb8b3505ed040632882930a5d03ae8939111204a3384654409d812e012c33d824b01d60404025824b012e03ac04e90f50d22405a04ec24b0096025c075809d05261a444b3409d813a4052075c67b01d6444400d8d7f1e62001c6688fb881d703ac1d8901681d70fa406280eb09460a4c81040eb80360ec477c4097812e03ac125804b0cf6042c08b8e371f71045e1f480c5022e4b7c7da84a3045d045e71b8faa82170fa433d810b222203148868d3311ca307c0018ea300121ff483f410b99a219ec66f84e707d2031460f801b021634e41fb88b9116a2394918946d0aca2cd473b8f2d1e5e1ff435a803a8217006c1f48417081a47a422393250e0e3ca2075c3e9009619ec07580c50203065c88140eb8496025c1f4804b0cf603ac8818177166a27842b28ea125be43fc7d48857056a41f2075c24b013b116c992861a812f092c025867b012e027449e810101d6082c87a4101a26e0f5c87f40eb8de203ac881810102f903ae1eb8597166a050204ec67b21f2231489340978096092c1f4867b012e027489380c52246060c1f4932525be27846bf84471f5e3a9c004868704a5027602583e90cf6092c328809d26e203ac9928b35091a4b7c4f08d7f088e16347dc8eb1001226b4092908d225a082420b8a6a81d719ec66f409d8cf618ec896809d14d2111c9928cde813b190c89b8647211a0fa445c88e519be4b7c4f08fb90ffa3ac204bc67b02fe4442025c24b0096439471d8bbb21c6123404b90e9166a166480989e11d3e277c7d381250b1a155c2cb8565264a111c872852d01f2038c0a9810b1076480c534834121d61d84360409787d22ff496f8fa68097092c5dd90e321ce1fec02590e90842025c74f844d07f222d49188855202639ac78f816521ca2eec87183f9116a48c49218cc719c6159428e90f1023622749528606812f439471d824b21ce012c874809721d6045c209898303c241ec002809b006e35cc2b080eb037247ec03687fb0d3a03d404e8fa71206103487787470449045e04b90eb0ff62eec87184211ade027447c9012813b026c0b2895702da045c243832918f9025e3fd8bbb21c6108420b801b1e3e026c73088b1116a22ec918885520264bbc4ab826108d6027420880f727ed012e8728e3b07d647ec87390e504962eec87183eb0ff61bac6d690eb082e3a7c96288b3119a22c448388bb089a01b406482e7202643c40b1804b1f4e0fec54984fd21dd012e96288b3107e204c22684d5024a012c13c809682c7104413a8434812f0494219846d08e248ec0858097070e0f740b1420b8016116c507820a85674db42138d730ab20cea125c2b321da101c125442189ba139400f90ee880f19d471b90e6849743b433a90e71afe43b4004802104964392159c6770cf619f4899911707d215b4890840721fa0acc8fd8d7f1d564b7c0048fb3210e08242a088e50ffa063c70f912e880f19dc2b6867d222e19ec899800b0842116c3228407141e142c2868593087d0ace26e84e5056515b633b867d222e19ec32891328497007433a86730cee439c8798651003a19dc33a90e707d24b7c7d3867321e643a42b6819721c6241466384cb0a82307c22388df105e239474f8b2d1202404c12592231c3e43ba2b6c677003a43a433a90e700363c7c1f492df1f4e19cc879851d081a149487883630a16438ca3b8bfd0aca122c4d280f9107115a6011907a81f703ec99842258c9e1b3c1128a03083a25f22adc5550fc60cb22a2cbf5001a45a21c7c4e9071d14f61ae90e68a5f3c9c287c01b220d140e07990ad228e01541e6919c8a0303cc8508055230913fe8d98679233d1386079867d0cf642c408290bc89bf0cdc1a1886c899f03cc848805522ad126600e8d9b00aa4b7c7f143f59f6238dc88a41a5882e149490f863119aa48c445f92530036137c2678411034a0fd223ec4dd1935107e96f8eea880309643c8896487ff13942ed85031d9d0fc607990b9234a01542ed91be879b19ec00643ad803a46da1c7c2af2492528a1bfc52b1566140430489590a5d0a2e1e9828b10b10da696f8fa885a32eec87a42bb803e4462159c01f225d0a1e3189253154908e600d8f24846b443400f9110845f006c77541fb95de117c53185c51c8a026c24c418380363c9a0bfc651220d05e67d58179221905de87a814180363c8209ac01b2219043e8128673203d037675886731d5502ce7d986731f71014e059800d00a600748a5863111ce006479a8b35032e38dc2b2913b28da3ef2029c0b300a60154006801d22964534655817707d2))))) (q (q (q (ReplayFast.packedGroup 6 0x44844d8817f09ce1504417805b0cca407c595912e82c7012c08480b9032e00849e9939b01ba012c08483e923f602e401081830402058c0bf41838212012c1f484e70a82239406e91fb0172008412282550306058c083418383fe2e3c10192cd003a46ea0b1c4e700960c941a6819315524f1a06ec04b02120fa48fd80b900420bc405884e301b902e6200819902fe02e456e41098042012c084816303062bd40d480fb1d0906a6058804b0cf203ec745418380962eec01f80210212058c3b68203291a0d0c12c82f1016221ec07d80c3030619e45768fd683073fb47dc8fa51faa3f8c7fc844d1855030e31d855b0d9e0794061925c82c702c40258163007e0f8c07dd2df000e18dc550811b07a203ea0b1c0b10096060c33c8ffd02c63b9a0c1cfe71daa058e96f80072596347410f8bd7048a058c08341098042012c17880b1030604242d78679003a468a084c04b030619e4178948d0eda2bd4192834d040604cc0d490811d4a049443d82e101ee19940708109223106a60c1867900962bd43b881830cf2012ca46834d02661db41018325024a0074858887b05c203dc33280e1234a04260a992cd060204220c1c04b05e202c45dd81a9291a09643b68337069a0d0c1018af503760fac377805703a21464058869701620f3c058804b003a42f44368b490305074688e8eb12206444426a84171b5a44b20ddc0b100960bc40dd911d224e2ecc7588353220506ee00e81ba838b0c6415041bb8162012c28084ff2352037c273886d25960ffc33283f08353012c01082f1016215742d7402180960bc4058869d0cea19cc01083cf0b5d0086010867300960bc4058817d08a6449a0bec04b028326240bf810f8aae02e617086208043012c178814107d2008405c8673016238dc3d240b98d3a02c496f80b28043012c05c8aa1028219cc34e82f1016202ac010817d09ce150441781fb02fe064c06e810f24460a9c21d419389ce150405881a903260ab20d4c0b10a31064e4179223055e00740c1c665237d05f60cb804b14a602ac550869d03f62d2c0bf80b10ce6440c76090430876049405584c505720c4418c81830a2e13a40be40b982821314339804b016218cc37486e3035202ac05c8021054e0a6c0ff8203031e218c92988e7174a060c27481930e6e46120d4c04b02820bc41f492df0ce61a740588fe3003a02ca05cc1410dc61ba4319867300960bc405880ab004202e489c9111226e065c292838f055e440c30089950b5a1f4c89640b98d3a012c0bf83c9250a1b8c3198673016202e40c186970327523c22d81d08307065c8cd40b981561b8c262804b00da02c41f6818309ce2ff428b82030a8207f40ff882f11ca021414e8383055e1a9c61680bb01722dc461181bb0fd60d9c2f2838c82ff05fc43d821d1491060e273854111ca4b341c1417f83fa041c0ff41418d3a012c17880b1028216ba0becb2103522c0a0b1c21b056e4cd20a0c0b10ce619d41e740fb856e03ea08dc87b0402251c151410580363eaa080c0f30209032656383bb042e0b92021c6eb00861cfc26c40438dd613649c6874303890106020804317e502c6199804a815f006c8824099803a133a034c9f9083a25ea025c11b009601a4079810500aa42c408d804b00d203cc02a867d212101a602584a9009612bc02580f3016201a40d18b79015e18ec0809371013218ec9b886cf183e188454389e914461a4c2ad837d122902be03480eb016101a6057804b01e605cc02580af0b76032403480b1009602bc2579371003a2cec0a0925300323cd445689f3264905060de88630d4e0d7c7de4069809612bc21780b1015e012c07981a300d2277c00e8fbd229e45544c48add0a5a37e426e84f911fa454a058c0af009602c414a410ba4a62dd2058c0b1015e012c0858d2d0e89042e05880c9015e042c025411b803a012a085c01d0215045e27285650ef6110c9ec84471831042e64a801909463cd2064c04b095202bc025819711a5031615789170d4e1dec2ff40af809612bc02580af0162031433d81570cf64c9459a845712b200740a491be818b02c4057804b018a032400e84e0819312bc33d80c901d6055a080c0eb0d9e18ec2c6855514c6131a075c63b26e22cd42c686c081930fac33d801d02ae46e49f39325037a126422382af178d031605880af009619ec1058696816312a402540af809612a4025867b015e00740cb8500815f19ec00e8c95003a0fa40ab91b31afe334424c404b809602765bf80979052008a025c24b009619f404b85f1013a444c05786e50fa21a9487b80c9018a02c450a91050aca132446f920301d6398488a40eb8fa20bfa058c67d222617c437286a50cf603ac88a80b10c761b3c47985110f66170430340eb8cfa44642f886e50d4a43dc06480c50996237c58591048163444c37286a521ee03243e887210d3a445436783631c860cb44fc910513fe006c792841d016234f404289748193137427282ba818b17c428e87d10fb102be889911b015e149488240afa236444c0628643141a007c3d690f7220a137469c8413082e445436782a9130635cc6308203037207843b285c9015e42045b386ff0315031688d9113018a445406488c521ed032688c8a952209031688c911b22260acc87b8d7111c2237c49d9203018a104c42740c59ae60cec3a68d490805) (ReplayFast.packedGroup 6 0x444469283511c6a079c2b2817907b607e438441e78e5651fc12d407b87d6086c883846b08f2442c35f86d300f615942ba911106a21caa03dc02107d6086c23c910b08d61afc36886c3191e441c7d584e70c6a4824223817900f627144e18665111a1e9c0f38d64845f04441f5821b027605b600d80c882d30fac1f4826d142e270209dc0210c6e2a84006886f0223028448f410ba1f2441c20b911e814318dc55083eb04360fa4117810b07b238d4131826506a216449698637045e0fac10d8aa107b2098c132816d1c6a04f408880a101fa06cc36c9334821718dc1178aa107d6086c002810b04c60f9419c813b14622f5a085c63704622a841f5821b07ce18d400282850512028c14180350072019c3d780630826157c22384b9140a1744a1086090d2a05a412282670b6e03a498893ab1976224c1518325021614bc01083eb07ce0034972913e821700841f383e90216003400e802107ce44ec3fb8fbc82170324128825507aa16ac23a887f021643d212ad0e521e22a6c879425180420952122c021097218240b48447046218dc55083eb04360f9c1f4824d12ae11ac313873b262205441928351048a09440aa83d504ab3eb487b911b071644120aacfa721ce439487190ed02aa43c2128c02107ce0fa400e800d099e44ec7de8cef229509160108245003a00348a64245a242449424d9126845f0e7c3aa421b8c6a076e3bb8022832b19040ed8269051206520ccca110331085617482a483a3008497241bb8042242a064cf2300422eec79081bb1e4e085401080c91dd606ec7938bbb1e420744792822f1e62007c23e8f2281932eec79081d11e4a06ec79384e7048a074479281bb1e4e2eec79084e701923be40f8885481932eec79081bb1e4e139c1a8821b019251fc50f821c843700845dd8f210376094479341d184360742128c4eb1e450556273815484974874123c021186d09162ed8f308473008465680f0845f06ec7938a9d1e5e1c7c791422591ce494c698421d804218c210dcf2307d200840dd8f271a02107a10ac4eb019107c6010923283db00842a341a5904606920e5c3e51cd21c8a0d2c021034a07b40dd80f30076072c98d8ae3019230dc90e86a702b906960f681bb01e6069401d41ed85de07b20e5c1cb037600cc98281cb05de06ea0f6d3050065072e49e8021186e03249f5870b01e600ec1f58705003a26620d2c01d0a7d03265dd8f5901920074796894d006503260648f3d034a3cb40cd83cd1efd0696010803303963db47be85251e9634ac693830b00123dcc0d28d791afe3d8a064c1ed03363cb4064803283db00847be81cb1eda3d2c7bf801d1e5a00cc0f68f790f9e3d8c1f48711198616a20f6ca5f0065072e0108f4b03da03cc79681cb061600247b9898b082e370c26e84d70a5a0f8426041ed806617ea0ebc021248d06ee37781d7007606ec3be8f20837700840dd89351df2075c01d8647118e3bac3e48e7700122e043cb8f2d054e16245a141d78dde07b40eb81bb055e38dc77541d783ae07b649e8f2c83af00841f58c37243a075c0c681b91b5a00847908f230c62494c7948a6715263baa0ebc20b037706ec0e8cbbb1e4106ee01081bb1e5a3c941f5815f1cee113446c841e837706ec5718f20837700843708f2507d647ec3ff41b180421cb20cfc717054e199c4b6419b81e60bb20ccc1cb11d1064e26e801f25ed05f626790e48263108c09841638402310c5254105a20e491488640b386360c7c0cf40b180264eea025c0f5000e4c9c32e80d506ee525a010c0b1009604a401080b30cf2055c08241098792042208bc4df0281042617080f711e1041608280b30cf202c4888804b0252008466f40b3809604a40108117020a02cc084414183fe080410e87f4822f02cc07980210b29042611c9104820b012c17880c58432191c0f840b3809602cc0628aa705e10316059804b154e07ec01081928167058c08480c501660f7c010852e816702cc0b180c507d20f7c0108003000e041477540b3809602c41ef81410166008401d80c502c6065c1f4817d0036259c7988f29082e04b4a3b8f2d055e045a0bec04b018a058c1ef8021028202c4059803b032e0fa488890f5221204b48868705055e237c08b946c82c70424025802303962b1c1dd8009033e0b9418882510361042606280b100962c3432b81630212219c10c864703364c7c0eb4163809605f406eca3f0b1a2c3432b80dd0c4a120c58a8629097a12ec01e8337147603dc909841a81bb28fc2e981a912b1031602580b101e60504059819701ba008401d83e9003a00647a192df1eaa26640de80c503322b7449a8162818b006400e80f300761604096854b018a3d620dad2df02b903060fe8def0d2902ce06087db0376080472a80b2818303040dd81e5036906ee12b863b10da087412381fe83531bbc32b8b1704fe00f20c9c587181a117c10f84890c91060e22d84f72725037607980dc82c714b420c4141804204240a0801d10e10506084867301b90426025802105e202c40a0867302123cc20a0c04b05e2008479581098162006c63140dd804202c40ab40c395422a3c607834d28ea314c68e82151c0e1192059c32d073a030c43640218212012c0a0804b02120fa405c92df00420bc4058825d01ba0d2c05940dd809602c408480dd0172065c01082f102c6)) (q (ReplayFast.packedGroup 6 0x27bc4db807312fd00fe04d816f014203a424b8052806f00dc04d803f0b7e01ae0158635000a08843ab83b9034100fe01b809b005618d403f803f010e03540b7806a807f0fa401b807f11de11ac04d806d0c6a00ac10b80f307d6086c1f38005007e08c4040808901420e9c1cc80e925ba15f4313849d096212d4a0c8d55121a078407f81510406159404a80a5015e105c87b807921c502be882807921c9029688a807921d502564ee897713c6274c4d782810bca0252044c6350056085c1f5821b091d01fe04d86350056085c9008089019a0e94035c2270ead00de31a802b042e03cc1f5821b07d20324052803704da099c03d8169138201fc057898721e608f48994037814a00ac1f586370c6a0fa400280bf01da0b2c10782210eae019c0f081a106ee00dc1a7825f00d503b631b83e905f21f743a586c30d7a16e43454067805618d4002822123b61d5a01bc0bf014a00ac07983eb043618d41f48005006e0b2c110875703420b341bb8066806f18dc17c87dd0e960eac3618167006d02fe052802b01e60fac10d80c90c6a085c31b83e914f203e43ab83a7074a0be43a58535017e048401b8bb313de26dc039897f09ea039a05fc3eb07d2040c2cf813d0231029631b80bf0fa203b407c80a50f3503b605f87d1005618d41f480ed07121b0c44c860709260dcc2dc88ab0ead02fe01583eb043618d410b80be81f318d4015821707d6086c53c851a814b18d4015821707d6086c05280bf01da29e41d28756817f0fa407980bf019102961f483eb043600ac07980c9014a03b4136807780f626cc03b89c081db0fa43e883890d8617a424940a587d20fac10d86350056085c1f38637000a099c53c87d10eae1e5411582f90b7a171496e8617014a12fc01c81e103b239ca033c067023e2eca06cc3a301b203a407c922c81b30ea41d180e080cb0fa4002849302ea187c25b84b100c900de1f480050a6a1d4c249861f096e12c401b806580ca1cd40a6408187d20e9404080850bee03b44a4849281ab0fa4136809b11de021c2fb849109624bbc6aa40cd87d6086c002809b0656480205fc26d04ce01ec4e0801b015f1254885407f964a445a03dc07b220a11e4885407b88f611d488b406984ce0fa413680c907ce43dc11b86ab1381019e1f583e725ee145c4fb4061839e41fa029c3eb011203a42f7853680a30f9c56984c0805701ec31b802b02120b8406c82a0805718dc02882a505460bac015839103fd00ae010863700a20a8c153860b00560034029817300420fa403d805700560034010805507d2244c472818f0406019c030914a80cf00842bb8bb5162621ba029c05300550146015807b00ce0144029c021001a0fac14a4051804201ec033802b001a01a40b983e900f6015c01580210aee0c9400683eb04360074267805322aa4d44905886f22a211ac028810480a700841f483eb00aa040c1798053139a09bc0d589c480d301ec0158021001a0fa44258067800a0d0c19b83e50146084c42c81fd01ea194a030c02122be2ae48ae402b87d20fac10d8061019202bc1f4807b00ae00ac03083eb0436032408483e702ee03342bb832507d6086c002801b00d2111c0338fab09ce02fc03582030e12087c0fc90e500fe444205fc3710d5e49c44fb40678c6e001407a8d5900cd01a6010857707d6086c21c9209119e137427388411f56289c08640678e12019c03580a30a0d0186015807b000a0414030829700d206cc09580f5049d01a61ec83cb0136001414582850c5e509407a8087121a17dc1da873901a9018609d802b020a0f4c1e5809b00f60f9c31b800505420184307828b284a078c05f92f9038e0ed2030c021054e0f641e983cb013601b41f4805707d6086c1f386350366506405f855f0406018414782132402021c1aa80f508d617dc25982d5092210b434e888f0c9e1b543878069048609440c7890f187504ee015810507b20f4c1e5807b0c6e079c0d9813b05421c2405fc09b000a2f5c05f885883cf0fac10d83e922260f9c87c83d907960a14317942503c6197c486846b02160a34874413b87d6086c1f49113220e0f9c87c83d907a606cca0c841302561cc4141824d21d22434890844708e60f02095c09b114d041631b8105054204ac18a8313036504ae1cb800518ba0f941b78bd6820b026c1b680d913560b641f240d986360c640d9402b87d201ec02b83eb043618dc00282a505460c4401580cd0192026c05080d907ca0dd41dc40d987d6086c06680c907d2444c42990e90022449c04d8637054a0014082824f05160364043410580420fac10d860b224a0f9c4b580f50a92448c0d9810b16c2447a066c3eb0436143a015c3e900f6015c0668637054a0bac305857705460a9c18883eb04360f9c1f4811121ea443c01580c91662442c41990e5020a4444081812a820b1c244a7910d020a1394925844713d24422015c021022218dc15282eb0aee0a8c188802b24b24802015c3e707d6086c87a83e9128e00ac872890d0022111c888894f020904460108af881b303640d940cd80420fa41f5821b07ce43dc882860b22360944292896b143902861cf83a1010d01ee1f5821b07d2044409d80c9015e04441f5821b027603241f393e907d6086c31b8aa1022204ec064803b014218d4002822f220e43940668fab09ce01ec21887f1088e) (q (ReplayFast.packedGroup 6 0x18e0dd893b043a239c397816f0dee1e0426440538dd2082424082a5054e0c940c7887702d10126367863b0a4500e687980d121190086034913700c60124891803921fe00848448053089a33ac16092f70bb5014e03491370092448c031805321de00e487f802121121be41638fb480d3008415a908880c700b40108062809300849be9088807300849de908880430084897805321de00e4016910d0092087440b801b0192278459a932513be3ab42cc84471f6a08248fe9020809300e4034802c807306cc8868005033a3ab2010d10d0042448c01c804907d20084891807925be05347da4079a1fe00848918039032e0126088802c804306ac024840521fe014c87780212112112c328802c80930084844805321de00e489b833100f2012460f802c8093014c8778039221a11cc2664039a04200e488681ab226e070c06481c704624bbc048805321de008484482090f8e05dc40c83250092048c47d41c780a643bc0109089041244dc4b8941a8387014c87780212112082411e868f03de44d203ccead041205da01cc079007206ce5dd90fe8073443401090892042059402990ef007206ae0028eac807302548fa819d02d200b419287ee804300240108d7f0059008603c93bd21fe0084223844d17963ab2010d10d08e600249de90ff0042024c46588c9117620449018a69225207849ee8ca304063ab40268091006a00e42af841308524da41f9851d09ba134c07a92f68043002401093e72245008689b83df005a1764886400d80420032068c02101a106a6010838a833b0084143418380421f1209cc021027105de010921882eb00842a8417180422e420b7c0211b7905a6010934a82cf00845bd415980420eca0aac0211369054601081d2829b00846804145804223fa09ec0211b8504ee010865a826b00845a241318042290a095c02116c902f601080bc824b0084350411d80424f2208cc02110c904260108ab8820f00847784105804249b2081c021088903e601091f281df008418340ed8042178a074c021268503860108c9a81b7008440440d980422eaa06ac02124110336010941e817f008493140b380422f42058c021187d02be010920a814b00845da40a1804230a204dc021243d025601091f08127008421b4089804210e2043c0210f09020601081f480ff00840f9407b804248da03cc1350191014e886807b204228bc89b834d00a600b403c91230e3e182c89a407ba21a014c0168079224619fc199913680f300845dd90ff00a600b400289b51d5901de0108cc480e315d49c082c880d710040b6405380a601a6891819707d24b7c87f84c525ee07b2029cafd1d5a38dc49a8a3f161a44347da90210b1a014c101801b03fa0324087810680a7014c8868125147e159491d883b0036204406491fd0092111c04881a9059d018e1ef908880a70c94586403f8fbe116c22c814b078603bc3048131030500b601f802d005e444a016c02d007f2eec87b402d804200b40359081220a018c0298d011f5a001401f4053804200b40359081220a018c0298133069a25ac034403f8042439c01f806b21021de4752402d805a13940389118805b4414010802c80e30084038407380422c12038d115220a178c26e84e7158a3eb2035d37d220a01ac88c8021222613ac0a390f680d700845dd90f726fa444c0f0910505a601a66808fac805f4df484091050042050c03180d31f5a1994370802f222a0c342f180050036137475280c90c861c5400f84d91bf201a419f402f80c6034c7d686e107d6001400d8ea5019201a4099802f26f24472034c021122620bc08e80c70a7a4472031c06900c6277c8894069804244647d68ae122323eb4278806707f20084101844709e2178c88a85670f3a18ec34d406780424b8a032c0211225018e88c8059804213aa029c0050042441407f8d011f5a001c07a82c5143625aa01fc32512d500de0f8937a805f441400d80c9005e446401b840521ed00de01084f10c62370c41684171686445415382af09864202017c6ef17021994840835d0692439a016c5e32229001600280030057001431a83e707d6086c015818701e6085c01683c905fa077405980b1256a0ff491481b30a2e4bdc18e8a5d1386263c4dd89fb04e615340e18bc910e500b631a802b042e03cc1f5821b07ce001401b802f0596083c110875700ce01ac0f081a106ae0b3453c83770ed6145c97b8063138627544df89fb005a0e141388159131d00be01b86350056085c07983eb04360f9c1f48381007e0324017816702e20e941d083a900a64be403286c300f605a44e089f5139227b40aa8729047a44c2029c0c907d60fa4a0a80db0be61b0c29c855300f627c44fa89c9131a1c94049402f806e0fac06c807100a600ac07983eb043600dc01f80c90c6a085c1f383e9000a01cc07484f501c24b7424b819d005e14dc02c86130a2601dc07c86c300d201ec4ec89e507de27aa03bc637054901ce1f480c9078e0514361807680e3014c01b803f00565054071802d01cd014e01580f307d6086c01b803f019218dc1f4805301d20e7c1d1839700f209b435e84b5092617a403989c5136e01c44bf407987d21b0c03c4053806e00142349415005603cc1f5821b019218dc1f4922d0a6e179c029807301f216e403cc07b138225e403889b280e71e6c0908bb280a7) (ReplayFast.packedGroup 6 0x6c989910f01ba142488541cd819618ac2f693a7161a0c940ce80d308a2159432880670cca4c4c08b821282cf2ccc2214061885e00ec03080eb0f11032e065878a826f073422140cb8c66059c09b8a5b15fa032c34180dc839b11040fe8a6d03fd032e0ce820b07be194403381cd0c66083c26b84dd0162111c31d813d1262059c09b82010c4a032c03288e5188a2c342b28021064a1ccc34c8203259a084e7db93511f65083e0b3852d026d080630e84d909b613ec40541678b1a266c9394137819618ec0ce865100ce008403288e504160f7c4d2855715ba2a1c2b2858312b200ec09b8441096a1ee423586990406062c96682011f6e059c7d9420183722b22065c63b0c6606740e6820b0ca2019c5ac877f040211fc06585331631032e2c186330c4a2acc065420196b2160c2b286330c761dfc3288add0c4a2acc29584dd09a202c43dd844701f2110419286b9040107360ce820b00420f7c83e8afd1d4219440338065039a3ea44c48a3f0dde2c342b2832501f20d7c52d910115ba1ef487e41cd91ca21140ce92cd040607fc1928935147e309480a419d87be0bc2073c0e7098a06461ef802281cf0ccc03382472406064410e88e7174a026c4a980e7066e0d3419281ed09ba1394010819d0af2021c3ce86e30cca07347d582c5153a1c7438c863d0ede0c8c13541cd8cca1b8c00d811b019106761f492df1f09039e0c88a530dc6039c010419187be065c87a80ef00b6259a089d475045a080c966802081df01ac80a40679776440c0e6911100ce02ee0ce802c80cf03bc0028eb12222065c88180671c6e3ee4089802109e20abc10e882d0176011c0eb4113800a3ac488881972206019c2238441088638dc7dc8191227206a489385830dc2006c0648113090903be1ef908c80cf019c1fc8a69225a0fb41f492df1f7203bc2788b790041024e226925317be4b14205809283eb17b40b641cd800a3ac20cac1cd032907ce00385a6807f00fc19e4051800201420f7cac115f500fe528803e83cf01044a741e387d230ba0abc19b02ad07763218c6083b303cc01641918dba444400d80c900a643cc1bc811a830306ac0104167893616cc9a8415b8082405a09ac02320fd049e0209014824342cc0799106823f049c12340b581660082042c085016904569658c05181a1adc0fd4109825a2bf2081c0f300ad01ae87a8103183e131483e8ea1021201ac1f490e3041204b401081d71c6e2b62084cea107d241f408490e3022a440c2bc818106d1045675090fd0212438c83e816d07d2131408a802112ba0da208ad07d02b62eb47d481931a3d0426750907d02da0ccc0bf91030cca15e4010885702123ea434f9100820700b408890f481df449c273910281cf089410e40e1906a1692068c0d921e9032e268852a80a70bcc029409180b2008400f84dd01c101d60669084809b45e48d291a1234e467c3a78134808711ac026807f012201d41188042811718347514089a212040c887404381160322020c6ed0d4a28bc1d8835100820014a0280cb0086003402a8e9b125e424c0b3908e808701040658351280a008c0028d25054e28bc021907d21c63a8412588d68087022402080cb06a25014011927b00420ec40168043000a349496c82a7145e11342e68ea701ce1e7406893d881cf1bb43cc8795023e1a4c1d1828f0c450346488809a811301040658351280a008c002927b004228bc1d8802d1a4a0a9c044802320fa438c75088d70412218c42f881717be47d4026836114aa024423580750462022c79040438082032c1a89405004649ec0028d25054e28bc1d8844701ce00b4010808920fa438c75088d70412010c4318565102e013c09181148113008c51783b1005a349415386ed06a2010c2b28799022a1e74091808904a6034475340e7801a015449780b1211d034604490e904124e14068408989ca30649ec404380460224464921d0086039c46b8ea701de3a82073c02304a603bc83e4043a1d203bc8714041800a349496c83110242191c32182d506ea0ddc02180230a2e0d4435d80e70d0223ec0cd924103260102073c0430242191c01180e71a4a4b64188864305aa0d6c1ba8a2f07620d4434c81910e76182c14c87a914f21afa090c0431a4a4b641888a2f07621bb41a882b501ce0d6c3ca83a3000a047c1ba8623051e0b5463086db003d047e34d86950976391a073cd2525b20c44376835128fe1e6c3cc836b0e561ecc3da82d50eb6045465b800f01ce048451682850522118c30585f907621b1c35f8783092504561a8811e80871bb41a881150b36010c3cc411d805a00348a540ff840651d2067c333224e4c6c05390f88097012c87c40a79c6e012e016804b01470014753404b843a2f7c226894b023a4fe480d80c91576448201ac035009643c201ac03521d2044471b802c806b00d437683ed07f6161401081c721d6296c0fc80a68097012c1af90e880972a7402c8020806b43cc01a90f1043a239c54e835f00422ec48744035a1e603fc08490e907da1bbc0698021038e43ac00380f51ab200d415582f5019d00d637780f51ab2001c15b82bd104a0f949ad80350826028c09e84dd0095074e00d81a4838f439410e92530c9e438c5338a95082e3e9c87481c3926e040a0d9c4e702cd06ae272816682df43a4010807989ca02c2034c0051d45)))) (q (q (ReplayFast.packedGroup 6 0x4ec0028eb48023007400880970dc200b401e813b0073001474f401181a6025c33281430dc20fac006802d010a015c0e986431b5a0c3401c844b013e105c0568067002215ec19884171cfe339c757821d02ee03e46a680ed015e051442182050f7e178422484ed038201bc08640ad8c8607e400f87ad09ba067a01cc00d012e2b8c1f586e1007a36b43218f951262001474c875909aa17f401c820303f21eb4053c96d0e2d027e0028ea8810b074c0af809e8107258c850405ba0fa00348474045803a047201ec001003a208c202803d054e4a54170800100320d240d2403d808a1bbc0008247243a00f4913917c807b011401e80010276489c0028ec6808b001400080f3009600f474e81550d0900f6000801d007a0014761800101e61bbc550805713be3f5c8588019034a2eec8bc8065105e0bec1a48665234900f64ef80b9004900a600e817c804b00040798303014e05fc0128989021d00961f4812d014e05fc1e883d90002005401286330cc6038403288e5005200f41018109031606f450c403d8002040405381a303f607f409b808508ba0114041803d0c4e038a022c001020220c4071402987a20f6410881c4804b065c053817f07a2000400a81a303f60404012844324e611742e792b7090a03f4014820303fa0304041842b03ca00f2014c10901fa145c03288e5031e062c15381b9037a02b434483ad0856016a012c0a7000204040128c0f005228849584029800204040128c0f0ae6029c0bf83d10792031c245853701ee0372012c0150002068c0fd80a7018e065c012817f0202011401484410296059c04180c318890116053817f07a20f240008101069a0214062895e805300040ff82030d120424014806511ca062c0de83ac80530f441e4866d008a19a2012c025000207fc1018109082615940d1801d141251dc8d7402582fe0f441e4800102020fa41a68003004a00a406d86132786037606280e481b715cc2d18485116d031e0538001020205fc3748a5305c60a8418e8748814f34b406380a70349031e000810103d6007400c85811e8616a40f640c580020404170816307ca1f34141895102cd030e0f28570817f139c0f640a78032000202dc7690ce1005600080bf029e00040798467014e0054061805b0002031404d92311afe002c0638c69270615e463393511f9a0dec44840c7979a000202dc0010346016a061c00101e6119c02a80a7002a068c7fe8ffb013648c40638f8f00b7016c06140c798ce3f7200ac015018e12b400040c7800203cc2338055025d029e05381df0001031600080550f4902fe000801d014e3f6400a8fdb017e14147e680bf0aea02544668107000a3a0a05fc00101e6119c02a804b1fc5029e2028001002a03cc233804b1fb63f747e680a71fae000402a8fe3012a498451f8b0d0aca0c946018adb1fc1029e1f586ef027609f2025c01d0001005600080f308ce06f402a801d048e48740c6818b054e080c00a80f11fb23f8c7ee8fe128ea07fc2538f88802b0a9c00081bb23ce06f40fe8231035a0b5c94a4001802a0314000401585e200060008b81000208b40258015014e00b402b83330cfe019a025cbbb0095000605f80011b16036a05fc0bf018e037498c90f881bb0fb406dc0bf0097031c00a80a70096037205fc0bf0042005402c8bbb025241f205fc187002a029c01680bf0222015a05fca2f017d033e0028ea0817f019c01080a7005a15d406c8187017e2eec07740bf954218dc0598bbb06d101c6371811b07920f641e88e3505721c8c0e58325062e1e7438d84dd017d005616880051d46029c016844d002a1bc40639107048e480c1fc84dd103608d200ac0c7220e029c0168021000a3a8c0d590f500e2111c32280150b1e010483f80670aea4c6c0bc4015814e00b406391070042001475181ab21ea01c43228447202e15dc00a8fab02f21f2c519907e802b031c8839017014e00b401080051d4606ac87a8645002a05d2038c0a7005a031c8838021000a3a8c0d590f500e213a498d8faa80e3029c01680c7220e033c0388066819f031c88380a7005a036c0ad40c79776031c067812920fd033e06386ef1542405c87a80a7005a057c751844d13be3eac5a481390041031e0b683eb10ea031c3b68203019e0fac96f8bbb1f5241f408480e70041042612592cc81cf033c5dd83eb25be3ea4063948d064a029c01680dd000a3a8410e88430c7e027c80a40cf93be031c00d80c90eda0964053802d019e2de401080e7000a323c73f846b0209039e03288e50406029c01684f1259a02c422680e6819f001403288e5043a494c00d80c9018e1db410180a7005a033c20b92c501ce39fc96680210dc2199408d40cf818e006c064876d04060fac0538875019d039e10f82191d31033e002802d1d523ec4842844d00ca10f440c802123fa027c02b40c7814e00b49be80cf018e015c1de80dd8666019a063c01b018e0322067c0a7005a1bbc0028eab02762eec87e40cb800a3aba05ccc1f01720372053c3e9025a039c0ce80cb066600840cb90f9019e406c1f481091d4e0f7c129806700ca20bc17d8faf014e441a067c0e7033a032c883806511ca039c1ef80cb04a6067406781131f5d032e0ce80cb0c5604540fa9016822b06740658643022a11442b2862b0ca2019c58685ed064a03249d381cd03de) (q (ReplayFast.packedGroup 6 0x239c92988bf14d2105c2928447082211ac5c64061804a01bc0088079001a43d403090f880f30044012913b00c244fa037c50322010096008802480c3149404a8065043a47d447288e7003a01760008fa91d42438c9bd88d702d201260c28020807f00fc024405b80220642024c01107d2065c96f8049004b10040124049802245b47e1914f22c206a48a0403f801a10bc6bf8bbb002200fc884912b07ea447c0d490fa807f00440048022807b4afc6d182c8806b21fc431949f11ae05a4045830506b20e1456b4033805a15dc2ba803100ad00be89d802f229500c60208066805f00a404c8029000a00bc2ba8095119a041c3894029802200a47dd803521c500a6008802f005200c47d38023135228e40198fcb13fa358c7404033802226a47e3802303924a240bd8d2525ae0f947e482a7032a02f47e140318022001401880231d3e113401990e524f60b14066806721d627f438f84dd0ebe43c2018c005058234941608031089a066474f40318026017c0184033802205ba018c81b00f245d2017c0111f8200bc01a90e8805f004489f915901e6425402a854500223f04017916301e6425402a80051d6e11346f9803100ca041405280b103a2239423585d70ad6137420984a10a8622a447584f30de2453420b847522c23ce400386cf0092260c96f808f266a035a017c011000a3adc294914c80530044014802f0046005c3268033007a3f040ba8f86807b004401ac0b7004500ce0088035004500be014802f00664c6c7df4033806604442e1403380224c6c7e0402f8206404a014c011005200cc01790e9005a0444809402f802200cc014802f0ad200d405b8f8702223f02019c011005200bc2b48033005a00d605b8fbe80670044014802f0ad200d4019913a806b00447e080b721d100ce7de90e520524c242bb80d922a500be00881870046015c7d390e3006a4392014c0f300ae001400e81a302fa452c255913a804f009c0644011927a01bc4148005005200445dd800d0dde00fc01e80671d420d749be805a805301740148417019a06ec22388bb005e04f426e8df90a3a2ce2017c829000a0174014824724061bbc20b864f07da00440068021005e299c3068e7f03863aba014c8230dde01f401480050d76315a014c07d00220034377803f0052019c1ae83df00c100a603e937d005200ca03ec0110dde00fc03e91c501060d749be90c081070fac212407d802200340aa8829013d00461f586ef012e0fac008948900df4dc432386ef007e00f41af88ed05e61dd2008c0a7010600f4037882321d601745dd86ef21e2071c01080cd0022111c99281d280df020c01f803d011a01f403390ed015201ba03ec05d0036069401e86ef007e2dfc1778085048e073ca1682db243a01f2046c05d007a208c05386ef007e0234184917722da105c00d81a5000a0bbc0428eb90c4215fc81985310eb2155c8ae408d807a020c04690f0815314746fc84dd014e0174206813c80df01740538083007a2e5c00d82d7034a0b6c00283251d3e4d442b29327075e13742a780b1088e1134037802c814f2eec041803d1052438a041c01d00b901be230855680bb020c0d180f3007a00348488823229e06f4053806f000a3ad4377813b023a01744374029805228fa053c083001a03cc01e90910dde2b8c3669153023e3ef204bd221012d020e4148082810b021498382ef02ca4acca168248810b0d1410a405d80ba28fa041c08320fe00f4872803f22221bbc1ae806881071bbc53b81d9076e02149de90f480eb0f34767405d815a0524014403f8dd61a9437583eb244201740578083015e01d401e803e80eb02a4057805d0dd61dcc1f5907f014e36b42268074815f02bc02a80a900ba02e445683270de613742b28159005902e602e80a9015e02e402a86eb07d604ec016859725be0cd205cc0af00aa017402086eb07d636b405c901700ae407407684dd197102e602a805d0e0200841f586eb1b5a02bc054821d027620b401682fb0b2e158c65c820109061374103813d1f56105c7d840af80aa02a402e86eb07d636b40578701004102be02a803d21c608243758109024a24dc7d440a98dd60fac5d3405d8dd6075201fc00d02e500a6217805d0ca202b429683df0052278499280a914a203ac2238789007a37e426e803f001a02c4469403f80ce025405891f5202a3a8416f90e280530f7c2b280ad0a5a194402e803d015e1bbc58b8df90afe00fc52d827f09ba0bbc18180e302a600a40338021043a210c05c835d0b62001474640b9843a20b4328803f007a404c8718fa7023e0bec0dc80b8805300f4006802916b600f4006809524c20874929882d1bf21374217801d00de45448a991551f7a0fdc05887e90212047c17d84a50f3e1e8413b820c817300f41f581a70162111c9578440805300f401440af8b061634056852d0c4a194437388ad06fe00fc13f80e505f21f9426840ad8b1a155a053c02d0ca2019a045c20900fd021601e808b21c900465c086650286034c3708ae3007a0fac04b801100b6029c8718fa9015a019c9bc88dd061a015c321801f0f5a021426e87171a3e3a82056cae3007a438c02d86e106ba033a053cae3012e004400e806f807a44ec00690f4802300f404b86e100220474037800d20fe112c03440858c8619940fc87ad0e12029a037c03d023a) (ReplayFast.packedGroup 6 0x3cc8849107004a002c0164025885e001a00cc0110269001e008801500320094006914d032e35fc89d80070119009600c80f3002a452c8588055079a46a200cc011004a00b401187a300220064012802d004600ac325894d03320a9c026402b802200940ed802c804b0274012819721e90096008807d220d00665dd8321004a0064016832121ea0324327802b007600548728dbb1b6e025403291f511ca307c751949f041201fc0b488d7047608cc1ac88a480570044190910700122e0441081e1098600849798fab054e04c4039874d0826307c4034019804a005400c40258642005408e8adb000500660068868802b2eec0028019004a00540158e831c6e0064012801500563a0c00083331d9e02544668ec30aea00bc73d803315123a3c764834d04f6045a017c01500923b0a015c01506663b3c10e88e7048e480c6778ba51d850056015801500022a8c10e804524a6239c5d28e3702b900560158001002a2d5c5518044802b0004226881b0162055c273801480570044000802b005e015406f8095043a2334473810728da3f5c06c8b57008a2a748d2402f80560004079803b009242c2015c3e90002087492988e7174a01840da4025804a00448cf800103d201e4461402580223b1400c8011089a10bc00081a3024201548d980f3129602540528057102615940b5812301fe013a00cc02b000200647a1802522f200d481b8aa3005d00ae0158e3722f100ae008917b0002140401a9037000a03ec551802a806b00448bd800101e6428428085751a9a176c2da8161093e00d40558e0b043a239c5e985dd1c1e14ec94f88a911aa00dc1928007006600bc1798886806f0194472809524c220fc086808708aa011c03d818e806b00448bd80010a0215d47e680b32302016c019402b834600ac3c68095119a15d4217810719de00cc081834d000a39ec741823f04f605047644033812a23340d180191e86001438681ee8057000c015400b8006002c015c81d221d002e001802b000a0034079803b00ca239404a88cd037a066c00c8f351eba39ec2ba818b020e080c7a19475001619140ba8efc8057193c00180331702008404a821d11ce00ac04183e70c9a1454033881b0e82111c7d582b103e6104c0dc80888057239c4668b81004200ac28a80670aea00f406840339b6e000487280c9007601a403288e5012a47d409281690116235c0df81c1064a0a9c1ac8c9f053e4ca403382d70042058440d8063023211bc227851f0725000e008806d007e00bc00080710066000c011802d006a443c8728db71b7641fc0028ea3012a082409291f503ae05dc0df808b054e0c941c28c9f053e4ca4450806705ae0084393816102321ab41204035802200cc0018023007e00bc0168071006a032c10e9253077e2eec8804035977600442928023005a0004002864f0222025410e806500ae47d447388e5006a3a840b290e320fa017407a889d024a4b7c0dc8050806b087445f81510305000e0198071005e2dfc01a8b810042087492980031776000452c806e80072e04010821d11ce00240958a9529460b5c5dd8fa900060b0431b82a0806b00fc0178b7f005a01c40028bbb010500ce0198009065e2eec01f802f005a00cc0028071010600dc0658035220100de2928b81004205c487d8821006e3ea2041cea321ea00d65c08180806700440028071005e00fc011802d006a3a8c5dd90f5089a00cc05240359776004401f802f004600b4000808321e2422c6ec8dd501964404049803481070044011802f007e00b4038811100ae00440118071007e00bc01680410e3e019a038c02f007e00440028bbb013a441c75380bb21f100be008800d005e0a54017803f00e200445dd939680e30044038833301e600748d980051d8a11344a580a500ae15943544071802207da017c03f008a00bc5dd81ae805f0074022803f005e00145dd85010aea03ec7e680b32302016e3218070808b001401f802f008a0074024c3330022012406f8095043a2334473810728da03ec7414049802a139c6778d9f0161011600e8333043a239c0228015069a2424a3640458022087447391a901be04cca3693831fae036426e80071586469200ac34d291a005496f8637154100be0d18049008a0fb400681a3003a05f4677802e8093003400e8394807f00fc02d8049010a068c1f492df004a00740414085802202140479124810b0fa41ef80110046443c96f814d1f6d012602d803f010a025c02483df0a4a004401180e900421b8c0f14049802200041f480051afe4b7c004802304a643a47538faf0412075c084804902ed025e008807d220e023e185802280fb00441f48d7f25be0024011807c810b016c1f4800d003a01e404292df011902161f4806080f300441f480612299016e5dd805b001a0fa400e913b00c34b7c012405b80220fa40008197000a35fc96f8009004641f47d490f921c63a840358209202a04241d8802100ce1b8c1ae403f802200fc02d842f07be1e241f48197000a4b7c012806100f20214892800d22cd021601f805b085e0f7c3c48197000a0fa496f8061004a01e40418417010a01cc7db4085801a01cc7e44083a21e00348aa4079810600340428079011b02fc7de40858022003414a408380220fa404191071f5e06c401086e3168e18e2041c07900fb02fc7d54079843a))) (q (ReplayFast.packedGroup 5 0x2600880b521f100160f8801101e60c94007802107be00b487c80091f521d041cd800480130c9432380130582068414f822304520f143464007802203cc1ef802d0c8e001c8818409012a004400b90f923ea2334930808108ee021c10184470f3a1a6a003c01101e60f7c0168ea10c8e43e402085eb032640547d485770ea1001609391028007002c00480f300ce000c1ef80f3005a00440798007043a494c0028ea7089a4b14733841302161a8c890400980160024006400f85864ca2006c00d1afe0762006c01101e6003400a861919de39fc00785db00be4bca00ac01101e600345c092f700423ebc3b38ea7027a328c085400d802203cc0068dc91b8a004c0558095043a204c46692530146113408392c5016202842b5856f0a8612843238611109a00544a193c5009d005600b864700264f140bb400b8022008c00a825320fa002c00c802d008242342ba800500ee3a6200cc0110046005400c907c80170044011801520fa002c00d802c801700440119001000e00441298023001619fc846401b802210bc1f482530046001c02c81b70041006612983e9017e2a0200bc0170096001a00bc011000e000400b80f30032001c00d83df005a0874049803880330cbc00380110012006200dcbbb0036000484780f30eee438a00dcbbb0002258200cc001002f00742b44001800e00440c38023003a000200ac01d000d003604d923102c2365c2078006800702440034001830e00540038003005a2eec000805700d619fc0058066800300c45dd8003005a001c00a8161048e019404d921d100648c4002800101560534207805c800300540038003177600040328803005a17644c3800d1b5e36cc067801701150036001802d000e005430c8bbf0e3e39fc0068eae800300b400090e3029a00a2001cc1f032e001c00a8003003201640c4802080330004750805321c5005e104824702ee049490e838504e61b2446b40158022028c008800121d208240038239003601c4013400b80221bb4217804100ae15dc02c80210016079c32187ad003e0d1c0e584dd01aa111c1ed828f03b9003654e802080170afc09f4003800e006c0018026800f004400a800b0046001400b800d003243941048bbb21ea001c226931d012a204c8fa8042801b002c00a8025001a4242012c007004a00143628016804b00440058023000a005c00a914d02fa001c30c8394802f004400580231d46005475a8e9d00aa01d2005c00501e6002c5bf8ea280172dfc008800b004a03cc01691070356008402f801303663eaa005c01101e62dfc87a80170c9a441c012802d028e002c0ba883d202e1fe4033400b8022) (q (ReplayFast.packedGroup 1 0x2dfc008800b01e6000c00287c9061e30e41608fa9000e405402084090011001e00880f3000a30e418782c11f521f2401690f90aee0022002c005000d) (ReplayFast.packedGroup 0 0x8bbb0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37855 : (runProg 6 (evenMask 217) (s37855,get4 s37855 0) p37855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h69 h73 h75 h89 h99 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s37855 := ⟨⟨⟨⟨⟨⟨(R u65 Z23 65),Z3324,Z7398,(R u65 Z23 65)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z4676,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1760,Z5539,Z1760,Z1760⟩,⟨(R u48 Z2460 48),Z6482,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z335,Z3525,Z7493,Z335⟩,⟨(R u32 Z1221 32),Z4908,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2002,Z5774,Z2002,Z2002⟩,⟨(R u118 Z2772 118),Z6905,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z621,Z3761,Z7595,Z621⟩,⟨(R u32 Z1419 32),Z5077,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2169,Z6090,Z2169,Z2169⟩,⟨(R (R Z2971 u50 50) u57 57),Z7076,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4044,(R Z7738 u99 99),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1572,Z5262,Z1572,Z1572⟩,⟨Z2319,Z6348,Z2319,Z2319⟩,⟨Z3121,Z7172,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3395,Z7420,(R u68 Z178 68)⟩,⟨Z1133,Z4741,Z1133,Z1133⟩,⟨(R u68 Z1857 68),Z5586,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u112 Z2479 112),Z6564,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u68 Z386 68),Z3614,(R Z7522 u99 99),(R u68 Z386 68)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z4929,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u48 Z2035 48),Z5823,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2790,Z6961,Z2790,Z2790⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3823,Z7614,(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1457 96),Z5131,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2197,Z6144,Z2197,Z2197⟩,⟨Z2999,Z7097,Z2999,Z2999⟩⟩,⟨⟨(R Z934 u81 81),Z4168,(R Z7770 u99 99),(R Z934 u81 81)⟩,⟨(R u96 Z1604 96),Z5306,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2343,Z6386,Z2343,Z2343⟩,⟨Z3165,Z7212,Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z261,Z3446,Z7451,Z261⟩,⟨Z1173,Z4771,Z1173,Z1173⟩,⟨(R (R Z1920 u69 69) u117 117),Z5700,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u113 Z2552 113),(R Z6599 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z498,Z3652,Z7540,Z498⟩,⟨(R u89 Z1341 89),Z4968,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2074 112),Z5856,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2838 u115 115),Z7000,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z714,Z3859,Z7646,Z714⟩,⟨Z1502,Z5167,Z1502,Z1502⟩,⟨(R u48 Z2249 48),Z6193,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3038,Z7117,Z3038,Z3038⟩⟩,⟨⟨Z1004,Z4392,(R Z7796 u99 99),Z1004⟩,⟨(R u32 Z1639 32),Z5378,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2375 112),Z6418,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3225,Z7231,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z293,Z3493,Z7471,Z293⟩,⟨Z1194,Z4857,Z1194,Z1194⟩,⟨(R u118 Z1962 118),Z5744,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2671,Z6664,Z2671,Z2671⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3699,Z7566,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5056,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2139,Z5951,Z2139,Z2139⟩,⟨(R u113 Z2927 113),Z7020,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z748,Z3877,Z7667,Z748⟩,⟨(R u32 Z1530 32),Z5217,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),Z6298,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3086,Z7148,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z1031 68),Z4584,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u96 Z1656 96),Z5414,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2409 48),Z6448,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3259,(R Z7263 u99 99),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3335,Z7403,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,Z4708,Z1101,Z1101⟩,⟨Z1770,Z5547,Z1770,Z1770⟩,⟨(R u48 Z2466 48),Z6492,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3533,Z7498,(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1236 96),Z4915,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2017,Z5778,Z2017,Z2017⟩,⟨(R u118 Z2776 118),Z6915,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3765,(R Z7599 u99 99),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1426 32),Z5091,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2177,Z6114,Z2177,Z2177⟩,⟨Z2985,Z7081,Z2985,Z2985⟩⟩,⟨⟨Z894,Z4068,Z7745,Z894⟩,⟨(R u32 Z1576 32),Z5266,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2329,Z6354,Z2329,Z2329⟩,⟨Z3132,(R Z7193 u99 99),Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3415,(R Z7425 u99 99),(R u68 Z182 68)⟩,⟨(R u118 Z1139 118),Z4747,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u68 Z1863 68),Z5624,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2483 112),(R Z6571 u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z403,Z3618,Z7527,Z403⟩,⟨Z1322,Z4933,Z1322,Z1322⟩,⟨(R u48 Z2045 48),Z5827,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2801,Z6965,Z2801,Z2801⟩⟩,⟨⟨Z678,Z3828,Z7620,Z678⟩,⟨Z1476,Z5139,Z1476,Z1476⟩,⟨(R Z2214 u11 11),Z6158,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3018,Z7101,Z3018,Z3018⟩⟩,⟨⟨(R u3 Z944 3),Z4196,(R Z7775 u99 99),(R u3 Z944 3)⟩,⟨(R u96 Z1608 96),Z5330,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2347,Z6401,Z2347,Z2347⟩,⟨(R Z3182 u54 54),Z7217,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3455,(R Z7455 u99 99),(R (R Z268 u2 2) u5 5)⟩,⟨Z1180,Z4777,Z1180,Z1180⟩,⟨Z1925,Z5707,Z1925,Z1925⟩,⟨(R u113 Z2556 113),Z6616,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z503,Z3661,Z7545,Z503⟩,⟨Z1348,Z4980,Z1348,Z1348⟩,⟨(R (R Z2105 u9 9) u33 33),Z5861,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2864 u54 54),(R Z7005 u99 99),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z718,Z3863,Z7651,Z718⟩,⟨Z1507,Z5184,Z1507,Z1507⟩,⟨(R u48 Z2259 48),(R Z6200 u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3049 u115 115),Z7133,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z1017,Z4484,Z7815,Z1017⟩,⟨(R u96 Z1644 96),Z5393,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),Z6423,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3233,Z7236,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3500,Z7476,(R Z297 u69 69)⟩,⟨Z1198,Z4868,Z1198,Z1198⟩,⟨Z1972,Z5750,Z1972,Z1972⟩,⟨(R Z2675 u115 115),Z6696,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3706,Z7571,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u89 Z1397 89),Z5060,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2146,Z6053,Z2146,Z2146⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7039,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R u75 Z763 75),Z3881,Z7672,(R u75 Z763 75)⟩,⟨(R u32 Z1534 32),Z5228,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2301,(R Z6314 u99 99),Z2301,Z2301⟩,⟨Z3098,Z7152,Z3098,Z3098⟩⟩,⟨⟨Z1042,Z4620,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5423,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2429 112),(R Z6458 u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3264,Z7269,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3372,Z7410,(R u65 Z68 65)⟩,⟨Z1122,Z4732,Z1122,Z1122⟩,⟨(R (R Z1786 u33 33) u51 51),Z5560,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2471 48),(R Z6536 u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z353,Z3564,(R Z7503 u99 99),Z353⟩,⟨(R u96 Z1244 96),Z4919,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2024 u99 99),Z5787,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u118 Z2780 118),Z6939,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z647,Z3773,(R Z7604 u99 99),Z647⟩,⟨(R u96 Z1440 96),Z5100,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2183,Z6122,Z2183,Z2183⟩,⟨Z2989,(R Z7086 u99 99),Z2989,Z2989⟩⟩,⟨⟨Z920,Z4104,Z7750,Z920⟩,⟨(R u32 Z1580 32),Z5278,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2334,Z6364,Z2334,Z2334⟩,⟨Z3147,Z7200,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3432,Z7431,(R u68 Z186 68)⟩,⟨Z1148,Z4754,Z1148,Z1148⟩,⟨Z1873,Z5652,Z1873,Z1873⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6580 u99 99),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z475,Z3633,(R Z7531 u99 99),Z475⟩,⟨(R Z1330 u25 25),Z4941,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2058 112),Z5836,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2813 u51 51),Z6970,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z695,Z3832,Z7628,Z695⟩,⟨Z1486,Z5144,Z1486,Z1486⟩,⟨(R u75 Z2228 75),Z6168,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7106,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4220,(R Z7780 u99 99),(R (R Z984 u81 81) u115 115)⟩,⟨(R u32 Z1629 32),Z5337,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),Z6410,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3191,Z7221,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z284,Z3462,(R Z7460 u99 99),Z284⟩,⟨Z1186,Z4799,Z1186,Z1186⟩,⟨(R Z1945 u54 54),Z5726,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2645,Z6628,Z2645,Z2645⟩⟩,⟨⟨(R Z507 u73 73),Z3668,Z7550,(R Z507 u73 73)⟩,⟨Z1352,Z5006,Z1352,Z1352⟩,⟨Z2110,Z5866,Z2110,Z2110⟩,⟨(R u118 Z2869 118),Z7009,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z723,Z3869,(R Z7656 u99 99),Z723⟩,⟨(R u89 Z1511 89),Z5192,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2273 112),Z6208,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3067,(R Z7137 u99 99),Z3067,Z3067⟩⟩,⟨⟨Z1022,Z4512,Z7831,Z1022⟩,⟨(R u96 Z1648 96),Z5400,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),Z6436,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3248,Z7250,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z308,Z3510,Z7484,Z308⟩,⟨(R u32 Z1203 32),Z4896,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1988,Z5762,Z1988,Z1988⟩,⟨(R Z2679 u115 115),Z6710,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z3716,Z7576,(R (R Z590 u4 4) u11 11)⟩,⟨(R u89 Z1401 89),Z5064,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2156,Z6064,Z2156,Z2156⟩,⟨Z2946,Z7046,Z2946,Z2946⟩⟩,⟨⟨(R u75 Z769 75),Z3886,Z7683,(R u75 Z769 75)⟩,⟨(R u96 Z1548 96),Z5240,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2310,Z6320,Z2310,Z2310⟩,⟨Z3104,Z7157,Z3104,Z3104⟩⟩,⟨⟨(R Z1064 u17 17),Z4640,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5459,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z6465,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7274,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3380,Z7415,(R u3 (R u1 Z100 1) 3)⟩,⟨(R u118 Z1128 118),Z4736,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1830,Z5565,Z1830,Z1830⟩,⟨(R u112 Z2475 112),Z6548,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z379 u4 4),Z3589,Z7508,(R Z379 u4 4)⟩,⟨(R u89 Z1284 89),Z4924,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R Z2028 u99 99),Z5800,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6946,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3797,Z7609,(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1450 96),Z5110,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2187,(R Z6136 u99 99),Z2187,Z2187⟩,⟨Z2995,Z7092,Z2995,Z2995⟩⟩,⟨⟨(R Z930 u81 81),Z4152,Z7765,(R Z930 u81 81)⟩,⟨(R u96 Z1600 96),Z5298,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2339,Z6370,Z2339,Z2339⟩,⟨(R Z3156 u117 117),(R Z7206 u99 99),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z3439,Z7445,(R u68 (R Z190 u67 67) 68)⟩,⟨Z1161,Z4763,Z1161,Z1161⟩,⟨(R (R Z1896 u5 5) u33 33),Z5681,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R Z6594 u99 99),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3641,(R Z7536 u99 99),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1337 89),Z4958,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2067 112),Z5851,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2833,Z6980,Z2833,Z2833⟩⟩,⟨⟨Z704,Z3849,Z7632,Z704⟩,⟨(R u89 Z1498 89),Z5158,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2242,Z6184,Z2242,Z2242⟩,⟨Z3031,Z7111,Z3031,Z3031⟩⟩,⟨⟨Z989,Z4248,(R Z7786 u99 99),Z989⟩,⟨(R u32 Z1634 32),Z5368,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2361 48),(R Z6414 u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3207,Z7226,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z289,Z3467,Z7466,Z289⟩,⟨Z1190,Z4815,Z1190,Z1190⟩,⟨Z1955,Z5740,Z1955,Z1955⟩,⟨(R (R Z2649 u50 50) u51 51),Z6649,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u75 Z544 75),Z3677,Z7562,(R u75 Z544 75)⟩,⟨(R (R Z1381 u11 11) u25 25),Z5022,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R Z2134 u73 73),Z5872,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u118 Z2879 118),Z7015,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z740,Z3873,Z7660,Z740⟩,⟨(R u32 Z1520 32),Z5212,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),Z6224,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3077,(R Z7142 u99 99),Z3077,Z3077⟩⟩,⟨⟨(R u68 Z1027 68),Z4560,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u96 Z1652 96),Z5405,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2404 48),Z6443,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3253,(R Z7258 u99 99),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z3519,Z7488,(R u3 Z318 3)⟩,⟨(R u32 Z1215 32),Z4904,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1993,Z5768,Z1993,Z1993⟩,⟨(R u49 Z2698 49),Z6891,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z3756,Z7590,(R u75 (R u68 Z600 68) 75)⟩,⟨(R u75 Z1405 75),Z5069,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2165,(R Z6068 u99 99),Z2165,Z2165⟩,⟨Z2965,Z7069,Z2965,Z2965⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4020,(R Z7733 u99 99),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1558 96),Z5258,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2314,Z6334,Z2314,Z2314⟩,⟨Z3109,Z7167,Z3109,Z3109⟩⟩,⟨⟨Z1070,Z4660,Z1070,Z1070⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5487,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z6472,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7282,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z3328,Z7399,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,⟨Z1095,Z4680,Z1095,Z1095⟩,⟨Z1761,Z5540,Z1761,Z1761⟩,⟨(R u48 Z2461 48),Z6484,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z336,Z3528,Z7494,Z336⟩,⟨(R u96 Z1229 96),Z4910,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2006,Z5775,Z2006,Z2006⟩,⟨(R u118 Z2773 118),(R Z6908 u99 99),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z622,Z3762,Z7596,Z622⟩,⟨(R u32 Z1420 32),Z5081,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2170,Z6098,Z2170,Z2170⟩,⟨Z2978,Z7078,Z2978,Z2978⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4052,(R Z7739 u99 99),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1573 32),Z5263,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2326,Z6350,Z2326,Z2326⟩,⟨(R Z3126 u57 57),Z7188,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3397,Z7421,(R u68 Z179 68)⟩,⟨(R u118 Z1134 118),Z4744,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1858,Z5591,Z1858,Z1858⟩,⟨(R u112 Z2480 112),Z6568,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u68 Z391 68),Z3615,Z7523,(R u68 Z391 68)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z4930,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u48 Z2039 48),Z5824,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2795,(R Z6962 u99 99),Z2795,Z2795⟩⟩,⟨⟨Z671,Z3824,Z7615,Z671⟩,⟨(R u96 Z1458 96),Z5133,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2201,Z6148,Z2201,Z2201⟩,⟨Z3005,(R Z7098 u99 99),Z3005,Z3005⟩⟩,⟨⟨Z936,Z4172,(R Z7772 u99 99),Z936⟩,⟨(R u96 Z1605 96),Z5309,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2344,Z6388,Z2344,Z2344⟩,⟨(R Z3179 u54 54),Z7213,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨Z262,Z3447,Z7452,Z262⟩,⟨Z1175,Z4773,Z1175,Z1175⟩,⟨(R (R Z1922 u69 69) u117 117),Z5701,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6600 u99 99),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z499,Z3654,Z7542,Z499⟩,⟨(R u89 Z1342 89),Z4969,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2076 112),Z5857,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7001 u99 99),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z715,Z3860,Z7648,Z715⟩,⟨(R u89 Z1503 89),Z5173,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2253 48),Z6195,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3044,(R Z7128 u99 99),Z3044,Z3044⟩⟩,⟨⟨(R Z1010 u4 4),Z4396,Z7802,(R Z1010 u4 4)⟩,⟨(R u32 Z1640 32),Z5381,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2376 112),Z6420,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3226,Z7232,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3495,Z7472,(R Z294 u69 69)⟩,⟨Z1195,Z4858,Z1195,Z1195⟩,⟨(R u118 Z1966 118),Z5745,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2672,Z6668,Z2672,Z2672⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3701,Z7568,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u89 Z1390 89),Z5057,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2142,Z6042,Z2142,Z2142⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7021,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R Z749 u11 11),Z3878,Z7669,(R Z749 u11 11)⟩,⟨(R u32 Z1531 32),Z5224,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2292,Z6302,Z2292,Z2292⟩,⟨Z3087,Z7149,Z3087,Z3087⟩⟩,⟨⟨(R u68 Z1034 68),Z4588,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u96 Z1657 96),Z5416,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2410 48),Z6453,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3260,(R Z7264 u99 99),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3337,Z7404,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1117 u54 54),Z4716,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R u3 Z1772 3),Z5548,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2467 48),(R Z6533 u99 99),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3534,Z7499,(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1238 96),Z4916,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2018,Z5780,Z2018,Z2018⟩,⟨(R u118 Z2777 118),Z6916,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3767,(R Z7601 u99 99),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1430 32),Z5093,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2178,Z6118,Z2178,Z2178⟩,⟨Z2986,Z7082,Z2986,Z2986⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4080,Z7746,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1577 32),Z5267,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2331,Z6356,Z2331,Z2331⟩,⟨Z3141,Z7194,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3417,Z7427,(R u68 Z183 68)⟩,⟨(R u118 Z1140 118),Z4748,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u68 Z1864 68),Z5635,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u112 Z2484 112),(R Z6572 u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z459,Z3619,Z7528,Z459⟩,⟨Z1324,Z4934,Z1324,Z1324⟩,⟨(R u48 Z2047 48),Z5830,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2802,Z6967,Z2802,Z2802⟩⟩,⟨⟨Z679,Z3829,Z7621,Z679⟩,⟨Z1480,Z5140,Z1480,Z1480⟩,⟨Z2218,Z6159,Z2218,Z2218⟩,⟨(R (R Z3020 u51 51) u57 57),Z7103,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u3 Z953 3),Z4200,(R Z7776 u99 99),(R u3 Z953 3)⟩,⟨Z1624,Z5333,Z1624,Z1624⟩,⟨Z2348,Z6402,Z2348,Z2348⟩,⟨(R Z3184 u54 54),(R Z7218 u99 99),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3456,(R Z7457 u99 99),(R (R Z269 u2 2) u5 5)⟩,⟨Z1181,Z4778,Z1181,Z1181⟩,⟨Z1929,Z5712,Z1929,Z1929⟩,⟨(R u113 Z2557 113),Z6617,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z504,Z3663,Z7546,Z504⟩,⟨Z1349,Z5001,Z1349,Z1349⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5862,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2865,(R Z7006 u99 99),Z2865,Z2865⟩⟩,⟨⟨Z719,Z3864,(R Z7652 u99 99),Z719⟩,⟨Z1508,Z5185,Z1508,Z1508⟩,⟨(R u48 Z2260 48),Z6201,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3051 u115 115),Z7134,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u68 Z1018 68),Z4488,Z7817,(R u68 Z1018 68)⟩,⟨(R u96 Z1645 96),Z5394,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),Z6424,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3234,Z7237,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3501,Z7477,(R Z298 u69 69)⟩,⟨Z1199,Z4869,Z1199,Z1199⟩,⟨Z1977,Z5751,Z1977,Z1977⟩,⟨(R Z2676 u115 115),Z6700,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z565,Z3708,Z7572,Z565⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5061,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2150,Z6054,Z2150,Z2150⟩,⟨(R u113 Z2936 113),Z7040,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z764,Z3883,Z7674,Z764⟩,⟨(R u32 Z1535 32),Z5230,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2303,(R Z6315 u99 99),Z2303,Z2303⟩,⟨Z3100,Z7154,Z3100,Z3100⟩⟩,⟨⟨Z1044,Z4624,Z1044,Z1044⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5427,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2430 112),(R Z6460 u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7270,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3375,Z7411,(R u65 Z69 65)⟩,⟨Z1124,Z4733,Z1124,Z1124⟩,⟨Z1818,Z5562,Z1818,Z1818⟩,⟨(R u112 Z2472 112),Z6540,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z357,Z3566,Z7504,Z357⟩,⟨(R u96 Z1245 96),Z4921,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2025 u99 99),Z5788,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6940,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z648,Z3774,Z7605,Z648⟩,⟨(R u96 Z1444 96),Z5104,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2184,Z6130,Z2184,Z2184⟩,⟨Z2991,Z7087,Z2991,Z2991⟩⟩,⟨⟨Z922,Z4116,Z7752,Z922⟩,⟨(R u32 Z1581 32),Z5280,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,(R Z6365 u99 99),Z2335,Z2335⟩,⟨(R Z3152 u117 117),Z7201,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3433,Z7432,(R u68 Z187 68)⟩,⟨Z1151,Z4757,Z1151,Z1151⟩,⟨Z1885,Z5658,Z1885,Z1885⟩,⟨(R u113 Z2508 113),(R Z6586 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z478,Z3635,(R Z7532 u99 99),Z478⟩,⟨Z1333,Z4953,Z1333,Z1333⟩,⟨(R u112 Z2061 112),Z5840,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2821,Z6972,Z2821,Z2821⟩⟩,⟨⟨Z697,Z3842,Z7629,Z697⟩,⟨(R Z1489 u25 25),Z5145,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u75 Z2231 75),Z6174,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3026,Z7108,Z3026,Z3026⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4224,(R Z7781 u99 99),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1630 32),Z5338,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2352 48),Z6411,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u118 Z3192 118),Z7223,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨Z286,Z3463,Z7461,Z286⟩,⟨Z1187,Z4804,Z1187,Z1187⟩,⟨(R Z1948 u54 54),Z5727,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2646,Z6632,Z2646,Z2646⟩⟩,⟨⟨(R Z508 u73 73),Z3670,Z7551,(R Z508 u73 73)⟩,⟨Z1353,Z5007,Z1353,Z1353⟩,⟨Z2130,Z5867,Z2130,Z2130⟩,⟨(R u118 Z2870 118),Z7010,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z724,Z3870,(R Z7657 u99 99),Z724⟩,⟨Z1512,Z5197,Z1512,Z1512⟩,⟨(R u112 Z2274 112),Z6212,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3073,(R Z7138 u99 99),Z3073,Z3073⟩⟩,⟨⟨(R u68 Z1023 68),Z4516,Z7832,(R u68 Z1023 68)⟩,⟨(R u96 Z1649 96),Z5401,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),Z6440,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3250,Z7254,Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z309,Z3514,Z7485,Z309⟩,⟨(R u32 Z1206 32),Z4897,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1989,Z5764,Z1989,Z1989⟩,⟨(R u49 Z2692 49),Z6712,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z591 u4 4),Z3721,Z7577,(R Z591 u4 4)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5065,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2159,(R Z6065 u99 99),Z2159,Z2159⟩,⟨Z2958,Z7050,Z2958,Z2958⟩⟩,⟨⟨Z774,Z3976,Z7684,Z774⟩,⟨(R u96 Z1549 96),Z5242,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2311,Z6322,Z2311,Z2311⟩,⟨Z3105,Z7160,Z3105,Z3105⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4644,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5474,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2434 112),Z6467,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7276,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3392,Z7416,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1129,Z4737,Z1129,Z1129⟩,⟨Z1832,Z5579,Z1832,Z1832⟩,⟨(R u112 Z2476 112),Z6556,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u68 Z380 68),Z3594,Z7509,(R u68 Z380 68)⟩,⟨(R u89 Z1287 89),Z4926,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R Z2029 u99 99),Z5813,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6947,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3799,Z7610,(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1451 96),Z5116,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2188,Z6138,Z2188,Z2188⟩,⟨Z2996,Z7093,Z2996,Z2996⟩⟩,⟨⟨(R Z931 u81 81),Z4156,Z7767,(R Z931 u81 81)⟩,⟨(R u96 Z1601 96),Z5303,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2340,Z6372,Z2340,Z2340⟩,⟨(R Z3157 u117 117),Z7207,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z3441,Z7446,(R u68 (R Z191 u67 67) 68)⟩,⟨Z1162,Z4768,Z1162,Z1162⟩,⟨(R (R Z1897 u5 5) u33 33),Z5684,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6596 u99 99),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3644,(R Z7537 u99 99),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1338 89),Z4959,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2070 112),Z5852,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z6992 u99 99),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z705,Z3852,(R Z7643 u99 99),Z705⟩,⟨(R u89 Z1499 89),Z5160,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2243 48),Z6185,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3032,Z7112,Z3032,Z3032⟩⟩,⟨⟨Z990,Z4288,(R Z7791 u99 99),Z990⟩,⟨(R u32 Z1636 32),Z5374,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),(R Z6415 u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3211,Z7228,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z290,Z3488,Z7467,Z290⟩,⟨Z1191,Z4817,Z1191,Z1191⟩,⟨(R u118 Z1956 118),Z5741,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6650,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u75 Z545 75),Z3679,Z7563,(R u75 Z545 75)⟩,⟨(R Z1382 u25 25),Z5049,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R Z2135 u73 73),Z5879,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2891,Z7016,Z2891,Z2891⟩⟩,⟨⟨(R Z745 u11 11),Z3874,Z7663,(R Z745 u11 11)⟩,⟨(R u32 Z1521 32),Z5213,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),Z6230,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3078,(R Z7143 u99 99),Z3078,Z3078⟩⟩,⟨⟨Z1028,Z4572,Z1028,Z1028⟩,⟨(R u96 Z1653 96),Z5407,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2405 48),Z6444,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3254,(R Z7259 u99 99),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u3 Z319 3),Z3521,Z7489,(R u3 Z319 3)⟩,⟨(R u32 Z1216 32),Z4905,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1996,Z5770,Z1996,Z1996⟩,⟨(R u49 Z2699 49),(R Z6892 u99 99),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u68 Z605 68),Z3758,Z7591,(R u68 Z605 68)⟩,⟨(R u75 Z1406 75),Z5070,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2166,Z6077,Z2166,Z2166⟩,⟨(R (R Z2967 u50 50) u57 57),Z7072,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4024,(R Z7734 u99 99),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1559 96),Z5259,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,Z6338,Z2315,Z2315⟩,⟨Z3113,Z7169,Z3113,Z3113⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z4664,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1749,Z5534,Z1749,Z1749⟩,⟨(R u48 Z2456 48),Z6477,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3318,Z7288,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3331,Z7401,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1096,Z4688,Z1096,Z1096⟩,⟨Z1762,Z5541,Z1762,Z1762⟩,⟨(R u48 Z2462 48),Z6485,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z346,Z3530,Z7495,Z346⟩,⟨(R u96 Z1232 96),Z4911,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2007,Z5776,Z2007,Z2007⟩,⟨(R u118 Z2774 118),Z6909,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z628,Z3763,(R Z7597 u99 99),Z628⟩,⟨(R u32 Z1424 32),Z5083,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2171,Z6110,Z2171,Z2171⟩,⟨Z2982,Z7079,Z2982,Z2982⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4056,(R Z7740 u99 99),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1574 32),Z5264,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2327,Z6352,Z2327,Z2327⟩,⟨(R Z3130 u57 57),Z7189,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3399,Z7422,(R u68 Z180 68)⟩,⟨(R u118 Z1137 118),Z4745,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u68 Z1859 68),Z5597,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u112 Z2481 112),(R Z6569 u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u68 Z392 68),Z3616,Z7524,(R u68 Z392 68)⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z4931,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u48 Z2041 48),Z5825,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2796,Z6963,Z2796,Z2796⟩⟩,⟨⟨Z676,Z3825,Z7616,Z676⟩,⟨Z1466,Z5137,Z1466,Z1466⟩,⟨Z2203,Z6156,Z2203,Z2203⟩,⟨Z3006,Z7099,Z3006,Z3006⟩⟩,⟨⟨Z941,Z4184,(R Z7773 u99 99),Z941⟩,⟨(R u96 Z1606 96),Z5312,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2345,Z6389,Z2345,Z2345⟩,⟨(R Z3180 u54 54),Z7214,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨Z263,Z3449,(R Z7453 u99 99),Z263⟩,⟨Z1177,Z4774,Z1177,Z1177⟩,⟨(R (R Z1923 u69 69) u117 117),Z5704,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6604,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z501,Z3656,Z7543,Z501⟩,⟨(R u89 Z1343 89),Z4970,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨Z2083,Z5859,Z2083,Z2083⟩,⟨Z2840,(R Z7002 u99 99),Z2840,Z2840⟩⟩,⟨⟨Z716,Z3861,Z7649,Z716⟩,⟨(R u89 Z1504 89),Z5176,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2254 48),(R Z6197 u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3046 u115 115),Z7129,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z1014 u4 4),Z4404,Z7807,(R Z1014 u4 4)⟩,⟨(R u32 Z1642 32),Z5389,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),Z6421,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3228,Z7234,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3496,Z7473,(R Z295 u69 69)⟩,⟨Z1196,Z4860,Z1196,Z1196⟩,⟨(R u118 Z1969 118),Z5746,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2673,Z6672,Z2673,Z2673⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3703,(R Z7569 u99 99),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u75 Z1394 75),Z5058,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2144,Z6050,Z2144,Z2144⟩,⟨(R u113 Z2930 113),Z7032,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u75 Z761 75),Z3879,Z7670,(R u75 Z761 75)⟩,⟨(R u32 Z1532 32),Z5225,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,Z6310,Z2295,Z2295⟩,⟨Z3092,Z7150,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z1035 68),Z4592,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u96 Z1658 96),Z5417,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2411 48),Z6456,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3261,Z7266,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3339,Z7408,(R u65 Z66 65)⟩,⟨(R Z1119 u54 54),Z4720,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u3 Z1774 3),Z5550,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2468 48),(R Z6534 u99 99),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R Z351 u67 67),Z3536,Z7500,(R Z351 u67 67)⟩,⟨(R u96 Z1241 96),Z4917,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2019,Z5785,Z2019,Z2019⟩,⟨(R u118 Z2778 118),Z6933,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3769,(R Z7602 u99 99),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1431 32),Z5095,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2180,Z6120,Z2180,Z2180⟩,⟨Z2987,Z7083,Z2987,Z2987⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4092,Z7747,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1578 32),Z5272,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2332,Z6361,Z2332,Z2332⟩,⟨Z3143,Z7196,Z3143,Z3143⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3418,Z7428,(R u68 Z184 68)⟩,⟨(R u118 Z1141 118),Z4749,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z1865 u99 99),Z5637,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2485 112),(R Z6576 u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z471,Z3620,Z7529,Z471⟩,⟨Z1325,Z4935,Z1325,Z1325⟩,⟨(R u48 Z2048 48),Z5831,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2807,Z6968,Z2807,Z2807⟩⟩,⟨⟨Z680,Z3830,Z7622,Z680⟩,⟨Z1481,Z5141,Z1481,Z1481⟩,⟨(R u75 Z2219 75),Z6160,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7104,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4212,(R Z7778 u99 99),(R (R Z958 u17 17) u51 51)⟩,⟨(R u32 Z1627 32),Z5335,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2349 48),Z6404,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u118 Z3189 118),Z7219,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3458,(R Z7458 u99 99),(R (R Z270 u2 2) u5 5)⟩,⟨Z1184,Z4779,Z1184,Z1184⟩,⟨Z1931,Z5718,Z1931,Z1931⟩,⟨(R u113 Z2558 113),Z6620,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z505,Z3665,Z7548,Z505⟩,⟨Z1350,Z5002,Z1350,Z1350⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5864,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2866 u54 54),(R Z7007 u99 99),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z720,Z3866,(R Z7653 u99 99),Z720⟩,⟨(R u89 Z1509 89),Z5186,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2261 48),Z6204,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3052,Z7135,Z3052,Z3052⟩⟩,⟨⟨Z1019,Z4496,Z7822,Z1019⟩,⟨(R u96 Z1646 96),Z5396,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),Z6428,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3235,(R Z7248 u99 99),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z300,Z3503,Z7478,Z300⟩,⟨Z1200,Z4873,Z1200,Z1200⟩,⟨Z1978,Z5752,Z1978,Z1978⟩,⟨(R Z2677 u115 115),Z6704,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R (R Z586 u4 4) u11 11),Z3710,Z7574,(R (R Z586 u4 4) u11 11)⟩,⟨(R u89 Z1399 89),Z5062,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2151,Z6061,Z2151,Z2151⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7044 u99 99),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z765,Z3884,Z7676,Z765⟩,⟨(R u96 Z1546 96),Z5233,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2307,(R Z6316 u99 99),Z2307,Z2307⟩,⟨Z3101,Z7155,Z3101,Z3101⟩⟩,⟨⟨Z1051,Z4628,Z1051,Z1051⟩,⟨Z1712,Z5430,Z1712,Z1712⟩,⟨(R u112 Z2431 112),Z6461,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7271,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3376,Z7413,(R u65 Z70 65)⟩,⟨(R u118 Z1125 118),Z4734,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1820,Z5563,Z1820,Z1820⟩,⟨(R u112 Z2473 112),Z6541,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z377,Z3572,Z7505,Z377⟩,⟨(R u96 Z1247 96),Z4922,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2026 u99 99),Z5797,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6943,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z654,Z3793,Z7606,Z654⟩,⟨(R u96 Z1445 96),Z5106,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2185,Z6132,Z2185,Z2185⟩,⟨Z2993,Z7088,Z2993,Z2993⟩⟩,⟨⟨Z923,Z4124,Z7753,Z923⟩,⟨(R u32 Z1582 32),Z5287,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2337,(R Z6366 u99 99),Z2337,Z2337⟩,⟨(R Z3153 u117 117),Z7202,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z3434,Z7433,(R u68 (R Z188 u67 67) 68)⟩,⟨Z1159,Z4760,Z1159,Z1159⟩,⟨(R (R Z1893 u5 5) u33 33),Z5665,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2509 113),(R Z6588 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3637,(R Z7533 u99 99),(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1335 89),Z4956,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2064 112),Z5847,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2822,(R Z6973 u99 99),Z2822,Z2822⟩⟩,⟨⟨Z702,Z3847,Z7630,Z702⟩,⟨Z1490,Z5146,Z1490,Z1490⟩,⟨(R u75 Z2234 75),Z6177,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3028,(R Z7109 u99 99),Z3028,Z3028⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4228,(R Z7783 u99 99),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1632 32),Z5339,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2359 48),Z6412,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u118 Z3193 118),Z7224,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨Z287,Z3464,Z7462,Z287⟩,⟨Z1188,Z4805,Z1188,Z1188⟩,⟨(R Z1950 u54 54),Z5733,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2647,Z6640,Z2647,Z2647⟩⟩,⟨⟨(R Z509 u73 73),Z3672,Z7553,(R Z509 u73 73)⟩,⟨Z1359,Z5010,Z1359,Z1359⟩,⟨(R Z2131 u73 73),Z5870,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2873,Z7012,Z2873,Z2873⟩⟩,⟨⟨Z738,Z3871,(R Z7658 u99 99),Z738⟩,⟨Z1516,Z5203,Z1516,Z1516⟩,⟨(R u112 Z2275 112),Z6220,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3074,(R Z7139 u99 99),Z3074,Z3074⟩⟩,⟨⟨Z1024,Z4528,Z7839,Z1024⟩,⟨(R u96 Z1650 96),Z5402,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2402 48),Z6441,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3251,Z7256,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z310,Z3515,Z7486,Z310⟩,⟨(R u32 Z1209 32),Z4900,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,Z5765,Z1990,Z1990⟩,⟨(R u49 Z2693 49),Z6887,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z3733,(R Z7588 u99 99),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u75 Z1403 75),Z5066,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2162,(R Z6066 u99 99),Z2162,Z2162⟩,⟨Z2959,Z7051,Z2959,Z2959⟩⟩,⟨⟨Z777,Z3984,Z7686,Z777⟩,⟨(R u96 Z1556 96),Z5247,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,Z6324,Z2312,Z2312⟩,⟨Z3107,Z7161,Z3107,Z3107⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4648,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5478,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),Z6468,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7277,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3393,Z7417,(R u3 (R u1 Z104 1) 3)⟩,⟨(R u118 Z1130 118),Z4738,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R Z1843 u4 4),Z5580,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2477 112),Z6557,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z382,Z3595,Z7510,Z382⟩,⟨(R u89 Z1293 89),Z4927,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2030,Z5815,Z2030,Z2030⟩,⟨Z2787,(R Z6950 u99 99),Z2787,Z2787⟩⟩,⟨⟨(R Z667 u73 73),Z3820,Z7611,(R Z667 u73 73)⟩,⟨(R u96 Z1452 96),Z5122,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,Z6140,Z2189,Z2189⟩,⟨Z2997,Z7094,Z2997,Z2997⟩⟩,⟨⟨(R Z932 u81 81),Z4160,Z7768,(R Z932 u81 81)⟩,⟨(R u96 Z1602 96),Z5304,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2341,Z6373,Z2341,Z2341⟩,⟨Z3158,Z7208,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3443,Z7447,(R u68 (R Z192 u67 67) 68)⟩,⟨Z1164,Z4769,Z1164,Z1164⟩,⟨Z1899,Z5690,Z1899,Z1899⟩,⟨(R u113 Z2550 113),(R Z6597 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z496,Z3645,(R Z7538 u99 99),Z496⟩,⟨(R u89 Z1339 89),Z4960,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2071 112),Z5854,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2835 u115 115) u117 117),Z6994,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z706,Z3854,Z7644,Z706⟩,⟨Z1500,Z5162,Z1500,Z1500⟩,⟨(R u48 Z2247 48),Z6186,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3035,Z7115,Z3035,Z3035⟩⟩,⟨⟨Z993,Z4300,(R Z7793 u99 99),Z993⟩,⟨(R u32 Z1637 32),Z5375,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2363 48),(R Z6416 u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3222,(R Z7229 u99 99),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z291,Z3489,Z7468,Z291⟩,⟨Z1192,Z4824,Z1192,Z1192⟩,⟨(R u118 Z1958 118),Z5742,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6652,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u75 Z548 75),Z3684,Z7564,(R u75 Z548 75)⟩,⟨(R Z1385 u11 11),Z5050,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2136,Z5895,Z2136,Z2136⟩,⟨(R u113 Z2921 113),Z7018,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z746 u11 11),Z3875,Z7665,(R Z746 u11 11)⟩,⟨(R u32 Z1522 32),Z5215,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),Z6293,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3080,(R Z7144 u99 99),Z3080,Z3080⟩⟩,⟨⟨(R u68 Z1029 68),Z4576,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u96 Z1654 96),Z5411,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2406 48),Z6445,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3255,(R Z7261 u99 99),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z320,Z3522,Z7491,Z320⟩,⟨(R u32 Z1218 32),Z4906,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1997,Z5771,Z1997,Z1997⟩,⟨(R u49 Z2700 49),Z6893,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u68 Z611 68),Z3759,Z7593,(R u68 Z611 68)⟩,⟨Z1413,Z5071,Z1413,Z1413⟩,⟨Z2167,Z6080,Z2167,Z2167⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7073 u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4028,(R Z7735 u99 99),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1560 96),Z5260,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2316,Z6342,Z2316,Z2316⟩,⟨Z3115,Z7170,Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z4668,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z1756,Z5537,Z1756,Z1756⟩,⟨(R u48 Z2457 48),Z6480,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3320,Z7289,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3333,(R Z7402 u99 99),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,Z4704,Z1100,Z1100⟩,⟨Z1763,Z5543,Z1763,Z1763⟩,⟨(R u48 Z2464 48),Z6488,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3531,Z7497,(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1235 96),Z4913,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2013,Z5777,Z2013,Z2013⟩,⟨(R u118 Z2775 118),Z6910,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z634,Z3764,(R Z7598 u99 99),Z634⟩,⟨(R u32 Z1425 32),Z5089,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2172,Z6113,Z2172,Z2172⟩,⟨Z2984,Z7080,Z2984,Z2984⟩⟩,⟨⟨Z883,Z4064,Z7741,Z883⟩,⟨(R u32 Z1575 32),Z5265,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2328,Z6353,Z2328,Z2328⟩,⟨(R Z3131 u57 57),Z7190,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3412,Z7424,(R u68 Z181 68)⟩,⟨Z1138,Z4746,Z1138,Z1138⟩,⟨(R u68 Z1860 68),Z5603,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u112 Z2482 112),(R Z6570 u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u68 Z398 68),Z3617,Z7525,(R u68 Z398 68)⟩,⟨Z1307,Z4932,Z1307,Z1307⟩,⟨(R u48 Z2044 48),Z5826,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2797,Z6964,Z2797,Z2797⟩⟩,⟨⟨Z677,Z3827,Z7617,Z677⟩,⟨Z1475,Z5138,Z1475,Z1475⟩,⟨Z2206,Z6157,Z2206,Z2206⟩,⟨Z3009,Z7100,Z3009,Z3009⟩⟩,⟨⟨(R u3 Z942 3),Z4188,(R Z7774 u99 99),(R u3 Z942 3)⟩,⟨(R u96 Z1607 96),Z5322,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2346,Z6397,Z2346,Z2346⟩,⟨Z3181,Z7215,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z267,Z3452,(R Z7454 u99 99),Z267⟩,⟨Z1178,Z4775,Z1178,Z1178⟩,⟨Z1924,Z5706,Z1924,Z1924⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6608,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z502,Z3658,Z7544,Z502⟩,⟨Z1347,Z4972,Z1347,Z1347⟩,⟨Z2084,Z5860,Z2084,Z2084⟩,⟨(R Z2862 u54 54),(R Z7003 u99 99),(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨Z717,Z3862,Z7650,Z717⟩,⟨(R u89 Z1505 89),Z5183,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2255 48),(R Z6198 u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3047 u115 115),Z7130,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z1015 u4 4),Z4408,Z7814,(R Z1015 u4 4)⟩,⟨(R u96 Z1643 96),Z5391,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),Z6422,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3232,Z7235,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3498,Z7475,(R Z296 u69 69)⟩,⟨Z1197,Z4862,Z1197,Z1197⟩,⟨(R u118 Z1970 118),Z5748,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2674,Z6692,Z2674,Z2674⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z3704,Z7570,(R u75 (R Z563 u67 67) 75)⟩,⟨(R u75 Z1396 75),Z5059,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2145,Z6051,Z2145,Z2145⟩,⟨(R u113 Z2933 113),Z7033,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u75 Z762 75),Z3880,Z7671,(R u75 Z762 75)⟩,⟨(R u32 Z1533 32),Z5226,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2300,(R Z6313 u99 99),Z2300,Z2300⟩,⟨Z3094,Z7151,Z3094,Z3094⟩⟩,⟨⟨Z1037,Z4596,Z1037,Z1037⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5422,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2428 112),(R Z6457 u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3262,Z7268,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3340,Z7409,(R u65 Z67 65)⟩,⟨(R Z1121 u54 54),Z4728,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u3 Z1783 3),Z5555,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2469 48),(R Z6535 u99 99),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3543,Z7502,(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1242 96),Z4918,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2023,Z5786,Z2023,Z2023⟩,⟨(R u118 Z2779 118),(R Z6937 u99 99),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3771,(R Z7603 u99 99),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1432 32),Z5097,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2181,Z6121,Z2181,Z2181⟩,⟨Z2988,Z7085,Z2988,Z2988⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4096,Z7748,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1579 32),Z5277,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2333,Z6362,Z2333,Z2333⟩,⟨Z3144,Z7198,Z3144,Z3144⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3420,Z7430,(R u68 Z185 68)⟩,⟨Z1142,Z4751,Z1142,Z1142⟩,⟨Z1871,Z5649,Z1871,Z1871⟩,⟨(R u112 Z2487 112),(R Z6577 u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z472,Z3632,Z7530,Z472⟩,⟨Z1327,Z4936,Z1327,Z1327⟩,⟨(R u48 Z2050 48),Z5832,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2810 u51 51),Z6969,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z694,Z3831,Z7627,Z694⟩,⟨Z1482,Z5143,Z1482,Z1482⟩,⟨Z2227,Z6164,Z2227,Z2227⟩,⟨(R (R Z3023 u51 51) u57 57),Z7105,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z967,Z4216,(R Z7779 u99 99),Z967⟩,⟨(R u32 Z1628 32),Z5336,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),Z6409,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3190,Z7220,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3460,(R Z7459 u99 99),(R (R Z272 u2 2) u5 5)⟩,⟨Z1185,Z4782,Z1185,Z1185⟩,⟨Z1933,Z5720,Z1933,Z1933⟩,⟨Z2628,Z6624,Z2628,Z2628⟩⟩,⟨⟨(R Z506 u73 73),Z3666,Z7549,(R Z506 u73 73)⟩,⟨Z1351,Z5004,Z1351,Z1351⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5865,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u118 Z2867 118),(R Z7008 u99 99),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z721,Z3868,(R Z7654 u99 99),Z721⟩,⟨(R u89 Z1510 89),Z5189,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2269 112),Z6205,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3054,Z7136,Z3054,Z3054⟩⟩,⟨⟨(R u68 Z1021 68),Z4500,Z7829,(R u68 Z1021 68)⟩,⟨(R u96 Z1647 96),Z5398,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),Z6434,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3236,Z7249,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3509,Z7483,(R u3 Z305 3)⟩,⟨Z1201,Z4884,Z1201,Z1201⟩,⟨Z1981,Z5760,Z1981,Z1981⟩,⟨(R Z2678 u115 115),Z6708,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R Z588 u11 11),Z3715,Z7575,(R Z588 u11 11)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5063,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2153,Z6062,Z2153,Z2153⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7045,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R u75 Z767 75),Z3885,Z7677,(R u75 Z767 75)⟩,⟨(R u96 Z1547 96),Z5236,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2309,Z6318,Z2309,Z2309⟩,⟨Z3103,Z7156,Z3103,Z3103⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4632,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1723,Z5436,Z1723,Z1723⟩,⟨(R u112 Z2432 112),Z6464,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7272,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3378,(R Z7414 u99 99),(R u65 Z71 65)⟩,⟨Z1127,Z4735,Z1127,Z1127⟩,⟨Z1821,Z5564,Z1821,Z1821⟩,⟨(R u112 Z2474 112),Z6544,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z378 u4 4),Z3575,Z7506,(R Z378 u4 4)⟩,⟨(R u89 Z1281 89),Z4923,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2027,Z5799,Z2027,Z2027⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6945,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z660,Z3794,Z7608,Z660⟩,⟨(R u96 Z1446 96),Z5107,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2186,(R Z6134 u99 99),Z2186,Z2186⟩,⟨Z2994,Z7091,Z2994,Z2994⟩⟩,⟨⟨Z929,Z4148,Z7758,Z929⟩,⟨(R u96 Z1599 96),Z5293,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2338,(R Z6368 u99 99),Z2338,Z2338⟩,⟨(R Z3155 u117 117),Z7205,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3437,(R Z7444 u99 99),(R u68 (R Z189 u67 67) 68)⟩,⟨Z1160,Z4761,Z1160,Z1160⟩,⟨(R (R Z1894 u5 5) u33 33),Z5671,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2518 113),(R Z6592 u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3639,(R Z7535 u99 99),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1336 89),Z4957,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2065 112),Z5849,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2823,Z6975,Z2823,Z2823⟩⟩,⟨⟨Z703,Z3848,Z7631,Z703⟩,⟨(R u89 Z1497 89),Z5147,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R Z2236 u99 99),Z6182,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3029,Z7110,Z3029,Z3029⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4236,(R Z7784 u99 99),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1633 32),Z5362,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2360 48),(R Z6413 u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u118 Z3201 118),Z7225,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨Z288,Z3465,Z7465,Z288⟩,⟨Z1189,Z4806,Z1189,Z1189⟩,⟨(R u118 Z1953 118),Z5738,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2648,Z6641,Z2648,Z2648⟩⟩,⟨⟨(R Z510 u73 73),Z3675,Z7561,(R Z510 u73 73)⟩,⟨Z1360,Z5011,Z1360,Z1360⟩,⟨(R Z2133 u73 73),Z5871,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u118 Z2878 118),Z7014,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z739,Z3872,(R Z7659 u99 99),Z739⟩,⟨Z1519,Z5211,Z1519,Z1519⟩,⟨(R u112 Z2279 112),Z6221,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3075,(R Z7141 u99 99),Z3075,Z3075⟩⟩,⟨⟨(R u68 Z1025 68),Z4536,Z7851,(R u68 Z1025 68)⟩,⟨(R u96 Z1651 96),Z5404,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2403 48),Z6442,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3252,(R Z7257 u99 99),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z3517,Z7487,(R u3 Z317 3)⟩,⟨(R u32 Z1212 32),Z4903,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1992,Z5767,Z1992,Z1992⟩,⟨(R u49 Z2694 49),Z6888,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z3735,Z7589,(R u75 (R u68 Z599 68) 75)⟩,⟨Z1404,Z5068,Z1404,Z1404⟩,⟨Z2164,(R Z6067 u99 99),Z2164,Z2164⟩,⟨Z2962,Z7068,Z2962,Z2962⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4012,Z7687,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1557 96),Z5253,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2313,Z6326,Z2313,Z2313⟩,⟨Z3108,Z7162,Z3108,Z3108⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4656,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5484,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2436 112),Z6469,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7280,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u3 Z113 3) u4 4) u11 11),Z3394,Z7419,(R (R (R u3 Z113 3) u4 4) u11 11)⟩,⟨(R u118 Z1131 118),Z4740,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1844 u4 4),Z5581,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2478 112),Z6560,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u68 Z385 68),Z3613,Z7511,(R u68 Z385 68)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z4928,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2032 48),Z5816,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2789,Z6959,Z2789,Z2789⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3821,Z7612,(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1456 96),Z5127,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2192,Z6142,Z2192,Z2192⟩,⟨Z2998,Z7095,Z2998,Z2998⟩⟩,⟨⟨(R Z933 u81 81),Z4164,(R Z7769 u99 99),(R Z933 u81 81)⟩,⟨(R u96 Z1603 96),Z5305,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2342,Z6380,Z2342,Z2342⟩,⟨Z3164,Z7211,Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z247,Z3445,Z7449,Z247⟩,⟨Z1167,Z4770,Z1167,Z1167⟩,⟨(R Z1919 u69 69),Z5692,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2551 113),(R Z6598 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z497,Z3649,Z7539,Z497⟩,⟨(R u89 Z1340 89),Z4961,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2073 112),Z5855,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2836 u115 115) u117 117),Z6999,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z707,Z3855,Z7645,Z707⟩,⟨Z1501,Z5163,Z1501,Z1501⟩,⟨(R u48 Z2248 48),Z6188,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3037,Z7116,Z3037,Z3037⟩⟩,⟨⟨Z1002,Z4344,(R Z7795 u99 99),Z1002⟩,⟨(R u32 Z1638 32),Z5376,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2364 48),Z6417,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3224,Z7230,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z292,Z3491,Z7470,Z292⟩,⟨Z1193,Z4854,Z1193,Z1193⟩,⟨(R u118 Z1960 118),Z5743,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2670,Z6660,Z2670,Z2670⟩⟩,⟨⟨(R u75 Z557 75),Z3697,Z7565,(R u75 Z557 75)⟩,⟨(R u89 Z1388 89),Z5053,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2138,Z5943,Z2138,Z2138⟩,⟨(R u113 Z2924 113),Z7019,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z747 u11 11),Z3876,Z7666,(R Z747 u11 11)⟩,⟨(R u32 Z1523 32),Z5216,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),Z6294,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3081,Z7145,Z3081,Z3081⟩⟩,⟨⟨Z1030,Z4580,Z1030,Z1030⟩,⟨(R u96 Z1655 96),Z5412,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2407 48),Z6446,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3258,(R Z7262 u99 99),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z334,Z3524,(R Z7492 u99 99),Z334⟩,⟨(R u32 Z1219 32),Z4907,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2001,Z5773,Z2001,Z2001⟩,⟨(R u118 Z2771 118),Z6904,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z618,Z3760,Z7594,Z618⟩,⟨(R u32 Z1418 32),Z5072,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2168,Z6088,Z2168,Z2168⟩,⟨(R (R Z2970 u50 50) u57 57),Z7075,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4032,(R Z7737 u99 99),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1561 96),Z5261,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2318,Z6346,Z2318,Z2318⟩,⟨Z3119,Z7171,Z3119,Z3119⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z4672,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z1759,Z5538,Z1759,Z1759⟩,⟨(R u48 Z2458 48),Z6481,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3322,Z7292,Z3322,Z3322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37855 ok37855)
