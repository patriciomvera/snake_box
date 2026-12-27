import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s32110 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 9372080975723843518480) (lf 1204357) (lf 1204357)) (node (lf 3288719377) (lf 8043618185729653817398) (lf 3288719377) (lf 3288719377)) (node (lf 122609439694991) (lf 1125991177113255974) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584161841) (lf 8781695092272004923406) (lf 7584161841) (lf 7584161841))) (node (node (lf 97316511015053) (lf 9371756723147742019612) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424767508519) (lf 9150666036628746534988) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443416725) (lf 801718802353078280) (lf 16443416725) (lf 16443416725)) (node (lf 1144050661371592886) (lf 6567788572444494970906) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 49481915793435) (lf 9371783745845017919518) (lf 49481915793435) (lf 49481915793435)) (node (lf 8389107757) (lf 141299189956616) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 1126008766681628680) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056889) (lf 8560235096289913225252) (lf 1056889) (lf 1056889))) (node (node (lf 100617059377319) (lf 7527172396562072010796) (lf 100617059377319) (lf 100617059377319)) (node (lf 125358554317000) (lf 1157522970701611028) (lf 125358554317000) (lf 125358554317000)) (node (lf 1777873) (lf 6124985643284297842702) (lf 1777873) (lf 1777873)) (node (lf 3539297) (lf 9224317901636362715206) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4899151881) (lf 9150296712871999160344) (lf 4899151881) (lf 4899151881)) (node (lf 1466419) (lf 9372062982216054931510) (lf 1466419) (lf 1466419)) (node (lf 7583965257) (lf 1157555959406379078) (lf 7583965257) (lf 7583965257)) (node (lf 16309182643) (lf 9002704743684521541652) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190542357) (lf 8043699236229295472668) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577388723) (lf 9298239990318203011150) (lf 16577388723) (lf 16577388723)) (node (lf 14967038151) (lf 1071938082556772360) (lf 14967038151) (lf 14967038151)) (node (lf 2056315) (lf 9224173762259030786074) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 9150666011339979096094) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341883) (lf 725160913262510092) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 1099009158747635720) (lf 6241820701) (lf 6241820701)) (node (lf 3375385) (lf 9076599816266155704358) (lf 3375385) (lf 3375385))) (node (node (lf 101716168335525) (lf 9372080991117006307372) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 747682203089248282) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 8781343811501069385742) (lf 66528037642281) (lf 66528037642281)) (lf 3506557))) (node (node (node (lf 112709673787525) (lf 9372080980121890029592) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482805) (lf 9298122885732774887482) (lf 1482805) (lf 1482805)) (node (lf 5772050515) (lf 1157555960211685458) (lf 5772050515) (lf 5772050515)) (node (lf 139104933028021) (lf 9076545763175022510100) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117110136283269) (lf 6862963501421172195358) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416622761) (lf 9150666042126304673878) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 801730896981164040) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663316666) (lf 9076743924857162055706) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12819095695) (lf 8855274917277769089064) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 1157560353560641548) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 6567734521552385032204) (lf 6376087583) (lf 6376087583)) (node (lf 3506473) (lf 8781596026274342125606) (lf 3506473) (lf 3506473))) (node (node (lf 1523886) (lf 8855419035764380090414) (lf 1523886) (lf 1523886)) (node (lf 6040436811) (lf 1157559254988521498) (lf 6040436811) (lf 6040436811)) (node (lf 1117020815994978472) (lf 7453232281387094294542) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 7822122127965194256400))) (node (node (node (lf 43433863553039) (lf 9371657643955939688476) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702322573477) (lf 9298113886230101524552) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327672045651) (lf 1126035157578367094) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440148023) (lf 9224317874148572020756) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 100066162573458) (lf 9150395795362336374814) (lf 100066162573458) (lf 100066162573458)) (node (lf 12685107355) (lf 88520619204628) (lf 12685107355) (lf 12685107355)) (node (lf 67626341195803) (lf 1107976775717404680) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243729007) (lf 8560090981101837107236) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 99517413531813) (lf 9371909852132142661672) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515681) (lf 1157540562485264398) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 8560090967907697573900) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 9224263847445717893170) (lf 3547567) (lf 3547567))) (node (node (lf 11142328850567662002190) (lf 8855392017465150701620) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 990906280989769868) (lf 1157562554194542628) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69276749652014) (lf 8560181040999756775438) (lf 69276749652014) (lf 69276749652014)) (lf 9297969740255699828752)))) (node (node (node (node (lf 1155205) (lf 6641530511643681980440) (lf 1155205) (lf 1155205)) (node (lf 7583703081) (lf 7896134305132256542774) (lf 7583703081) (lf 7583703081)) (node (lf 131405532684431) (lf 909824992068845618) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731607728) (lf 9003083042754686468110) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1220755) (lf 9371765730346996776988) (lf 1220755) (lf 1220755)) (node (lf 65425170161703) (lf 9372062994310682837068) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426781003847) (lf 1044913185854963720) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393817) (lf 8560036932408750424090) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 120409073885339) (lf 9298077834343338311710) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 115454224113672) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675210) (lf 1098989367538040840) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105593) (lf 9224317882944665042980) (lf 2105593) (lf 2105593))) (node (node (lf 12215238823) (lf 9371864818334892130348) (lf 12215238823) (lf 12215238823)) (node (lf 125358554316932) (lf 1157540562887917588) (lf 125358554316932) (lf 125358554316932)) (node (lf 1712289) (lf 7748299121773691174926) (lf 1712289) (lf 1712289)) (node (lf 3539313) (lf 8781596046065551425610) (lf 3539313) (lf 3539313)))) (node (node (node (lf 40134926016521) (lf 6641602569237720039448) (lf 40134926016521) (lf 40134926016521)) (node (lf 3892756531) (lf 9150485882748046737466) (lf 3892756531) (lf 3892756531)) (node (lf 14027448521) (lf 1157560357452955718) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 7453223277486374420500) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46181367611413) (lf 8043735265026314502172) (lf 46181367611413) (lf 46181367611413)) (node (lf 9076653869361651925158) (lf 8855419056655101018196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401685) (lf 738675003700232200) (lf 5973401685) (lf 5973401685)) (node (lf 69827243499579) (lf 8781541976481743814682) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8117414157133615939724) (lf 9372080983420424912926) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228243487) (lf 738678858970333196) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 5460875833932270125068) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 8560181054193896308774) (lf 3490073) (lf 3490073))) (node (node (lf 128104984289445) (lf 9371765740242601426990) (lf 128104984289445) (lf 128104984289445)) (node (lf 14564270279) (lf 1157522971104264218) (lf 14564270279) (lf 14564270279)) (node (lf 65978214719528) (lf 6125057700878335901710) (lf 65978214719528) (lf 65978214719528)) (lf 3408255))) (node (node (node (lf 112710479093893) (lf 6641539521041959993372) (lf 112710479093893) (lf 112710479093893)) (node (lf 29140480991253) (lf 9298140900131284402234) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211795902611) (lf 1157555961688080488) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664461525) (lf 7748434233061047418900) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7822230218758660702340) (lf 7600842271570151194654) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622825) (lf 9372062999808240975958) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 1044925280483049480) (lf 16711885001) (lf 16711885001)) (node (lf 8389615733) (lf 9224443978236673507354) (lf 8389615733) (lf 8389615733))) (node (node (lf 270367) (lf 7600959370658021179432) (lf 270367) (lf 270367)) (node (lf 466993) (lf 725164211931660302) (lf 466993) (lf 466993)) (node (lf 8523604047) (lf 6125057699778824273932) (lf 8523604047) (lf 8523604047)) (node (lf 3424565) (lf 9003056034351061729318) (lf 3424565) (lf 3424565))) (node (node (lf 3020201997) (lf 9372080992216517935150) (lf 3020201997) (lf 3020201997)) (node (lf 14631403723) (lf 1157562553523453978) (lf 14631403723) (lf 14631403723)) (node (lf 7583932461) (lf 9002758783581515202574) (lf 7583932461) (lf 7583932461)) (lf 6862900443329807499280))) (node (node (node (lf 113260302041231) (lf 6641602571436743295004) (lf 113260302041231) (lf 113260302041231)) (node (lf 103915996881045) (lf 9372062992111659581512) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262711230484) (lf 693631310173929480) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 65978684325942) (lf 9076897043945958047764) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 117659959279762) (lf 8855256897381701435422) (lf 117659959279762) (lf 117659959279762)) (node (lf 16845889723) (lf 137449759055994) (lf 16845889723) (lf 16845889723)) (node (lf 67626072629275) (lf 945853783786012680) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186634616894) (lf 7453376408669798318116) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905424130181) (lf 9371927866530652176424) (lf 125905424130181) (lf 125905424130181)) (node (lf 2105505) (lf 1157559254183215118) (lf 2105505) (lf 2105505)) (node (lf 1056857) (lf 8560181039900245147660) (lf 1056857) (lf 1056857)) (node (lf 3391821) (lf 9224281861844227407922) (lf 3391821) (lf 3391821))) (node (node (lf 16040468655) (lf 9150566944242804670516) (lf 16040468655) (lf 16040468655)) (node (lf 43435743043599) (lf 1157533967026012198) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735727) (lf 9224263827654508593166) (lf 140203907735727) (lf 140203907735727)) (lf 7527172381168909221904)))) (node (node (node (node (lf 122889) (lf 7895909108658213191704) (lf 122889) (lf 122889)) (node (lf 11879702673) (lf 8855401025763917086774) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297806) (lf 1157552659529269298) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 6051225691885624573972) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269907) (lf 7896044218846057807900) (lf 1269907) (lf 1269907)) (node (lf 101717107957927) (lf 9150548944137946316878) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 693635708220506120) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445145505848) (lf 9224119719063502241818) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 981871590655615122) (lf 9298086841542593069086) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16980091061) (lf 141302814277640) (lf 16980091061) (lf 16980091061)) (node (lf 9224362949183415074970) (lf 1071972167417741320) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3482023) (lf 9224443983734231646244) (lf 3482023) (lf 3482023))) (node (node (lf 57727112241161) (lf 8855419034664868462636) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839118407) (lf 1157555956050935828) (lf 5839118407) (lf 5839118407)) (node (lf 16443580645) (lf 9224038647673139658766) (lf 16443580645) (lf 16443580645)) (node (lf 3449251) (lf 9076897073632771997770) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42333143965709) (lf 8043591147639215128600) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816619585683) (lf 9371864826031473524794) (lf 102816619585683) (lf 102816619585683)) (node (lf 16174948557) (lf 1157552661139882058) (lf 16174948557) (lf 16174948557)) (node (lf 68177774944308) (lf 9002749779680795328532) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 99516071190675) (lf 9298140883638609985564) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639541) (lf 9372026969911710318676) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 909811792090447880) (lf 8120901717) (lf 8120901717)) (node (lf 69277487677498) (lf 7748542322750639390746) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 52228882915343) (lf 8855211866882985787432) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 1157522970164740108) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 7305550241306580729868) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 9224263840848648126502) (lf 3440925) (lf 3440925))) (node (node (lf 1044931881915957412) (lf 7600959373956556062766) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15638077641) (lf 1157536165243994138) (lf 15638077641) (lf 15638077641)) (node (lf 136904835899561) (lf 7748371179367729233934) (lf 136904835899561) (lf 136904835899561)) (lf 3539327))) (node (node (node (lf 918820095555379332) (lf 7526983236581629083676) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64324987297813) (lf 9372026955618059157562) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089990970954121427) (lf 1157562558757945448) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9298276040563618513076) (lf 9002902902068126203924) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282175635) (lf 9297942726354516951070) (lf 12282175635) (lf 12282175635)) (node (lf 34638576115739) (lf 9298276025712291807322) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398278219) (lf 1125990074983677960) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389566557) (lf 7748380198661611896868) (lf 8389566557) (lf 8389566557))) (node (node (lf 1319071) (lf 9150503887250951602216) (lf 1319071) (lf 1319071)) (node (lf 1564849) (lf 1157516373229092878) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 7453232280287582666764) (lf 14967070927) (lf 14967070927)) (node (lf 3391803) (lf 9224443984833743274022) (lf 3391803) (lf 3391803))) (node (node (lf 12684992677) (lf 7822320306140008218676) (lf 12684992677) (lf 12684992677)) (node (lf 5167996941) (lf 1157536165915082788) (lf 5167996941) (lf 5167996941)) (node (lf 7516815404) (lf 7453286324582622838798) (lf 7516815404) (lf 7516815404)) (lf 9150296708473952649232))) (node (node (node (lf 9346855575561) (lf 6715398554930970476572) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 9150539935839179931724) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330785941) (lf 891789696731021320) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204444672183) (lf 7305649328194964455450) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12416393365) (lf 7527109338470707314718) (lf 12416393365) (lf 12416393365)) (node (lf 16845856923) (lf 141296773742600) (lf 16845856923) (lf 16845856923)) (node (lf 138003542139083) (lf 1107983372787269640) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204310388927) (lf 9076689887159191650340) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1026919682631073957) (lf 9298275998224501112872) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 13758963845) (lf 1157562552718147598) (lf 13758963845) (lf 13758963845)) (node (lf 1827033) (lf 9224263826554996965388) (lf 1827033) (lf 1827033)) (node (lf 3391829) (lf 9224317890641246437426) (lf 3391829) (lf 3391829))) (node (node (lf 12819226767) (lf 9298239976024551850036) (lf 12819226767) (lf 12819226767)) (node (lf 114912858300615) (lf 1044926383820439590) (lf 114912858300615) (lf 114912858300615)) (node (lf 139654084812974) (lf 9002920913168100835342) (lf 139654084812974) (lf 139654084812974)) (lf 9371864802941729341456)))) (node (node (node (node (lf 581647) (lf 6862900447727854010392) (lf 581647) (lf 581647)) (node (lf 16174686381) (lf 9371927874227233570870) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 1157536168196784198) (lf 5436465225) (lf 5436465225)) (node (lf 16577880275) (lf 7453178241490100633620) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 9297996768450533867548) (lf 14161240211) (lf 14161240211)) (node (lf 16577405111) (lf 9150566958536455831630) (lf 16577405111) (lf 16577405111)) (node (lf 135804116164807) (lf 891794094777597960) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360920) (lf 8560090975604278968346) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1286173) (lf 8855419026968287068190) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 141303753916424) (lf 1564735) (lf 1564735)) (node (lf 8389369947) (lf 1071984262045827080) (lf 8389369947) (lf 8389369947)) (node (lf 3440913) (lf 7748434242956652068902) (lf 3440913) (lf 3440913))) (node (node (lf 89462576903014139050622984) (lf 9298239971626505338924) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 13826064583) (lf 1157560354097512468) (lf 13826064583) (lf 13826064583)) (node (lf 16443547813) (lf 7305604285601620901902) (lf 16443547813) (lf 16443547813)) (lf 3375485))) (node (node (node (lf 41784394776589) (lf 9150503878454858579992) (lf 41784394776589) (lf 41784394776589)) (node (lf 1089973376620331187) (lf 9371873833230728282170) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948497) (lf 1157560357721391178) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576181) (lf 7748380189865518874644) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108257235077) (lf 9372062967922403770396) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639157) (lf 8855419057754612645974) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 1098962979258581000) (lf 8120901657) (lf 8120901657)) (node (lf 140204578660539) (lf 9076707896060143026202) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10551960982613844549646) (lf 8043600163634562908200) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819292319) (lf 1157552656979132428) (lf 12819292319) (lf 12819292319)) (node (lf 9298154428528259072156) (lf 6124985642184786214924) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3408159) (lf 9002920926362240368678) (lf 3408159) (lf 3408159))) (node (node (lf 12550791341) (lf 8855364992568851546158) (lf 12550791341) (lf 12550791341)) (node (lf 50033081294923) (lf 1157552657918656538) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835670185) (lf 9076536752677232869390) (lf 136904835670185) (lf 136904835670185)) (lf 6641530507245635469328))) (node (node (node (lf 1171471) (lf 8043492070646436053020) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 9298077857433082495048) (lf 134702591025331) (lf 134702591025331)) (node (lf 1089990970954113170) (lf 1157562559160598638) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9298276040562678857908) (lf 9002920916466635718676) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12282224787) (lf 7600869293167915466782) (lf 12282224787) (lf 12282224787)) (node (lf 11585104751533025091634) (lf 9372063014101892137072) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 52232909905995) (lf 945847186716147720) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153060609606975676) (lf 9224119724561060380708) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1351717) (lf 8043708250025619996712) (lf 1351717) (lf 1351717)) (node (lf 1548465) (lf 1157533965415399438) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 9002758782482003574796) (lf 17114587351) (lf 17114587351)) (node (lf 3440961) (lf 7748524321546269409330) (lf 3440961) (lf 3440961))) (node (node (lf 103915460010125) (lf 9371864822732938641460) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832738507) (lf 1157555957124677668) (lf 14832738507) (lf 14832738507)) (node (lf 69826572574767) (lf 9002812826777043746830) (lf 69826572574767) (lf 69826572574767)) (lf 7527046280379342618640))) (node (node (node (lf 82209907356971112272592904) (lf 6862999529118679597084) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9002857885867424645268) (lf 8855419052257054507084) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443449557) (lf 666610811518697480) (lf 16443449557) (lf 16443449557)) (node (lf 140204310192311) (lf 8781388854094412939290) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 50029859676187) (lf 8043618172535514284062) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124061) (lf 91270269943816) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356819) (lf 1044943972181000200) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881518900173848766) (lf 8781559996377811468324) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1368103) (lf 9150395803058917769260) (lf 1368103) (lf 1368103)) (node (lf 15369674957) (lf 1157515274120101908) (lf 15369674957) (lf 15369674957)) (node (lf 1810649) (lf 9076870017950147264524) (lf 1810649) (lf 1810649)) (node (lf 3440993) (lf 9002920943954426413126) (lf 3440993) (lf 3440993))) (node (node (lf 131404458746023) (lf 9372080995515052818484) (lf 131404458746023) (lf 131404458746023)) (node (lf 122609439695047) (lf 1098969579348983846) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584211049) (lf 8781596013080202592270) (lf 7584211049) (lf 7584211049)) (lf 9371927853336512643088))))) (node (node (node (node (node (lf 1196164) (lf 5829873772398985314328) (lf 1196164) (lf 1196164)) (node (lf 3288703017) (lf 9297996782744185028662) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717199) (lf 1157562554328760358) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991730552880) (lf 9003056021156922195982) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7674638256168252850316) (lf 6863008536317934354460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638307680295) (lf 9298239989218691383372) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406036) (lf 891790796242665480) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144050111280234678) (lf 7305658335394219212826) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 49481915809819) (lf 8043681222930297585694) (lf 49481915809819) (lf 49481915809819)) (node (lf 8389107741) (lf 108862456250376) (lf 8389107741) (lf 8389107741)) (node (lf 120410684874907) (lf 945866977925742600) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056881) (lf 8781596025174830497828) (lf 1056881) (lf 1056881))) (node (node (lf 100067236446375) (lf 8043699245025388494892) (lf 100067236446375) (lf 100067236446375)) (node (lf 116561924391044) (lf 891801246838079508) (lf 116561924391044) (lf 116561924391044)) (node (lf 2105561) (lf 6567707501054132387854) (lf 2105561) (lf 2105561)) (node (lf 3457393) (lf 9224416980828165046342) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4899282953) (lf 9297870665461944008728) (lf 4899282953) (lf 4899282953)) (node (lf 32439284441139) (lf 9372080996614564446262) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436416017) (lf 1098987171535028294) (lf 5436416017) (lf 5436416017)) (node (lf 9224480056519836713138) (lf 6125057704176870785044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801155093) (lf 9298077833243826683932) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292327) (lf 9298276019115222040654) (lf 12819292327) (lf 12819292327)) (node (lf 16577650887) (lf 1098959680723648520) (lf 16577650887) (lf 16577650887)) (node (lf 69827377979483) (lf 7453376403172240179226) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 85837127663781805736230924) (lf 9298239963929923944478) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228309039) (lf 1157506477490077708) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1126030756914511880) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 9224173768856100552742) (lf 3408153) (lf 3408153))) (node (node (lf 128104447402149) (lf 7379508373079091216430) (lf 128104447402149) (lf 128104447402149)) (node (lf 12101532535098593321030) (lf 747686059164614682) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 62129453998121) (lf 9002704740385986658318) (lf 62129453998121) (lf 62129453998121)) (lf 3539325))) (node (node (node (lf 112710479126669) (lf 6198817663272125448220) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638579221) (lf 9371909862027747311674) (lf 31339638579221) (lf 31339638579221)) (node (lf 6040485971) (lf 1157559258746617938) (lf 6040485971) (lf 6040485971)) (node (lf 136905641205973) (lf 9224119715764967358484) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 6641530511650192507012) (lf 8043555122140730982430) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622745) (lf 9298239994716249522262) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 891802890870751240) (lf 14564368585) (lf 14564368585)) (node (lf 1135045111048782010) (lf 9003056027753991962650) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 14966579343) (lf 9150422822457658785832) (lf 14966579343) (lf 14966579343)) (node (lf 516153) (lf 1157562552583929868) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 7305604284502109274124) (lf 6376054863) (lf 6376054863)) (node (lf 3522857) (lf 9002956955159259398182) (lf 3522857) (lf 3522857))) (node (node (lf 1417261) (lf 9371927869829187059758) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 1107974029354909722) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621220008) (lf 7748380186566983991310) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 8043483056850111528976))) (node (node (node (lf 113811198713999) (lf 6862945485923151052828) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702322573461) (lf 9298239987019668127816) (lf 134702322573461) (lf 134702322573461)) (node (lf 51132995624981) (lf 1157562559697469558) (lf 51132995624981) (lf 51132995624981)) (node (lf 69826975031351) (lf 9003056024455457079316) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117658348617874) (lf 9297969747952281223198) (lf 117658348617874) (lf 117658348617874)) (node (lf 16845873339) (lf 88521021857818) (lf 16845873339) (lf 16845873339)) (node (lf 67626072694859) (lf 1125991174495322120) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243663455) (lf 8781451909986754379812) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 95119098552453) (lf 8855419032465845207080) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105529) (lf 1157552657113350158) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 8781451896792614846476) (lf 778329) (lf 778329)) (node (lf 3424585) (lf 7748542335944778924082) (lf 3424585) (lf 3424585))) (node (node (lf 91277957943850287122137102) (lf 9150539922645040398388) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 801732003941990438) (lf 1695823) (lf 1695823)) (node (lf 61580100878382) (lf 8781541969884674048014) (lf 61580100878382) (lf 61580100878382)) (lf 9371765723749927010320)))) (node (node (node (node (lf 11074183301) (lf 6862891440528599253016) (lf 11074183301) (lf 11074183301)) (node (lf 7583703057) (lf 9150512902146787754038) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297862) (lf 1157536166854606898) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445818464106941382832) (lf 9224443971639603740686) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10403094675) (lf 7379535384781250838556) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544570728498) (lf 9372081008709192351820) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 12618104422856315822150) (lf 1071934784021839880) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 66528440393785) (lf 8781397861293667696666) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 120409073901723) (lf 8043708244528061857822) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091067) (lf 115459526115336) (lf 16980091067) (lf 16980091067)) (node (lf 8191345281055680184474) (lf 1107996566926999560) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105585) (lf 9003056033251550101540) (lf 2105585) (lf 2105585))) (node (node (lf 1384489) (lf 7896134299634698403884) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1044923634168954900) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 8559955861018387841038) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375481) (lf 9076743951245441122378) (lf 3375481) (lf 3375481)))) (node (node (node (lf 40134926082057) (lf 7527046284777389129752) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816619602099) (lf 8043699252721969889338) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948559) (lf 1126008769299300422) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 7748371182666264117268) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46182978224149) (lf 8043744272225569259548) (lf 46182978224149) (lf 46182978224149)) (node (lf 3825655833) (lf 9150566961834990714964) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 747682203089190920) (lf 5973401673) (lf 5973401673)) (node (lf 69277555056730) (lf 9002902905366661087258) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 8117414157133615890572) (lf 7379472340983537303592) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8523341871) (lf 1157515273583230988) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 6051171644292049518604) (lf 16980353243) (lf 16980353243)) (node (lf 3522841) (lf 8781541983078813581350) (lf 3522841) (lf 3522841))) (node (node (lf 128105521160357) (lf 8043618181331607306286) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638012103) (lf 891801247240732698) (lf 15638012103) (lf 15638012103)) (node (lf 61579698176040) (lf 6567779558648170446862) (lf 61579698176040) (lf 61579698176040)) (lf 3441023))) (node (node (node (lf 112711552835717) (lf 6715326497336932417564) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412517) (lf 9371927876426256826426) (lf 64324987412517) (lf 64324987412517)) (node (lf 133605361377491) (lf 1157559260223012968) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664461493) (lf 8560090972305744085012) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7822230220957683957892) (lf 8043564129339985739806) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622809) (lf 9150666044325327929434) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 1071946878649925640) (lf 14564270233) (lf 14564270233)) (node (lf 68727732084797) (lf 6567788577942053109796) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270365) (lf 9298059825442386935848) (lf 270365) (lf 270365)) (node (lf 96718788214909369626001440) (lf 1157515273717448718) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 8781388846397831544844) (lf 6375989279) (lf 6375989279)) (node (lf 3359031) (lf 9076843010646034153510) (lf 3359031) (lf 3359031))) (node (node (lf 11068316686594672459788) (lf 9371765743541136310324) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14631420107) (lf 1157522971775352868) (lf 14631420107) (lf 14631420107)) (node (lf 8389238829) (lf 9076545759876487626766) (lf 8389238829) (lf 8389238829)) (lf 7600770206279531741200))) (node (node (node (lf 113261375783055) (lf 7379472334386467536924) (lf 113261375783055) (lf 113261375783055)) (node (lf 134702859460773) (lf 9372081006510169096264) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368595) (lf 738667307118723080) (lf 14564368595) (lf 14564368595)) (node (lf 69277219209270) (lf 9224470996535902896148) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 10330573028833030774804) (lf 9150404802561591132190) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12550824091) (lf 88520081375240) (lf 12550824091) (lf 12550824091)) (node (lf 121510733439179) (lf 1044932977064558600) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711704186097745982) (lf 7748524313849688014884) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 125906229502117) (lf 9150666016837537234984) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445588753034933305504) (lf 1107974028549603342) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 729121) (lf 8781541968785162420236) (lf 729121) (lf 729121)) (node (lf 3359055) (lf 8560235103986494619698) (lf 3359055) (lf 3359055))) (node (node (lf 12819226791) (lf 9298140896832749518900) (lf 12819226791) (lf 12819226791)) (node (lf 61028197556239) (lf 1157536166049300518) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507191861423) (lf 7748542316153569624078) (lf 132507191861423) (lf 132507191861423)) (lf 9150485859658302554128)))) (node (node (node (node (lf 319497) (lf 8043483061248158040088) (lf 319497) (lf 319497)) (node (lf 16174686383) (lf 9298122883533751631926) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125265038) (lf 1157555958064201778) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662547) (lf 6125012668180596998164) (lf 16443662547) (lf 16443662547))) (node (node (lf 1466515) (lf 8043618171436002656284) (lf 1466515) (lf 1466515)) (node (lf 12416639155) (lf 9298122896727891165262) (lf 12416639155) (lf 12416639155)) (node (lf 14564384967) (lf 738671705165299720) (lf 14564384967) (lf 14564384967)) (node (lf 113643749955257345633878072) (lf 7305712378589747757082) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 981886983952629915) (lf 9371873817837565493278) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12684992669) (lf 141303216979976) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956382669815962) (lf 1098993765584617480) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3514795) (lf 9224480012531250675748) (lf 3514795) (lf 3514795))) (node (node (lf 57727112224777) (lf 9150566939844758159404) (lf 57727112224777) (lf 57727112224777)) (node (lf 47284235075655) (lf 1098966829697499156) (lf 47284235075655) (lf 47284235075655)) (node (lf 1908965) (lf 6051225688587089690638) (lf 1908965) (lf 1908965)) (node (lf 3473785) (lf 9224480033421971603530) (lf 3473785) (lf 3473785)))) (node (node (node (lf 42334217707533) (lf 8855247886883911794712) (lf 42334217707533) (lf 42334217707533)) (node (lf 133603213631667) (lf 7896134307331279798330) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027432081) (lf 1157555959674814538) (lf 14027432081) (lf 14027432081)) (node (lf 65978550091828) (lf 6567788569145960087572) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 117108257235091) (lf 9371927859933582409756) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825541145) (lf 9298276022413756923988) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 945840589646282760) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140467) (lf 8560199061995336056858) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 52231030431771) (lf 7379508369780556333096) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325087) (lf 945844441829752844) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 8559928838321111941132) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 7748542329347709157414) (lf 3473693) (lf 3473693))) (node (node (lf 1044936279962468516) (lf 9298077843139431333934) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638143177) (lf 945844442769276954) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803273) (lf 8560027918612425900046) (lf 136905372803273) (lf 136905372803273)) (lf 5756068777307456864272))) (node (node (node (lf 918828891648401540) (lf 7600770212876601507868) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025198314593222676) (lf 9298276008120105762874) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 981902380739747986) (lf 1157559260625666158) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9298276040563618382004) (lf 9224263830953043476500) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14429659283) (lf 6862999530218191224862) (lf 14429659283) (lf 14429659283)) (node (lf 67624193450035) (lf 9372063002007264231514) (lf 67624193450035) (lf 67624193450035)) (node (lf 67626206978123) (lf 801731996492808200) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389566525) (lf 8560036937906308562980) (lf 8389566525) (lf 8389566525))) (node (node (lf 1319069) (lf 9298077839840896450600) (lf 1319069) (lf 1319069)) (node (lf 1564833) (lf 801729253887852558) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 7748380185467472363532) (lf 17114587355) (lf 17114587355)) (node (lf 3506491) (lf 9076897053841562697766) (lf 3506491) (lf 3506491))) (node (node (lf 11611185293) (lf 9298059832039456702516) (lf 11611185293) (lf 11611185293)) (node (lf 12249052440094493458444) (lf 1157540563961659428) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8322121772) (lf 7748434229762512535566) (lf 8322121772) (lf 8322121772)) (lf 9297870661063897497616))) (node (node (node (lf 26939175854093) (lf 6862972507520915324956) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424759956) (lf 9298113888429124780108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416787) (lf 909804095508938760) (lf 16443416787) (lf 16443416787)) (node (lf 136905775308983) (lf 7453223280784909303834) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 972878685320454292) (lf 7600896314765679738910) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 9224227824150620029082) (lf 88520618311688) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733373595) (lf 1125997771565187080) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445881521099734106334) (lf 9224263839749136498724) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1026915284316102788) (lf 9372062974519473537064) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15369674953) (lf 725164212334313492) (lf 15369674953) (lf 15369674953)) (node (lf 1827025) (lf 7748542315054057996300) (lf 1827025) (lf 1827025)) (node (lf 3359063) (lf 9003056040948131495986) (lf 3359063) (lf 3359063))) (node (node (lf 16040583343) (lf 9372026952319524274228) (lf 16040583343) (lf 16040583343)) (node (lf 131405666967755) (lf 1157552658723962918) (lf 131405666967755) (lf 131405666967755)) (node (lf 131957436039342) (lf 9076707889463073259534) (lf 131957436039342) (lf 131957436039342)) (lf 8043708236831480463376)))) (node (node (node (node (lf 581671) (lf 7600770210677578252312) (lf 581671) (lf 581671)) (node (lf 11879653521) (lf 9150666024534118629430) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 1157540566243360838) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 7748326146669990330388) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 9371783744745506291740) (lf 14161436819) (lf 14161436819)) (node (lf 12819292339) (lf 9298140911126400680014) (lf 12819292339) (lf 12819292339)) (node (lf 14430134471) (lf 909808493555515400) (lf 14430134471) (lf 14430134471)) (node (lf 9445854497302812229816) (lf 8781451904489196240922) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 15944730714125) (lf 9150566932148176764958) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341815) (lf 137449758998536) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 1099005860212703240) (lf 6241869853) (lf 6241869853)) (node (lf 3457297) (lf 8560090982201348735014) (lf 3457297) (lf 3457297))) (node (node (lf 89464347826477860678582280) (lf 9372026947921477763116) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14362935495) (lf 1157562553120800788) (lf 14362935495) (lf 14362935495)) (node (lf 1876133) (lf 7453178238191565750286) (lf 1876133) (lf 1876133)) (lf 3391869))) (node (node (node (lf 41784394874893) (lf 9371864807339775852568) (lf 41784394874893) (lf 41784394874893)) (node (lf 1089971177462849682) (lf 8043735281518988918842) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1728595) (lf 1126010968322555978) (lf 1728595) (lf 1728595)) (node (lf 134706483601589) (lf 8560036929110215540756) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136316053) (lf 9372080982320913285148) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639145) (lf 9150566962934502342742) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 1107970178647539720) (lf 14564384981) (lf 14564384981)) (node (lf 138005018534075) (lf 9224281848650087874586) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10671579279) (lf 9371765736944066543656) (lf 10671579279) (lf 10671579279)) (node (lf 17114325175) (lf 1157555955514064908) (lf 17114325175) (lf 17114325175)) (node (lf 6376087639) (lf 7305577262904345001996) (lf 6376087639) (lf 6376087639)) (node (lf 3490079) (lf 9076707902657212792870) (lf 3490079) (lf 3490079))) (node (node (lf 12483674284) (lf 9150512897748741242926) (lf 12483674284) (lf 12483674284)) (node (lf 49483258363979) (lf 1071945232335880218) (lf 49483258363979) (lf 49483258363979)) (node (lf 1117024664621449416) (lf 9224110705267177717774) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 6862891436130552741904))) (node (node (node (lf 2080514063) (lf 8855148809891132719132) (lf 2080514063) (lf 2080514063)) (node (lf 103915996995733) (lf 8855365006862502707272) (lf 103915996995733) (lf 103915996995733)) (node (lf 1744981) (lf 1108019659557224564) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 9076707892761608142868) (lf 2023543) (lf 2023543))) (node (node (lf 14429708435) (lf 7822230222052832739358) (lf 14429708435) (lf 14429708435)) (node (lf 11585104751533025091610) (lf 9372081028500401651824) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626341195859) (lf 1044926379994693640) (lf 67626341195859) (lf 67626341195859)) (node (lf 1153060609606779068) (lf 7305712384087305895972) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 2953117733) (lf 8855364989270316662824) (lf 2953117733) (lf 2953117733)) (node (lf 1548449) (lf 909815644944941070) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 9224119711366920847372) (lf 14967038111) (lf 14967038111)) (node (lf 3473729) (lf 8560181060790966075442) (lf 3473729) (lf 3473729))) (node (node (lf 846773498580074636) (lf 8043708256622689763380) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13758980237) (lf 1098968479837356068) (lf 13758980237) (lf 13758980237)) (node (lf 62129856700463) (lf 9224173755661961019406) (lf 62129856700463) (lf 62129856700463)) (lf 7379508356586416799760))) (node (node (node (lf 82209907429036952849072140) (lf 7822230220953321111580) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 9150566957436944203852) (lf 1499191) (lf 1499191)) (node (lf 14564368533) (lf 693632409685573640) (lf 14564368533) (lf 14564368533)) (node (lf 1144050661371822294) (lf 9002749782979330211866) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 50031738724379) (lf 8855274911780210950174) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107771) (lf 91268122460168) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066907) (lf 1071965570347876360) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105473) (lf 9002920925262728740900) (lf 2105473) (lf 2105473))) (node (node (lf 30239724216359) (lf 9297969755648862617644) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295867525) (lf 747686058761961492) (lf 14295867525) (lf 14295867525)) (node (lf 1810641) (lf 9224443970540092112908) (lf 1810641) (lf 1810641)) (node (lf 3473761) (lf 9224281872839343685702) (lf 3473761) (lf 3473761))) (node (node (lf 131403384938639) (lf 7379535399074901999670) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532717255) (lf 1157559255793827878) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211025) (lf 9002956941965119864846) (lf 7584211025) (lf 7584211025)) (lf 9298239956233342550032))))) (node (node (node (node (node (lf 10000375941) (lf 6198808653873847435288) (lf 10000375941) (lf 10000375941)) (node (lf 3288702993) (lf 9371846809433940754486) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491847) (lf 891810593559330866) (lf 131406606491847) (lf 131406606491847)) (node (lf 1153054011731804368) (lf 9076842997451894620174) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 936845490254913678) (lf 8043600157037493141532) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 65425170161715) (lf 9372026965513663807564) (lf 65425170161715) (lf 65425170161715)) (node (lf 1761367) (lf 909805195020582920) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 7453232287984164061210) (lf 2039929) (lf 2039929))) (node (node (lf 102814874558611) (lf 9150485867354883948574) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107381) (lf 111061479538696) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855771) (lf 1044946171204288520) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105599) (lf 9002956954059747770404) (lf 2105599) (lf 2105599))) (node (node (lf 11678318759) (lf 8855355984270085161004) (lf 11678318759) (lf 11678318759)) (node (lf 125358017413252) (lf 1157533965818052628) (lf 125358017413252) (lf 125358017413252)) (node (lf 1777825) (lf 7305577264003856629774) (lf 1777825) (lf 1777825)) (node (lf 3482023) (lf 9224444002425929318470) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541666230281) (lf 6641584554839210524696) (lf 22541666230281) (lf 22541666230281)) (node (lf 3624304691) (lf 8043681238323460374586) (lf 3624304691) (lf 3624304691)) (node (lf 7583965201) (lf 1157559257941311558) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 6567779561946705330196) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 9371864809538799108124) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 9372062995410194464846) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 1107966880112607240) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979451) (lf 7748524308352129875994) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 6936696433977169445004) (lf 9372026940224896368670) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228309023) (lf 725164211797442572) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 1126034055449444360) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 7453376409769309945894) (lf 3424537) (lf 3424537))) (node (node (lf 128104984289447) (lf 7600869301964008489006) (lf 128104984289447) (lf 128104984289447)) (node (lf 12101532535098593320968) (lf 1157516374034399258) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66527500509225) (lf 9076491716680959082510) (lf 66527500509225) (lf 66527500509225)) (lf 3359103))) (node (node (node (lf 112711552868493) (lf 6346391615862070296604) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864371) (lf 8855419042361449857082) (lf 64325255864371) (lf 64325255864371)) (node (lf 6040502355) (lf 1157560358258262098) (lf 6040502355) (lf 6040502355)) (node (lf 136905641205941) (lf 7305712375291212873748) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7822122132367603810436) (lf 6641611579735509680158) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711622837) (lf 9372026971011221946454) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 909817289648668680) (lf 16711885013) (lf 16711885013)) (node (lf 1144052310303523002) (lf 9224416956638909235226) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 8191210140627843104910) (lf 9297996775047603634216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516145) (lf 725160913396727822) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 7453178237092054122508) (lf 8523604055) (lf 8523604055)) (node (lf 3391789) (lf 9224317884044176670758) (lf 3391789) (lf 3391789))) (node (node (lf 3288702989) (lf 9372026949020989390894) (lf 3288702989) (lf 3288702989)) (node (lf 119860593524939) (lf 1157560354500165658) (lf 119860593524939) (lf 119860593524939)) (node (lf 8389533773) (lf 8560036925811680657422) (lf 8389533773) (lf 8389533773)) (lf 6420178585559972954128))) (node (node (node (lf 113811198828687) (lf 7379454319987958022172) (lf 113811198828687) (lf 113811198828687)) (node (lf 101716973625493) (lf 9372026963314640552008) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158293) (lf 639588113840177160) (lf 64327135158293) (lf 64327135158293)) (node (lf 69277286588502) (lf 9003083046053221351444) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 117659959230610) (lf 6863008537417445982238) (lf 117659959230610) (lf 117659959230610)) (node (lf 12819325107) (lf 141300800765985) (lf 12819325107) (lf 12819325107)) (node (lf 50033349713947) (lf 891810587452260360) (lf 50033349713947) (lf 50033349713947)) (node (lf 69826975227999) (lf 9002812838871671652388) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 125905692598437) (lf 9150566937645734903848) (lf 125905692598437) (lf 125905692598437)) (node (lf 1450145) (lf 1157555955648282638) (lf 1450145) (lf 1450145)) (node (lf 778321) (lf 9002812825677532119052) (lf 778321) (lf 778321)) (node (lf 3457353) (lf 8560199075189475590194) (lf 3457353) (lf 3457353))) (node (node (lf 11879702695) (lf 9298113875234985246772) (lf 11879702695) (lf 11879702695)) (node (lf 52232104534087) (lf 1157522971909570598) (lf 52232104534087) (lf 52232104534087)) (node (lf 69276682272814) (lf 9002902898769591320590) (lf 69276682272814) (lf 69276682272814)) (lf 7527109330774125920272)))) (node (node (node (node (lf 1220741) (lf 7379400274593406222360) (lf 1220741) (lf 1220741)) (node (lf 11879702701) (lf 9371873831031705026614) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 945853789087875122) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011328954544) (lf 9076897040647423164430) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 12013707411) (lf 7600896313666168111132) (lf 12013707411) (lf 12013707411)) (node (lf 11437512781245968695334) (lf 8043744299713359953998) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 119311441748167) (lf 1098956382188716040) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077785) (lf 9002758790178584969242) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 120409073868947) (lf 8855364983772758523934) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685058221) (lf 115457378631688) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 1126010965704917000) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 9003083054849314373668) (lf 3416479) (lf 3416479))) (node (node (lf 22542605918217) (lf 9371873825534146887724) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834058006599) (lf 1157552657516003348) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 8781316789903305113614) (lf 1990885) (lf 1990885)) (node (lf 3408249) (lf 9224317903835385970762) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1155085) (lf 7822194189957278826520) (lf 1155085) (lf 1155085)) (node (lf 100617462112403) (lf 9150503897146556252218) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027448465) (lf 1157562556476244038) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 8560027921910960783380) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46182978256917) (lf 8855419025868775440412) (lf 46182978256917) (lf 46182978256917)) (node (lf 8120639543) (lf 9298140914424935563348) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 801725399422943240) (lf 8120901719) (lf 8120901719)) (node (lf 69277555056698) (lf 9076689881661633511450) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 1302559) (lf 7527046293573482151976) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 747686058225090572) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 6124958620587021942796) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 9002902911963730853926) (lf 3375389) (lf 3375389))) (node (node (lf 828759099802173604) (lf 9297996778346138517550) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 128107132035271) (lf 1157533966220705818) (lf 128107132035271) (lf 128107132035271)) (node (lf 65977744687144) (lf 7305649321597894688782) (lf 65977744687144) (lf 65977744687144)) (lf 3473791))) (node (node (node (lf 112711552966797) (lf 6862900449926877265948) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987412501) (lf 9150666026733141884986) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410953375891) (lf 1157560359734657128) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664330421) (lf 8781451901190661357588) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822230220957885309060) (lf 8855220868584682405918) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1531963) (lf 9298239996915272777818) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 1098968476816801800) (lf 16711884953) (lf 16711884953)) (node (lf 8389615709) (lf 7305658340891777351716) (lf 8389615709) (lf 8389615709))) (node (node (lf 270361) (lf 9371846801737359360040) (lf 270361) (lf 270361)) (node (lf 1564861) (lf 747675606019481614) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 6567788564747913576460) (lf 8523603999) (lf 8523603999)) (node (lf 3522871) (lf 9224416963235979001894) (lf 3522871) (lf 3522871))) (node (node (lf 11879686309) (lf 8043618184630142189620) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 1157533966891794468) (lf 1679437) (lf 1679437)) (node (lf 8322416716) (lf 9224119712466432475150) (lf 8322416716) (lf 8322416716)) (lf 8043492064049366286352))) (node (node (node (lf 927837191354318991) (lf 7822194192156302082076) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702322458773) (lf 9298086866831360507980) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771155) (lf 747674506507681800) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775538391) (lf 6125057707475405668378) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10330573028833030774792) (lf 9297978755151535980574) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16845856947) (lf 141296639508488) (lf 16845856947) (lf 16845856947)) (node (lf 138003542139091) (lf 1071954575231434760) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711701987074490430) (lf 8781541981979301953572) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 125905692565637) (lf 9298239969427482083368) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295867593) (lf 1157560353694859278) (lf 14295867593) (lf 14295867593)) (node (lf 106390194915959185433296928) (lf 9002902897670079692812) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457359) (lf 8781596032871411892274) (lf 3457359) (lf 3457359))) (node (node (lf 11745419407) (lf 9371927873127721943092) (lf 11745419407) (lf 11745419407)) (node (lf 61028197523471) (lf 945847192018108454) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773255855) (lf 8560199055398266290190) (lf 140203773255855) (lf 140203773255855)) (lf 9150503874056812068880)))) (node (node (node (node (lf 581641) (lf 6420178589958019465240) (lf 581641) (lf 581641)) (node (lf 11879686313) (lf 9150566945342316298294) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092016033906830) (lf 1157559256599134258) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 6567734525950431543316) (lf 16443662515) (lf 16443662515))) (node (node (lf 1728659) (lf 8855274910680699322396) (lf 1728659) (lf 1728659)) (node (lf 12416639143) (lf 9371909873022863589454) (lf 12416639143) (lf 12416639143)) (node (lf 122609976631495) (lf 747678904554258440) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775554793) (lf 7453286331179692605466) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 981886983818403986) (lf 8043735266125826129950) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16980091053) (lf 134151224066056) (lf 16980091053) (lf 16980091053)) (node (lf 6241869909) (lf 1108000964973576200) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 7305712385186817523750) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128457) (lf 9298140892434703007788) (lf 57727649128457) (lf 57727649128457)) (node (lf 118211393167559) (lf 1157559254585868308) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241445) (lf 6125012664882062114830) (lf 15638241445) (lf 15638241445)) (node (lf 3506553) (lf 9224471030620763357266) (lf 3506553) (lf 3506553)))) (node (node (node (lf 42334217805837) (lf 9371765728147973521432) (lf 42334217805837) (lf 42334217805837)) (node (lf 133603213598867) (lf 8043708259921224646714) (lf 133603213598867) (lf 133603213598867)) (node (lf 16174948553) (lf 1098989370558283850) (lf 16174948553) (lf 16174948553)) (node (lf 68177573347380) (lf 7305658332095684329492) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 86321931657349) (lf 9372026939125384740892) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120639529) (lf 9372062998708729348180) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 1044919782924828680) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140411) (lf 8781559990880253329434) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10551960982613844549658) (lf 7822230227550390878248) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 17114325179) (lf 1157540562351046668) (lf 17114325179) (lf 17114325179)) (node (lf 14832738461) (lf 8781289767206029213708) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 8560199068592405823526) (lf 3490077) (lf 3490077))) (node (node (lf 1044936280432255142) (lf 9371864819434403758126) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1044953874766045382) (lf 1157540563290570778) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136905372803241) (lf 8781388847497343172622) (lf 136905372803241) (lf 136905372803241)) (lf 6198790635077291409424))) (node (node (node (lf 918828892453732493) (lf 7822131141761518780444) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101716973740197) (lf 9372062984415078187066) (lf 101716973740197) (lf 101716973740197)) (node (lf 1089988771796639890) (lf 1157560360137310318) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9150688575524852891828) (lf 7748542319452104507412) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14429708441) (lf 7379508364282998194206) (lf 14429708441) (lf 14429708441)) (node (lf 67624193450011) (lf 9372081016405773746266) (lf 67624193450011) (lf 67624193450011)) (node (lf 51133398212635) (lf 891803990382395400) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658288700) (lf 8781397866791225835556) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319065) (lf 9371864816135868874792) (lf 1319065) (lf 1319065)) (node (lf 2105535) (lf 1157522970298957838) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 8560036924712169029644) (lf 14967070879) (lf 14967070879)) (node (lf 3375425) (lf 9224480013630762303526) (lf 3375425) (lf 3375425))) (node (node (lf 12684992653) (lf 7822338320538517733428) (lf 12684992653) (lf 12684992653)) (node (lf 14027432139) (lf 1157552658589745188) (lf 14027432139) (lf 14027432139)) (node (lf 1957999) (lf 8560090969007209201678) (lf 1957999) (lf 1957999)) (lf 6641584550441164013584))) (node (node (node (lf 44531361898509) (lf 7379481341585722294300) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002839869819446395028) (lf 9298122895628379537484) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916693) (lf 945832893064773640) (lf 14295916693) (lf 14295916693)) (node (lf 140204310421719) (lf 7748371185964799000602) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1269787) (lf 7822257243650597011486) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 141297176444936) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139035) (lf 909835981346619400) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445881521099733975230) (lf 7748542328248197529636) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1026919682362613892) (lf 9372080988917983051816) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14295834757) (lf 1157509776561881108) (lf 14295834757) (lf 14295834757)) (node (lf 2105567) (lf 9076842996352382992396) (lf 2105567) (lf 2105567)) (node (lf 3375457) (lf 9003083062545895768114) (lf 3375457) (lf 3375457))) (node (node (lf 16040452239) (lf 9298276004821570879540) (lf 16040452239) (lf 16040452239)) (node (lf 114912858300559) (lf 1071947981584711718) (lf 114912858300559) (lf 114912858300559)) (node (lf 139654017433774) (lf 9224281842053018107918) (lf 139654017433774) (lf 139654017433774)) (lf 9150512881256066826256)))) (node (node (node (node (lf 1677860873) (lf 8043492068447412797464) (lf 1677860873) (lf 1677860873)) (node (lf 16174686377) (lf 9372026953419035902006) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 1044943976006484038) (lf 5436448841) (lf 5436448841)) (node (lf 16846315731) (lf 8559982885914686996500) (lf 16846315731) (lf 16846315731))) (node (node (lf 1220629) (lf 7527172387765978988572) (lf 1220629) (lf 1220629)) (node (lf 12282388647) (lf 9371927887421373104206) (lf 12282388647) (lf 12282388647)) (node (lf 16577650899) (lf 945837291111350280) (lf 16577650899) (lf 16577650899)) (node (lf 9445854497302006923448) (lf 9002812833374113513498) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51129237069845) (lf 9298140884738121613342) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341807) (lf 141304022384648) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 1108013059601661960) (lf 6241820749) (lf 6241820749)) (node (lf 3490065) (lf 8781451911086266007590) (lf 3490065) (lf 3490065))) (node (node (lf 89464347826477860678565896) (lf 9298276000423524368428) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14362984647) (lf 738678859909857306) (lf 14362984647) (lf 14362984647)) (node (lf 1908841) (lf 7748326143371455447054) (lf 1908841) (lf 1908841)) (lf 3416479))) (node (node (node (lf 86321394720901) (lf 9150539907251877609496) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376486105234) (lf 8043744288718243676218) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 50033618231379) (lf 1157562556744679498) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 8781397857995132813332) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99516339626117) (lf 6862945487022662680606) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639129) (lf 9298140915524447191126) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 1125984577425457160) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663513306) (lf 8560235090792355086362) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 12819095707) (lf 7379535391378320605224) (lf 12819095707) (lf 12819095707)) (node (lf 12819226783) (lf 1098966829160628236) (lf 12819226783) (lf 12819226783)) (node (lf 6376087631) (lf 8559955859918876213260) (lf 6376087631) (lf 6376087631)) (node (lf 3424553) (lf 9224281855247157641254) (lf 3424553) (lf 3424553))) (node (node (lf 1425580) (lf 9298086850338686091310) (lf 1425580) (lf 1425580)) (node (lf 5235114059) (lf 1157555956453589018) (lf 5235114059) (lf 5235114059)) (node (lf 1117024664621449384) (lf 6567788565847425204238) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 7379400270195359711248))) (node (node (node (lf 25840603766799) (lf 9150296715071022415900) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460787) (lf 9150512912042392404040) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327403610195) (lf 1157560360539963508) (lf 64327403610195) (lf 64327403610195)) (node (lf 69827109511255) (lf 9224281845351552991252) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14429905043) (lf 8043591150937750011934) (lf 14429905043) (lf 14429905043)) (node (lf 11585104750433446281242) (lf 9372081032898448162936) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 52232909905947) (lf 1071947978161569800) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153060609204125884) (lf 7453286336677250744356) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 3489988645) (lf 9150512894450206359592) (lf 3489988645) (lf 3489988645)) (node (lf 2105533) (lf 1157536164438687758) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 7305712370893166362636) (lf 17114587343) (lf 17114587343)) (node (lf 3506497) (lf 8781541989675883348018) (lf 3506497) (lf 3506497))) (node (node (lf 1433647) (lf 8855364995867386429492) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 1157559255659610148) (lf 14027432077) (lf 14027432077)) (node (lf 69826438094895) (lf 7453376396575170412558) (lf 69826438094895) (lf 69826438094895)) (lf 7527082309176361648144))) (node (node (node (lf 82209907429036952849072136) (lf 8043591149838238384156) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772796967) (lf 9298140910026889052236) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443482325) (lf 738668406630367240) (lf 16443482325) (lf 16443482325)) (node (lf 1144050661371822262) (lf 9076536759274302636058) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 50031738740763) (lf 9150422816960100646942) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074909) (lf 141298384551944) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356811) (lf 1098987168514752520) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056895) (lf 9076707901557701165092) (lf 1056895) (lf 1056895))) (node (node (lf 3691323431) (lf 9371765739143089799212) (lf 3691323431) (lf 3691323431)) (node (lf 15369609349) (lf 1157516373631746068) (lf 15369609349) (lf 15369609349)) (node (lf 2105565) (lf 5682263785514463297550) (lf 2105565) (lf 2105565)) (node (lf 3490145) (lf 9002956972751445442630) (lf 3490145) (lf 3490145))) (node (node (lf 8781505959783715618958) (lf 7527109351664846848054) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113813078204559) (lf 1107976778603741222) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210993) (lf 9076743918260092289038) (lf 7584210993) (lf 7584210993)) (lf 9372026932528314974224))))) (node (node (node (node (node (lf 11074117765) (lf 6346382606463792283672) (lf 11074117765) (lf 11074117765)) (node (lf 3288670225) (lf 9371864823832450269238) (lf 3288670225) (lf 3288670225)) (node (lf 122609439662223) (lf 1157533967831318578) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011731804336) (lf 9224416950041839468558) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 936845490254913676) (lf 9150404801462079504412) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 65424633258023) (lf 9298276018015710412876) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907539) (lf 945833992576417800) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393833) (lf 7748380193164053757978) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120407060603027) (lf 8043699237328807100446) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107373) (lf 141300800765960) (lf 12685107373) (lf 12685107373)) (node (lf 138003407790235) (lf 1071967769371164680) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105597) (lf 9076743930354720194596) (lf 2105597) (lf 2105597))) (node (node (lf 12215189671) (lf 9150503889449974857772) (lf 12215189671) (lf 12215189671)) (node (lf 125358554284164) (lf 1157536164841340948) (lf 125358554284164) (lf 125358554284164)) (node (lf 2105553) (lf 7453151216593801478158) (lf 2105553) (lf 2105553)) (node (lf 3506545) (lf 8560235117180634153034) (lf 3506545) (lf 3506545)))) (node (node (node (lf 40133852274697) (lf 7379454317788934766616) (lf 40133852274697) (lf 40133852274697)) (node (lf 3892740147) (lf 8855337977568157040698) (lf 3892740147) (lf 3892740147)) (node (lf 14027448525) (lf 1107994370789785670) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 7305649324896429572116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 28589181566997) (lf 8043708243428550230044) (lf 28589181566997) (lf 28589181566997)) (node (lf 16577388711) (lf 9372081009808703979598) (lf 16577388711) (lf 16577388711)) (node (lf 1777753) (lf 1125981278890524680) (lf 1777753) (lf 1777753)) (node (lf 68727731871803) (lf 8560181047596826542106) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8117414157133615939732) (lf 9298275992726942973982) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8523341879) (lf 1157509776025010188) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 1126035154961088520) (lf 14832853205) (lf 14832853205)) (node (lf 3473689) (lf 7748524314949199642662) (lf 3473689) (lf 3473689))) (node (node (lf 128105521160359) (lf 9150404811357684154414) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027399367) (lf 801729254693158938) (lf 14027399367) (lf 14027399367)) (node (lf 65978214719560) (lf 9224065669270903930894) (lf 65978214719560) (lf 65978214719560)) (lf 3383707))) (node (node (node (lf 95118293049477) (lf 6420178592157042720796) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538661834773) (lf 9150566947541339553850) (lf 33538661834773) (lf 33538661834773)) (node (lf 120410953392339) (lf 1157562557281550418) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 7453286327881157722132) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7822230220957885309074) (lf 6862972508620426952734) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416524441) (lf 9298276023513268551766) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 945846087204503560) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 9003083049351756234778) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 9371783751342576058408) (lf 1318945) (lf 1318945)) (node (lf 1056831) (lf 1157506477624295438) (lf 1056831) (lf 1056831)) (node (lf 6376054815) (lf 9002704739286475030540) (lf 6376054815) (lf 6376054815)) (node (lf 3359023) (lf 8781695105466144456742) (lf 3359023) (lf 3359023))) (node (node (lf 4094009381) (lf 9298276001523035996206) (lf 4094009381) (lf 4094009381)) (node (lf 13826097355) (lf 1125988427864424474) (lf 13826097355) (lf 13826097355)) (node (lf 8389533741) (lf 8781397854696597929998) (lf 8389533741) (lf 8389533741)) (lf 6641539514444890226704))) (node (node (node (lf 95668115996815) (lf 8043537106642709839900) (lf 95668115996815) (lf 95668115996815)) (node (lf 134702591025317) (lf 9298276015816687157320) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 666609712007053320) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69277286588470) (lf 9224443974938138624020) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 117659959279768) (lf 8043600158137004769310) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819325083) (lf 141302814277665) (lf 12819325083) (lf 12819325083)) (node (lf 67626072694811) (lf 909824986230177800) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186634747966) (lf 9224173767756588924964) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 99517145063557) (lf 9298140890235679752232) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105521) (lf 1098966829294845966) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 7453376395475658784780) (lf 761945) (lf 761945)) (node (lf 3539273) (lf 9002920932959310135346) (lf 3539273) (lf 3539273))) (node (node (lf 11879702671) (lf 8855419039062914973748) (lf 11879702671) (lf 11879702671)) (node (lf 61028197556295) (lf 891803996489564198) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735759) (lf 9076689875064563744782) (lf 140203907735759) (lf 140203907735759)) (lf 8043618164838932889616)))) (node (node (node (node (lf 1351813) (lf 7600761203478323494936) (lf 1351813) (lf 1351813)) (node (lf 11879702697) (lf 9371900852629469298742) (lf 11879702697) (lf 11879702697)) (node (lf 8781587041621250719886) (lf 1157540564901183538) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16577896691) (lf 9224480000436622770190) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 7822257242551085383708) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544570728486) (lf 8855401038958056620110) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14564384979) (lf 1125977980355592200) (lf 14564384979) (lf 14564384979)) (node (lf 113643749955258445950812216) (lf 9076545766473557393434) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 837756402579759250) (lf 9150512888952648220702) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12685058205) (lf 141301337702408) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029609626) (lf 1044950569250865160) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3449251) (lf 9076870031144286797860) (lf 3449251) (lf 3449251))) (node (node (lf 57727112241189) (lf 9298113870836938735660) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839069255) (lf 1071945231933227028) (lf 5839069255) (lf 5839069255)) (node (lf 1982692) (lf 9002677718788222386190) (lf 1982692) (lf 1982692)) (node (lf 3424633) (lf 9076843030437243453514) (lf 3424633) (lf 3424633)))) (node (node (node (lf 24740957921293) (lf 7379508360984463310872) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816485367955) (lf 9298077849736501100602) (lf 102816485367955) (lf 102816485367955)) (node (lf 14027432137) (lf 1157540566511796298) (lf 14027432137) (lf 14027432137)) (node (lf 68177774944340) (lf 8781388850795878055956) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 86321931657363) (lf 9150566931048665137180) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825639449) (lf 9298239993616737894484) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 891797393312530440) (lf 5973401625) (lf 5973401625)) (node (lf 68177976049722) (lf 9224263834251578359834) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 34636696870927) (lf 7822194198753371848744) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325111) (lf 801729253753634828) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 6567680478356856487948) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 9076689888258703278118) (lf 3391773) (lf 3391773))) (node (node (lf 8560118009301034123428) (lf 9371783754641110941742) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906183) (lf 909815645750247450) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835899593) (lf 7453223274187839537166) (lf 136904835899593) (lf 136904835899593)) (lf 3506559))) (node (node (node (lf 774704907479523460) (lf 7379409283991684235292) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 64325524299797) (lf 9298239979323086733370) (lf 64325524299797) (lf 64325524299797)) (node (lf 133605361344659) (lf 1126027460996972648) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040563618513108) (lf 7453376399873705295892) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671562899) (lf 9150368773764572102686) (lf 10671562899) (lf 10671562899)) (node (lf 67624059232283) (lf 9372026973210245202010) (lf 67624059232283) (lf 67624059232283)) (node (lf 1794139) (lf 1107975676205760520) (lf 1794139) (lf 1794139)) (node (lf 8389615677) (lf 7453232293481722200100) (lf 8389615677) (lf 8389615677))) (node (node (lf 270353) (lf 8855355982071061905448) (lf 270353) (lf 270353)) (node (lf 1564857) (lf 747686058359308302) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 7305658327697637818380) (lf 14967070935) (lf 14967070935)) (node (lf 3359035) (lf 9003083055948826001446) (lf 3359035) (lf 3359035))) (node (node (lf 11879686285) (lf 9297996781644673400884) (lf 11879686285) (lf 11879686285)) (node (lf 6241755211) (lf 909817295487451172) (lf 6241755211) (lf 6241755211)) (node (lf 8322416684) (lf 7305712371992677990414) (lf 8322416684) (lf 8322416684)) (lf 8855148803294062952464))) (node (node (node (lf 113261375897743) (lf 8043555121041219354652) (lf 113261375897743) (lf 113261375897743)) (node (lf 6936804533563976614036) (lf 8855392030659290234956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832804051) (lf 801717702841434120) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672215) (lf 6567779565245240213530) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 84628054252200188107194376) (lf 7379535385880762466334) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001260109979) (lf 88520215609352) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733439131) (lf 1098976173398310920) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204578889967) (lf 9002902910864219226148) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 810742502202318980) (lf 9372026945722454507560) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15369609417) (lf 1125988427059118094) (lf 15369609417) (lf 15369609417)) (node (lf 1827037) (lf 9076689873965052117004) (lf 1827037) (lf 1827037)) (node (lf 3539279) (lf 9002956961756329164850) (lf 3539279) (lf 3539279))) (node (node (lf 16040452263) (lf 9150666023434607001652) (lf 16040452263) (lf 16040452263)) (node (lf 100949364644900102929432590) (lf 1157540564095877158) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139654084813006) (lf 8781559984283183562766) (lf 139654084813006) (lf 139654084813006)) (lf 9298077826646756917264)))) (node (node (node (node (lf 319503) (lf 6641539518842936737816) (lf 319503) (lf 319503)) (node (lf 11879686289) (lf 9298140897932261146678) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 1157560356110778418) (lf 5436465229) (lf 5436465229)) (node (lf 16846348531) (lf 7305604288900155785236) (lf 16846348531) (lf 16846348531))) (node (node (lf 12013756563) (lf 9150422815860589019164) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 8855419053356566134862) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038163) (lf 801722100888010760) (lf 14967038163) (lf 14967038163)) (node (lf 136905775456473) (lf 7748434236359582302234) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 981886983952621714) (lf 8043744273325080887326) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16980091037) (lf 141303619682312) (lf 16980091037) (lf 16980091037)) (node (lf 6241869901) (lf 1126015363751493640) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 7453286337776762372134) (lf 3383707) (lf 3383707))) (node (node (lf 57728185999369) (lf 9150666019036560490540) (lf 57728185999369) (lf 57728185999369)) (node (lf 117661570236615) (lf 1107974028952256532) (lf 117661570236615) (lf 117661570236615)) (node (lf 2007269) (lf 6567734522651896659982) (lf 2007269) (lf 2007269)) (lf 3539321))) (node (node (node (lf 41783321034765) (lf 8043618169236979400728) (lf 41783321034765) (lf 41783321034765)) (node (lf 837769598330101906) (lf 9298086856935755857978) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14027399313) (lf 1157559258209747018) (lf 14027399313) (lf 14027399313)) (node (lf 139104664576213) (lf 7453232284685629177876) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516071190661) (lf 9298275991627431346204) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639513) (lf 9372081013107238862932) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 1071941381091704840) (lf 5973286937) (lf 5973286937)) (node (lf 139105067032763) (lf 9002920919765170602010) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664369572614550798350) (lf 8855247895680004816936) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292335) (lf 1044923633632083980) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 9224011624975863758860) (lf 16980353181) (lf 16980353181)) (node (lf 3359007) (lf 8781559997477323096102) (lf 3359007) (lf 3359007))) (node (node (lf 1044936280432255140) (lf 7896134300734210031662) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1663051) (lf 1044923634571608090) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 9002749776382260445198) (lf 132506789159081) (lf 132506789159081)) (lf 5829873768000938803216))) (node (node (node (lf 918828892453707908) (lf 7895918118056491204636) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716973740181) (lf 9372080998813587701818) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089990970819895442) (lf 1126030759531855982) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9298262528114529304756) (lf 8560199058696801173524) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429905049) (lf 7527082316872943042590) (lf 14429905049) (lf 14429905049)) (node (lf 67623924949019) (lf 9298276037806919712880) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626206978075) (lf 909818389160312840) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153060609606975708) (lf 9002758795676143108132) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319057) (lf 7896134297435675148328) (lf 1319057) (lf 1319057)) (node (lf 1548473) (lf 891801246435426318) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 8781397853597086302220) (lf 14967038159) (lf 14967038159)) (node (lf 3408193) (lf 7453376416366379712562) (lf 3408193) (lf 3408193))) (node (node (lf 97318390243469) (lf 9298077846437966217268) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 1071946879925600292) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574799) (lf 8781451897892126474254) (lf 69826572574799) (lf 69826572574799)) (lf 7379472327789397770256))) (node (node (node (lf 26939175854089) (lf 8043564128240474112028) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857884217955877012) (lf 9371909871923351961676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319253) (lf 1125976880843948040) (lf 134704470319253) (lf 134704470319253)) (node (lf 135805995245751) (lf 8560027925209495666714) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 32437673631771) (lf 7896044219945569435678) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124077) (lf 88521021014024) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066955) (lf 945864778902454280) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099197104318) (lf 8560199067492894195748) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1026919682631049348) (lf 7822230229749414133804) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15369576581) (lf 738678859507204116) (lf 15369576581) (lf 15369576581)) (node (lf 1826977) (lf 9224416948942327840780) (lf 1826977) (lf 1826977)) (node (lf 3408225) (lf 8560199086184591867974) (lf 3408225) (lf 3408225))) (node (node (lf 105015105872015) (lf 9372062981116543303732) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 1157555957258895398) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 8560235084195285319694) (lf 1974385) (lf 1974385)) (lf 9371873810140984098832)))) (node (node (node (node (lf 4899086345) (lf 8855148807692109463576) (lf 4899086345) (lf 4899086345)) (node (lf 16174686353) (lf 9298276005921082507318) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 1157552660871446598) (lf 7583965261) (lf 7583965261)) (node (lf 16846315699) (lf 8781343814799604269076) (lf 16846315699) (lf 16846315699))) (node (node (lf 29139004497941) (lf 8043681221830785957916) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418983) (lf 9150666037728258162766) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 1044916484389896200) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854496202495295672) (lf 9076599809669085937690) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85837127663781805736280084) (lf 9371927861033094037534) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228341791) (lf 725157614727577612) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 1126027458379579400) (lf 8389369941) (lf 8389369941)) (node (lf 3522833) (lf 9002812839971183280166) (lf 3522833) (lf 3522833))) (node (node (lf 97318121824421) (lf 9372062976718496792620) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 1157515274522755098) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 8559982882616152113166) (lf 66528037642313) (lf 66528037642313)) (lf 3473789))) (node (node (node (lf 95117487743109) (lf 9372026936926361485336) (lf 95117487743109) (lf 95117487743109)) (node (lf 1089973376620322962) (lf 9150548933142830039098) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 49483795300435) (lf 1157552661676752978) (lf 49483795300435) (lf 49483795300435)) (node (lf 139104933028053) (lf 9002758786880050085908) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670533) (lf 8043537107742221467678) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 9371927891819419615318) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 747687700647411720) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663513274) (lf 9002956948562189631514) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 122606218076303) (lf 8043618178033072422952) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325167) (lf 1157559254048997388) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 6125012663782550487052) (lf 8523604059) (lf 8523604059)) (node (lf 3457321) (lf 8560235097389424853030) (lf 3457321) (lf 3457321))) (node (node (lf 1523884) (lf 9371873826633658515502) (lf 1523884) (lf 1523884)) (node (lf 6040420427) (lf 1098966830100152346) (lf 6040420427) (lf 6040420427)) (node (lf 1080992018976014504) (lf 7305658328797149446158) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 7526974222785304559632))) (node (node (node (lf 43432789811215) (lf 9297870667660967264284) (lf 43432789811215) (lf 43432789811215)) (node (lf 99517816152213) (lf 9371873840927309676616) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369429) (lf 1157562559563251828) (lf 48933972369429) (lf 48933972369429)) (node (lf 69827109511223) (lf 9076743921558627172372) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14429905055) (lf 8855247890182446678046) (lf 14429905055) (lf 14429905055)) (node (lf 12685107379) (lf 88520216551438) (lf 12685107379) (lf 12685107379)) (node (lf 52232909840411) (lf 1098969576328445960) (lf 52232909840411) (lf 52232909840411)) (node (lf 2089087) (lf 7748434241857140441124) (lf 2089087) (lf 2089087))) (node (node (lf 3490021413) (lf 8855392010868080934952) (lf 3490021413) (lf 3490021413)) (node (lf 1515697) (lf 945844441963970574) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 7748434228663000907788) (lf 14966972575) (lf 14966972575)) (node (lf 3522881) (lf 9002902918560800620594) (lf 3522881) (lf 3522881))) (node (node (lf 61026049777679) (lf 9298086853637220974644) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738445) (lf 1157560355171254308) (lf 14832738445) (lf 14832738445)) (node (lf 69276749652046) (lf 7748524301755060109326) (lf 69276749652046) (lf 69276749652046)) (lf 7822230214356251344912))) (node (node (node (lf 82209907429036952849055752) (lf 8855247889082935050268) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424767508531) (lf 9371927886321861476428) (lf 65424767508531) (lf 65424767508531)) (node (lf 14832803989) (lf 747675606019325960) (lf 14832803989) (lf 14832803989)) (node (lf 1117028513516011702) (lf 9224110711864247484442) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 49480036745243) (lf 9297996769550045495326) (lf 49480036745243) (lf 49480036745243)) (node (lf 8389107765) (lf 97867339808776) (lf 8389107765) (lf 8389107765)) (node (lf 122610245001371) (lf 1107994367903711240) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056893) (lf 9224281854147646013476) (lf 1056893) (lf 1056893))) (node (node (lf 29689901285415) (lf 8043618180232095678508) (lf 29689901285415) (lf 29689901285415)) (node (lf 15369674885) (lf 801729254290505748) (lf 15369674885) (lf 15369674885)) (node (lf 1810593) (lf 6051198666989325418510) (lf 1810593) (lf 1810593)) (node (lf 3514795) (lf 9076743949046417866822) (lf 3514795) (lf 3514795))) (node (node (lf 3288719405) (lf 7822257256844736544822) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491851) (lf 1157560355305472038) (lf 131406606491851) (lf 131406606491851)) (node (lf 7584161873) (lf 9224317870850037137422) (lf 7584161873) (lf 7584161873)) (lf 9298275985030361579536))))))
set_option maxRecDepth 524288 in
private def p32110 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c50e870714460db4831c5c5140d4186212807ea0bf13a4617488991120134095505d8f3a1e6a80fc58706d20d9c022808688cf119c80f878ca017006c805472b8e2a1caa82dc04d20ad41665cc86871719415e2be836906ba04ac0458128a0ab0bac11b505386ba0d5444382f28a0b187428250518c3e0bbc04b823ea09f30b41f38c589f67166430a8fb294f71c2c3848a7b0b8a2b2a826c13b0221141638387050d7a1414443504b89360e72824c25102bd411e382855d0b1540be10a8161205d0c8e2568701055a0c8c330834b0d2240943ac504586aa15d40a24105820a000a821c593071140fe2b6903f0dd141062b686ed207f1e943ba5031a062142a81ec6110b1d40ee2618482a07310a42a890372052162c1e184c307111836385860ca06f149c294838896f32de45bb836aa06b1d5c1a550338bf2178a814c4292052162a818c45308aa1874287502f831206b280ed01d069540b60b081b6a057183c33e502987521032813c7150f014096387878ea04715b4397879d0eed40860a98535009a04a280fc79d0ee11df6389877d0ad940763aa87a58f4e1e9280dc3c30a15406678484e51dfd405e2c98386a02b16e434f4b2996562ca41b550138246094c39887498f221d22808c6170b1d403e0b0830d04e14036186821506d5402e5bd8b7d06d5402613281a102e9401e30f858ea00b1bbc341474f8f4e1d3a801c2ed03811bb637e86eca0031bfc292834b02461d5c7ffc79d0e5d3ff6381860306961e0c3c2875a9ff711d422b4ff983a6013a7fbc5990b1d3fbe04680028ee71e9c3b9476b8f4e1daa553c26d02ed272638587070e0a2a9c2ec8aa0936b1c2c3838705139227142e289b49fd715f42ba809b012e14324a1c36706ba003c00481da9283161c1b48367008a020a49ec70b0e12250c49e859f12813eae30c8faa825b0f8c1e04103825a040a443c887141b1c1c3828fea910f221c38587090e0e1c1450686170d7a3eac2f8867b099e12140fa8445002e2d82506c88702f21c2c383870506c60d541548a0d0b1a17bc2f886bd03ea15d41aa8369028a221c2be8ff51fde142a7fac5870aea140404a840d1fe7126c0744a0d910e1c2c3828a0d0bdd3f561f483c0941b2834443870b0e0e1c147ea86c1059a17c40fa8fbd002e2db27eac8871faa100c7f7c3fb1f7d3f562be85751662142a5d4c00b0005286e38587090b46169450d4b318c3a163a50ac70b0e0a17ba506c8870e161c142f881f5002e2d52443c7070e0a2cc436086bd0b1a184430b861d0c3e221a4d3c1d302ed221e1668887181e3ef46224887859a3fbc44389a7182a0a1c62e49a7934e0a1c7dc8fd4934f1c243828c17134e24e422286610cc62b4a4d3c3cb07c6269c33184890bca301c0ef83fd16a9269e22084651fa62e02443c2cd1fde0d540bc8363055223ac44384450882116c4d383cb07c626a42328229170200341c3839f002e0e4c5aa83fd180d26a61148c14934f08a449ccc0b09ca2ea2475c229182d221e1ae82cd02f215f41b4893907920f2c1ed812911d6221c1148ba891d71c243828a150cba2862443c70b0e120d9c1aa843d1352197450d88870bb203e44d388eb00ca07f24d4c7050b0615f4507848306f63f4249cc2cd0e161c1c38289391fb6197450e8a0d1446176c4d481b91fe3171c4be4939890a161c2ba840b07360eac49c8fbd175124e60bc836306ce06d47f88c3718962c5c272819112713fc63848ff1142a13947de8c0a9fe31c14343865d1862139450c4fef98263fb67de8c549f93039c074808901e52cc62be85751662142c7f78fc91fda133c0bc836706aa163c30b861f0d76305c0e081fd088a12142448fd7180d3fbe5988fc91fda133c0bc870b0e0e1c141b3836306ba16342cd85970b261afc0d782ed18262f2c1388c15182217e40c789371f9e25b27f6c7070e0a303c7f5c61f05da1afa7f4c00907b60e227f3c00d00053f9608d8100818303047e84fe3890a11127f0c48908893f7e0058fd09fbb18a41134fcf8c5a110a7e4cb311f9e184430b86bb1f92004c5874fdb8e161c243828a211436175c5054fd9875616ea7e4c57d0aea142c2678fc918ba05e41aa8367038207f42228485091230947ebc3fd07393f267eb817904420d541b182a9099e1c2438382251f92110a7ebc4cf050e317422184651fab2e647e9c00d1fa302240014fcf9662133c38487070e0a1afc166858f045209ec143867d188a1c2438382270886090422d865318ba3eec2cd8bde9f5b092c7ccc18f02b92cc626781790e0e1c141b183550c3a140435f82cd05da3eac1548b311f5a3e647e6c01b18313e661e08fbd18aa0f9c6144b319816133c5988c0b1f320f047e5c3e307392cc6267844d077e0f447d88b309f9318ac3168a1e9f8f028c5ca4fc58016032a7e1c3d1077d3f0608d80ac9f7f005c00d8b589f7b0a1c1144fbb8496089a7dcc24d044d3ede1e683be9f6b19845524fb38e121c1c13086509f6300240014faf8e121c1424c867a9f5b160c1b48363012a126c22a80e5000602e40794fab8e121c147d4c49d0cf53e9e0c5817e9f4b024c0014fa383923e861e8803b823600ea4decbbd1866139462049a58e121c1c4d289bb0c5226f27cfc49b08b13e762e485cb15993e6e385870503de17c27cccc131816301c7cbc3e70781) (ReplayFast.packedGroup 6 0xd8c00280f2815f15f41b4835d015e02440935023829603e42a09023024141c63ca90678efe1ca2014c5a30051418e385870503f617c2830c08b0005410e192834aa05f0a9c33e502d8606048a4c4c08f08a920ee38587051076167c4c4483b8e161c1441d8a64a0270d9c1b1902c92ab16844aa4ff19f8e1dd238dc7250f221de2388c7110e353f1e3d38736951300341c44a85801a410a53bc2d7045128762428440851b1c2438284a30cf505ae38587070e0a05ac1468ada8e27076c0b58712940f00147e849a1810e1ff24c4c5a512dd25362cc8174914b2ea40db483b8b422532014c02916211c4e38387050e162b6c1b3835d03b60a362e489a082d71c2c382816a845b1c2c38485c30e0a2b6441f896f14ca16940158b1082d717142e5899a8163281c0018089114a28742c8870b0e1216f4503816b0e0a1c2c54287071516171c4c48003114a28742c8835d06ce20d438485870afa0da41b180b10c2a025c3288127045a014404281ad03da40ba058c0b1114a28742c8862502d61c14383835d06ce281c2ce870915121bec2c1857506d20d8c13789d90ca2183c3088613070a0eac25281ad01e629dc0bc883b095a0534349878b0f2a1c5c389874b0e5229fc05c866101d62f7c124828c94ff0d741aa8181012228c617981c0816305ac3828a070e122a241b1835d056e0ac4156883b13b202e400180b1045a09ba50eca1d140e3e92511c6291f8d28861538680943b1c243828a890e0e2a2c0b5836306ba09c44ec862917ba30541248b95140e3f42507c5910b791c7e38a871e940f002441a49b58c2a163a41ac36702d61c143838a8b0e162a141ae81db106922960b5836706ba26d40ed80090006024c04488a492ab009458848a58e121c14544870b150a281c4aa85a1182205ac5ea836306ba2e3413788a4940f05ac4e5c36706c606da452c24913b105ae382870715161c2c542883503a605aa444c14b202505ae384870515121c2c54285830afa0da41b3836306ba05ac2ce85a112aa22244da816302c205944ec89cb025622940da80f310763e6c04f8a058bf22e424e5c7090e0a2a243858a850b4225542ce836706c606d41c484810bf23e6c62949b58e0a1c2c5428707106a2a2a444c7050e122a243858a8502d616844aa8707151618a444489d89277161c1b48367010d0c8e35f82f1110d05ae0b585950e121c2c2de8705064627643838a8b0e162a14444c161106b171c4c447f18b2a1c2c38481a30b790c8e38487050e0e09040b585950e162a142c3836906ce0d8c1aa88351f66194430786130b7a16ec0d1808705521fc405c814f0416090438387090ca61c143858a851516171c4c482ff1512160c2ba8889044628c40dc89b5064629dc1d584a49113116c60b8889181d220614380b8906b1c243828a890e0e2a2c314816b0b2a1c2c2de81a3162e004c5fd416b8e121c14544870715161c2c54285c7131220d42cc816b189618a44ec48358e0a1c1c5458709151220d462586290d92189c62888810c3a187c30b8c3f1822313411288898cc21102440c7070e0a1afc16682ed044e304241ac7050e0e2a2c3848fb3182220d4328864f0482116c4408473187d22063838705044e110c16686a70d7e314241ac7050e0e1c242c1857d06d20d8c1ae883513b2194c240812b171a229404f80f3107520d631d90648fc71cbc3ce87228f071c443c1476594621a9c53f46598f0a1d92329c6590b1a194a3b3c0a3014222023a1c00f036d08261b38363036902e638587070e0a288c50e8ff10e0a1c2c50e87071446418c3828709144202e441a82b7029a222450284b50e1628745078209008a1f8c105906720c1082650787050e1228843838a23140e18a44e580b9106a0adc3858a1d111228142cf84b508420d9c1ae81db02b205841d2893b0ece08240ce87150e85281e3828709144202e441a82b70e1628744448a050b3e12d4210870714461bec34985c50f26281c3888765074a283e38280b9106a22245028027203e1f8a05cc0b9141d41be04a8002941f1c143858a1d0e1228844448a050b3e1c1c5118a0f0c4e41b44a18ff0a0db0e1c80b859718952226382870b143a1c1c511888920c54196384870706c60d742cb86590c9e0e2430a800d001e09ba444c36d111125f6002800291131c143858a1d0e122884444893b0b420ad4832870714461bec2c1836906c6283c31384b10a3e1a4c3c6870d0ee2171c4be901f0fc6009441a80f3013a11a2835c09100052226382870b143a1c1c51185c712fa41ac3848a210df6160c2be836906c60d741b68a0f0c4e12c428f906d0b3a1a4c3c6870d0ee211a404e80f3106a0284444506d8e0e1c14511836d141e1c24510862706de1c2c50e85c712fa0d9c1b181b7036a05840c48659189617e40f78c52a0cb1c143848a210e1628743838a2306ce0d8c832859d0b4224ec0db85c70b8a166c4be8a0702c20db44e586590c522c5a833c7190e1e1c940765065a0d64194833506b8e0a1c24510858306d20d8c15b82b1106a272c834c0f3016f02dc7e850678e0a1c245108a0f09621c1c51186270e1628742e28a070b8e25f437d836706ba1a4c3c7870f0e322c4480f8b170fc61644105865920c2076c0b085bca0c300b402287e3029e418205cc58306d20d8c07980b3817202cc00150658e0a)) (q (ReplayFast.packedGroup 6 0xda404387fd0e0e2b6c292814b00e61c3439780d50e122b6431489f3026a40b4018883500ee0db455841358e161c1403b8ab10b0e0d9c1b48049010e1ff4397858306c6027409a80f302d620fa06ac70b0e0a01cc38680771562161c1b383690092021c3fe879b0e5e1c1c56d83030a4a1bec2c183630daa035404e80f3107e027c4f9813502d70db4058803102d62bb40b0802512dd04d6382870b06d20d8c2c1809d01e620fc04f89f30b0e0d9c02480870ffa2994116808302c200bc4cd40d58d421c14385858706ce0da402480870ffa1c1c56d83030a4a052c2be8575205a047c01880f5106a0db453280b7090211d42868c4309ce2b3a05bc7050e16161c1b383690092021c3fe858306c603cc57a8027107d01de382870b0ee21c1c56d85250e122b6431384b108d21c2c382858306d20d8c04e80a100ed020e382870b0b0e0d9c1b48049010e1ff43838adb060614940a5858306c6048c576809d004e01de079883e80e71c1c382870b15b6052c024870915b2161c1b483670e461e3403989f300ee20fc25c82b701da03ac04e80a1010e2ac43fe8025004e25bc532808302c2266c1b689c481071bec1b3836306ba09e40db86250b3a1a4a03bc7050e1601cc4f980b70b060da41b180f280e71d5c39c87230e0e1c143858adb0606052c024870915b21bec2c3836906ce0ac4057883f026a158c2568ac501aa035c49280b9064a0d2c09c805901061ff403b870b0e0a0d14039813901aa249203bc7050e161c2456c8135095a2b142b18723015e20fc15887570e721c1c56d83030296012437d80d501ae249405c8325069604e403b8aec826b1c14385870915b21c8c057883f0b060da41b18135013a03ca09ac7050e121c2c56c82b10e0e2b6c31486fb0f1a1a4c39180af107e160c1b4836301e604d42ce87050e121c2c56c8241023201242c3836906ce0d8c04480870ffa00c441a8199114a20ea0ccc00d06da032a09ac59d0e0a1c243858ad905621c1c56d862906061494024836706c622240ac8aed036e064c4b740af8562052c25c809f01d5012638387050e162b6c3848ad9005a02bc41f814d09720adc0cc89f30e1e0024382870b00922494057883f029a15f41b4835d140e049c07a8105141e000c5288799020e0c7c38b8acf0e6e150409a4a0f8e0e1c143858adb0e122b640cc89f30c520bfc00486fb020a000c5288107159e146435386d4938b172c058476797721a1c5e24745a0b22e520e5c7090e0a0a7c30d867c83331d9c821870b0e120d8c1ae81cb03321fc450782708333410c38587050396161c3a28583076a06140c3896f138a056482181790e0a1c243858ad9015e20fc15b84b9029a40ac3fe8025040e03b40cc87270e7f1e1439f502b8fc63ec406e839c938b0d8c1ae8a0704dd1d16057822c8397281c00487050e16012482180af0b0e15f41b4836706c60d74137815902c2266c0e5818901c20244093804f03da0212180c7090e0a40aa0ffc7090e0e11cc309864e83971c1c382870b15b60c04024892520861c2456c80af107e0adc0a6802d0df606044e2832903fe0d2c3ab870d0e8a072a83ec0dd0005288e3c887248fc7161c1b4836700c60212024c0490ecf024c7d84049809203647d8474b97ba2e541248c14800b001483040498e0a1c2c057883f0e1202e4024865b0cfa183c30c8767000a000c045874a8ecf1c1c382870b15b61c2456c85830afa0d8c1ae82730906288a024c0b90e0a1c243858ad9015e20fc15b84b9029a00b43838adb0afa0da41b1835d20fa000c003800504de27cc02481270e1f22d4292809f205a1f8c07540498e0e1c143858adb06ba41f4001800506c6001c13789f305fe1d9c3848ad9015e20fc15b84b9029a1bec2c3836906ce04ec04287fd009203ac5c08b4715ea1c9414280770e1e41fe3ac834a80931c2c382907d00060d740028363000e09bc4f980af107e027c45a8047009241ea83ec7050e121c2c56c907d0cc2036c562507d81221d2a3b3cc170e161c141b1835d000e00141378bdf173209244f9474ba08605e438287090e162b64057883f056e12e43838adb0df615f41b4835d06aa02243b381270c4a22d4347852506061e2c3c687170e1a1d2c3cd828f0daa0c6c35082f314a1410e38587050e122b64004800301260244821892501b2036c05c8ac50d0219845e28bff182e221c8298c6305ae2942821c7070e0a1c2c56d835d0012000c048857d06d2022409388b5060602bc41f87670c4a024c3848ad9056e12e40a686fb06ce0d8c1aa907d0e1a1c8c3ab878d01da1a4c347859d0cb606d4154896f01720654821507d8e0e1c143858adb06ba002400180910afa0da40448127116a0c0c29280af107e1d9c3128095029a00b437d85750e5e1e6c09086d501f21a842868acea0f705ac05847678e0e1c143858adb0e122b642c1857d06d20d8c1ae80890126025404882730906049c4f98ab10ece18a45ca507986c60d74138808d04f141de5fd8bdd031a2c5a511cab1144627ca3a6c5930b751c5638587050be1034e0a680ef00fe033e39287910e3102be83b870b0e0a1c1c56d870915b21bec06780af01a603440498091124a22d456280b90d0212b433082ad064a2f1460b80f71fba294434790530f2e0a3c38a874ca0ef41cc00150758f4e1d2a839c58306d2) (ReplayFast.packedGroup 6 0x2bd600d8c0295b3006c6164077876e01dc2748ab0959f3f345f54ac587a22cea55bc97f0d4a2652558c3d1168517762ee85db00912a9e5de84e918b12a2e00b8bea94d7017c03088ca938701242ed89c294cb13a41df4a5594fa29e42e3898294a3052c05082b301dd18de31b86490b1d283e21785290b15180e3818602938b1c1c16286410d3526860a9812a9337186c066c09b08b1031e0668001018d25be2b7857307c1210625e85570852162a3c7c56d1fe204e238dc14b05f203ec08f46ad8496094472244df856e12e42b6871b01d5020e30b86be8057020c01587070e0a1c2456e83690b0e160c2be836706c60d74004800f001a04ac043827901e622ec40089f91082027c5ca8af50c56009c55b837514d5020e0018089010600ac38387050e122b741b1835d172a137c55b862b13f2024c13940838e0e1c141b4858306c6027404180f31082137c55b80a10d5a22ea26fc02b0b0615f404a84828107137c2c9808289bf1c1c382870915ba01242c3858309be25bc3c74975801e000a4b7c59f076a29aa3a2c0dd0311148e0f681c089bf1c1c382870915ba012426f800f0f1e16844ba896f00060244044802b0e0e1c141b485830afa0d8c1ae80f30e8a049c1398523108125be26f8947801e3e923c7c4df001e3f440158c4b0e0e1c141b1835d171a3e941398c11049a27e226fc7070e0a1c2456e804906ce0d8c0db89750b42137c3c7800d1fdd20d638587090f370eac3a6478f8056312c5ea87070e0a0d8c1ae82711822092c4fc44df8056312c5ea87070e0a0d8c1ae84de8f1b2da45b1868716d91da615a819c8e8b00ac5ca87070e0a1c2456e85830afa0d9c1b1835d0e8a06d40e5827313f218ac55b84830e5318647d7472596462bd40388b468e3b0f6c02846ad80561c1c38283690b0615f41b1835d013a03cc09388410006026404b903b04e62adc05189f88a4722ec04f89f889bf2e3413c825113f1107e3c383d38efe1c72057c20b084a01ea041c7090d5900ae38387050e122b741b483631fa6160c079884109720adc312802b0b3a1bec34987950efe1ca40a680ed0e4a1e3c3c887790f1a1e743b485870afa0d9c1ae81ff128e1e6c1b68a8b07a604ac04388bb100202bc01289f912ea020c83d43d38092107c38387050df60da42be857506ba00b483581271176148c2b683d3076e142c56a84d909be2ed23cdc7070e0a1c944a386fb0c4a00ac2ce836906c63f4c2c180f310821c2456e879b0b2e15f41ae8ab70712028445d8127012220d24a3c37106ea4192398c60f0cf51c96384802b0b2e1ab638585ba80570da47e9835d0afa00ac095812702cf0024835402b8e0a1c1c35689f91fa607fc3928a6b00921c1c382870915ba167c61f83690b0e160c2be857506ce0d8c0798b11108200ac0138975100206dc809808702ce015c7d883db012230c42858bb909ca2b52392c1ff0e0a1c1c35689f91176052c7e986250e122b7402486fb06d2161c2c1857d0aea0d8c07983b5108202dc15b84b9005a00243928a8b00ae107c291901312ea168461f86930f1a1e3c3ce879100061da43bc809107a615b45dc83b709ba142c56a472583fe165c7e987090e0e1c142be857506da0f6c55b864f014218445c48b9b170e14242718ad48d5b1c1c38288bb1fa60da42c183630d5a03cc42046ad8b2e1c2438382410ca2184430a8fd30ca60bf43828add0562052c02486fb0972027c5c68b811736167c535836d1516148c30080eb0e521c943bf87910eba1cc41a5811f05a21ab2492c00920dd22d6240800d070d2296307889b8b22163a444c599154d1c3e0f6806e816f1c3c05b886181163f9a05bc0b70e1e024441a907a907f126c07148358e121c1c1b1835d106a000c1bd800f04de194a41ac5970e121c1c30a80970c9e0dec00141ff8b2e07fa3fec08b17511e6e0a682b7097203ac83886928e6b1dfc39a47998c1e163a05bc70f016e1dc6007906a8eaf04ec0fe470f86ba0d54387873705e61ce630a87228e6f1844391c5970b1d1c3e2be835d06d204a438387050e2e1c3c0e087230e7206645e48737117622cc353889a83330664459889b01fa218239cc369208a01941ce839901b60dc400147378e2e1c3c39181c1037e012438285870afa0da41b3835d06aa0f840ed83cb0e1a0fec82281fd0fe21cbc0ccc199120203e4525472f977a17e45dc47238afa0d741b4812900921c1c38280b107921cbc2e2872300ed1cbe02487070e0a171445d472395aa03ec52b47178e0e1c1430886be8e1f15f42ba850d0c261c3c0df471396722ee408d8b8c8e1f3fdc05b470d87fa0f2a234c0950c263e7a116c0490e121c1452a85a1128d066607d80f7123d05ae2fc8048816f0d9c1ae81da80e72fcc626828718210126382870b06d201242be835d00e622d4095800d0e0a1c2c0248073116a415c001408386ce0d740b081da80ef2ec41e88b2680e705ac039870d0e5e1c2c38280b700ee020c558836d14c902de382870b00920d741b380b703b6266c2c38369005e26820b5c0b700920d9c1ae8713016104d62cd838681ab024417940bb8122143205bc0730e1a1cbc38387050e162b6c292814b00921c2456c858706d20d9c04387fd00ee2ac406a862913e604d4816802f133605840b58a65045a02ec05b416b80921c14385858706ce))) (q (q (ReplayFast.packedGroup 6 0x2a7c4b08ac9053a024c07290690475307e14e823e95932a7c4b08a3f0aea1a844ae8587159207040df81ed08260f2c7f5829d030e404c11b4ac992ba161c2be857505d608cc28683cb08262aee0f68188947f160c2ba84a50d420da42be8509053a024c0c480e901ca07b482282eb219a04524b0c5830aea1294191836706c62fcc5ff90a30dc228fc4b08687035e3ecc5fd4a9f8b0615d4252895d1892315484b8a3f0d0e1ce46294a3f8d421c2438387050afa15d45638ac90d4a1a8c51f8abb0a0b0bac28643238e0e1c14282858d153e006c1918c2c95b343044434a9f8a0a1634384870500362b6433e867b04f6121454f8c071f56306c5d8c2291536111254fc7090a0a1634382801b153e2b664ae86a12191252e4ae895a8a0b14144a5858f0c2e2b624a5c5051762163c30790cb12ba006c60f8c2521ae0f1c1e6894b0d92173286bc95d18420f8c86a81c103ba252c2f150d5980e0b3482982271f7609343fecbcd0ffa2e1249dc00300d224ec869c0e10cee038a5d8cbb10a0a006c616888701070bc4041475786ce0d54048875681071c1c38280829763006c60c85051f56306c2718c1f12ba15f42ba86a10a122ec44a590889763006c60c85051f56306c27182cd151a1e646124a398afa15d435085090b0e25742058a37212a0f9c6058b5d205615f42ba86a10a121c1482f8bb121120b5c2eb8a4a946f28dc54d8a38a19714147dac7090e0a3ed2863c6c9189528e63838705147101ce02485f900e514164ae8179218e14142c7862121954346609828718a943266108c29183e30b44a586e100911d5e08b87570381431e2c18575094a25740bc836706c60d5486490c7055243440e0903b03f943460bc895d110e432a863c58f12ba1c24382857d0aea283430a90c72192160c2ba84a502f225741b38355012e07040fe90cf8276043c07190cd816a000a095c09702554326864817912ba414c17890cb80362d1a864c58f12ba1c24382857d0aea28341758615218f143400d8c211852307c6168bad18363094370868709ce2b4a862c01916a1430e3168ac6a1831c1c38282f1215e1b0285fc5930b1d42f638487070afa15d444390530a1a006c6168c07175a309460d90bb85ae139c5238fdd149142e62678444a1673eac5f28bef174a2fcc38487070afa15d41ae835505e6300c28682d709ce0f248448a471492167c7ee8a2517f60dbc1b6860f0c9d42868598b6c9f6b186c54fc2a10cf9297638587090b2616f24aecf9b0e0a1c2c2f881f512ba005c8504a5b80362d42489c16300051fde489805d0fed1fd6487805d0fe9282e384870514163ed405c4a0b8cba198c5054a2986d2161c1b38084929717e461047eb944e20ec38487070fd628a42d086a51295241634386688fd7241402f87ea92931c2c4a48a5d0b4a168452d4a5d8e161c2454f85a314b942de28183caa16b1c1c38289bf8a021af24ddc7090e0a26fc32e89baa167005c5ff50b186d215d41aa8091028942be2838886952718a43a54a338e161c24383870514662a3c54a8a911526255c2d086a518a128265048a94a12f425c62a50a5936e429462c49498e161c244a450ad80b20d541b381fd0aea161c2098583094a2d1c50983ed136d42ae28386bc94531c24514893ca13730b484d8c62a147428c5ff498b8e161c1c5478a930b8e262a854cc1f189a122461f50a79286000a84fc6a318bd425684f90951841429638387050afa15d454a8a9314861a9428682eb1465428e5f4848917dd428600c8be8a13f0fac1f68c18a13b1b24612509b8912311a84cc5750b0e01642098c59184230cc84b83e91485425e6108489188142561f48c32a12731546108fe11881424609d908f81c624ec033508d827601a449d80e0a0bf423482f8bb4a11b139c2718bb092d31c24382804915a616844b450438afa15d428780990a11285e8218b709407280c54d8a16a1171c2438286e10cc22b4a50bc7070172280c3528a16a1131c2c3838049159a1a945224abd8c4e257a546c6c90d5d290e383870515262a543518a8c94831c1c3828abd1536290c3518a40a10f139454650858dc21ac2841c5c50161420627483c0957b1c1c3828abd147941ee1668228a0b329dc5d6493ba0e624ea05ad07306d215f41ae80b4a0af139c2224a298b4228a2509c35506c60aa43838c5917ee31546098c41050e122405c8a130d4611127d7c0f30ffa06b25a3c35506c60aa46108c2d18522fa44408c0695830d541b182a90172415c3708af494d3042c0374a4d8bb22a7a4dbc70b0e0a3ebc4db4a099412197c5484a118e161c24560865f1421289e41d870b0e1225cc352893d149a169451349738e161c243838b4690771c243828049107625cc2d18a68a0af006c5ff504386aa0d8c1548b6516a22db45aa88818dc2220281dc091027603a24b0c7090e0a012456485a112c140ae048812b8276045a05ac0b502553fc632f82289f9b09ec114495d9f7e2d424adc01b17ed25264ad895d0b3e25224b9c7090e0a20ec4b949b98dc217924d8c70b0e1226ec4dc859f13613ebe54a85d9151d2e6e09d806e80e70d8c1aa82a900e602e25c3cc5d03fe311255ecabd0d4a2afa5a3cad712da16945314a038e0e02e450086a314052a6e35486a7005528e651b8a9d0d4a2a6a51bc7070e0a28d451c86a3146d) (ReplayFast.packedGroup 6 0x1fdc4df8a21090a0a9c0c48bbd0aea161c4ae841314be0f2c2678019088a2d82534c01916a9297e0ee895d127a40ca510c7f700e61c243828a20937f257405a90448fef02d419190c4816b01cc10480b482cb29a41e540b582ca01cc7da83232166300c5f28bef0276024400187f7090a252486980b512b342e408849498e121c1433e827b17611fde04887090e0a1a04867878d84f641ea0b2c07302ca08261538aba82cb15f42ba85090b0e257420583230e161c245fb8bf318062fbc5f584e307ce2a5c54c85a104122562039c7070e0a1e340b280730c3a26fa039c1650fee1e34039832306ba0d5460190cd05e607040f68a9082cb05945de895d0f1a297c1e584cf02ca41144a48a4b87da2d847f08b6c9293257452f8165149641142ba8583094a42442c38583076a25220b2c78d14be0f2c2c18575094a1fdc0398323154e292c54a81650d76163a553ca4d1805297e3c687f70b0615d4252858712ba104c5258a4d03da070452f86bb07922aec0de818506ce0d8c55380d9203e019a52fc95d0aea161c209898b149529360f681c106ba0d5484782f294970c8c4abc01515f91fde0398323141a300c52f832300e62834601895d18b2161c2ba8ac908262dc41f689568f1b01cc191895d0b0e15d42058a0b0fee1e3451389b1802a0064578416986ce0d8c0b4494982da1c2c3848949149606044db89b10cba2932548c01916e1289e1ae835520d22a54179861d131705942c7478d944e0c8c0398a0b0b0e25742ba840b0e0e1c142c184a5137624f44ab898b05e21c5c36081c1099e1e340b683c118711e362c18575094a161c0c0878d21520ed44a4478d8e122a4400c878c931701cc4ae83231416289c4dd893d1316311461c8bc5154b13941e0498b80e6161c4ae857508160c8c5058a270fee26ec49e89570e0a1c1c2be850b0d820b342c184a502da09ec4c58489151f08a4607498b936e06e44c549578b0615d4252870b0e12318c628909b02da2a444db8a8f0b4206044ab49bb8b0e25742ba840b06d20d9c0f68abb00de01ac06c89bb037928ce2c38575081630f482790868fef0c8c0398a0b141a1fdc0398a0d18c6289c1918a0b0b0e25742ba840b0b061294552893d21364294843816d03020bac51950878aea15f42858583094a30f4623909b210e2f22552c5830aea12942c3895d081607b48018c3d2136413c8524a27864601cc505895d0e0e1c1462c8c33137a18742c786bd099e05947ea8b6482cb0d9c1b181ed037a06140b281b6937b2574822858712ba15d42059069137a424a505c58712ba15d420587070e0a160c1b1835517ee2ffc5f58c0307ce2834154816d094a1874504c6bd0fd7133c1e0416d94161c243828a0880e70d741aa86a100e605b43f58a27154a433417981bf012a429a025c04b00052a960b68a2700e6297e1b383630c42026c2c7829d02d3000c0c38169036d292e384870500922a942cf8a5e944f0c8c5f9816b17fd1fae0b68073064625742c3857508161fac5138a4b152b07b455d806f01b22a52513ca27064601cc0b6858712ba15d420587eb0d420d741aa82f320d2292e49e8a4b177b00645b14a4ba1961c2438285870b060124552859f076a297a513c32300e605b42c3895d0aea102c3f586a10fef188404d87f6927b42541f38b5c8fd71c243828bf317fe2fac37083e7154a1a1c0ff8bfa82db01cc350832312ba161c2ba836706ba0d545fb90971496433417981c1037e07b420983cb078e1fac225844d0b1e000c0b6804b8096076a3f5c32312ba2fdc0398c49212e292c350835d06aa433417981c103da06fc2ba858708260f1c4a08369028a2d946098bbd05ae0254074800303020dc449e8a271292168c3f550cd92ba161c2ba836706c6026485b841303da06f40c28aa78006058c0db4a4b92ba304c62a86a10e121c142be857506ba0d5461990cd0a1e0bcc5de8aa705ae292c7f88a46a19b25742c38575081641a4822509792ba0c8c5fb904515930a7455d47f78fee307a54ac3690b0e0d9c0f6806b037626ee0018961807e021a3fbc09b0c420da42c1857d0aea0d8c1aa82eb0a1e115c14e8abb0476051406080f301c101ce56489610d4225742c3857d0aea425c0398a9521521fdc0e081ed08260f2c1e3850d0122000c1b890910dc2122441d8b6103020fb450547f792c22b240398a952152425c2c18575094a1a844ae858706ba0d54179908f0122104c00183cb078e28a41b8810b01d2424438286e1091220ec5b0818107da1fdc4dd4a9592c22b2403990970b0615d4252895d0b0e43340e081ed0826432c3828049152a0fb42fc8b62a19b160c2ba84a50d4225742c3835d06aa0b34179908f08260f2c26786b121971b84848508f83da2aec0c28a7f0276423c001407386462ffc3708072a12f2b244b085830aea1294350832312ba161c2be835d06aa102c2849013148642a451c82f320d242440b5c6e102d5424600c8b6c9487161c4ae857508161a841ae83551486290484a83e705e62d74834c1ed1735404e2be85750d4214242c184a521462fac1f38a42959325842c18575094a1a84191895d17ee310484b8ac9202607040f6904580322d92809c95d0b0e15d41ae835505e6111404884cf00060f2c20981ed21212b266208c33153f138c22249618b0615d4252836906c6)) (q (ReplayFast.packedGroup 6 0x2d40f68abb0a4606f413d82cd0726133c4758fe1151d0e4e3f8836706ba0f241ed81da8257257400a8b12817301cc05a85830aea1294025895d0e161c2438387050b0e15f420589bb017224f4095850b05e21afc0e0858d0b7a06040b6c16d212104ae4ae80b5009628344dd80b9127a161c2ba840b00e6160c252870b0e121c1c382836906aa1b0435e82cd05e216340a285bd021209ec0c089b7151e1224475410986d2160c1b18fc8817326f405ac5830aea12940258a0d12ba161c1b18355055202d46108c0718522fa4143888701724304205816d1fb6175c32e8a10816b012c506835506c60aa42c18575094a25742c380b50212104c1e590af17ee2ffc5a883ed02d904260258a0d06aa0d8c15485830aea129481d888712ad02d602586a10036282a025c07312ba1c2c38385870aea0d8c1ae804b184230b405a8fb5180e04243f88bcd0256104c4528c2504e2092c364802b13e2175c4ef412b8212082405a410980962fa47df804b12ba306c05a8fb517d201cc4528c2521aa42f43ab8091099e3f8c86740b592ba161c2c1857d0aea129408480b51316104c3f940b58212012c616895d184230a43708c1b0e0a161c2be85750816306428480b509c62d6454e81ed13850426025895d0b0e15f42ba836706aa2d1c084812b082607f4282412b92ba012c5a380930212160c2ba84a500e61c2c384857d00061ff4286874d079104260258be912ba30b46108c290dc2160c2ba84a518361c142c3857d0816306428484e3157e2a7484585dd1f4e2974039404b80e6257438587090e0a161c2be857500960424104841302560f1c1e5850d054e024433e80030b1a0dc42dd412b80960424104812b02d32c740088b7082571c24039870b00961c1408482a70cfa16342dd839f0fe21a0424283010afa15d4284858712ba08242098fb5025624f41c9412b86ba0d8c1388c13188230cc5b28c5317b2138c1f4824b13b5042657a804b1f6a01cc09588a512ba161c2be857506ce0d8c1aa8169082607f41e383cb038206f44a0850d02120b34085810d14ba403c48987f507da296a3fac70900362d445f28bfb134a27247ee87f4922701cc7da8a5d114a2574385870906ce0d8c6098c53217e16342dd81ad06da3f147dc8b9082d3012c039870b0e120da42c1836706c605a4048813b217e16348698faf0b7922061b4858706ce06f44b0806682d3012c7da8073114a1c24383857d0aea0d741aa850d05e6006c5f78be517f642ec5d2412b92ba0d541b3812b03fa012c7da80730e161c241b1835d03820bcc0488169037a16342de8323922606b2095caf500963ed42c3895d0aea102c1ae835512b628e4179812b02d342fc039412b8276024449d404b92ba161c2be85750256104c191804b02d21fce1e383cb0a1a01cc385870901221fda0b4ca9112ba220449e857d0aea14242c384130b0612941ae8355148628dc0b482cd05e6024400187f304f623ac38286e1005601242e3894313191fce514816d01ca31145b6907309c62c645a080710fe5012e03983230fe215d42c3895d0256104c2be836706ba252c1e383cb0a1a3fac175804b037d252e2ba858712ba104c2c184a5110228fc49e8c63053a05b2440c57d0aea14242c184a518aa42645b2432392ba04ac1918a17110242b2191c12b12ba0d541b381fd0aea161c209857d064614161e5850503810c8e095895d06aa0d9c0fe85750b0e104c2c184a50646316484d893d136d0c8e191894a8257160c2ba84a50256262e55d829d149904ae57a835506c604ac15485830aea12942be835d207614341798a411103006c851412b8b0615d4252812b0ffb0bac04b90ce825704ac039870b0e1215f42ba850d0792024c3fbc0030e9b0dc43a6412b92ba161c2ba835d06aa102c0958abb0a460a7483482f2825715f42ba85090b0e25742058583094a04ac5098af506aa0d8c15490130fee0f9c61c888118151fde2c18575094a28dc81d9052825715f42ba850912ba252c1918a3305d604aa191c5750b0e2574205801b202505a661c8489185d01ce38487070e0a01cc3fe87f7141a187460386bf059a05a47e6867c82d3257403987fd0fee1c14383861d0d7a14045068c070b0e15d420586bf059a163c1918be91852289c5ac82290fd609ec22681688fef25740398c2d0ffa0c8c5f487090e0a161c2ba898b08262d6452f81cb0c32301c33e827b0fee42dc82c47f78fee30624c5c7fd064601cc5f48a5f0c32262a3fec32300e62fa438487050ffa26fc30b902e937f1ff40398a2116b215d42c3895d0826306c4df8c0706d2160c1aa8c29094a1fac1e584cf0a0e2eb40a28443152e0b3438b8c2508ca3f4c5c24a978452089c080827b014a03a40448b848fd71c1c3828c19212a05b413d8229059a1fac36047fd80e628845ac85750b0e25742098c1b137e301c38487050afa30b452f8a970796133c28684450886121433d86810c1e09ec612822508ca092c3fe4a979832425454ac4e30781297e039895d21912886191807317d22aec13d89bf180e41ec29149bf80e625741918be9141a072c86440b5985a306c382857d0aea3064284909509c62a72039c7090e0a01cc05a86191f511fde84a822915360f0205ac07306461c243838705016a185c35e867d0cf6133c24282a7088a2fba05ac073016a) (q (ReplayFast.packedGroup 6 0x70c0bb8241079a172c475845b0c69290e0e18a42a147004c67e509d861a08341b54fed80363df25dac4850cc92cd636286bf0a563fb2599cb3516660daa5d9cbb517660daa84cc6870b59425e0098ce4a12b0a1c0bf5093850e0892318c6870c614246218860ca11f1294071508d84321822845c01519b9421e6038174a0e70aec0ba5069802633a282cc01319ed413e0098caea08b10ac1cc502f8346061280ed01d0dd540b616081b4a04f098411d49bd89ca26f2811c1ab04ce2532810c4cf0885407e0088cd4a02b0e7c242839aa0270f341c4500f8d0a193a806c09b047d40261d5895aa003006463e4be9802a2fa27fcc6c50d7a0c2c36e4fed86221b727edc2bf0d353f2e04d823c9f9300546634fc5812a11527dfc49b07353ed61f1904a9f5f3c9c7d5c01519b13ea6612845689f3025422b44ed89da13e42c54fa78b260eac616c009070930a62cb8384984b00041c44c218c3a116260fcd7f183700446494c19834e0a540c34c07848208925f4c0111b592f361f383bc977b10c43044a9787562a641cc83e3152e0ef25d8c42b0c112a5e2c98485079a2a5c1c04bad8bf216aa5c2c61111352d6622d844296a33a4c4ab8eaa968f0e9c1cc4af587560e62560c18d02b52afe21383848bb70ef42ed85d0954f1cec1a54a0387c6280a54ec73b0ea50a260098cc285030a24140840e8edb1db43b04a9987560e6a54bc45b08812a467668a69802a32fa52fccd30496337a52ec3cd08b60e2252dc4bf0d35294636f86be949b006c7534a4b899e0efa51cc00f0b36070c51c8a43831605ca520ceab0032368a51fc27b0316061a51cc3cd0b920e141cf85aa946f1a1c3194a3389ca0efa518c26703422532513c24d04491fd62cd87f494431334064426984d205da50bc537062e2682509c19f03090f7e1ef838894230f44505c0710071270e21589c294071b7c2fa49c98ffa0e624e1c21d0c1926fe0c9815a937b1e444ddc3c1090a3f2a4dbc4e5025a0e624d8c18b030926962048398931b0c5436e498b849208924b0c465088125761cf895b87c60e624abc24b0449252e14e8188927b187c0498c1e9277062c0ee818492271df43d748eb8b360e22444c59b001e0e22440c68708ca18ca3fec3e307790bbe30f82ef0fef025c11e47f5801e05da3f9c6111fed1fae1e883bc8f4f001c835479d8482057a3c8c4e508891e1624085971511137e0a684de8f03146c811477f829640023bdc4b314a11de60a5902c8eef0b0480647758e124052349c7010d251a4638086908243052c090411f8296047a091c14b02451ba637e86e88dd71bf437546e78dfa1b9a03cc14f00f11a3e380868e80ff053c03f407b829e01ea077c14d01dd03ae0a680ea81db053407646d58dfe1b5239dc77f0e751db63c2876c8ec71e443b147518f3a1d422b6c7810ad91d863bd856c8ebf1de42b6475d8eee15b23adc7750ad90d2e3ae834a8eb31d6c1a54137829204da03ec14f00f904e60a481388e3b002438e4135801e04d23abc00b111102be0a780ae8e37146c38d4755800e3fe23a6c2c1201d1d1e0059008810f055c043408582ae0212093c153024d04960a981248253054c094460b8e16182a304c70b0c11181e38586068c0b1c2c30240f382aa03ca36ec7070db91a7e384869e8df31c1437c469d8e121a7234dc7090d351a663848698828b05440a246f78e0a1bda37ac7050de91bce38286f28db71c1c36d46d98e0e1b6236bc7070dad1cf618990208a0b0e7c2d3419b83360d2c3ac844f8f221cf220ac6c70d85103e1a5856d204e1d7a1f4c75506950e4e1a587610ebd0da60098cc6864704ec03440b588120e72039c4150ae6103a025c04b1f56012c03980b50213187485f40b58096257405a8c21185a30a4370802b03fe427205ac9b1016a012c04a8003157607b44c580df110102d6025807312ba02d46108c2d18522d1c37086210056163c2c8909c816b012c4ae85870aea0d9c1ae8355021202d4191841303fa42dc51843238096042405a8369216e0d741aa82f3037e02541b1807306ce0c8c52e436986aa0d8c05a82a90212012c039836706ba0e4c28183c305e607040df806300ca0da400180e101d241cc22583e90b1d0da61b4857d06ce0d74000808f089e049c2c7805107d316540ed43938212012c039870b0e120f2404a87f68213257408480b50032285a095d0d117ed04262c3895d0aea102c2be836306aa02d4154812b0a1e410c084416d8f4e1d1a095c35506c602d4154858712ba15d4205804b02560264084412b8b0e25742ba840b016a04ac0b6835506ba0bcc1f48ac1050e300c1c98bea87d3318c61c839387ce28da0b6c01b17c904ae1aa8363055225745fb8c5921a2304c50182cd1fd904268468002816b012c0398621217d012e039804b016a02e630b90be816b012c506807312ba0da42c385830aea0d5425280b50172306c603812b02da104c1e584cf0a0e2eb40a28443152e0b341f4810882db012c05a80b9141a301c55d878d0a4504ae02580b5017225746148a0d180e160c2ba84a50b0e102c4dd87eb16b102e64ae85870aea02e4095839308260f2c2678a4b00960e4c03980b5141a05b413d8a6920f60fa638587090e0e1c1435f81c10b1a06042de416d872615d42c3895d0826160c252816c872702e40258a0d00e6) (ReplayFast.packedGroup 6 0xf22498c5051262267c370859718ba1b242c98c4d0bf2173a4cfc0490b8a00aa498c6cf0dc21cc62c98597009200ac2fc90c68d9f436462685d30b221b2462e45058b36141438287070b1a1af45f0850507920f3438287070b1a1af436781c907b62d0a367d0d90b263142282c58d0a0a1cc436780970b362f8417581bf047a1e760e1879c8e6314141bf857d0aea28342864505851a133c1bf858d0e0e1c142be85750e62143435f90af059a012c2828593126208a4113827b133e31145f78c3f1886061c2fc818b21a1267e38587090e0e1114221899f0bf201243318c5d1f9e18ac56b499f989631347e78663005524c660b8c0f1822305422285f90d0e121486485a68a0b16444988c17181e304422285f9090a01241cd865d0a0924c638487070452089c13d82410ca6116c2218c4517de30fc0c385f90316435c0244731851a133c1bf86cf188e1114242909b0122000c1bb839a851b1634146804a8d9f163438387052155197e28183c88c770f6c1e3437f86fe126c025437f812a163422a837f0005169662a872918811086369840e84570904112829d181504ae025839f084204ac11589c9187908ae61e83cd185a2ac2095c12b16620e7c1b3835d1f3608ac17880911f6206fc00184db801e076a115c887174a2fbc4db8bea82f7074c003817282570e7c1b1835502f6163c50686110c2e304c6298c5504562fdc09582a9110e286c87c843f83ba4252115c5870aea0e6c1cc84850822241413d8aba82f705ec598822b073e256c38587090bf215f42ba90330b5207740c590f9030a221c2858ba517de1394565417b84560e7c61985f912b60e6c242858f0c2e30e481985a90cd207740c5817b030a2faa115c4db0456133c2cf8049087e108426d90f6887f1c1c382858f0d8228343088617059a0bc421f888717fd136e025839f07320e6c2ce836706c6111c0c28189036e41f40b181bc888f161c2ba8f9b03da104221fc6870cbe26a2115c59f073e167411589730d9e1732115c5a50b3e0e7c2ce822b079a172c26d422b877e108461e859f073e2a6c22d822b186e07fc2218c2e8457116c38487050c4a1a1c3148c390c2e19f433d8485045610fc617422b8e161c1c382836306ba111c23a86c113ce08ac1394421873e1a8421080490c761a8c3648931133e2a6c5698a3908b607fc3988485087e0efc617473180921c2c3848705157219743988443170d2b4e350857d0aea14240ff8a389537161c2be83870702293e00483e094730efc61b499f8e161c242c3857d15962a048218fb107c124c631d8421073e1c2c38483cd0b9624c44cb8943070924c631d85cb079a10841cf859d0b4a136e38583851286136c49849938d421c2c383835d06aa026404d904305e620ee5668a9b149d18ee21085cd0b9e0e7c4b9859d06ce0d8c51c81b6884310841cf859f0c7617e436485c5009620ec4c98c5507320f8c1dd86a3176a0e6a4c9c7fd142920ee41d87151f3607d42c7860f117120ee3cc8c528ccb1b84332463b8842167c350839f0b3a1c24383857d0aea0d9c1b185a31076070c2fc90fb0e86116c4c9850915a2138c620862f18863e6c2c781af0c7605da4c9c45b03fe18bc62987151f3607d445ccbfb002e2da241dc59d0ba61b3e1e684db8e860e12210cae50b3e1084350839f0b3a1c2438286fb0b0e15f42ba8b590b8e1b3436786c90b8a264c61b883b133e02c40ff90fb07c230bc284845b005a013456988b909ce136c09084411ffe12ac3ae4b598bf230cc2cf86a1073e167438487070afa15d42d190fb08b618bc61b81ff0a122b4454d8743070a0f342e981c316b205dc7d98241044e302a5acc36706c63e6c0d7474386ce0d8c3a149938d421c242be85750d46171c3648c3703fe30bc284899312862d641c3511197f6221c62f45a3873e1c2438389730b46167c4b8510f84a20572886c15f2092092c5c6808d1821020e02587290afa15d428480830a152dc67cd81f514a7300c00b8b7092d30a740c3494583262c1a116c945045a2a6c4b44105800215f41ae8355020a0bcc0468126928b1c2c3848707221a2a6c3518a4f14a616844a2510d8e0e422488685a112ce1a9449f510d8e121c1c56886a5148d1d9e3b38bc0a2171a1c33250b58c3a42d255ac02b0c5a2ad2225c39d08960f2a884c70b0e0a0fec2f751078386056a882c5870afa15d41b383cb0a1a04ec0438068a2071b845b6cb6d00222c625b2cb6500222c4a5a0cb3b0dc22d020b4c3fd02d144060c5818f030a2fba87fd05d0eb91cce3c18732807b043c01e8066a1fb0f3422d8888a1f70d9c1b18135036d43e617881c0a1ef300c0098b1ca1eb0f0c28450f389460e72878c4a3073519de33b849b0c4543be62286e1188d43b617581c0a1d731443708c4c9623063c0c5818517ed2bf68758b11031e2bf2875c18d03262fca38bcc4b0e2e3142874c5ed0df10d2615f869c829f053c3b0875f0e22288c03e834901dd439e293850ea1cb019486f50e3801e0e12870c2130c11437e19e8144a1bb0b1c07950db8b2e11e41d48009070d43662fc85d0a1af197c2d450d59e5a434e00a8cdea1a31a1c2d450cf80de433603490cb8422021a864c39f0735431674180151955430678a90bd802a334a85dc01b209d42ce36a905d206942b613d8186a153004c67d50a58b36))))) (q (q (q (ReplayFast.packedGroup 6 0x143c22b40778d42141403b8009020a00a47cd836706c6164c0d7870b0e0a17c40fa822d17e60ee600b8b62845b1a841dc822c820b01dc3858705005217c40dc8057020a000a282c0291f360d9c1b18593035e0dbc1bc837d0d421c2c38285f10e0e0ee400180910a0a06e41168bb920da2f5457e84e90d92259a282c02900ee000c38587050be217bc0df81050fc6013a269c08f1ff50a361468a8087730dfc821800280ef1c142c6870700ee1afc041c2f10afa1c14383858d0d7a0dfc2ba850b0e1600a42f885ef06c60d547cd81f5141a020c0a282a91fe901de03b83b8896b1c2c3838a5480ef12d4382870b005217bc1f18077078112d62cd83b91562165c25a83d1167d12d62cb86c907a221841aa835d06c60d9c59481db0e161c1c13c8b2304a210764bd85c913e10ee6382870b00521ff42f743a3853a038215ac1c902b500a62c9859b00510a363848707150e171c4c34029939600a20e3c4e50885043660881cb21d500a608680290b920a342fc859b038e0f442c98bd51672165c625910d209225f45c641c7821a0a342fc837f038d00a6146810d0bf20dfc01481c78b2630c2014c28d0a0a00ac08685d90bf217f41dc804b0b360dfc2c687090e0e1c1437d85870aea00a41b78a6d1366254c5438411072a019415a867b14ea242432e84ad0a8a05241968bdf0d221e2c3cb87a507261ba40e386ce80531414015828d021a17641dc837f0e161c2438385870aea170c1d18aa312e2271c533841100c600a43ff43a38e161c242e18505051a04342fc859b0e0e0e8c52c837d06f2165c001906d14c241e431589d287470a3408685f915ce141401585fb0772012c1c586fb096a0e8c32c85a318a20eec37184d30ec1043628283b900960e2c2cd858d0e161c24383870515ae2a844b682b5021a196c33d839514c625cc25a86910f26196420e8a830b2e16a220ec41d07450436383870b0a0a0ee4550804b0b360a342cb837f0e161c1c1b3835d0b522a0c086802d07a2076c5e881c913310436383870b12da1c2456b802b0b2604341b98395155e2b0c4bc865d17be064c58c410d8b2600ac2c687070e0a25cc1cd8b3921d63ec408686bc8b530dfc38587070b0e15f41f0836f06f200b42c9897312f22aba282c04b0b360dfc38587090b26165c28285a917a230c461b86c9187a177461c8687128a25aa2eec7050e0e163435e84cf06fe1c2433d8729090a111461745a98a0a01242cb83b900960a342d489310bba317a498c6e10d4631743948a1b188516a6146859b00960ee42c985970a0a16a436485dd17c240cc0ee870b0e12160c2be81851806063c4b590d10c4e18a4631895f126e1ca406084828bbb1c14383858d141116a61bf858d0e161c1c382836306ba2f5462586c918a21afc50682f1182209c4443824b17e6277422381848a0b165c2c983b906fe0a342c687070e0a17e42e28c3118961b2462886bd099e0eea1dcc04b051a0f8c4e483b90b520dbc1cc43b99392165c4a4828d0bba0f8c025859b12620e741cc836f06ee0dcc4f789970b1a1c2c38387050d7a14141dc8a7b138207b483b862715511416024870b0a0a427c53c49ef8e16253c1dc899712c524c64e485970b260a344a483eb07c6012c2cd870b0e122d2c5b18b6907320dcc4988af093930a344a483e300961c2c383802b0bae0e741cc836f06ee2a0c1dc8acd132f0434001444d9656064c576410d86fe163438387050afa15d422690430a16043435f49798e0e1c243858ad718962ce47d8862b20f227c24a8d0250ebd2526146859b06fe1c2c3838bd1129200ac2eb896d128b0dfc2c98945186125261bf859b17a20f8c025828d0e161c242c98597186230dc2fc839906e62c1c498c193157a25aa2d4c5d72105168e38287070b1a1af426785d70775141638587091502189c537428d851a164c624858d0e161c2438387050b36165c5ec8c530d0e14142d185cb0d92171462c89970b521afc0dc8b108b470dfc6198505158a00242c98c490b362f642cb8c530c6209441258b911fde304a282c5931892165c62986870e121c1c282836f1262316436485a314cd24c61bf8c330b1a1c1c3828a4b0d7914162c98c490b2e314c343859b17b2163438587090e0e1c14543895115021b2458885c718b2261c0dc86be86ff164c2cd804b22120dfc5ec8505038631244df8b128e63070c2e945058a0a4424025450586fe1c2c384870706c60d742cd859717b2314c282873118b228346098271049627d44f785c712f11cc6282837f0b2e314c2cd8bd90e121c1c364899d039227241ed8b3a8a0b0dfc2cb8c530b263124343828d851a31521bfc37f0a0a24c439886c90b2e310a398c93106fe1cc42fc8593187d1cc62828731038628e2498c7310386141449885f9129228e62e683cd139306fc1e482cd099e1aba4a4c505126217e402486e10d9225242cb8c5c93530f8c81949498bf201243518a1a9263164c39881c30a0a06fc498802b0dc231342c687050e1219ec24282cd1292304417586af09ce2ee2498c58d0e121c142e380490dc21a8c4e48c4c8e631414398837f0a0a24c42c98c3f0bf217442e783cd0d92310c2cc8bd3078e0f8c2f1815b03ba4402498c9311352141450d86a30ba5286e2c687050e1227267f1867a935316343828709126219ec24283cd2172) (ReplayFast.packedGroup 6 0x3043648c0f00921c1c2be857506ce0d8c1ae835505e62ecc28681bf05ae0f2454688ff0e7a111e07c889882d70dd4060870706c60d741aa816b188a184c310808f013209cc62e8c1717320bcc5e286c9049a0b5c4e7416b82d205ac04a8c4082d703040b58095106a30fa1bac0290b1d0a364d689af0d4626aa115c3cd0ba505a68848048825b16ac52185d08183012c02480c1079a05a41e340c18096030441a8c5081830124025910918b217e4014858f0e161c240608729012a126c3098c6300060e6c62f868706e22a02060c0490096442462c8c4721b2070c0de81dd20660f8c058c3cb073a133c7f140498456012405880c1079a04b48358003179202545198c4681830124058822b06ea2ac422387a7051a00a41c4857d06ba074c0bb80570182049a223c04b016201241ba883518a22c741b3836317c206dc35f89bf0e161c1c2e54375816201240258375051a00a41c2839f106a31441b38363088e070c0b9818b036a2eb47cd8c58888f02c4024804b106a314458e85d10bf2316405880491f36004c60143758162012402588350e161c1c1b3836317c206dc35f894f12a6171c0ad428d8162012c2c3858306ce0d8c1ba8009106a250c006800f0bba021c14680f30cba19621bac0b1009208ac0048ab08163111c09685a3016104b62c3857d149d02c62238009016104ae384870714e629c454989d48163111c4a18447025602c4115802906ea11340e4858f037e0bc435d812d051a16a45cf84e517a50a363858709051916a6014858f0c2228340df82f120a6185c11585a909ca2e943f88766889b02c43848987089a16a60148a0d0b1e06fc6078617059a3fc4622444d8e12261c058822b005228342c781bf0c2e0b3417886bb025a139449c8ff117890dd61b3836306ba0d54599822b0052163c0df82f10d761944593412b809608ac014870b0e0e0d9c1b1835d06aa0f4459988351286003c2ee85a91672113409583750b97172c2e4896c86eb24ac1ba892e8ca3139409644478006111c2c3857d07c200a42c180950112163c30884830711111e025822b00521c1c38285870afa15d41b3835d0ca2025404880930112142c44381270b1e1b0430882cd088e0e7406e80db0e861b8c387818903721f66042804e888f024c04480950122111c3a1cb81181e305449c871588ca110a223c57d0112025404885750a1608ac3718fcd088d1b8e2c1857d09061c1c5f78bfb174a2df427284651fba2ab2328c6e30052163c30885a3141a1c1c38285830afa15d41b1835d012202242858127090609cc36082cd0ca21c545c48c0f1f72310a38ac36306ba09cc115870909ca24e45ba8bc108ca09344f146518e122aac45789e90c5a1942371c22b00521c2438385830afa15d41b1835d141a168c2c78611012202242858127090609cc56888b7156627d40528b7509ca2e22367c54d065a40fa35fcc51163a064c5f0465d80922d0c0e48be08cb31c2c41587d9130a25544964651814a2e522eec8350e85169624289608b4700a45984447888e0622282c8a1120e03dc51544b5908a230c07d88c08777092c4f543b9849a11944f2430185e206fa0ffc9d50b8a2782091c525024502c64cf80b0825b1c2c383812d130626542e28990825b070c38587071f3a12d2024c049020b20d4025404980960124394843b020a2e1c0828049025a05ac0ff80291f361c540fa858f0c2622e20ffc105009207fc6294231801e05ca082c6c90056012c0248729025a08ac11881050bf2264c2e683d11f622d02082c04b009204b4014812b08761a842be85750b4a1a1c2d686310c5e062c120845b0602304c04d8621020a08f2180c241005209341258b9117b2002c0ba4231805204ac02587290e161c141b183551f361c540fa858f0bde188415490a100561c243838687143e299c3318395158d04b602580490e5231341188c4b0d9200ac370812c846307fc024c505009230fc004822b09c60eec61f412d98923e6c38a8bf303ea0ee2024c231009204b2118c0090a0904b611883bb04561c2c382812d188108c6835905e80931414024816720bd0126282857d0d4215d4284870b0e0e00242d185f9000601248448acd21de0b343648c43060209ec1188a8e8b47141400483bb809608ac2218445090a0e741f183bb079a116c01483888a0b08ac28285dd0b4504b609685ee8bbb161c2be83e104560efc1e884430b5300a422d906515122cfc2328b228b470d9c1b1835d06aa3f0c59945058b0e15f41f0822b0e161c1c1b3836306ba0d542718c3f16660f4405886a3150617e41de8c4107c628521bfc3c107c608b67f1839c8457012c1bf8c33106a30c4014812b045a2c1c1158c0b175a062c0c9818717a209ec007908684572c1c2828c37106a30c4014812b045a0d9c1b181cb0c2a3ecc61c8bd1036e064c0c3822b0b5914161bf8c33106a30c42fc8029025608b45d685a70316064c343818717a230e413d800f039605d46038c0a86ff3e6c116422b805209ec11687090e0e1a1c61b822b0ca108b65f58013160d020e25182a880ef292407b88b080530dfc03b870b0e0a00a42f7808316ba10248318ace810700a41bf80771f362a2a03bc0830e0a163438386bf00ee1c2c382802916e217c2041c0770e161c1401485f103ea3e6c0418a5280ef166c03b410585d6)) (q (ReplayFast.packedGroup 6 0x1d0e10780488e7714d44d0472f82ee0b040b9472983a6001c0bd82c102ed1c96264869e8e2f07ec0c447138a5e012a387c4a301c91c2e21384108e13157437b47078aba43a2382c5b9036d1bee2a8855708b11b8e0f686518ca2148a35fc1c1060e06f235dc1e5043a061233bc1ef0379041625e81048cc70fac1e0465d87b20ea40254659838219460c281bd065e18e615d85c88c4707042e481bc8bcb157c03984110852037c1cd45dd83de172c19981bd0312061414a85c88b9707bc0e045c9842a0c1c02445a9857601222d1cb2d074705440aa83a28b1705440a982eb021d161e0ab81510b0707b4033457d8c4211522bac0150036335a2b5c42b0bd6084c30544ed83de062226dc4350c09133625d84878aae012a230c6ef0cf511362f885f513860612225c5010791107630f823c86eb0c4c0934211810e08440de43718ce63f6a1b5c4bf0d390d9e2b385690ad61a9419090b286c7025424e861908a90d76164877485630ac4314868e86ab156419d86790de909de18a86da806b133416580f2806700cc01880350fad00ce43580330f79087e10f808684eb1834122c6db046b2e1436e40758e761df403a8136845b133434f41cb8c72163a0b5c1bd066206fa0b4c5290a5e115a0b1c05700a2085c042412b834e0a5c0c3402980524272086c02909d904160148a0e81ab00a442040c1805240e205bc0290eed02c60149028809700a42c5404980520daa015c27706ae09d2014c049005642d456c802917de02dc5b08011161d00a601580290092163c30b804b15b22ffc05b8b6c8097030401580290b1e184402581690d421c2c38480b118a6444406a86bb037e07040e181dd020a1c5c2de87f10316056c5ee4105809243641e689a9078d035601580290092163c308804b02d2314c1e583c907c60f340828c4b21b2070c0de80bb83ba40ca05bc029009200ac2c780d5009502c601480490056163c56c804b016e02c45f280bb01ab148c1fe86bb079502ee05b80b116aa004458040b1809605a4024802b15b202ec16680b117ee148c5b240b181760b3406a846108ba1c1c01587050d82133c0258169038207740df80c10052163c38486fb0aea0d9c1aa844501621214243814503fa0e7408683e305ea09147e7862b0bc6179449385fb0bfa0c840a4840e821b00ac30880b70e121c14112827b0cc619840c3874d13ed0356383802b0e0a02ec16690210d8102ee01580290092163c30890b50b0615f406a86bb07963f4c24180bb0e121c1411486630cc22ad411340bb8b0615f4024802b216a00a42c786110906012c56c80bb072a08a47dc827b16fa061c2ee838681ab0354113804b02d2092c1268bd91fbe2e4206ac70700561c1436084cf009608b4383802b0e0a1b0426781c103ba0f8c11485e50cc61112060c02b00921c1c382850705e21b0205dc7090e0e089c220862b218502de506802b86ea0d9c1aa804b02d200ac05b80bb03fa06f40e08235214d02ee1ba80b70c420124025857d0aea0ff41e58feb0a1a000c1758943037d02c6025804907fa02c205bc04900960dd42be8575016e0ff41e583c708961434835813b220a010403440b78056012c0b4836706ba0d540fe81bd03820bcc04890a680570dd401581c10312061411980b714fe000a05bc02b128606f2015c36706ba00ac00180b7001202ec0df81db02c625a205dc04b06ea00ac00180b7046617740c340b78056000c0048375016e186430781ed009600ac0018a2901821c2438385830afa0d8c1ae8943001e09c400685dd106a120c0c3867707360dc406a86c9021a02ec543862b025502ee38587090e0e02ec3158ad70b922672086c70b0e0e10744eb40d586c60d741388b69167e312c58b8bdd0e9601c40c987d481771c2c383898f0b922aba05bc04b00920dd4015800303da0d741aa80bb037e0bcc05b86230936197c1b8839a816f012c015800303da00240b480b716ca440c06040bb800628a41b3835d09b6011c0e5402b86ea0d741aa802b046a0352015c16b087615f42ba80bb02d601240df802b03da42c4025816901821c1c1b3835d079204344a0905b0396044c0ed87f10e5e139c115c077123900ae049816b087615f42ba80bb06ba0d5406a837500920f240b5802b011210ec31181ed2162012c0b480c10e160d9c1ae81bf1282416c08981cb03b602dc3f886a50d462d0452288930e5e1c4c08d8a0483971c74024402b82d60dd40e5860f0056022406086c90876000402480290b0615f41b1835d04e6120c1158bdd0e963fa459f83b98392057a115c04b02d20ee4629402b86ea183c0e5816b0056024411543b987720f3447543b980521fc40bb8c4b03864362115cc1508760304383857d0aea0d741aa82f31782143427382d7149100ae0e5816b087601242be857506ba0d54015808b05e614340df83c9038608aa086c70b0e0e20ea015c02b06ea183c0e5816b087600040f6804b02d21c2c38385830afa0d8c1ae827309060ee46098b81089a11941288aaf179617e43f8810c8773160c2be843b0906012c0b487070b0e0ee45c84587809600a438587070b0e0d9c1b1835d06aa1134126824b16f21fc40bb8b8d03a617e404287250ff511362c1857d0876120c385870713ca27c423285f9106a2e320b5c1ed2162012c1ba816b0396183c30c8c430122) (ReplayFast.packedGroup 6 0x1a443c587930f2e41d43c183930eb2066c3b080f70a96151c3e188a711560a2c10085ed0cf221c23b0c5d502ae05443e68983040224642f488ca8eb317540ab81510e2203dc3e68983083624642f3890a8e2317540ab81530f86260c20d88ad0bce229a366c57f06b61a8436d815102a616d436688b08b6b03dc292891c845705440a98155103a03dc409419b8e020adc25c89510d21053e2ea815702a2051c0a9815511f21f9c5248893106e291c37f8525056e12e434887930f2a1e0c4c18a450bce28d42a5841b0ef901e62bf835b0d421b6c0ab8151028e054c2c4836502aa066437e822b13d623e43f38a49112620dc2a6852503361bb4102820b040e080455b8a45127e0a34846860d0b6a16dc2f58a47144a28d425c80270846017c3b0814f0e22046c03c46ed82a6224c2bf835b0d421b6c52485250606054447c854d065a055441b81570fce1bf40a3858906ca1d641c987b10f2e1bb432d89ef148a18342ce89f5148e16cc5128423096e103a4fac57f06b61a8436d8a4902aa20dc25c86c90d2527be0a383930f12055441b81570fce16141b084251306103c2ce84b90d3a291a3acc15111f215341968155106e055c3f386fd0b0a0d840a382b305560adc157893f1402291c4e685d9148a10943ac869d08fa196c3398a3b0dda28f425489128eb316742dc8603144a1e1c25b877c8bb316241b285b50c19066e2bf835b0d421b6c0a88153033208ac4f588931492149447c854d065a055441b81570fce1bf42bb81470b120d942ea8609148a176421285d7051a28d40cd840b082201643c784af096e28f41ca8a24851f01f43888758833715fc1ad86a10db608ac4f5858906ca17543048a450bae055c3f3820b0dc2054447c815311262924181832d02aa20dc37e814706a627bc4fa81fd02f2066c49f818114020aac1f49075051d066e1058025056617e40cd49f58baa16241b28609148a21d40f685f913ea006c5f888a517f927d660e88a5184d27be2bf835b0d421b6c11589eb146a1624524857713de104c0f686c917f2006c611413985562a9c09c49ef86ca0d4c1fe81fd0d9205440aa8c5b09460a9c073422b82a2054c35486a5045527ae0a881530d46111e22388fe93d3055c0a9835b06ca076c004805093cb2ebc1e88b2493c7024c11d495587b6002431d83c912aa03041c249d78c3a14041e587070d89275610681da86eb14b41ba49d383da0612258c4b10c4e1a3a4e7cb850de9272e25585430ad911f616286470d3d085e10b808688f311e423e804a939307d40e049c7873610a41ce49c38792109c1e545a985d6002c12f8237047a163487681bf02ea083419b81d10b512706000904c93670bac0df49af83e2079c02443df80120f7a4d6c097135308f415c823e93470f6c1e2499f849226760af822703860b340df4639865e05dc31c894c93330ea41c344cd884e18740b4861d1842133422b4997869a0ba44618886826f0c7c16d8a9d026d26561d585930b7d264e0ee89b881070d840a8835302aa038404180e293230b34113498f83de17ca499c15102aa024415380e091ab055c0a8806890eb055c0a883fd00d1162e04b858a90cb0924113483f82a2055404a883e905f1b242e94827944641fa406c3030da91f6e0e1815e8f7b185411d45a380020d840ab815102a60d940aa800f00122bac2d187bd109e2034012886501c206b40c08067105e21d22d1c00915d60d4c1b2836106b6003c59485a3031606344c78b2c8b4700240068b21001e00041b0815702a20d6c1b28155104e027c07085a304de1f6c46a8933035a060403389a3105f017458f45a38002002457580130b45209e004800d001e00041b0836502aa209c41783a30359263e004835306ca0d841ad800f165200340bc80010b0a263c0c98b370b2617040c38991105e0a7c4da8fda905f2c841a9836506c20d6c594815504de2cbc124882e93232c84000836102ae0d6c04f80250b4609bc3ed498f96420d841ad8155104e027c2d1826f1265261e16082b9030d261609d902b0122043c29689a09307082c2128602819f0adc25c80ed019e01f24bdc05d065204e24bcc2bb041e06040da4973856e1a3a4b8c017203d25b6273844292d7130c25d839a92d314442878551092a0e720ecc56f0af610420ebc1d703b201224b3c3a90735257e0fb8067067206224aac3fd078d254e1ca882b21c614bc09a494f88060f1a4a4c4bf0d31251615181889287154420949418856181249cc187066e0ae401449318b3605d2497c3410ac20512496c52b0db524ae15e8186921306fc0e081d1039a07ac024490783460afc0c348eb837240ba3a1c1d30e8515ae215856b037a07343064743837a06fc0b58742907714cc41d48c3867e0cd40e048b98992131409a48b7866e0cbc0e048a1867e1c1a443c6c110d71b1430886dc9083003c2cd872f02ee05cc0df83050e9520ee13b86db106b0c2c0df433b8aba0cec37a47ff8ffe0f1a2f7c5ef0bea084c30644bd8a9e012c25e84bb026920ae06a8557026a12ec02547ff801e166c47583c921c6130c2a885270852012a3fec0911d011fee1e383cb07320e74082c54f02091fc621980868fc7156c86f4743800e074c0bd87290e8605da3ebc6c90c691dde87f86d48eeb138c221476783ba06f23a1c3050e851d2e0df81bd0662))) (q (q (ReplayFast.packedGroup 6 0x55c3e6822b00f2051c0a9835b0afe094c0a7834305560adc15788e7123623742ec8919084a13840cc86710cb619cc48b85450dd21ebc3be85b50d97190436e467182a2054c07b84e10332055c3e6842505f216141b08147138a1a747ed85b5123a1b042ce862518c21b543cf87a10f061df4372898289c316142bb836106a619c434e89cf1fb5053e09c80f702a201e40a9814f063a0c6c19088cb11ce06640c082d91232138448e864d0bda1b2c373c57706c20d4c37a82a90c3e1b0a365c6ef0b8a0f2c1df8c3a8c9b15dc1a9864c89c306041b0835b0afe0d9436d86dd03c61382326c6f90dee17a630b86c285b316241b285e90c11053e09c80f704a6055c0a887cd00f2051c0a9835b0b1215fc1b2814f0402082c46589190c12151c2ea85eb0bd2240c4858199110e108c2a486db0dd616d4489414f827203dc129815702a21f3417c822b00f216140a3839320fe0d2c3d18a2307a6147c481814f11ba0b6448d835d0c4a19042da83e98daa247216cc13901ee05440a788dd0456055c3e6814704a60be483f8a2306960f4c28f89030a8e24641f4874f07261e8c1ad857f05b21b7432685b71229053e0a3813901ee094c17c907f144608ac04f814f01dd16de050801d01dd0b6609c82f901ee01e40a881530b6a247436a86290b8e189446e84b50e9a088416c45478b120d942db860c8a3f009c211850581de135e08d807e84a7054438187011232176448d414f8272054407b822b02ae00743e6413984560d840ab8151028e054c1ad857f06ca055442c87c3063e053c45886dd0c4a04e4320863f10fa031c45482f5055e028c2598ae103c2219c2ec88ad041641fc511874901de094c01381590e0a227a0f0c025040e209c07741398afe0d6c0a9814f11621b6c36e861102a2216418f822b0b120d9445782050c1a22b426b813905ea21f40b6c64b0b1d04e60a981570f86082c25c82b70e0218940a888590aee051c1a9839307d21e5c0b6869312e6167c2d0865b113e219c37c851f0272017402f88770e0e229a09cc5d502a2054c42c814702720784442850510ed147e0a9815110b216142c4854b0a8e229c4558395076914161b08365030213863f981ae89af054c0a788b10afe0d6c258c86b0db50d1e30886c4840b15fc1ad86db0dba184436281e38aee0d4c45289ce829f05440a98859063e055c3e1822b0b121b1c17d814f115e0adc25c84b10d820d1c2ce81e3040a0804105886f10ee22b42f4908c83c71b1c36084b9056e1bfc0a981570f86054442c8577028e0d4c1c983e90f2e1dbc3c4816d0d22196c37c85d50e223ff445685e70bd2229c43b854b00be0fbc00d81e2868f1b1c15b84b909621b0437f815302ae1f0c2bb81470b120d941a9860d115a082c212839306961e5c1e99067068e1a447fe865b0baa1be21a3c15306ca162430688ad0b3e227c3d181570f86109425c82b70dfe054442c8079028e171428283470daa15b43138629026202bc7e080ea868f054c28f834689631bfc0a981570f86054442c80790aee051c2c4836506a612c437a81990a9a135c2ce860d115a082c2fc901c89af05440a988590a9a1bfc0ab87c3028e135c456820b084a0e4c20787970da21a4a26bc15102a621642a686ff02ae1f0c0a3858906ca18242ea86eb0f561ebc3d8902507261a4c10086d110ee1df42f5841b114d12c637f815302ae1f0c03c8151028e162432d84b10b3a1a443c587970f4a0e4c1028201041621bc43b88ad211a17a42ea86e7033112c632d80790dfe054c0ab87c302a2051c2c483650c1a313c456820b0b3e17141c9889f0a0a1e5c258834786da22a20a7c2fb0dfe1b1c0a8815310b20c7c0ab87c3045601e42c28361028e16241b2814f0d8206641a3860d0d3a1a7c62788ad0cb618942fc820b0dce1ea43d8905d07261b54157851f10fa191c454434780f2054c0ab87c31636009c012889f0b72219a145c0251635053e36385850aee0d841a9814f0dea1a6c30886c2829f05440aa828a80f315dc0a8835302aa1a8403c86f5029e0a2e338866f01cd053e03c857f06b61a8436d815102a6053c14580fd01f61a9c42f428b8d4215dc1a986f50cb61bdc0ab81530eb20a2c26b834701f21eec212841b112a179c44644d7859e12e415b857f06b61a8436d84470dfe138426b8157028e054c2c4836503361df42ce87950c1a1a3c365840f0d9a03e43dd820b11291b360ab81510f92082c47d428b8afe0d6c35086db088e0b3c2bb83530dee1bd432d86cd05151d660a8815311fa03e444b444782a2054c22346cd82ae054c1a380f906521eec43984250bd222521a3c15702a21f24212841b11f6179c47942cf82a2054c0aa880b01f22062145c343068e138426b814709721df43ca828a829f1a842bb835300f21bd432d857f06b61b6c0ab8151028e16241b28155029e18343b082cf11f21f9c5248837148e291437f8303056e12e410586cd0e3e1cac1c9812f05ab02bc08d80ea859f055c0a88147059e0b5411580f7123624743e6875912311d860ab814702a6055444988b1115e1f0c40988ad059e0b543acc6ff056e12e410583930d9b1e5c145c6c90d1d053e350857706a601e437a865b0dee15fc1ad86db02a2054c2ce814f05ae0b3c16a86cd051622bc07b891a851708ac32d8157028e054c38082b70972) (ReplayFast.packedGroup 6 0x16cc306402d80ee05440a9805d109a146c0ab87c9059e051c2c483650efa1d742b687a10e823ffc38f872b005a23ec30685d90b6622f447782070566147a016c07702a2054c02e884d0a36055c3e482cf00f216141b0835b0afe17dc10580af0c4a1b7434f84470b3a17142e388f1096a033c47a802d11a60abc28f836d11dd00b60a88153109a0c0c0ab87c906c20d6c08e802d024601fc04e802504f2058445e411d86b60d940ed859502c20db42df40cf82a2055c3e48153109a0d6c1b280a10c5a1de4469802d03b605640b088bd004a0acc0ce40af82a2055c3e48153109a0d6c2bf880d11fe1b7431f864111ea234c15785b680bb01742bf835b096204740ab815300ee03e43dd80cf112a1094105815100ba066437e80af0a820b3c03c8147088e1b0428c8c570bf2313c0988759056e12e4207877d0da61e54349413182ae054c3dd8b1b004e009444585b910c504760ab815300ee03e43dd80cf112a1094105815100ba066437e80af0a820b3c03c858506c2051c1ad857f0baa1bac3d687af0f06180c2ce812f0db6111c28c877d09721d6408e869e825f0d6c2bf8886823b18943d4905d0f5e051c0a985190daa1df417f84b310f2191c44740cf82a2054c02e81990dfa02bc0ab807701f21eec2a082cf00f216241b286090c1a17542ce80eb0dd6111c36087ab0f5e1ec428c9025019e1d642ec828b10c5033e0ab81530f76051c15b84b90d261df4369841b0726223410085eb10e50176057815702a601dc07c87bb0a8201e42c2836102a2051c2c48365019e2254304860d05b2179c0758873111a01b408e84470402017420d8b6f0dfe1bbc5c28b6b0d362d9c3ac86890d161082067c07702a205540678131025e1d62098c15702a603e43dd8873084a1c0c2a082cf028e12e408e875b1f8e25ea067c0af00ee03e42bb8353019e1be437b865b0c2e04c43ac811d00ee0b3c25c82b702ae054c07c87bb084a1c0c2a0814706b615fc3be87950d1e1894099c6dd0d8504c60a88155025f13840f080e6819f055c0a980f90f7610943818541059e051c2ea85ed111a017c08e80cf0eb2078444884af0f1d033e25c80ce823b054c1ad857f0a32145444c888f01a718dc36e40cf82ae054c3dd842504161c0c2c281470b121df43ad87870ed6180c1f7859d0b3e0e2c1da888a815f055c0a9807701f21eec1678151068a0cb40978329064a0664439888305b2138444a8759084a0074067407782a2054c06988f9015e291403b832d0652066416c89aa80ef054c069889302a223e42c48365015e2914304860d01d601dc18185250baa055441b8139148e12e415b814f02ae1f9c03c8147023a06642a686eb0f5e1ec43be83930836080451a85eb135504762c483650c12055c3f3815111f2051c16c85e7135628d4100854b0836103a075c35b0afe0912057c15501a620dc09c8a4709720adc0a781531126055c3f3815111f2051c1ad857f0416109405780770db61b74308811d01d60bf40b689cc823b055441b81570fce054447c8153065a04bc19483250332033c4d58a0103c600944bc893e81d704c4212820b081e0d2c08e906701d504c61058130815f082c25c82b7060602bc098c13302620d2c1e9906705a902be1818525084a082c25c82b7081e15b4097871f015e046c26f4139829e034c0aa883702a6224c0ab87e702a223e403c858506c2051c1ad857f051e04e415982ab055e24fc50089cd0bb213845228199084a153411586dd0d360d7403b865b144a149425b86ce8457055441b81531126054447c81470c4a191c3208a3b00ee14842598776829f034c0a888f900f2054c1ad85890afe0d9438186ff15d2291403b82350c1904e60698343051e04e40aa883702a6224c0ab87e702a223e403c858506c2051c1ad857f06ca0d2c81a907f07a6419c115905d089e2894129893f004a1dec51d814f0dba1a7c03b859d0b6606745228159084a171c03f897f005a076a129c0d306860a3c09c807904a50d0e0a888f902a60cb4192819909c22802147c15301a6224c0a888f906b615fc17e8303139a1b2c03b425382aa20dc0a9889302ae1f9c0a888f90b0a051c1a5903520ce41741158a2506ba053c51d84b3014203aa115d06707a612dc28f414f8c4a18fc03b85250da904e60ab87e7040e082c49f85d91489034e03c815702a2051c0a9822b027203dc17c87cd01a6158c2b48567096612bc25b84b9122a245c481891b029e07840cc8253051e0e4c103820b117e151c48c428f8b0a054415982af117e2374323835c84a716141b081510f621e8c374865b0d36189431f83e883c316142bb836106a619bc34e89cf0d35053e0a8815306360c8447384e10331034e0a8813901ee055c3e682f9045601e41b0814702a60d6c0a788bf004a081c159825303320a3c48c8703084a078418d88e709c2246c2d0834301a601fc04e809f0e322374812844f0d261da4312815904f10d0e1598207004a05440a9835b06ca00b4017811b096a03bc0ed872702b21cfc3b441e18566081c012834b03c20f4c26b428f82ae05443e681470b120d9430485e705b2242c03688cb083629ac18e8adf051d094e11582b302ae054407b87cd040e009417c81470b120d9437e832103c20e4c1a5811b0f620f4c03f8565084a1bac48c85d50c11053e0a8813901ee)) (q (ReplayFast.packedGroup 6 0x9cc04e871b00ef1cb43a782da805b00940a881530226055c2c48365109a21643db802d10b6182430680eb10be1a9c5e386c105b2179c03d402d82a2054c42c884d022600942bb8353005a01dc42f86a7178e1b0403fc5e90df101de0a88153022600940168bbb0bf208145db402d82a605440128113005a01dc42f407b908e01b4429807980c22d2203bc57f06b61b740a9815102aa200c02e86371092215406380a316e500b62fb815102a621644268113004a16141b086c70d4e171c5e388450d821bbc3618bc30b1a187c308869b177e217431486871092009e5db874d0b7900962c2836102ae05440a3815306b615fc0aa807900ee00b407e80fb10061edc012885b0e06082c212802700f6175403f8199025e0c8436d86eb10be1ea43d687a50a320bec82e87830eb61b5430184b90c4a167434f885c80ff01ec2ea802702a601dc01680fd02ae054407d87b7004a216c2128703028e0d6c2bf807f019e260c3c3877d0a32145442f80d310a9033e03b802d01fa03ec03f807b004e054c0ab81510f6e009442d842504161c0c0aa880300f216141b0814706b615fc1b2859d019e196c37786db10be146417d85c70eba1d7c3be84b520ba409436a86250d3e217415b85a105620d2c4218849063605843a6884b053e06ba067c59d00fe054c0ab81510f6e10943818155100616141b0869d10ba0adc2cf884f019e054c0ab81510f6e055400e8802819f054c0a881551006051c0768a230ebe145c28a885106da215203dc02702a601dc01680fd02ae054407d87b7004a216c212820b0e06055440180790b0a0d841ad857f00f61b7442f851905f6033c0cc86c10642315c2fc8c4f01de12bc25b84b910ae213c42e869b0b5e19b42c740ef82a205540a988030b0a051c3ad840f0f4a0aac15b86e91096217432d8fda819f15fc1ad86dd0c9901fe0a9815102aa200c25784b910ae078442e407b804e054c03b802d01fa055c0a880fb0f6e009442d842504161c0c0aa880300f2051c312807b10be146417d86d50f421df425984af0972215442b885d0c8e07844248199055e0d9a03dc35b0afe1b6c308816d0afe0d6c36d802702a601dc01680fd02a203ec012885b110e054c0a888490afe0d6c36d861102ae1edc2128155100615dc0a383530df2196c2c786370c7a2154063885d0a2a028c0cd85f9171d009e03b802d01fa054c0a880fb02aa200c2bb835b0afe0d4c29d853f10ae066401386f90dee19e433a884b0b1e1b0c36e86490c96215442480c70472028c1118b7e804f054c03b802d01f603f40a8835b0afe009c17d82f510be212436e805d8c96072a013c02d00ee03f407d815102a614fc0cc853d10a617b4423831d0baa0554401853b10ae078442e82b702ae1edc012885b084a082c03c81471ffa167c427839502660d54615818900363002012c077005a03ec07e815102a616241b28609004a14fc29e81990bce214a012c077005a03f407d807b00ba05440a9858906ca1834075885f05f6146437f859d02ae1edc0aa880300f2051c3be856d0ebe1e843a0872b0ec61b54012884f004e0e92012c62500f605440a9858906ca1834075885f0b3a055c3db815510060d841ad807f0a8e217442182b70c5200941038769109203bc0ac809d04f101ee0a8815502a6200c25b84b9109e01fc42e405d805a054403b80fd01f6054c2c483650c121834075885f05f61bfc2ea81570f6e05544018079028e159420d842310a6213c05785eb00fe0664423885d0642080415b901c805b01dc03c815702a2051c0a9835b0b1215fc1b282cf00ba21343e48123005a1d6415b807b0aca109420d88fb11e6182405785eb04ea17540cc88c7088e0cac1008303203901ee03b82cf005a1d6425c82b7024605440a9805d109a146c0ab87c900f2051c2c4836500f6066429f877d0ada1ebc38f872b019e18242ea86eb068a147c0a788ef004a151c45e40cf80ee0b3c01687590972051c0a8815300ba213428d812300f6066429f819c80f7048c03b82cf005a1d6425c815102a60174426851b028e04c42b6872b0e3e1df43ca82b702ae1f242c48365045623cc122860d05b2167407588c70d26111c10080610c4e147c03d88f5019e23ba122c15100ba048c03b82cf005a1d6425c8153109a146c0a38131033b15b415b8157033a1f22115c12300ee0b3c0168759097205440a9805d109a146c0a381310ada0adc0ab87c9015e0676366801d029f1cac38f8504826301dc016875902a2054c02e884d0a360b3c29d84dd0a7a23dc4798131027317b40e041338dde16142bb835b0afe129430e80950d86034c22b4131897205440a9884d0aee0d6c2bf83530df21bdc32d86750d86163c36e864b0c4a1924469897311ea027c233411d914a04ca057c58906ca179c304402d8246054402e807702a602bc08e802d0a7614fc47b81e10331048e0a8805d02a60d6c2c4857f06ca1c0c37e86ff11f6066447f860d03c61b7208ec15100ba054c4268077059e01e42c28361096612bc25b88f511ee23bc0f0819900fe1b34067811d0d3a1a7c23e86730c7e234c472844705fe027c15783270efd04760a881e102ae1f241ad857f0b7222f401288871635033e0a881570f92054c426803106da23c203fc58906ca01fa057c15102ae1f242c48365084a108c47d88ef00ff) (q (ReplayFast.packedGroup 6 0x5440898025004e01fc1ad80558dba03ac5df402782a2054c0898025006201fc5d7836102ae0d6c2c4857f06ca0d4c01386170c1e186c30c86db178e2efc5d38bb30d92138c53e83e10eaa2e7413883ba804f01ec0a88153022600940188baf00fe009c2c2836106b616242bf8bc301de1a8444386110c3e1acc5df869b174e01d41f080cf00aa03ec53e851b114501565df86d100a9033e2a083be80eb055c0a98755173a070412581ef019d01565df86d302ae054c069807500aa2c92069c36102ae054c1ad87bf0fca1fb418f862905b61f74069875280eb01d4516805b026d01d65d38bbf15c6051c34480751f7a172c5d14075863e01d207dcbbf00fe2b8c0ab814702a616242bf80fb164a0f8451788a3150e1fbc18f82f90d1201d603a875305b503ee5d38bbf06c2055c0a9835b0eaa2e7413881c11392092c2f68b4913be017c3f040ef82a2054c0898025178e03bc5df815102a6044c012803100fe02bc41740ef8aee0d4c37a802502a2054c0898bc70afe0d6c36d8bc300622ebc1b083650c2618545d98ba709c603bc03d815102a6044c012803100fe03ec3528731037d03ee2ea815102a6044c01281570fce3ef43768ba3040207bc14640ef804a05440a98113174e2f0c03d836106a607040f78ba305520a1c50c407b82a2054c089802500622ebc03f857706c20d6c2c4857f06ca0d4c3048bbb01de1be444386db178e03ec5df861300f503ee0a88153022600945e186e1006201fc0138ae30b0a0d840ab86250d9220bc34d88bb15b62b544008a5705ee00bc56e85fb0d121e02077c36506c20d6c1a986170c322f1c03dcbb300bb138c1df403182a2054c089802506b615fc1e581c1037e0f8c1e481dd03860f34018805d0dba2efc07780fb0c2e01ea07dc15102a6044c0128bbb0aee0d6c2bf835317861be44dc8887178d03be0a8815302260094075c6c300f720bc5e3405d977607040ee83e300ba163c2c89033176d0176308860f178e26e45e1403183820f2c0a88153022600941fd81ef1756006c5d14027804a05440a9811300ba01ec013803101d604e41e540eb8afe0d6c36e8bbb0bf2078c5db403182a2054c089802500fe00c4057c1c3037d01fe0ab8153079a279402ac0550eaa27a2018c027005b1b1c2e9402780f600c42bb835300fe00b401382f900f61b7c018805d02a2054c089802515c616141b0814702aa17543778bc30d86163430f86110d362efc0578bb70d0e18042ff891b1042146c333910b06360aac29d84af081d02be5df82f90bee055c0a881550b3a16f42dd80eb015e246c41088e10fa2146c04f89830e66047a075cba706c20d6c12082710346033e8498ba2815f055c0a88155015e24743e9882311c6260c04f87870e6a1c6a057c1510b8a18a431388d706da236a013c07b006201742fb815102a6044c012858506c202bc3778bc3019e23fc36185c70b1a187c30888c10d362efc47e86290d0e009c46940cf80620d6c2bf87370db902be0a8807b006201740a98113004a15dc1a98bbb0df217e45db861706b615fc08e407b825e00c60a88153022600945e380310d922efc2bb8353015e23e4351807b120102be2bb815106a61a9c352891f00f71bd403cc60f0e4501860ee81c0806305440a98113004a2f1c2bf835b0db601740168ae30aee0d841b28353123a23fc28d86a905f224a437b86f500c200c418e831b05a623444768ba70bda19e44cd83cb1766138c5d7403182a2055c3e9820b028e0d2c39a8121005e00c42e9406182aa054441182ab056e23b4270892680bb00940a881530226055c1ad85890afe0d9402e86db178e0184304807b123a23fc3e986a912520b642f380eb00f2234203dc3650b1205442bf835b00ba1b6c012815302262f1c030860d0aee0d4c3648bbf015e23e4351807b120102be2bb815106a61a9c352891f00f7229437a406191f62464353892280bb05440a98113004a0184097805d05b224342f6807a80bb04bc030815100ba232405788cc80bb04bc030802d004a05440a9811306b615fc0aa80cf01de03ac40f892300ba1b72075c1510b120d9430685e701d62442077c6ef02a2054c0898ae30b0a0d840ab814706b60554363852506061b0c30f86110d362efc07785e711e6206c3e5890f063a080415b86290696034c46c40ef860614941b0815702a2051c1ad8155103e23ec3e78921063a080415b86290696237c069c73501a5033e0978061004a05440a9811300f72eec36f85de80c300b4012815102a6044c1ad857f00f6221c1f1815702a216241b280cf0c1a0b640368b4901de1f4c03088d081df0d6c2bf823480f301b403c40cf8afe0d6c0a889230dba055440f815300bb017431b88df018e027c5b9407b8aee0d4c36386c100fe1b1c36083e30d4200940a88153022616141b081570dde2f0c361861f0c222e9c34d807b169201b416c81fb17461b9c14388e880f705440a98113004a2efc0168ae302ae033c03d87c911f6018416c88c6819f055c0a887cd12320b64535407b860614941b08151028e0d6c0aa853d00f6033c20d80fb05b2205446784b90c521d7407788c481f70c0c292836102a2051c1ad8155103e248425c86290eba237c077cfff01a709cc04e811e819f055c0a887c505b21f3a03dc30306c2055c0a8835b063a01843e886290f8e) (ReplayFast.packedGroup 6 0x6400d8dd901023c7a305c0911d39180e04980911d0202046cb46018032006c0498d83010238ca2fdcf73012e3b0a2f4c0190036024c6a680811a5d179e0e490488bbb024c72545d3824a0c242e5c313037d0c7e273831e86f3166c044801b06f105964e481f5080605921bcc38f0442165c01585cb06f2174a2ecce6d0102364a2e9c0190ba50de6232824d06f1174e6db80811dad172e7118081003235fa10cc2190c19171e2cd8f0a871f02241c7444d8dde07bc22645b788ca3f021c7c597133e16da1bcc4430882133c1e4837906de0e3c4e845b78032006c28c8e3f0102363a2dac4cf06f20f222d9c0191af916a60f780ee8b4307bc1e981bd030a08540ed404d8b360e2c1ed804c8b3f024c724459d81263daa2bec507079515b6124815c8ad302547b54567859a105626784150c69159603785550a19158e20189c903ea0f2c35c85f48a9b077487c428b851607bc0c482bb0309152e0448e628a8f02247124545811238b22a0c0911c2914fe04480911c2114f60448e308a6b02240488e208a4b02447374521812239da28fc089012238721f0c0911d35058e0448e4c8103161c0f686511575018e0448e64809b010c0b183e10b22025400a83c700363364044804d00c6020428bc18503120a540db45159dc2064476543e182c6010c049801507c1132616b8fb887c30f1c20183e30792133c26485930a2a0f840478d0f19d2344c7dd9033059a01821f0c3c708060f2426784c90b260fd402680630102182c1f08d130a2e33ba1f0c02b0792133c264859307c2092c112827b031202546878c9d19b2112e0c7910e87c333a46768ceb192e112c12883e119e6146e36485f913e11466125899c8a2f328c04c844b049232e41468d248a2b34446908ced0132112c1258cb7051a348a264cccd198e330404c844b19520c7c668440f812a3db20b1c59700860f1c20183f5002a0f1c1f183c9099e00042c681630886116c22284850912164c1c1839f076a132400d840f206617e45d681dd0bbe062c36f81850cf63382207c58d1a3a103c66d41638112058a1c9c0891c5d058e69083931941010e04483db00020f241e3804d085a02140b18359020e010a282c2a7030d0136000850500a60144189804c8a270b5c7dd4511849a02aa282c0010792041c02844b7879a12da280c2ed037d13862b7857b0815137e0c7819319b112de1cf8382872711941c9404d824e013425b4043824e010c25bc52d0791013e02780530a6a049a117c22f096a12da196c32d1b5113760c7818d1911135e2c682e5047e0cdc0e0430d87960f1c2a785290a1904660a98157009d040608c810080af0c3c186805706b20c3c18687d8845f00ac1178987099b06fc1868278896f02344c38270896b0c3418281be89670cdc01444b1893e1042243c33f0cf9015e02b8433009d0a2e1e981ef051606240e0847d865e012221cc32f087111862c6846088cf07744d8815c88c312344b5845481af03c406b8187089f062410781b6888f0f2c4e1848688730cc40c444219b3636841f38d98881f0a9c33f43fb849a089413d84ec874b0e946c782491bb10fa619f86f687c314ac36b43d383de1afa1ddcb5b1bde0ebe0f78222874b092c1288d828747092c1b8c37102b90e4e81083c886e3062c856822486cf16bc33f42ff80360bfa1aec09b04750d167da9080868712341cd432d802631f2195c3af0653124c1cd4327841a07f2192c5270a5e0f2218fc6c905ae1aba18ec013190d0c6e125909285ff004c64142fd85da04c217cc1c30ecd0bd600a8c7e85b3140422584cd07950b56293804a85a737240098c8c85970f8c87942b785d61fda159c2f10d890ac6125815c855f18cc242827b0d0a19fa155c50d00490a3e0448d7e851b0b5c113428b839e07a40de427787f61fea13ac00f2149094e4eb81c0848b10644e542398b3218e211ac59b12a508b61d3865c823b109c08e422b812e16a2108c2170421088e32c8188843f0794509407f897201fa0d9c5971169033631080cc836306cc1af81b0840f00644b84205812a3e7a100c6e30e2d078e04983a283c305442ee41cb8c2e40120d7c61708c106760f785f481d7024c07540af866a02ba0cdc4c906b90666165822c82db12fc1b841618872087a0a7c09b0af9051e29982768273132c86e41378c424032099c59b21c504c63108fca825f06f44bc823a8247005400c859b18f9047e14e811f130e278a08fc29d0126278c11f830504f104762bd858108520e141c185970905044e16f89ae81f7144c2b7851081df0a9c0c440eb8c360a8411d40cf8c2a1952057c6b90aa61bda03fc2b70d2101ee0a881550002038a03ac6c30d82185c38340558c32126422c403188060f2a016cb2500e22bda013c6e10cd50096057802702a2054c0898025006201fc02a8bc7005a1b0a02ac15102a6044c012803100fe01545ce85d3004e05440a98113004a1b247fb8bbe80ab009c0a8815302260094018807f06b615fc02a802502a2054c089802700f61b0c5e38075006201fc06785d30eca1a8c3528a2a819f05440a98113004a00c403f802700f617442fb86c30aee0d4c37b86f502b6062c0678bb7031e2e8c069c1ef0309033e2c886950b7901ee0a8815302260094018807f005901d6013872302a616242bf803107c200240ab804f0386)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1df63be8f451d0e13a4799477d8efa139c2718e848efb1df474848498c42026c22b44bb864a12ea2f5c42b0bd64382423c5290786143a422c09b093a0a840744837906e03ea2e5c5cb021d210e81b850c906f1434413c529078d0d76310835c9047186c11f482185d606ea11cc2390479207e309845684270cdc1098048903b124c07980e0857f06bc80881cb057e164c34f481b8c2611cc22a44bb8976111a40cc5270976153c0254105820a0e1a355c4e30d5504161c4810508ad20562ab84108e270e1c1c284bb0e250eb61d690450b7520361ed8384901716444da42b3856615f2400c26d12991ff603281168cfb001c33e473188521cc201ec001007909a600582688fef05540a980c516f51fbe16081ac8ad715ac2f841e983d201223f6c01319e91bbe2ca86ee8fcf024c3fe4601812618020a6c09302991f960488ea68fc3004465747dd81263b723ecc0931ead1f4e0b0806a8fa3373c0088ce48f5f024c3d742018b0e08020d3c58703da148c4e981bd05d2069c2e447cf8026022464c47cd8112389a363c5f90d8e169a3e5c2411f811f260488eae8f772c6c3dd414d81223a4a054c14b029a02a23e3c0911ce119f60ba81770342075a1f4c1890cfa19fc2ac83e88f8b32bc0458c98843b170410e86088f7f02440448e168f771bbc68f47b7802e37a23d8c42d04211b9e221845b0d5f089c37386ae8f5f022472247ad85ae3f923d5c3e715490ace15990f88f5336e44dc8dba8f4b156437947a3802632023d0c08916fd1e7e00b8c868f2f004c6494795811236023c9cdbb002233423c7c0911cd91e2e134874700911e260488e848f0f00446d8405780ae09ca3c1c77309151e0627189bb153d1dfe0088ce285570d4c2bf835b05e60aaa348c08901221a423bec4e51e791b1e36385cc85f30be40ad477b802233a23bcc2510fad1dde88381ba8edf3c5c0468e368ed31dbc04687688edf360c0458d968ed3025c6be4767812a022472f476587c6264a3b1c0891cd11d860498f1682c7024c0b143e181260f8238cc7191c9a022c74d475d8112388a3acc4e70dc91d4e0488e7c8e9b022471d4749811238f2134c1d104d11d060448c9e8e7f02246c5473581223a22399c0911d151cc62bd8573085e14341e2472d81220224648412d8bf204b2393c0911cfd1c4630787108e3f139c38a471b8122024c7504719811a025c70f47118d2a195231cc0930c711c1e66c87058022370a37bc0171ba91bbe81781a302ea24e40b946ed849a1f5a375c98700510cd619a86f88d8f1b1c807436b802e37e2162c6570c9e0b141b546e981263c62365cd11002237e2348c69101de1b2c879855f21bd1b9e36382410cad1b9616b90848dc7361436bc01119311b5604880951d491b461268eee8d9f063c2b64073812601ca366c01119cd1b2e879869100ca03ba362c4a30169167604a809320d1151e04985468a4b024c29245698ad2026c2ce46b98b1a128c33f46b38112326a354cd8d00223282348c2a709461a4487846a3881207d405a80db00dd03de07b82268d3b38240088d208d2700446654691830e04e4073468f860a09ca0efc1df20651a264ae8bac8cf3064c2b64675880e0fdc0254673893e101c1ce4629849218a2338c49f080b10141ce466f8a0e0f22159c8a10a0e0aca32cc6c714a1180e1fe88750ff517761e690d881770f8c05d454183262eb228cc1c921b11246248839a809b166c0264123812a048a039c0890a810136049851900e6013476e85250a8e025476f84e50e2a165c77245198bba14622f4c0951edd177604985930b2e01cc02685dd0c0619042f4460380e6182c0448541221e063c00c86028c73024474a45dd9eca18047b984e501121c542ee4627857e1a7a28cc073012a14622cfc0950b3d18060488e988bd301cc02680191ba201cc026801b0bd10e3e1c7808d012e38621c7ce950116391a081c38f020517a60408f16871f026404d8e9482073d8c04b8eb080e702541c780730206166c31e804d0c4e3ee416681c103ba164c78085e90cb23c0a2f4c9c90c010fb604a80911ce9040e04a85e880e701cc1c7859b0b2e0fb427286390e2a0f047ea83e307ce0e4c081828e8c730e3c1e08fd507c60f9c6db8f0d020707d408143ed8b360e3c31c80910a7e1c541f684e31cfd18e62cb859b0acf024473d40738b2601341c782210b36165c31b8efb0112093401580730c710fb612684650517163438a85671f7101ce0268ef7179e0e2c040828b1b5e3be42d0807307d919ae0488e728c5318a4112465d812a022471c465987ce40ca328c1c90241040e0e0806f059a040a303c5971b910fb62fc83ed13b9168635d860685170a2c2d0464d812a024475e464b82960534053407f80fe41c4076464981123962320c4e507820e443c8463d81120254715437981ea02641bc463980363b3a31bc0891c5118a651f856c8c4f025477a460d8112395a2ecc01900361762026c0950099048e0498ede809b166c091804d1f91180600c8db08bd3165c2cd8f048b3f02242cf4123812a013409185198032006c0498f190102374a091c519009a006400d859702450de604480911c35048e6fd80811e850136049804d06f2166c091801b01023b2a026c379009a0224300404d809a0de42cb85e90c1a09442328fc106f2006400d86028c1b) (ReplayFast.packedGroup 6 0xe742a889c708aa118416a413f854e061c33f85b10592190c262869e82330a844114045808a085a07ec13f219d03e609d903b01ef038c041c2bd01e5017e2cd8230805f13947e1402d8002017a012c6170cfd008e30f82ed047d00861768136803b0074011801b002e00842c58af715de2c0c46a83fd107e0f8c5828aa51615008e00e81e315f20086016801d03c6055c0aa80210046007c00a80130f6a2f9c0a88155003a024c070883f03c6162c2bb83610afe0d940d681b50b2a401c28680250466163a016c083003a078c07b83c3005a0074049802f000503de0088082805b020c016801d03c6004c5f34083805a2c0c041802f15de11fc00e402f82a2055400e809301c2038c41f815711aa019c1ca85a310ea224411981b9005e0df42c740839f4a0072016c019071600b4041802d071600740f1815702a20d4c00d8b4f17fa2354033858508060f8c0ee8bf51372300417682528107007404980fc80f706340ae402d803a024c443401d805a2bfc00e8015180900760168aff01ee00b403d802d003a2cbc2bb815702a215fc2c180670b0a20fc041800101220464285816c803b00b4604857702ae054c2bf815501f2024404a87a1174e3034285811b09ca1f0c409801d15fd03e6016815702a203e45a985830106161207cc02d01f22e9c155888481f303e42bb857f01ea0b3c28540f9805a30240a8815501f22e9c071848506b620fc3c88c0c86b70544016835b17c6055c2c1837a8b0b15dc0ab81510b12235403381f508150d6e016817906b50f0e0098b4e86f721f45a9435b81062232167c02d055720fc43e40f790ea21e203dcb5300222bfa019c869100e028c436402d81ee00b441f803300f60044581407b82ae05442c18b56806700b404a822106c205441a9815500f6038a017c15702a600cc44e87e9005e260207cc15102a6044207bc02d012a08841b0815106a6055407180e1093a0aa42c3888e80f7038424e82a880bf0dec22b405b859a2a32016c02d00b6088403d888b126603e4155405b80f600b4110805b0122013480882aa80b703dc03d802d02a2055402d80e1054e017c006836106b60d941a9900a80bf00b407b805b00f605440aa80e1054e006c02f87f681ef00b407b807b078624cc16743c3805a03dc03d8221055603e4167c01b17f103e60a88155054e0384026901080f703dc016838b0b0a15dc0a88155094a01ec073827b01fa0244044804d01f215fc2c284830aee08a4166802520360e2207cc02d02a2055c03482cf005a0e2c07e808901ee0f0c1e584cf01f10f0e016838b02aa05442c28577094a039c07e857f012209ec285907b00490b3e00c8b5e81f31114221848918b611945cb40f7805a0e2c07c809101fa03e4499802d111605440aa809101c6121407b416d8372009207cc221112900b611080f90122225401640fd8b0a15dc0a88155211d03e643b815102aa038407184850f1a42e401240f782a2054c4ac402d90ee054c0aa802d01120034062805f88b605440aa8a1d01c500b6110858506c2055c0a8835b0afe120c139802d1706017c07b808301f22bca07bc36102ae05441b28001109603dc57981b501f3160c441405f972608841ad836104e6055c1b2815516ee092c579805f000203dc5c581b703261f5400e882481ef0eac80b405f82aa2bcc5c9824b02a20384071816d02ba062c0c98b8b0756218a016c02d012221dc110805f1846020c2c38b1500222d9a02fc09100b705440aa85a501c500b6110835b06c209cc2bf8585090621dc2bb815700b62eac5df824d08ca1f7c016850b13220092016c15702a621d45a4871d0059016e43b815702a603dc124824d17b6308c02d811b0eaa2cf202dc24d04922f6c2bf8585090608840ab815300be1f0402d84e5186a21d43aa8b67167a01c458a405b82a6054442a81570f8215dc2bf88a90a1621d402d8b6680bf0d6c1b082730afe1614241857702ae05440a9836502aa028c3d98803001e222409a859b109621bc0bb80f91026142c1e18875101e017c5b340f982aa054c0a8880301fa0b3c21e81b910221d1400140f784420d6c1b082730afe1614241815702a6055407b8465162a03e4404801d0f7103e62bb815702a2054c2bf81550142046c40b8b3d01f21c74285883081ef05440a9887b01ee236a43bc1571616224c0a8858310ed22562cb903d055715dc15548939616004c5f64891800215dc0a881530afe0094087850a910f05440aa8886911f006400a8aee911b006c602488b80362fb2443c2a101c111fe0f1847e910b15dc0a881530afe044408782f10a11220e0088b4490fb0064602487980222d4a43bc01116bd11fe008801715f111ee23d847f009521ce10a81b490e31854813486f875606d2435c52f0905219e0d0818690c7164c2e0485f898a288242ec187041e062242dc21b010d09be19b8331069e0d3413c826f0c2a08fa19cc33901c92166614848290af0e341f748538b3605ca29bc5370db903fe27280fe81a30344001426183a606ea11cc61504c208e2259c30f134111f615c847c83f30ae428084b3200504a60fc89448187030c064853102511a8e351800290a3185411e41f39b3a37ac2748dfe83d307cc0f4484f8d7617c2426c84d1cfe39d42718e72909b406427484e71de917962f2855f21be0622425c00f1261)) (q (ReplayFast.packedGroup 6 0x433a356c1c915810aee0db81b1057606222acc24d0ab11a06215841080ff0a1c03f45b188323d7c3568eda8ab30924786438d8a860e32255c4330709106620c82490496394220cc6d11c4d0e36255838d083213ee3c1875a82171554199810b02890cd62ac8334832316c442f819089e3006c75242fd8aa213c41f8804a845b023400684750c420412111c4fb009507e60aa83d507b208b411183ca815f026c1508119093a02bc3108682804300840fc82fc8b730bac8768713037d11c630d858e867b13bc2388452854b43c487984a3054e03bc28280e90b720cf434085ed0e110a5e1528297009121d612c825d009111fe000847f073521c6218908c90df0f4486c486d873e2eb2434c5f90b99219e0fa81bd008a01aa420c5731081130614e885d09820122384d0f30946009438486808bc30fe41f8800d08f617840d683888d8306fc36085331319052e1d5814a90c70724508485f831a064c71d48579e0a093476f48558326161a429c0e701ca02440a247738ee61c82424c5710af243d237ec6fd208121061ff85ee907f006c65f45b1993e16c464945c9907e172466e483f831a063c68c417182e605c40058272906b0da476846b78d6e24b2418c00f06f504de04a8621053a04da06ac0d50709131e1ea804a840b43cc30c880306c602540a884c7040920b6239881e90570fc45a34137847610e409b4819927640ca21cc3050872217440c457f8b2615fa414c49508de012a413c08d001a166c12f8231047520961ec83d507f206b4248804a904711943bc437580a20dd40294819930e012216cc09505b119fe1d3804a8c8b10a421b80688613163433f8645047508e61fa83c68297164c1cd83990472164c23f402d8b2e11cc3098381005a0e1a0a4c69f20560c244d040ff8296052407f481787b60f22409c2630f7912ee2c6818702ea061425d817283ef07dc4a2454f8a9e143a34cc85f0d3120461f5903285230a44433480f8aaa203c28680fb00ca209a407c55521bd202630f87c2900f0a4c12b823690070004400c4990fff1164293c455073a271c2a8852712d6012a100c201125d0f0e18283c28ff71544213804a8fef073446180488fd3083c1af835104a511fe2ab847e84630cbc0bb8175057608c23efc11d168d1f5612690928f870bb43e0c23d0f7208fa39dca9915ea0eac2ab85e08223045c08883090e751ee615c81c1037e22dc014429b81260a6c172823684d3002c134817502ee085402447b5801620020dac2c703691ece4cb80748bc300341c28387084e11ea11ac3990736109c11a427180ce178403740d788aa031606b80c9018a261c18782708f43064c0ae478d85e227223c5c58d0a061e2c22c413f8b1a127409f83628f171634281847d08ad1d561ce89c702a51d2e22a84eb01a91d16066847d109102de11b80b7037d1c4e04b823d135a00a236cc61f20a207e415b4675883219d230ec3ab15ea2a64195855707e20d4c02583d9070113e617983310379138636c8315106910362cb86131f510cfe19f86f482c311bc38e8713109215ec2b7839509f20f7c7d4861d0c320f24270840d03ea15ec1ca856f09c210343a28161010e17c41a886f48e8b172c03347438026340227cc46f0b1a13e238ec383070200042c684568e271144229858d18490b262c98fd9132a0b2420fca5b153101f64c1841f00f9007600e88708e07275487c4307860e0ba6174804888ef184c23b89888ddf0ecc80b46eb8f321bd204fc09f105202844bb409f814a027c41646a581e6012c15e855701d11a7e4e0906a8cfb10bc02540458866011233ac54310ad152638183210bae1a942a4901c80fb109403e44c183120cf44c380e101d21304079825f01ad190e18283310091188e0078185030e212c42984bb866e12ea119c1cd046605ba03ac57d21f2141c17880748bc310b442d45cb828204ec03281c10d7e0bca2e4cf4703263b5228ac515031a064c78d41919c46064471645b1831e325219cc3390289168e27883c88b1738841248e9c8b1339641248f668b0f161c12482511ee5161e731824b1c95161600984bc841704ec087407d841601f2139c35906be09ca2bfc08f001a11d408245778aa20e72263c5510a4e11ac1ad804b01822afa041c0e301d2131c04145618276038a2adc845093a046408580cc868315542ad80cc840315841a0820904021be2285c2eb047d0b8617085ca898b17e42f044bd87623304666824d19250ec61d88cef04a2325a1d8c24b0492328a11cc42707620e12061c3570582030a082c10508a905462c682050936054200ec01d0471041600e81048977007437541e9803a07a223fc01d0e2511ee00e847a84270074109447d803a12ea223c01d088d07e600e81f888f3007440c43c3803a11f21d7c01d0cf90df600e878a86f700743774365803a0eba1b0c01d0e850d6e00e867485b3007416c4277803a09da1a9c01d08f10b5600e895482270074089422b803a08aa0ebc01d03ad0b3e00e8908855700744d74235803a08d2129c01d0c4508ce00e874a846300742e4422d803a12f2111c01d1055078e00e8840835b0074116416d803a1fea0abc01d0445055600e87fe80530074014410d803a043206ac01d01a9030600e80c082a7007482340b7803a02da058c01d0161012e00e804a809300740244151803a) (ReplayFast.packedGroup 6 0x3b3c04a8ef5063e1f5477f8efd0142128c15f40638066166c026863d0a7e1f34031839304ee26f431b40638b3600cc31e85470b2e14f402687cd0a7e164c2a28063137a1d7431b860302da0f8c0ef828e85f320340ef8eca855f00446d5422f87520d0a0ffc58d049a119451382af12c1075676c8181802633420b1c27b108d0216126853680c7000429b85f90e7a18ac316845b0b4e12dc43440338066018c02680850f5d040e1ff804a810b00cc03185970b26166c026809d010a040c0b18251012600ac04a8f5908ca112c78a8365010216847ae8dcf0bf2206438a89e10b6a1f620b1c03300c6165c026814d81263d7a081c03300c6164c02680931eb50216026806300660532039c4650fad00ce048809500e6024c019827700c6164c7b58f65137a3a62039c093011200cc13b836500c601cc04285971e323c5c74085bb1e3d02160c7809300c6165c887801319dd01ce7248e15137a391a019c093020600cc0c78073221e058c0818033031e1a24042416380c6058a042c2f9206501ce2cb806300e600cc04280171bb2180c4de8f6680e7018c2cb860b020600cc0c78063221e01ca019c03300c61f9c042803300c6024c4de8f17024f180c085cdbd0022334a081c03300c6164c08180931e35040e08186030b26018c04986f6820702140318593012618044de8f64810b024c04240a187521242042c063081e018c2c985690066164c26d80630b2e0254374859f0bd2063c2fc85970b26166c04e8251005606c449b4033812602240194053858e24aa019c081014200cc1cd8449073100ce050809500021f7c040815703ca040c07a80850d2207ac2cd8597045e164c26d8063073e0dbc1d4837300a6062c0c081b702720d5c09385d3100e27540df81d502160f8427280331c8d07567b580331c91042e26d81ff071e07540858fe301cd07560ea86b50dba07644f689e70bae276a0ffc587175a00cc72641d58b1a1af429c83350ea9049e1ab80f500c6165c2c68001009e01441ba81b9062e049c361856f10a6121406e84451ba63db43318f6281bb03747b884e91ec5037627284e71ed1014e1b7809500021f7c040815703ca02140f58187052a012406e81d500a5037604a8103030e03741ce83e302ae07742cb859300c607fa1f0cf6b09ca3d92050c09500021f7c040815703ca040c07a808503ba165c2c9806302da0f8c050836f07920dd40ffc1ff1ee6392c2c38f6b0b6e35820ffc1ff20660e3e7ba8e4d1eda16dc6b141ff8762064c4368f7504a23932050c16d07f220cc1cd4033806607246b185f9039202841288d648207055c0ee859309b6018c2a585fb0c920e3c1f0825102ae07742cd8597045e0204031864d1b2e40cc1f183eb03fe05b4081464d8b36165c117809904a2018c3d081ff19d10e3e2fd815703ba0204031838e8c9317ec0ab81dd0102018c324838f8ed21c6481983e307d605b41c746498bf6166c2cb822f02ae07742a5859309b6094404d80970f4207fc65945fb80c6164c300454b8b26018c2cb86490a9617ea324cec7012e3dd22a5c0630b2e40cc1f18399073e2eb40c98cb9012e33ba29bc22504f614d60c4818703ba062c344903280c7213c031451f8b1a128c33886b90d8a1a0c0cc86f110a5018e42480631f5a147c2c98537013a1d3228fc51f0b26004c3a0451f8b26147c00980951a1d147e0318961090a147c0318593009a1c542dd856d0bce133c0c685351eee205c6b445358b260e6c1b783c91a09147e031824b0442165c2c9859b009a1f9428f864d013a11940158961090a0e6c1b981b1126a02440c68cb480c7018c2cb8593133e152a031c849031e018c2b6853480c7018c2cb80950026344a2d1c3e303bd018e0c78597009a022442c818f0b460e6c1cf8bad0ada165c03189bd0c9116162c282248b47022421d82210b2e01340008763050e29dc2b68e6b1ca21f7c2508493009608944de858907b2168a324c2770c911d8e0448597009a1d8c42cc56d1ca11d8e2cb84a30ada1d8a20ac58d082a110a427c1791093022429bc537109111261ca84490aae1c2a419c84f089114de1b282210b2e164c2cd804d0c520dc412584190b0e399404083a50a6e055c0ee85972066399229bc59707c60fac0b68e58889300041c18399073625ac2248859064a076218bc3170a6d02864f0887f014220ca26dc4db12820e620ffc46512c218d4242839b06de0dcc0ff484f89260f6402545358b2e14d2424c597133e38fc12585931c761e8464a48478b4a072a40ec16d07c640cc0ee815690331394331480d88ca1cf6220848507360e741cf83e310322eb22ddc4e50e29022e06480c701161cf210ec21d0b75201e1af835703b613e40df44eb89d6012a401c24b0f411fde21c823e8a93207407442fb85f615222e4c1590b91027e0e887f68067027c019423386be08ca07cc09101f103f62b980fc8c3b164c30e437d80160df219ec08b06790a9634882a48ff72124368478b812e4152206c47308191cee2c9873a8f07024c403455b8126156a285c0970a15158604885608e27079442747118012203235bc551108d0c2e18586b68e13186440146d18a521fea327c0990f15054604a81508233024c08c437d843e0df22c8c6950c1e164432783110e2112ae000814a80d3000403780690da212ac86546d18c8a))) (q (q (ReplayFast.packedGroup 6 0x32e211ac0131965047e0098cac82330c5c0c287130575039607087e301c903ae2d1846701d60a9c08c40eb8b463ae407584670c46062c0d18eb3023e3adc84c839f034b08d4099411f88ce03ac31181190546067c13581d10fe9046623380eb0c46068c2da8eb281d703ac74a8e7308ce06941d18eb681d7119c1ab8119034a186c075811f0126095c12d84c0834b01e41ab41199ce60d5c14b8eb708ce141408c818b05623a5208cc50501de03ac08c81a5057d0a5e233835719621684095c6950c1e164c54c8487075a04ac24f81a5052e0d4c2c843578b463ae473985af1d6e0d5c75985bb04f610640c98cb08b77119c2dac53509da3ad21abce730b5e32c42d0859308ce3adc1d5873b1c32443c0c583568b5f168c2cb8eb91ce6119c65885af1d66064c0ad81c3207a19dc75d8eb50bf22eb4370839f12b6177a2d7c467029600246a2848703160ad2243caf5030a17ac4ca4297852e012424381888583186c14f82c086af306420f85c086830b3408c429b875643c2134c35708e1098e12f829b04d1022e007848101162222068c08d001a204c131848101a2032209fc619027e163a0e5c18d0ad90336066814f015e0a8442281cb0681168e75180151961168600a8ea2891b126424a848d0b2e11cc16284f70095119e2338e848a4f184c04a852708d1167e04d862109361ffa2bbc00f0295119e0098cb086bb119c4dc423186ba08c409845698b320d822b3c6191001159624489048abb00646c945599b2600446544439887208ea2a5c01918fd086610c85f08a8f15743794545802a32ea297c4e309d23a5a292c01b1d250ce619c80e289bf004c67944db95ea11861f18a9486830d0487344478cf6189c34143f58936025407b43f381e60af4230437599b2343c0c78cc681d3128c074431186b207f2081c3f30205035623780d508ea0fd41888375085a0f1a1fac46b08de111c06640d58a06193c06680d513450f861c1838908520f820a9c42902a5018e1fa8062898704cc444883109860ed2091c1231f6110be24d800d08ea023c1c4858d08a9088e21782228907188404d87fe88c302547f944538ade15c424140c1878e03041e4442f88d60ea426f84610701088e415852509420fe426d40f781ee03a204cc0990a5e10bc1b683a90446114a213c619084e0154228803306da11fa29fc3f108ea023c2948551206114be294852f08a5010610d84330082021a29ec62101361f02188c46b0941051e0a386db06221fd229ccdf91bfe1b846fe452b91861baa1f8c475011e114a1e2c7f50e5e1a3a1cac3c5092a123426383f1072a20a4250871c878b2d1c24a848d098e0f12292c82b078b12841e2452183be3ec2162c5970c260b14299852b0819147e2bd8581090613de1d38381084e2d1a275c3ab0b260872080c82b097e012c2ab849f15ea2522065c1010195137e0008033070d00b61d5802c898f0f6426342fd878e0bf41e444db82c2012a1add0cd1735029657a832b06b5028e22d809d0482029405186550cae00d450b880483ff0bb411f823d166a09ec0ff44d7879a017225bc5531081128627b84ea867f17bc19f86f50be60d4484843b190aa0ec2248c4df02b9115e0088cbe88930e641ce84a10cf9076e19b832f06a20d340ed81ba833f067c0d08048875f067c0d08599075e09ac0244419a13240544824415870e21ac1c240dd81ba1c6c74b84e30c71103e4a78031080614a45cd85648817024c40443ed8b5e1c921f0c0330b1a0fb420583e10e96115a1f6c0330b1a1bea1f0c3250986012a0f3c1e703e200a432181be871f157437a42df83ca0b7c02443738dc213121b7c4a10aed0d5e150819886ab004c63841ff8dbe07fa1a1c01b1ad90666019870f03321ae219dc017003634c219ac48520750c7e2449056862f0d5419d839c862b1bfc380862e85f300cc2c684d70b710b063fb823a857f0b04321428f862a2752145c63b07ea048a0ffc6870ccd077e01982d482c7005441f412380663fa4388863b064a130c031c4010095013600d8e708067166c2c98033009a048c0318ef70c0636cc0088cc880c7018c2c985970066048c2e3859b01263b8412680951e02119404e802b02c6148402684db146626dc31a85c506e62782091c04d0066166c0ef852502460a2c0ff82be8517058c019859b01263b8a0ffc093009a05b41f186030066166c0ef812300c6165c77282f91b55077e02680630066165c2cd822103be07fc04a8f0510ae02141128ed11f720a1c1668f07038202ec87941ff82c600cc2cd80951e05077e026816300c600cc2cb859b03fe15641268567137a3bec301816d1b6e0f8c81981df03ba055c76b41ff80c600cc2cd81ff009a058c01985970b363c342b389bd0a6e3bec76b860302da168c6db41ff844e0b342328a3703fe18d420a86c91e250136031809d0066165c2cd804d0f8e3bbc04a80931dd63b6c18f846508320a2c7794163809a0a3c2cd8033012a3bac3e380630b2e3bbc0498edb09923bcc0b183651d99058e3ea8a2702c63bc2147c2770066166c147852502460afe4de87dc851f018c01985970b360d9414782bf0ace0fb43c784650faa1dd4513875302c61c9a15fc2bf06ca018c01985970b26166c04a8f051da2289c13d82870a3e3c1a15fc9bd051f0d9413b80630066165c2cd866b1df6) (ReplayFast.packedGroup 6 0xd4070827b0cd211047604023804600840268169035e365c0088cac835f0134010816912960a7404981e501ca0a5c0c3416993a607b428b835106b208544a582f30375008e0268021004601c40b4804d18320a7404981898312061c0f582df016d01c6040804c804703ac54c814b15ea155c00483650f4a008c7508e9f195a350474d86e101be0b040ec84111b2e00b44b4842d00e214bc3fc40df93a62aec1fb885b01be160a011cac9046d0086026802101d60a6415d90110412185c85f8033004605a439b844d07460d5a0b4c1691d25008614c82bb009a008439b8081035d008639b8021046a3a4c74f8e9d1d2e0c8474c856504f6006455d8d968643069c0b4402188760204010832100323a4a14cc04d01ae0a621abc0331b463b1c1f5829f0fd625f46a343219b3a00846cb4299809a1cdc15d808105320c5e1848011074632e2184c3a31b450b2e0088cb28533013411a81510e6e020416082bb1d3e3a5c6568d9701d60a64044897d10c63502160c2c915322bd4215855706ca104215dc04d01021562077c69507d103a604982c081af03bc153869121e603a42af90e4818b022400680d708ea163454480c5079a292c1f842b18b66385a016c02d09190a7e2c5837085330a6414f82b104a22202158ce151006324214fce990b0e0dc214cce9d19723b0c33c8e2081af0254006857f08ea035a14bc053036d09a627183c107222a7a11bc093046d04660f7811909d9096e1f58a9484a742141668776846f3064195829d1296217407281eb01e60b7c024825b046d04fe09f804c80470a7c01142358126187c14e8439127906be1d18a408333092c1ae41698032365a0a9c55d1ce1034e0f780d30252094a086c0151979033e12583eb06b901ee00c8da480ab1f846cc404d81d6033c026805500f6043403c8e8d1d123a442718ba10cb61b240a98e83058a2a3402e8a95082e0f3c1f286ab06421bf4346845d0c5d054e1658e90823f0e7c1e686c6821b22947488e8d09c61c5470984e300ba110c1e6845b150901ee0268055019e3a1c03d810d02a501ee30c90be80ab013473680cf00aa404439b80331d1a0aec30b87c280ab013474480b9019d0136184805502d2013414c807b031e1494158831680f739dc7618e99049601ea026c04d023e033c0758013059632f208fc0cf023e066414c818f202200cc15a80131f6231a20ccc30906ad047e06781690612047c0d79010823f033c184805502d2066414b818f023e08d465b88031d8d08d643690f0833339dc7618e990496089413d8199202105a603c80ce80ab033c18481ff2175013602a804d09e1054e30c8363093a0254237846b08b209a4287404d819e043402a8309009a0d8c23a801302d10436067847306c5015611a8309019e186424c8709091a043402a8033045e0e6c1ce844702a611bc81b845080ab123424c861900aa1154235826921cd04360678309091a126430c822f0736271c1ce8447021a109c0b0815284d3154c22341ff83fe09a2184c0cf053642ea0ffc09303fd0b2e1658a948543186c15084a321e20d9c23842998bb239c20ffc4a305420c2423841af894643c40cc81af05320fb2066c49d0199033e07580cf07063a1c0ff8e910efa3a3c1bf841888cf003412bcfb7071107fe0678cab019e3a3c39b8e8d04ae3a2473681ff10063a021c1c0cf04ae39b41c190c5091a3a346558e890326200c8878e81029e384a1c1ce8f1d1239b40a88e831956064c1d090990e6e3a3212bc0cf1956033c74780eb07063a1c12b8e9109b610662448e8284af095c2c9903d1d1a0eac39d839b0b4a384a1c1c0cf04ae0eac7df4257802a3a0a03fc4b900fd033e06784c0829f12540a740cf84ae0a5c1c180cf0b2203ac20c859701d6004c65a8cbd195a063c27184430ada116c64884d71511106620c83ab0366004c6568c910492424a067c29708ce03ac12b8383087603ec067801302d2033c006808d197a138c0d88cb9196a1a1c0c7815d12ca090434c40cf819e10621a4c05d14ba1dd2067c6150b2e06c40688013196a32f4648818f02ba1dd4120845b0146024c3de80cf21b60d22233c38304ae03ac20c83ab0026127c65e4383852e149c1c185af08ce004c247801b16a1123e1438cac88cf153c225c42f093614fc8254383852e095c2338527046a167c0a78a4d031e006c70b910f1d5505a665a8cb9089632420a7c09b0c42003423a84d3029e123c24b850f0af605a41da8382892b026c310842f08ea134c0b4814f092a143a293c23504ae0a5c23382a3812a0a8a233c4670a4e42ea2d7cebf06363a5a293c5270e76153e0098cad19721f546484467a176119c29382c9046a17dc2c9822d002632e464886c90bce173463483cd1f4d149e11a802d8756164c239802d15ea1adc1c042c587ce2a52151c473103620b4162854e84af130429382970e6e102c12b82a28b47116c51b45a19d2600546564257831e095c158811e8a4f130414b8593207a149c2c8c25700260c6c65645278b26401a0ffc61f200e00cc0ff448d891a149a260c0131975106620c8489209d127e1cd8485153d12262448a9e890f004c63d4467802632f220cc01b1d5d0d5e0098cb485770aec740431780363aaa15dc24b0f4232aa03dc07b19690a8e74c831b1d850a5e0098ca882a3054459842578026)) (q (ReplayFast.packedGroup 6 0x1e942a3839c8623062c4364223837a06fc198831109f108161028f92813302641ca8223087f0e6c1ce83f9035910160088cc487e7055c3b2816c86730924146422f849a3b5a0ecce23049638fa0a2c3610066000a04cc3390131038e0ba887302ed026604a849b138e3efc8258145045e02640ec855f08961a940714339893610140a2d04b1f7e025424d822f01320ce422583f3028a03ca082c105078b09042d143699006372218bc59b07890afe0ac8316818303041c240d580120352034c03300d1030e16380c2855b02441b4408b81161d5a0a3c533028d08ce1ac8232819b156c066420f841e0afa017c159005d01fe156807e88731a0457a442f859213ac5d8835f0d350fd628585b9066e43b2058d0092101026624d822f013210bc1fa855f016110d622b8da882c31dfc6e640b1816213bc0b04369894643c42b084cb1fce03e210bc02f06d100fe3518409134a07d42f9806b037a10d401f821687db0fdc5a3438f80263312074c089005e1e5c0178013012633041908ccf0faa111c666402f805e0fb41c7801b002603a40a88cf8871f006c1c781511fa6004c21c8c98871f10e41c783ed00263f9c64e438f87da10e40c7838f06421d9c7de82cd087e070221cc6cf071f006c21c40bf817e0e3a21cc3ed0b3a10e2235cfb118e1119e322835a887310e44048151212d10e61f6880920d10fb609483ed01720fb421c845d89ca1146019800100991136272804d809a110a223c033207910e61f6802f025210e4223818f0ada004c35944478c1a092419090931f1d10e609483ed085b004c0498ce687db0fb41c0842d1fce3ec4009818f056a319a216c02f07da3f9c0098427933e327a1f6c8091f620fc40a9802f10120fb2210c2f120551066519802087e3004c63743ed802633aa084c9bd004100be00d8109005e12ac1f8809d07d90fc601784ab0f9d053604980951eb104265c2802f003612ac0a687af2092004c0e1850119c902e60488020805f3f9c084802f0172029400d83ed933e0ca21f4c01b20b10f960098d02817304245c2830103861b6405c8013209233ba05fd06b017e1a7a1e7c01b0fd90e867d8838f8d3e14c40a440a59f620eac09d80a509ea044434f853105750d6e09d835a821304241c7880900262e146748d1304960d8a1c7c12900420e3c5c2801b00263f9c2728791090a2a6467e871519310e3e00d838e8723004c685438f82522e143f68a990e7612140098d0912c2326a1c1c0131a110d9e0098c9a8653004c64c42fd8036425a0ccc01319cd02e60098c96805f006c05c8129005e008418081c306ce005c0cc40b982520ca400b802f00420bf405c83ab0b2643e4808903d059217ac1cc40b98172379a17ec2870026255c17e436386c608921c0c2490ada05f41124367831e056a1b1c17d02b90d768088cf0865304f4094802f0db20082190c033202100be0178321002e00cc1948199031e088481e808906af0e940ae43298026024c6404321803600bc00b80130956320a18dc3eb077900be00d8013002e00bc0a88c828577164c1c0402f9f62034c094801700260aec0178c64862f05e40c6837486130eac4db42fd970a323216fc0170577004c64242b184a216da151c01b05110a7e09d8110820303bc5c28100852f35f43678d9e852700cc23f428f898e06b41944075812201d209ec0170f45045e00b848680eb141c17890f90602045c147813d00e906be2018867129d03be07781ae84af36b413b8db484770f3401d4129803608ec3018129051108ee09482378026078600b8c7c828b0d3c0a24123801218ec08e81228197116c21e80ca8253006c094419980263222094c12901de06640d7c4c705f90666094813f8926259a080c5810af209dc2758101153104a60f0840b0332425c09f81288333078420581af006606620d7c1e1081640f485181af04963e6409441e18172102c5c29097002633fc18d8cfc835f35740a98f5a8333004c7f38c9919f21b3c6724153831e0ad209fc18f002615b45038c988253004c67c4119802631d2077c3f909fa0f2a074c0131a1d038630180d3802e0c72067c0171bc501ee00b8de080ab07d40de404d88b6095a01ac293047500b60e185dc8047064c15a4021809a008c2d4804d004600b410482bb00f600d401080eb00aa033c0708da118f603161d0854080f7013406b8022806b04fc011402d809a008c01082a70b522aec01682bb062e183c077402d809a008c07480d70b41008e01a802d00420134075802302d201c403d4023806a00b40118021009a03ac062811902d218a407080d3061103860088cbd1966096c65b40d38b2e369c6ce8d7d09c6120423340cf996a00446cf40c5809a00840168035023203ac0b4884d1b26198c73c4035809a03ac0108023005a00d404082a302a6088406283a3053d01c60f781290a2e1aec389838f131d00d60168021009a05a4117844b20960fd40f085e4805b008402680eb005a01c401a8c1901a601ee02a80191b4e36841628d9c806b01c4016803500f63ab201ac04d1832034c0268021004600d4038802d01d618a407080cf0032369c6d18da108420662067ceaf1d523aac0678d9881c3184c2bf82b0806b01c40a9802d8b2601340108a9909561cec0a58af5090a00242ab836501be10442f282c109ee0eb4016845b0d0a) (q (ReplayFast.packedGroup 6 0xfdc15e8c6a87ef026400883f7057a34aa1fbc09903da274c1f6885b08c201aa05fccd1017e00446dd428f82c6330c21780f5051e1f1c7d8428f9986004405f8dac82cf059c1478438867b078465f428f87c205b41fc882b051e0f24279813f0095059e0b3883502ce10e41cb8cc5067a0e5e1fe870d063a133c1d48fe3072d059e21c83ed02ce07b41fb81848873058c219ccc317d2058c6618081085f004c76643df800600cc1c3899907be19cc33f44198a5a14221f0c4051b5d0abe1578cc0861f2bd4415861d05360cac217410f9b5a004466140bd9982026e0098eca807b3e9404d862105d60adc09d89ad2056043c05e84ef09660c3c155803c87af0bac15b89ad09990e862748f9684730f5c11c427183da09c20b1c16305750e6e2b885570abe03da0b1c08102c50b867d282eb136604ec876810f05c2011c4c2878305550de630a87c0865f0cbc4ea43638c2a0fd21a8c0e90f1d0d1e1a386c0869b03640c14345998a0cf60098ece866f15c407943358af215c4284432f869a0d640fe86be861b0f2c18688370ae2155407b431d878e0f2c27f84c6826311f422c40bd826202f408742f788661b4419142db88ca1bb215dc015200104961878124853f0a8c54840d587b6002406a83e10c7502be04d8621093a02bc22c4285804e09fc34882a70e1d09fe02982a7089e1412013c099152e009a101c017191d009e01380a70132004c01787811a4d009e0538013076e0264053827f050a008400b8203050e05e4110803f070221843968ca11f620cdc013428585ae3ef213fc02f1a3e1b3c4de8ca710c232f2101c02f0f02323a053c0a704fe080c04c8af5050a0f8c54a8f54850b029c1db827f19c2080c25580990e760c240108011014a372a101c203014e09fc7a5819301320edc401856d1ea639042cb8481001a2a241e69061083109fe13f80a70406004404c80810f02383a13fc0a704060e8c00880810e6e3832101c0a7076e338404c89bd0c5200844308ca4814f0a1457a83e30406029c04c827f152a026439d8af507c6052c00484ab07560edc1848011078200846e684cf02760e8408882ba850b09fc10180a701320a140088249076e12342b682250042064c13d84871b8a0cd454f428584fe080c04c8781076e0b04721427f8c5209fc1018099063a02043c08d908407267c101824b053e026213fc011014d080e10180990e6e0c7471f42038c520e8c05380810e6e080c0088d8e84070c7404c40a785b6026419782490ada192c112822702be062c13d827f050a080c17b818715f6338c81a907f0eea0a347ff8a2308c6117c0768651014d0cbe04c831d0f02329a16dc0990d420cbc124856d0c960dc4112815f044e2bec13f828504060bdc81a8751137a0b6a197c099063a32541d1873719450c761db82c190c2042214fc3b7137a00843ed830081bf40ac09d836f06f102fe1a289d28133020c0308cc70026020c0308ed10106018466380810f0d01860308083013200fc05f831c8133018404c801302f2020c1a88d111532121414d832f1a2902fe00b806181060cf41cd809901060d8c57a83e301be3d046e1806101063d141f6814b00122bd41f18a990e7612ac1d583b72102008414f82bb08f202fa14fc7fb053d01862c98083170a40447a182c90bee3eec16680610bc5037e04c814b00122a6457a83b7034e037c16089d307da0fde42d813b0b050b0654c8af50aae1cec2c983ab0106362438584390822092415d879b0a3e191c34a863f066214e44fc89d90b8a27ca06fc3b7034e0f8c041802101be42046ff41a78b26069c8088b8505810e6e01f83650e090de6284852d021d0d8e008833c857f00fc00980830f3d026604c801301060afc2b68fd319390266041809919b20de404180991e7e020c7a08cd9032619e44018e391e8621b40d9409986ca020419e8011076e020c6fb8df90cf2200c6c48dfb001a165c240903d07120f3404c83631fcd0de601f8704867b020c66c80831fa60cf2138c27103090d8e314837886a333640178d16868b07b409d8270867b18a464e41f388ca07ca19bc48509110cbe1438026857b0f4402e4205855607020f9c24d146d05460f5894481330c6c0f983be810f0fac84040838b3e126c04c8fd702a2021c04180ea82a3126c04c8561073a0e6c4e3840709960cf40254083812a25d404382bd033202542b38087010605441978efd1f22144c102432f9f7a004c16b8d0c857b021c15e84751e2d0af6041808702a211d479e8ecf0a263ce2043c59f08aa05e41db8151012a021c15e8003001e00841a284de857b11540bc8363010f026404a8567093604ec835856120760af41548351066e0cbc0378067007a0fdc0434363812a25d422a83b7012a159c24d881b089611a400984bd06c6333a234c2870b09115624d8483012a25d423f408382a2025424d80990c2611a423b845506de439c09d808288ff0edc04c80950ace126c23a8fb110362a647e98489004211fc66985151e3e3b2c8878e3288ff126c54c815108fe123614684868913158481d82bd03b60aa2243ced91e9a1e84671433d867a03e223fc49b012a206c04781d888eb020404c4473800e269a238cd5521b2355a047c08f1fcd08be0e181dd0bf2131432c85ce83b30764124822e88df0fb42178af4872b3cdc3708f3c8663) (ReplayFast.packedGroup 6 0x18a46f88d870b2e1204430802105ae139c35790850c1e37ca063c277018e0c3c13b85211a6a072464589bf1c0103be54c90bf0cda13aa063c277061e20ac290815702da07740f581e507c60fe407783f302d2028403c882504fe012c1e4832509e614b44038049096a031c1d2837082d340cc70240efa066381a074c07501d203bc54c8af50aae12142c9808306ca02e420888a509ee0eb4013845b0d0a11040b48f890cca3e2a077c0e900ea00440778365050a341a077c2851a1a341429a862904f6326c53b828e81d309dc187801104ee03a42cb80ef02da17844cf8ca081df165c0ab816d03ba0f8c2f09033084d03a613b80e907463482074c3a3103a346a053c2a5014d02e6041873b0b262a6457a851f102901d603a87d101d200cc07784ab00ea40f405c821d1b5502e6074807501de02e404181810ef503a603a80e90fa102ee05d8dd481d301d415780e90e6e07ec6ea80bb043b375464081931ba2020c6e989bd0042057443083a4817709dc0ab816d0176375a0fdc1fb01063ec4074821c83f704fc0748737030200844308301038607ea0c0c9bd0d9901d611f8075046a0d940c0423586ca08d46da8089010908d61b2808301de04dc1768c1b10c2008431b8819072501d611f8095047e01d414982351bbe37744cf8d8508ba0a3e4308020846b0d944ce8249046a004414787c480eb000401980c107b60f34149836500ea2e1414c80111a62378c28c8de0853333ec638851919f101d6000803301820f6c14980750746379203ac07505b23f4c2d886d700220a64638429380664044013903d01de0a8404480332022009c0778011133e326a077c82b02da03bc1d48292847f08fc0878083061a0d1409b83511afe0b046d7435181060c341a28137068a306c4308021137a10121a2c2771fce0cf60428e2e861b1cdc04e808505da36d41fd8db685db0d9404e80850d250a7e13b830e847f08fc14f813f827e03ba151c0111a350a7e11f8fd301d20a7c1518d87190a19e46f6429f853e0a8e0748284853f1cdc008829e85430e8c6f8429f8746342214cccfd19ee16dc657428f99ee206467d423f9fa6267c371423784920ee211ac01119e906160428eec80830614020421d99d2357c0118f6a83ff021477c41819dda060404241fb82b60ec40af41f1810a3c0a0f0c0151a0507560428f10817b3f5c06d80bc834f00cc0008348830b07ec38b840301b201ba0c0c09d0f9905a67c680991ee101060208002826f0fdc76f40fd8aa203f2092c45b202600ea088c0151a0d03de00a8d0c81bf005468b4041880607ec020894e80d7160434b83b30439010603580410309035e28685730802433a04dc56f0af2129407b408582c6026c04180851d9a026c052c0830545021604d85d5026e021204dc0a5106a1754042840b014a17540428ac91b623c2404d8ef507d602dc8408e7481371754042809b159202dc08840a58baa021405280d7005208da06bc0d70baa021405282350869035e2ea8085014a00a630f82ed0051029605281790baa037c06b40a58baa021404985d5024a029406f809b076e00842ea8085086a26dc4a5829d030e04e4072411182da0fe4088412581be0f8406f80a501360214049830d07f210d4088c09302ae0a7407290df00a6152206fc0df014a026c3018021109a03ec042818101263ec405f81108053024c0144111810a0cc40098c9318d6333c08d8fe50dc21c5416688b3199a049442840df810a026c3018ac91db23b3c0498fb1089500a60e081bf047a08fc0f882b900510296042811102f2037c1758097136602940e040df810a0bac04b809b0c06037a0b3c36f08310446042809b022210d476c8097072e3ec42258ece8223021405bc2eb012e0a744a5818703d602da05fc2a103fd02f61fe852100d1029610681fd116e09bc3c5409b853e058c0428ac9021d02160b18085010610ca042c0a5055e02941478439017a026404d80a5017e1cdc04280111926332425e8ccd08ca18cc5138441146e1a1413d8485004a333a042cd7f1b6602146db40bd814a10e404d80bd0e6e03a40888cc9097a14da088c0e9002236bc40e8db281d304040d340d782ce078205fc3b70b262a6457a855708222e1428f40bd868a04a421a40a5810202f404d843901ae0edc0528021010202fc4de80d6814b0c040e180f5010202fc052811100263324074886f1f6231aa088ced310de35241a88fb0814b0edc18484ab014a0a6206bc0810c060d1205fc3f702523b42032c0650221026e0b1809b0106330c21781630136020c661808117d1026e04d82af013610e405f8169109a1e4c147802101ae0044372833c81af008437280d71b7105a605f843901361e4c0ea8168889f0c3c0c841d5851e055c0b681dd07c626e460f84c903aa004419ec0d7199d07566db80791b7105a605f8559013710e405f81d5067a3b7c3018edd1982136c0b4809a867b10e4301833d07ef026477a433d817e10e43018021109a075419e816907ed112e15e8d48867b0b5c184833d099238a21fbc78106890cf61848efb210a229477e41d58102075205fc0bf055e3304040809a851f0cf40b3c011089d02fe0b3828f017e002407a8fb100661c9c1a48098817f02fc0ea844b07ee31aa227c0131b51112e05f81d507ee004c6a443f7857a026205fc099017e))))) (q (q (q (ReplayFast.packedGroup 6 0x166c03f8003089a004c396407f9fa601f40418039051d01f601c82a080ef07f413982328073051401c807d04ee251c7e980770b2a01fa03bc077007201f413b81f902aa078c1e681c31fae04e41518e0280ef01f403b8fd3007209dc2ca894700ff05c406480aa80ef02a403e80390b36003c0fc815503c60f641e681c3131a3f5c070807708ca09347e0812100fe045a090c27720d605fa03bc24d08ca09dc03b90110242436451382871ae904863ea8d7881c300e403e81f91fae0a9a055c59501060abc16440a9807201f404180e080fb006c851803903c605541ec898d003602a42ca807d08ca0484055824d1f820594808807f0faa3ab20b2c465015609347e08771030102a605482e08273436434e40a980fa04e412a801b049a119401c815503c60f340e18fc1015205940cdcea921b23a9a0b2c0390152078c0aa83d9131a070c1e6807f05b63e1486c8f82815311941268fc10b3602a40b2818185b63aba0b2c7d5047d02a6054816505b60a620bfc24d08ca098c86c8264827304841a14119803635a486c8d6a80ef046486c8076824301f411e812100361f546b741218b3609342329011003609b203ec07d05ce3fb2032c5030cbe019485b41198fae35da076c3cd02a902ae4a39096805b055401681e280fb0b0403e40a98cde15f428382f121f217b41a3407f8a0e1eca03ec03903c605540e183cd0b36251c00d8f59054a40443ea8f7e80ef20bc6bd405788e61ca402b4039828a00e41c1801b007201dc16083e500261194126871512c2289c319853b050e09f4256851109161dcc0764077928e066401cc2c10072166c00780131a2611348358cb8807300e4160801b00ee01f4232824d0e2a25841e88a270c66134426c83bd050e004c0be8701095a192c28884fb071a01fc2ff85aa80fb0f4451383bd050e004c1f18cf721e6345203bc2c10072166c0078119089a01da01cc121002e004c4a382c119d211943ba859b001e3f4c0bc871512c20f4422684d109b20ef4054831502720a0c0cd80ab0482093c3fa884b0386062c01c85d1084a01f42ed85fd050205fa055c65b062a02a4007859b0c6618d4055868b0cc21b4c076872120ce288c395874f0ebe091416e841b0072070c0e281810e5e0d2c18c82a913fa27fc1b689fa83370f4451b82410fea212c0e1818b10de00e484c867508461db209cc00f0b36129c25684af082a18cc120884b0272066c41e886b10710a0e1ae8cf28243251c1f8407788ca1dd41268715144e3ee42688283015a18d4181807702410b9e04182e18036428a160c00f20dd0aee2c68360855f003c035c06b07561052153c947027909564a382fc847b251c11e40358126095401a41d7800e075a152cf81105e3df204bc2eb012e0452150cfd301ad0a760a4857901f10a1600782848533006c3db4169802e004c63c40d780360ca2018c1690062253c2078529101e035a149c4e701d50a3e0098c9c850b024c00e427f88a625bc1c4426d8c6a1b246b842658fae3b12131c7d71d91095e27386e6847f4044756422ba0d632420dbd06b195d05be05e800282d3100c4a7803102d20d6a097c13b134a102423340c997622ef41e3400b8016099406440c38016097c061847303a616342ca812f02dd030e115826300160994061817482830aac024814100cd01be15581b680cf01bc3d88066836f07040db81bc847b006c6ae40fd81fa1422065c1c701961e420ebc1d702e508161838204846b28cc87e81c6845b166c2c741e58c3e07920f4c1e90be9053e1168593029d06a604181fa82e307340d48170843307a410c81bc843b15c4200831c83cf079c0de40f188ba0082030c06120d1032607880c88143006c3a1404b8ce602841f6804a841741ac65641fb802e0bfa0f2c25f011a07920dac017036907ae86c8e0883cb209c11e41b58026323a045c7570f6a022c10a81b4836f07341738048831300241ef418780a60dd20c2c0830a3d0606007831682db02441054137810604da0b4c58105ed055e04882e081ab020c06a4145800e0512072c1630309010e1458042804f0564013406182b20182045c26d011502060298ed080eb056403a40538102014a05dc7450a7a133c02d40b7816e014c19640b7802e014c22b40718c261c8a029c071016e01c4049829d1296061c42e80e500a602ec0db413187960f1c25b83d5067d02ee14e8c19031101c603a82bb00e101d605d807100ea0054640410f802a323205dcfd300ea01c4314801518f101d600c807180e2043c03882af06ca02ec03a8781013101d605d807100ea0f84098801104ae05b41f1815703ba1ea481982a51b6504c6665816d07c6055c0ee9033137233241528cce817701d43c9807180e202ec3e8412b87a2299205dc07101763f4c3148d8481d30af463840c78c2604c440f40bb80e2004405cc99f014f3f4c64c4071814e01c403a80b91bb6374404187811ba502e614f80ba814f03a405c80a700e2031a05cc0b9014e01c4008827719da0fcc1528cf0817302e4074c08300e21dea05cc071014e02e4063c0c700220d9467640c784b61b3205cc01104ee33ac40e8cec814f01d4038801119e501c603a80e9018e02e403880b902f2029c1dd4071818e0a146f784ed054e01c205cc1690baa02e409580270e7618a46c3416981060a146f58df50746) (ReplayFast.packedGroup 6 0xb0c07388530402046203ec21f00fa07b42c181a10699066e0e48d4e825300e40944199810a3b520c4c2cf05c60ba208fc24b023d05960418206828f004c3018202827f004c09f83ab09560e647d883e30fd631da09fc13f00261874686413f875643c41d581470106059409f8f951a2e063488741659fa6164c0c2816503030b24275860906be107a0b2c3ab134a09dc16f83ab134a051c013813d075609dc1648039073226dc2f590ed0041051e01c809b134a02da09fcfd31cc1049e7e98ca6823f26444e4405f8372017c10787f4823315bc27e8ff881fb005466d40f183ea158c20740ab8f32009a02dc05b0f8101d66e390d91b8901ce1e48943078d012e078804b041201d2025c02b024e3c5c0558d4d1e3a03c40398cd301063c640ac81c9002236f4437804b1e36136c79140ab805603c40398cd30012052c0558f1f1e361e8400882511b7a38cc33983ed08f60622055c07901e101ce860802b81e203140158cdd015638f40398f510c2e1cdc85f8f4f10063d1a039c24901063d0407e88a500e63d3a07ec5c90ad902ae015800d013a1d24001402b81e203140ac802b023e3f4c05586170e6e42fc07e811900974044190804b00060ddc1cc89b700420bc487c84f50ff903f60b28cd68157056408f80ab01fa22942c98185153212c457a40fd827e00446c086791b8902ae14d83ed02b2051c0c081890156116c0ec80fd0f421f5c7a64181830219e40c982b51a71060671d82371aa9059679a86791c6d051e1f68159023e335c64a8ce305b60af407e80ab18d904660a38cd719b631fc40c81191021051e0088164827f335c63f825b19c500ae07880c50106056441580791fa600ac077813f028d03be41580ee828f13840ac81d90c0a03f40a381810f423d3416d8e3a8303336c28d8ce282cb0da46e2411f8106026479940fd82b207647a487a119bd031607e80f102ca185c06290bf0c2e3ca44cf8e35023e3cb47dd82cd038208bc0df411f8b2e1e14240811f036505fe4cf817e82cb03c4062899f1c6a2674120824b1e5a183c0b240c581e2031407888a5133a005452f40c5933a092c03c8a5f018a3d220b2c5970f0a120441d86568233153401040f182b2014c08c81651e2e3c74790818101063c6466981991e4600446de80f1170a0cac23740f19e2e056478d8515137e0ad40e18d4d060203c47d8419981063c642718159153e121454c8f1b0a2a0dcc0ee8252830305640298119218105a62ba8f24823305940ac80530232009c66b816902ff3f4c71b417b802237020b4c2490cf215b40af82271e6a062c0e182cd075626540dd839908564382036c09100d904660ac805302d23cbc0ac8053023105a60b2815900a605a44cf81739fa638d20b8d01f1b7d05a67e9816882d700542a5416982d2267c71e416982b205a47f084cf02d6267c71b416b80320b143d58015004231fc2108ce282d305a471b8f330492057c04a81c91f6235420b4c14707ce05645e683c1079a133c20681d9133905960ac8053024f052485e81271e2905260ac805302923f4c2908159133e34e422782b4814b337c30180a4829305640298fd3133a09240984147933e38e209dcc9519c60ce4655413989ce1eb2098ce35002a3252090c01119bd046600a8ce0822f081c081c2f51b7d03f68458f2a81c33cc4069c01519c5033e66c80110c06370a054ccdf014b00446e4409b80723f4c0ea407f80720a2203dc4e3052501b609d809b01fa0522022c0a5007300e42b48fd3008a01fc036806f8c0605a2036cfd3008a035a031c2d704ad01160228013002e01fc031860302aa078c2bb83cd03864364644406384ee322c007816e808b01fc01c80e10fe60114036803900fe018c0aa814703c6070c1e6801b0076066c037807a808b01fc0aa81e303860f3401c80e100c60464022833a80c7078c0e8815507b20f5400780a92046027c03140a982aa051c0f181d107b20f542cc813107fe040c1a9852b1172194c133821880f7033c86c807a80db01140fd406383d20ffc0548102808b078c0e881cd001e408c024815507b20f5415581c1008a0ccc036840100c602a61a986ee80df078c0e8815507aa08740378353098e099c45c865280ff02a47e9836700fe02a40078083007216647e980130456113464e40a9801e00e43f9811701a60a1c05480131a1a41ac53b80ea822f02a41c880e1822e00e2069c947033202a603f8577015102ae33980aa815302a401c8fd302f20382054c01300fe020c0548d0f001e41ac4de8cb4815301fc0548039022e034c01c859902420f4415e8a330fe61dc465e4121801e11348358c6881a7020c01c862518ea2c345848d1507a20a1c11483bf01a6089416684cf007e090c123902b1a2232cc43788690256135416881c52165045e2cc8798815300e47e98179015203863d3804f800e16640e9847302f609ac816821b009d02ae1a98188815301fc0418013128e31bc67483d1077e1394007820a80ff0f3c03f801b0072004c0078599089a06da03fc2c107d101de03b81cd0fd205ca03bc07700fb0744102407783ce05da01cc9471fa605e403e807f04ee00e400381d302d606f43018076807301f403f827700723f4c0fc815503c60f3443881c31fae02ac35490d91a7a327c5058d8a80af001c02b407f9fa600e41b38039001e)) (q (ReplayFast.packedGroup 6 0x339c080c09f00a5001e0a8800681eb0694188862280a3014c019800107b61c4426180510e6210a408389a281e700e401040638c1e018a064c08301323c62059c3c30f710126024809f8b360d8403e404983c6166c10f809f019201240d185bd11d6241c16740498b3605540f182c1013e06dc0fc843f00b2003c0718571076a02cc0d98a31059e087c0e88049066603cc45b80e6816706dc0aa81f9087e166c02c800f0582027c0718571076a04d420a874706fa0b3c45b83330166039a071c84308260f2a068cdf70022343a040c08101063b32066c039042d032e1918399086e0d6a006d06b001a3252061c0391fa609e205fc053001502ae055801c815b020c07040ab9a9e38d47d18ecc815300742cd83d106c2354a052c4310c0901461ee8051086e04ca046c82105f2084c2df408b839e044a03ad0f903ea012a027c641003900d605490d5006a00fc0418f4300963b5c7ef8e3f009e007403a8e8d09ca05146ac8fe5059a06fc0e18fa080eb00d401f804b0ee23b5a01ac04f006a3a3436c82eb21a63cb40418121000a40ac0b3816c806b337c03a8cdf006a013c00e89bd1e8501d60418034809f029486a4035802a3cb2012c0bb1e290076046802501163b3c00e80ab19ad009679a801d004a3ce401a8cd71d9e00444df80050386015402540259e6a007478b80251d9e200c66b40259e6a003c0128fd11c6d009600e8f17049a07cc38a8a2708ca25843198635044e3cec13d84850d0a1a9c0128f3c803b013c767808b0039013e0b48fd31c6e01d479a80ad04a23ce40278d510046335a056c0cb00eb3f4c71b8a99090a202c4b08f38806b25d43b08cd700ea3ccc4ba85970f1200d439b80631e79022e00780be809f002400180ad1e2e013c0bf8ece809f030c0458091009d030e00480bf829605a2056cfb104421d82055c17b009500d621d803501d60aec6a8857502f63c947ef8e370ba602ac79c80ad017e185c78b84c91e7902b671b8d51087602ac79c846501d6046c061861f1e2e093405640c39e7603ec3be8331072a22ca055c0eb0c2a184478b8f3d0efa1eb201ac0f50f1225d200ec2211e6a166c00e8f33006a030c71b401d8126003c00e8f390b36188406680aa806b024c007801d1e7205146a8859b08ca034438f8f3d0c3e00d43e580e281a341ac07540c3813a3c5c3b780c281973cd43d08cd6815708c40828f3a811b3ccc03ac08302d1002e0258a90800b00146e081d51b8601d46e6800b057a34b2005c00903aa370c03a8dcd0016165c00283491b8101d639b800b8016043c6c081d51b86119403a8dc5000a370408181d9011a372c51b87150eea09042728dcd05de3652046c1d51b86119403a80051b82040c05f81d880eb00146e0819502050016002800d1b02003c05b80751b9a07546e1808d1b7a208c39c810e811b00140068d81001e01ae4cf80b6800b040c055810f00ea37340ea8dc3000a3604232806b0b361de405b406b80ea3734055810f0d9207546e180051b02119413b8dc7011a372c0358dc50bf221a43eb85cf04a209d405b40ab811a01e46e5408d811a07546e180751b9a032c22d80d11b7e0c7c05540d18b2e0e241ec8387133206b41fc8448819707546e180751b9a25b4055d06b1b29023632d8197021d01d60468155079a040c04681e3038609dc0808074811b02dc2058dbd18fe05c40a4400b8206001600280d10196043a002cdbd0e7600146e0800b021e181c04580ab016d00166de873b000a31fc8798dc50bc2166c0e28606800b1cec6e28dcb011a043c0458c7f016e064c00282b51a59032e39d80bf1b8a372c046c00d03aa370c32d86870206065c6e08c7f001636f404681dd0b5a0e7c0f280b70f4209040f38dcd05de10746ca82cd0195079e0ea849f1b8507960ea8dc3026607941e6805d1b9907760c58193016e097c42541978206372c31282771b8e065c6e2868718fe07741cf85f90b4d07762fc90d10316064c05b8135078a212a0cbc82b032d00160ea8dc30a4200146e089bd1b29065e13b8180832b164c1d581d51b86002c6de839907c62a548038dcc8017002c14d80270aee02da005c2211b8a07640058c7f100602dc0ea8dc3045a43cc30b83e3152a3732005c1d51b8611946c0800d08b6371463f8b4d1b96009c34380b70f2a166c444813500160f341cf80e3077e0ef484c85a7048210f40cb81950c62089c17d910a83b337146de81d51b8607646e5802703e602dc6c087951751076663f8dc503aa370c3ba88031b9a02dc30b822c821f3234087805300263722087c00f021e41ac6d1410f8b36003c0ec810f089a37ea0ecc1d71be1043e041810f1bc9075e0eb800f007237241bd8e03007237240f1815506ca070c1e681ea83af014c16941d58106040a0e2c803016d070601c802f016d01066bd80411a6d06ee05b81af033105ee00a8f25007e05ea0d2c1a500a50476009811c83730b0c1638174836f16042b984c702a905c613b811d802a05c204fc05303de19dc1e9811d0382230c04f829105e5001e003859914620ebc0eb419d807200bc01480b6823b014c33b81ef038223ac2b5819c805708840154073823a01ca089c1bd022606fa08cc21f031101f610f800f03c605541ea8003042201f408c8307059d0466007859b202207e41a781a1146212ec42582b30572) (ReplayFast.packedGroup 6 0xaa024c27701dd010611080c48077058401bc1c1036900ce00089a8805b016405b402b8002000a00fc02b1d22007c00e80ad1e8a034c1848f3080570384671801f003a001c6ad83d100220ef400283e30195007e069829f1e61001e7d88001800200ac00380951f5e0004015809507d1000601580010296025400f8039012600b47b58099002e3e1c05e8df6805b00ac049801f007200b401b8033026d00de0158095003e09dc05e836a806700ac0038089012a024c2488061006e3d8a016c01f011200e4042818f0baa00ac000814b012a001c0668091012600cc2fc8bad073e0e141e690d9038606c4248802d01f602944b180dd013200de1248e54805b00ac04a8007003e03340488093017a088a00fc02b000e025400f801d017a1c1a00fc001029602540158007012633640488e87019219740088005076e3cfc0198145007e02a46a98f41025a046c00f80368057010401d8007012600ac016801d017a042a016c09300560104003809108ba3a02015c041000e00ec01581df003a1174048802b0076077c0838020805700ac02080010076052c0038091005a017c02b8d3f0e6a32ac026873300920142026c041000e00741e8800101220254019804d10de0c6c3be81c3000a1cbc03b4057800e00b4020805680bf010401d8007011202dc0cc8049816a102406d8068805b01040038089005600ec13b8199005a070c0f1402d805a01040038089005600ec13b81990002052c031804900be1d32031c0ed08e101260208007011200ac01d82770332012471e805f84760552024c0ed21b100b60208007011200ac01d8277033200040a58733005a1cd2015c0410076024c0158277009500ae0208007009200aa028c0110009012601d8041000e00740138089012200cc3629011000a004409d4041809200e401d8041000204a40b780b7028e077c0a580890122005c02883390e7e054c694405180720a5c05b404980760104000816f03be052c0498017007202dc6ea81531a5d010601c803b01220424216803901120124020838e8093024422e80f2808702dc01f81fe80830e041b3403b80a2001c01d801d08ba012201dc0510126010c025803b000e0254020404380920144003804300af117400e40438076058c028803b000e05ac028803b012a03c40198361000207e40f18155036e07440e6908d028206e402b80e70286131c45c804302aa0f340f181c3000e017c86c908a80bf001c07e405780660004059907280a3006c01d40498076006c003809121890106078816a8077001c048809300763a0c3df8e930072267c738403b800e022401d8041007238d40f181550386074c0284043876606ac2e14041812a00ec0038089012600cc0008049008238d402580f1008603040cd80518476353a020c095011200ec02480170081012605b80f101c90106049803b025200cc00080410f5e373c7b0828b09ce35740e481250885010601d8089008204a44cf8e52808300ec04482d7133e36141458d3b039208a40be815a8077001c044803b08ba3ba400e87d91c9e00bc124828d1ef500ee0038039046a0072003c05300020dec044809101260d9404f805f000e188c03180570076010407a805100920044000837b00661eec0438d0480a3362c7038dd5027234ca020c05f00ae024c0298365011202440208d8d1c16375c09c8d3480830d94024801108ba341a01dc09500a600041bd80d101ea1b2a003c03b012a017c04f80071f02053467b8a7704f6004455d8dde800f00ec02f809f00a60224019800100820144273844d08861f64727846505ae3de47f280071acd010602f8d01006600042268f7b002201042918de880bf000404a805306ca0224019901106c2044c08c807d069e0684518829504fe1be425d818300be2cd204fc03b00a600041bd8091012600cc04f86d50f7e3a9c74980d91d5607cc16d8ead20221f2206cc09100a6000404f803b0daa28c400381191a861f2415e805101d5027e1b2805300020dec048862300c6027c6d080f51b3d027e048809500a600041bd83650c46068408c809f009203ac0d382ca813f3b2407a8ec480af014c04480930066001c02b406380a600cc0f68abb03ee03640cf827108e60c14130403b8716027c031803b00a3014c00080910092078c0aa81c3079a01041678523146220bc0eb4041812a014c0db81e303a201440aa821f0fe207e41b280890122024c019800105e60ccc1a788b712be039c19b80e28077025404f838b00c60144029800106f6022404883650092078c0aa81c3079a037c01d80151a3d00ee86c8e670076010206fcec521b23b22031c09f012a040403180f708ba037a031c09502060784081806306ca0442031c0890202040c00a80930066339c64d87590992342c0318d08820704041d08121020213a42284101812203ac0488095013e04340008033002a0d24659409f8112014c1908103020a027c080801500020dec6858c9b1a0a07cc6848a310231027e082809500a6005404f8d02822700cc000817702ea08540d08188820b04140898121802a02541b28d1082270254029810507ce005408387eb18e9041e0198360820b0c84048810508ba1512082c1030002014c1bd8091088e117400a872d196a07cc65c4103812a00040488093006600540818cad089a33a2081c0150126))) (q (q (ReplayFast.packedGroup 6 0x13600a800300723f4c0f880050c2a26cc0e190490016344a024c003006a0afc024404b802600540c3910f1a25012600a802b0012000c7e9803903e20674024800b18ea061c15a4049802a00ac004800300723f4c0f8813f0162340c3568d72808f4124689400f84ee003a022c2df0f0200da020c003007205e43c581db13660c9c876403d800600e404c8030806b003400c403180360062012c01501f20cd414e40198006006484b8003004a004c05c4019800e0064001819d0e8600c4001801301d20f3a00cc00700063f4c00785d5003100c600a800b19ed00a601c8cc1005e33ca011c01501e2003a00cc0150252004c0fd803119f50056001801b002900460fa80110045005604180150016029a00ac019133e000c00a83b7007200a43108fd300e2004c01a83d7004100d60418003003200bc00a8d010256016a014c0030106425a012c07f0005008e0fa87d30be50056001801b002900760e1808c803301140014015810600540058cf4802b00547e9800e802b06bc0d48002801f000c01c800f0c0602dc0078603000e000c00c801d002a185444d84dd00260ad46324015801e20ac0018005021e004c887818f191201240c0400f801e00348548002801f00140068019000600e407280230052005400181290e86003c001812306a9003e0128003002633dc67e84e7001e3f9200ac005001a006400180290e8a14f426782cd015e005401a90851fca35ba01ac1290141005600a80188053008c0068029209e000a014c157003100960018823221e063405d8cf6804707ec001401f80ae07f200ec0170005006600e8019027a000a00ec019000a000c01c806a8033003400180050072006430180e48033180c4cf800b19c9005606a83db0c76002409180728023172c033400f859a185402c400d8036000a005c013000500160018039067a00bc0028013001601bc64e8ca70f02326a005c0d70005001600180130036020c64c40038056003c0298025003200140268015001a002c011801d003e3b2c0088002803f008c00e802500320014026801500160e2c00f878d000709a40014015809a002c012802300520072006c00b0046003414280150042013c0124015802a00341428615004a0e2c17582b70066097454882ab0f3a2082006c00d0017002c7d58024802b0054002400d801a01345348024801b05640128023003a0034014c6410041003600686d9002a01d4002401580320092008c6d9004a0e2c3c68010801b009400a8003006a008c00e84e3004a008c00e800d0c8232aa006c715001900960268023003a00a401e8021137a009201ec02b009a00f4001830105e201042678051008e0c4c381404180460074012837f005100f6011801d004a1e04014c00b00460074014800707a2354a014c023003a013401280c9001600f40148706807b002c3838003009a002c0038023003a0094064803b14ca3a1a01dc2eb019640ac0b68407083100960058023004a3f4c71a8597007a0104741807906c63c544cf8ecd06c200ea020c00b1e4e008c00e823500463f4c00380aa807b1cdc012403b99aa01b408e4025804600740038d4f07a2002c7938035004a11940b94025804600740058f27004a0174001402580163c9c011801d14663a0c003830105e200948108050804b0c4c02687028017020c0058025124a353a012c04d004a1884011801d0016020c1e8803b1c6a292c269403b801610ec04080710bce00d2012c08300163c54038803508760594002802b001e020408f801e801700540b5804d001627241668023197e01c401a8025192a3eec669862107ea102c0a7402580e200d465f800b00aa070c824400b80460074026908b0016009401083a1000600a40b54025803200f4002400b810601340054023804a0514012803b00460b64001804100be0184002823900961d14310853d099e1284166830b05ca2a3401a846d1f8a12fc329887504b2022a030c03b02ca008a02fc03b0046020c0314041808200ec0dd40258076008c0418025218a00ec01182d90006017c01a80410106197c1e6882f038606f4030811680bf009401d80230106017c28190c4804b00ec011802500e200d2012c0410076008c16c8003010604c42648065002a0092032c03b00460b6400180bb19a5018e0d781168083023c011c02300760102000c00107350186000806480bf0004063405b800211aa02cc0010f81015e000826e80a3000408a40419f56033c7934023804600ee000897500a5008e01d80011fce00044048003009a008c020805700a2384c27380590b1a165c02d803480b30b5469c829f03220ad202bc27705f226cc876860305aa0cba028c0011012000c026802310461ce401a4041800e010471a8d4f00022024001804d0046014474184e71fca0ac41668379006901464d983630386412401a40418002001c4048003022e005464a8c6d02ae431418f84e719c20d047f2403b809a10ec011804b04ee03c408b4023887602dc0788fd30331007e0208a908023056405f4003815a000c0268ed88007038400380031fa6390a001c09d002205840018f4508861104267877d090a0a72008c1591e8a119401a859719c60044002801f007e3d340d8804b0326185405187a08007034c7988ce3007600040038d5b00060ff40078af51db2008c7a6404d801e) (ReplayFast.packedGroup 4 0x33a2004c003003e000c00e8033000200e40108037000600040178017001600a46408a9f005612140048024806f002c67340338002000c01c80b7010a39bc0118ee31dba1e344e481f51dce0b342718a9514061ac200ec003007200cc00e80b7010a03cc00d8013000e00640978cca8067000c00fc00f0061007600182870036004c00c800f004e262c64d4001802a00d4001819d1fa6003c00e8033000215ec2b983a70a12001c1f6801f012e12cc020401f807200844db82de800300d400e803300063f4c007819d000200ac004801f027e2a6424280150006067401d807b0889007e00a8035003a00cc000802b0012000c7e9800f033a00ec01b801f000600e47e9800f021100de019801d006a000c7e9800f033a00e4021809b010a0af46a5401f801634140a98c728003001c00180371fa6003c00f804700020112023c00f003e000c2088045807200841ce848520ad007e001803902f201044d990ed041a007a019c035003a00fc7e98003001e011200ec03500063f4c00780390092008400e803f0e7202dc00a89b30386002c0238c9c803b0054026850b056e09041758033000600e47e981f1000a0be4025825d009e0eac0ae818b003a057a027c0150072004c0c3815c8097005401c8fd303e205e40c280c306b218243f789950095)) (q (ReplayFast.packedGroup 3 0x67e9800b001e002400084e705ae3eec7f08011051a21942c480791cb5004600486410015003e0078003000204f2007c0030012002c0008fd30046006c0098019137a339a005c0150002000c83480031fa6007c01e801507ca000a004c003006200440078009001601e40018fd3002e000400184dd06ad004614d8008801f000c7e9800f007200241568020801700240018039016e3f4c01180f300160ab400c400b800600e40b140099fa6000400180090016004c678400b801600d2003c001000e0042005c009000600e400580b7010a00fc787400b801e002400180271cb6072c68540098012007400a80010016) (q (ReplayFast.packedGroup 2 0x12a4006801907de00fc3b58bd70eb50016001803900023f4c0028043079d00160018039000202dc30184388003000c7e9801f000200640028009137a002a002c00f001200440018fd3005e005c19c8005000e361a008c003005e003c0098381024d000600580090c8200040018fd3005e003c68681cb1cb9) (ReplayFast.packedGroup 1 0x18039000200b405b800b00123f4c042800509ca28cc1e080ff0f22071c20b851d0a86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32110 : (runProg 6 (evenMask 217) (s32110,get4 s32110 0) p32110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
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
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h54 h57 h68 h69 h75 h85 h98 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s32110 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4903,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1209 32),Z5658,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2018,Z6446,Z2018,Z2018⟩,⟨(R u54 Z2853 54),Z7159,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z382,Z5126,Z382,Z382⟩,⟨Z1369,Z5811,Z1369,Z1369⟩,⟨(R u98 Z2182 98),(R Z6737 u68 68),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R Z3050 u115 115),Z7412,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5267,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1534 32),(R Z5988 u68 68),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2338,(R Z6855 u68 68),Z2338,Z2338⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7546,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z967,Z5464,Z967,Z967⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6192,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u112 Z2481 112),Z7040,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3764,Z7781,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z4934,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1254,Z5706,Z1254,Z1254⟩,⟨(R u48 Z2047 48),Z6588,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2939 113),Z7199,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z472,Z5160,Z472,Z472⟩,⟨(R u75 Z1402 75),Z5833,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u75 Z2233 75),(R Z6760 u68 68),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3105,Z7443,Z3105,Z3105⟩⟩,⟨⟨Z695,Z5307,Z695,Z695⟩,⟨(R u32 Z1576 32),Z6034,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),(R Z6878 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3432,Z7586,Z3432,Z3432⟩⟩,⟨⟨Z1017,Z5508,Z1017,Z1017⟩,⟨Z1828,Z6297,Z1828,Z1828⟩,⟨Z2646,Z7078,Z2646,Z2646⟩,Z3878⟩⟩,⟨⟨⟨Z286,Z5056,Z286,Z286⟩,⟨Z1307,Z5741,Z1307,Z1307⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6640,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2985,Z7225,Z2985,Z2985⟩⟩,⟨⟨Z505,Z5211,Z505,Z505⟩,⟨(R u96 Z1450 96),Z5857,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),(R Z6795 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3155 u117 117),Z7472,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u75 Z767 75),Z5369,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1608 96),Z6096,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),Z6935,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3514,Z7614,Z3514,Z3514⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5577,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6340,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2678 u115 115),Z7099,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z4761⟩⟩,⟨⟨⟨Z310,Z5072,Z310,Z310⟩,⟨Z1342,Z5772,Z1342,Z1342⟩,⟨Z2142,Z6710,Z2142,Z2142⟩,⟨Z3009,Z7277,Z3009,Z3009⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z5244,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u85 Z1500 85),Z5887,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2311,(R Z6816 u68 68),Z2311,Z2311⟩,⟨Z3222,Z7516,Z3222,Z3222⟩⟩,⟨⟨Z920,Z5407,Z920,Z920⟩,⟨(R u96 Z1653 96),Z6144,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),Z6986,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3620,Z7704,Z3620,Z3620⟩⟩,⟨⟨(R Z1172 u21 21),Z5634,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R Z1974 u118 118),Z6400,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7139,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4836⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4908,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u32 Z1219 32),Z5681,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2022,Z6502,Z2022,Z2022⟩,⟨(R Z2890 u118 118),Z7167,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z5137,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1378,Z5815,Z1378,Z1378⟩,⟨Z2203,(R Z6742 u68 68),Z2203,Z2203⟩,⟨Z3055,Z7417,Z3055,Z3055⟩⟩,⟨⟨Z654,Z5283,Z654,Z654⟩,⟨(R u96 Z1548 96),(R Z6001 u68 68),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2342,(R Z6860 u68 68),Z2342,Z2342⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7551,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5480,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6208,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u112 Z2485 112),Z7046,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3832,Z7799,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z160,Z4953,Z160,Z160⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5714,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2061 112),Z6596,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,Z7207,Z2959,Z2959⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5173,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1408,Z5843,Z1408,Z1408⟩,⟨(R u48 Z2243 48),(R Z6779 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3121,Z7457,Z3121,Z3121⟩⟩,⟨⟨Z721,Z5312,Z721,Z721⟩,⟨(R u32 Z1580 32),Z6046,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),Z6884,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3437,Z7599,Z3437,Z3437⟩⟩,⟨⟨Z1028,Z5531,Z1028,Z1028⟩,⟨(R u98 Z1846 98),Z6308,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7082,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3882⟩⟩,⟨⟨⟨Z291,Z5060,Z291,Z291⟩,⟨Z1315,Z5745,Z1315,Z1315⟩,⟨Z2113,Z6660,Z2113,Z2113⟩,⟨Z2989,Z7241,Z2989,Z2989⟩⟩,⟨⟨Z509,Z5227,Z509,Z509⟩,⟨(R u96 Z1457 96),Z5861,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),(R Z6800 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u54 Z3163 54),Z7485,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5374,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1636 32),Z6110,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2409 48),Z6946,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3566,Z7620,Z3566,Z3566⟩⟩,⟨⟨(R u54 Z1114 54),Z5586,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6348,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u54 Z2750 54),Z7104,(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z4773⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5089,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1350,Z5787,Z1350,Z1350⟩,⟨(R Z2162 u34 34),(R Z6716 u68 68),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7290,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z5254,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u85 Z1507 85),Z5951,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2315,(R Z6832 u68 68),Z2315,Z2315⟩,⟨Z3234,Z7531,Z3234,Z3234⟩⟩,⟨⟨Z925,Z5411,Z925,Z925⟩,⟨(R u96 Z1657 96),Z6160,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2466 48),Z7003,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3672,Z7711,Z3672,Z3672⟩⟩,⟨⟨(R u85 Z1178 85),Z5644,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1990,Z6416,Z1990,Z1990⟩,⟨Z2822,Z7144,Z2822,Z2822⟩,Z4859⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4915,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u96 Z1235 96),Z5694,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2027,Z6512,Z2027,Z2027⟩,⟨(R u113 Z2924 113),Z7188,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z5142,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨Z1388,Z5825,Z1388,Z1388⟩,⟨Z2223,(R Z6749 u68 68),Z2223,Z2223⟩,⟨Z3077,Z7422,Z3077,Z3077⟩⟩,⟨⟨(R Z666 u69 69),Z5290,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1558 96),(R Z6008 u68 68),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2346,(R Z6865 u68 68),Z2346,Z2346⟩,⟨Z3335,Z7563,Z3335,Z3335⟩⟩,⟨⟨Z999,Z5499,Z999,Z999⟩,⟨(R u3 Z1783 3),Z6220,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u113 Z2550 113),Z7052,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3861,Z7815,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z262,Z4986,Z262,Z262⟩,⟨Z1292,Z5724,Z1292,Z1292⟩,⟨(R u112 Z2070 112),Z6608,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7212,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z488,Z5185,Z488,Z488⟩,⟨(R u32 Z1426 32),Z5849,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),(R Z6785 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7461,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z739,Z5323,Z739,Z739⟩,⟨(R u96 Z1600 96),Z6060,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),Z6892,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3454,Z7604,Z3454,Z3454⟩⟩,⟨⟨(R Z1038 u68 68),Z5543,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u98 Z1856 98),Z6320,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2669,Z7088,Z2669,Z2669⟩,Z3886⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5064,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1327,Z5749,Z1327,Z1327⟩,⟨(R Z2130 u97 97),Z6672,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2994,Z7262,Z2994,Z2994⟩⟩,⟨⟨(R u75 Z541 75),Z5233,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨Z1478,Z5866,Z1478,Z1478⟩,⟨Z2300,(R Z6805 u68 68),Z2300,Z2300⟩,⟨(R u54 Z3175 54),Z7494,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5387,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1645 96),Z6120,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z6963,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3591,Z7629,Z3591,Z3591⟩⟩,⟨⟨(R u85 Z1126 85),Z5610,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u54 Z1934 54),Z6372,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z7120,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z4781⟩⟩,⟨⟨⟨Z354,Z5103,Z354,Z354⟩,⟨Z1355,Z5799,Z1355,Z1355⟩,⟨Z2169,(R Z6722 u68 68),Z2169,Z2169⟩,⟨Z3032,Z7402,Z3032,Z3032⟩⟩,⟨⟨(R u75 Z594 75),Z5259,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u85 Z1512 85),(R Z5960 u68 68),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2329,(R Z6837 u68 68),Z2329,Z2329⟩,⟨Z3255,Z7537,Z3255,Z3255⟩⟩,⟨⟨(R Z931 u81 81),Z5415,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u98 Z1751 98),Z6168,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u112 Z2473 112),Z7008,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3708,Z7717,Z3708,Z3708⟩⟩,⟨⟨(R u85 Z1188 85),Z5648,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2004,Z6426,Z2004,Z2004⟩,⟨(R (R Z2835 u115 115) u117 117),Z7149,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z4875⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4926,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1242 96),Z5701,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),Z6572,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2933 113),Z7194,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z450 65),Z5146,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u75 Z1396 75),Z5829,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2229,(R Z6755 u68 68),Z2229,Z2229⟩,⟨Z3099,Z7438,Z3099,Z3099⟩⟩,⟨⟨Z671,Z5303,Z671,Z671⟩,⟨Z1572,(R Z6024 u68 68),Z1572,Z1572⟩,⟨(R u48 Z2351 48),(R Z6870 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3394,Z7581,Z3394,Z3394⟩⟩,⟨⟨Z1010,Z5504,Z1010,Z1010⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6228,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2557 113),Z7073,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3873⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5026,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R Z1302 u81 81),Z5731,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2076 112),Z6624,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2979,Z7220,Z2979,Z2979⟩⟩,⟨⟨Z500,Z5191,Z500,Z500⟩,⟨(R u96 Z1440 96),Z5853,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),(R Z6790 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3147,Z7466,Z3147,Z3147⟩⟩,⟨⟨(R Z749 u11 11),Z5358,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1604 96),Z6080,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2399,Z6904,Z2399,Z2399⟩,⟨Z3462,Z7609,Z3462,Z3462⟩⟩,⟨⟨(R u85 Z1070 85),Z5562,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1873,Z6328,Z1873,Z1873⟩,⟨Z2674,Z7093,Z2674,Z2674⟩,Z4755⟩⟩,⟨⟨⟨Z300,Z5068,Z300,Z300⟩,⟨Z1337,Z5759,Z1337,Z1337⟩,⟨(R Z2135 u97 97),Z6700,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2998,Z7269,Z2998,Z2998⟩⟩,⟨⟨(R u75 Z550 75),Z5239,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R Z1488 u21 21),Z5870,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2306,(R Z6811 u68 68),Z2306,Z2306⟩,⟨(R Z3206 u118 118),Z7500,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z883,Z5392,Z883,Z883⟩,⟨(R u96 Z1649 96),Z6136,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),Z6968,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3616,Z7698,Z3616,Z3616⟩⟩,⟨⟨Z1138,Z5624,Z1138,Z1138⟩,⟨(R u98 Z1955 98),Z6388,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2796,Z7125,Z2796,Z2796⟩,Z4804⟩⟩,⟨⟨⟨Z375,Z5116,Z375,Z375⟩,⟨Z1359,Z5807,Z1359,Z1359⟩,⟨(R u98 Z2176 98),(R Z6731 u68 68),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3044,Z7407,Z3044,Z3044⟩⟩,⟨⟨Z622,Z5263,Z622,Z622⟩,⟨(R u32 Z1522 32),(R Z5978 u68 68),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2333,(R Z6850 u68 68),Z2333,Z2333⟩,⟨Z3262,Z7542,Z3262,Z3262⟩⟩,⟨⟨Z936,Z5440,Z936,Z936⟩,⟨(R u98 Z1755 98),Z6180,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u112 Z2477 112),Z7032,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3760,Z7773,Z3760,Z3760⟩⟩,⟨⟨Z1192,Z5652,Z1192,Z1192⟩,⟨Z2014,Z6438,Z2014,Z2014⟩,⟨(R u54 Z2841 54),Z7154,(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z4897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z4904,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u32 Z1212 32),Z5661,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2019,Z6448,Z2019,Z2019⟩,⟨Z2865,Z7160,Z2865,Z2865⟩⟩,⟨⟨Z403,Z5127,Z403,Z403⟩,⟨Z1371,Z5812,Z1371,Z1371⟩,⟨Z2185,(R Z6739 u68 68),Z2185,Z2185⟩,⟨(R Z3051 u115 115),Z7414,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5272,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1535 32),(R Z5994 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2339,(R Z6856 u68 68),Z2339,Z2339⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7548,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5476,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6198,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u112 Z2482 112),Z7042,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3829,Z7786,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z4935,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1255,Z5707,Z1255,Z1255⟩,⟨(R u48 Z2048 48),Z6590,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2942,Z7202,Z2942,Z2942⟩⟩,⟨⟨Z475,Z5163,Z475,Z475⟩,⟨(R u75 Z1403 75),Z5835,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2235 75),(R Z6761 u68 68),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3108,Z7453,Z3108,Z3108⟩⟩,⟨⟨Z697,Z5308,Z697,Z697⟩,⟨(R u32 Z1577 32),Z6036,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),(R Z6880 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3433,Z7587,Z3433,Z3433⟩⟩,⟨⟨Z1019,Z5511,Z1019,Z1019⟩,⟨(R Z1839 u34 34),Z6298,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2647,Z7079,Z2647,Z2647⟩,Z3879⟩⟩,⟨⟨⟨Z288,Z5057,Z288,Z288⟩,⟨Z1310,Z5742,Z1310,Z1310⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6644,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2986,Z7226,Z2986,Z2986⟩⟩,⟨⟨Z506,Z5217,Z506,Z506⟩,⟨(R u96 Z1451 96),Z5858,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),(R Z6797 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3156 u117 117),Z7476,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u75 Z768 75),Z5370,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1628 32),Z6100,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),Z6937,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3515,Z7615,Z3515,Z3515⟩⟩,⟨⟨Z1095,Z5580,Z1095,Z1095⟩,⟨Z1899,Z6342,Z1899,Z1899⟩,⟨(R Z2679 u115 115),Z7100,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z4763⟩⟩,⟨⟨⟨Z336,Z5077,Z336,Z336⟩,⟨Z1343,Z5784,Z1343,Z1343⟩,⟨Z2143,Z6712,Z2143,Z2143⟩,⟨Z3018,Z7280,Z3018,Z3018⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z5245,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u85 Z1501 85),Z5895,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2312,(R Z6817 u68 68),Z2312,Z2312⟩,⟨Z3225,Z7518,Z3225,Z3225⟩⟩,⟨⟨Z921,Z5408,Z921,Z921⟩,⟨(R u96 Z1654 96),Z6148,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),Z6988,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3654,Z7705,Z3654,Z3654⟩⟩,⟨⟨Z1173,Z5635,Z1173,Z1173⟩,⟨Z1977,Z6406,Z1977,Z1977⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7141,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4910,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u32 Z1221 32),Z5684,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2024,Z6504,Z2024,Z2024⟩,⟨Z2891,Z7169,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z437 65),Z5138,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1383 u11 11),Z5816,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R Z2214 u11 11),(R Z6744 u68 68),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3056,Z7419,Z3056,Z3056⟩⟩,⟨⟨Z660,Z5287,Z660,Z660⟩,⟨(R u96 Z1549 96),(R Z6002 u68 68),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2343,(R Z6861 u68 68),Z2343,Z2343⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7554,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z989,Z5482,Z989,Z989⟩,⟨Z1765,Z6210,Z1765,Z1765⟩,⟨(R u112 Z2487 112),Z7047,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3858,Z7801,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z161,Z4957,Z161,Z161⟩,⟨Z1281,Z5720,Z1281,Z1281⟩,⟨(R u112 Z2064 112),Z6598,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,Z7208,Z2962,Z2962⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5178,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1419 32),Z5844,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),(R Z6780 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7458,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z723,Z5317,Z723,Z723⟩,⟨(R u32 Z1581 32),Z6048,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),Z6887,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3439,Z7601,Z3439,Z3439⟩⟩,⟨⟨Z1030,Z5537,Z1030,Z1030⟩,⟨(R u98 Z1847 98),Z6314,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7084,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3883⟩⟩,⟨⟨⟨Z292,Z5061,Z292,Z292⟩,⟨Z1316,Z5746,Z1316,Z1316⟩,⟨Z2121,Z6664,Z2121,Z2121⟩,⟨Z2990,Z7242,Z2990,Z2990⟩⟩,⟨⟨Z510,Z5230,Z510,Z510⟩,⟨(R u96 Z1458 96),Z5863,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),(R Z6802 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3165,Z7490,Z3165,Z3165⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5380,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),Z6116,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),Z6955,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3572,Z7621,Z3572,Z3572⟩⟩,⟨⟨(R Z1116 u21 21),Z5597,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6360,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u54 Z2754 54),Z7105,(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z4776⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5092,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1351,Z5788,Z1351,Z1351⟩,⟨(R u98 Z2164 98),(R Z6717 u68 68),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7291,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z588 u11 11),Z5255,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u85 Z1509 85),(R Z5954 u68 68),(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2326,(R Z6833 u68 68),Z2326,Z2326⟩,⟨Z3235,Z7532,Z3235,Z3235⟩⟩,⟨⟨Z927,Z5412,Z927,Z927⟩,⟨(R u96 Z1658 96),Z6162,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2467 48),Z7005,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3680,Z7712,Z3680,Z3680⟩⟩,⟨⟨(R u85 Z1185 85),Z5645,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1993,Z6420,Z1993,Z1993⟩,⟨Z2823,Z7145,Z2823,Z2823⟩,Z4865⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4916,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u96 Z1236 96),Z5696,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2028,Z6520,Z2028,Z2028⟩,⟨(R u113 Z2927 113),Z7189,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z5143,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u75 Z1389 75),Z5826,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u75 Z2224 75),(R Z6750 u68 68),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3078,Z7435,Z3078,Z3078⟩⟩,⟨⟨(R Z668 u69 69),Z5291,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1559 96),(R Z6016 u68 68),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2347,(R Z6866 u68 68),Z2347,Z2347⟩,⟨Z3337,Z7566,Z3337,Z3337⟩⟩,⟨⟨Z1005,Z5500,Z1005,Z1005⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6222,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7068,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3862,Z7817,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z263,Z4987,Z263,Z263⟩,⟨Z1293,Z5726,Z1293,Z1293⟩,⟨(R u112 Z2071 112),Z6616,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7216,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z489,Z5186,Z489,Z489⟩,⟨(R u32 Z1430 32),Z5850,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),(R Z6786 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3132,Z7462,Z3132,Z3132⟩⟩,⟨⟨Z740,Z5342,Z740,Z740⟩,⟨(R u96 Z1601 96),Z6074,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2388 112),Z6895,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3455,Z7605,Z3455,Z3455⟩⟩,⟨⟨(R Z1039 u68 68),Z5557,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u98 Z1858 98),Z6322,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2671,Z7089,Z2671,Z2671⟩,Z4733⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5065,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1333,Z5750,Z1333,Z1333⟩,⟨(R Z2131 u97 97),Z6692,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2995,Z7264,Z2995,Z2995⟩⟩,⟨⟨(R u75 Z542 75),Z5236,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨Z1479,Z5867,Z1479,Z1479⟩,⟨Z2303,(R Z6807 u68 68),Z2303,Z2303⟩,⟨(R u54 Z3176 54),Z7495,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5388,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1646 96),Z6126,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),Z6964,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3595,Z7630,Z3595,Z3595⟩⟩,⟨⟨(R u85 Z1127 85),Z5615,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1946 u34 34),Z6376,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7121,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z4782⟩⟩,⟨⟨⟨Z356,Z5104,Z356,Z356⟩,⟨Z1356,Z5800,Z1356,Z1356⟩,⟨(R u98 Z2170 98),(R Z6723 u68 68),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3035,Z7403,Z3035,Z3035⟩⟩,⟨⟨(R Z617 u68 68),Z5260,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1515,(R Z5962 u68 68),Z1515,Z1515⟩,⟨Z2330,(R Z6838 u68 68),Z2330,Z2330⟩,⟨Z3258,Z7538,Z3258,Z3258⟩⟩,⟨⟨(R Z932 u81 81),Z5416,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u98 Z1752 98),Z6174,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u112 Z2474 112),Z7009,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3716,Z7720,Z3716,Z3716⟩⟩,⟨⟨(R u85 Z1189 85),Z5649,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2006,Z6428,Z2006,Z2006⟩,⟨(R (R Z2836 u115 115) u117 117),Z7150,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z4878⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4929,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1244 96),Z5702,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),Z6576,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2934 113),Z7195,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z452 65),Z5147,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u75 Z1398 75),Z5830,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u75 Z2230 75),(R Z6756 u68 68),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3101,Z7440,Z3101,Z3101⟩⟩,⟨⟨Z676,Z5304,Z676,Z676⟩,⟨(R u32 Z1573 32),(R Z6026 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),(R Z6871 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3395,Z7582,Z3395,Z3395⟩⟩,⟨⟨Z1014,Z5505,Z1014,Z1014⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6232,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7074,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3874⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5028,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R Z1304 u81 81),Z5733,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2083,Z6626,Z2083,Z2083⟩,⟨Z2982,Z7221,Z2982,Z2982⟩⟩,⟨⟨Z501,Z5192,Z501,Z501⟩,⟨(R u96 Z1444 96),Z5854,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),(R Z6791 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3150,Z7467,Z3150,Z3150⟩⟩,⟨⟨(R u75 Z761 75),Z5362,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1605 96),Z6088,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2402 48),Z6908,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3465,Z7610,Z3465,Z3465⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5563,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6334,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R Z2675 u115 115),Z7094,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z4757⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5069,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1339,Z5764,Z1339,Z1339⟩,⟨Z2136,Z6702,Z2136,Z2136⟩,⟨Z2999,Z7270,Z2999,Z2999⟩⟩,⟨⟨(R u75 Z551 75),Z5240,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R Z1490 u21 21),Z5871,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2307,(R Z6812 u68 68),Z2307,Z2307⟩,⟨(R Z3208 u118 118),Z7513,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5393,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1650 96),Z6138,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),Z6970,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3617,Z7699,Z3617,Z3617⟩⟩,⟨⟨(R Z1147 u118 118),Z5627,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u98 Z1957 98),Z6390,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2797,Z7127,Z2797,Z2797⟩,Z4828⟩⟩,⟨⟨⟨Z377,Z5120,Z377,Z377⟩,⟨Z1360,Z5808,Z1360,Z1360⟩,⟨(R u98 Z2177 98),(R Z6733 u68 68),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R Z3046 u115 115),Z7408,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z628,Z5264,Z628,Z628⟩,⟨(R u32 Z1523 32),(R Z5979 u68 68),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2334,(R Z6852 u68 68),Z2334,Z2334⟩,⟨Z3264,Z7543,Z3264,Z3264⟩⟩,⟨⟨Z941,Z5441,Z941,Z941⟩,⟨(R u98 Z1756 98),Z6182,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u112 Z2478 112),Z7033,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3761,Z7775,Z3761,Z3761⟩⟩,⟨⟨Z1193,Z5653,Z1193,Z1193⟩,⟨Z2015,Z6440,Z2015,Z2015⟩,⟨(R u54 Z2843 54),Z7155,(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z4899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z66 65),Z4905,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z1215 32),Z5671,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2020,Z6498,Z2020,Z2020⟩,⟨(R Z2887 u118 118),Z7161,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R Z404 u68 68),Z5133,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1373,Z5813,Z1373,Z1373⟩,⟨Z2189,(R Z6740 u68 68),Z2189,Z2189⟩,⟨Z3052,Z7415,Z3052,Z3052⟩⟩,⟨⟨Z650,Z5274,Z650,Z650⟩,⟨(R u96 Z1546 96),(R Z5998 u68 68),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2340,(R Z6857 u68 68),Z2340,Z2340⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7549,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5477,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6200,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u112 Z2483 112),Z7044,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3830,Z7793,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z158,Z4939,Z158,Z158⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5712,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2050 48),Z6592,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,Z7204,Z2946,Z2946⟩⟩,⟨⟨Z478,Z5164,Z478,Z478⟩,⟨Z1404,Z5836,Z1404,Z1404⟩,⟨Z2236,(R Z6762 u68 68),Z2236,Z2236⟩,⟨Z3109,Z7454,Z3109,Z3109⟩⟩,⟨⟨Z718,Z5309,Z718,Z718⟩,⟨(R u32 Z1578 32),Z6042,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),(R Z6882 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3434,Z7597,Z3434,Z3434⟩⟩,⟨⟨Z1022,Z5513,Z1022,Z1022⟩,⟨(R Z1844 u34 34),Z6300,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2648,Z7080,Z2648,Z2648⟩,Z3880⟩⟩,⟨⟨⟨Z289,Z5058,Z289,Z289⟩,⟨Z1311,Z5743,Z1311,Z1311⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6648,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2987,Z7239,Z2987,Z2987⟩⟩,⟨⟨Z507,Z5222,Z507,Z507⟩,⟨(R u96 Z1452 96),Z5859,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),(R Z6798 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3157 u117 117),Z7478,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z774,Z5371,Z774,Z774⟩,⟨(R u32 Z1629 32),Z6102,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),Z6938,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3528,Z7617,Z3528,Z3528⟩⟩,⟨⟨(R u54 Z1111 54),Z5583,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6344,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u54 Z2748 54),Z7101,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z4770⟩⟩,⟨⟨⟨Z346,Z5078,Z346,Z346⟩,⟨Z1347,Z5785,Z1347,Z1347⟩,⟨Z2146,(R Z6713 u68 68),Z2146,Z2146⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7287,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z5247,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u85 Z1503 85),Z5922,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2313,(R Z6830 u68 68),Z2313,Z2313⟩,⟨Z3228,Z7519,Z3228,Z3228⟩⟩,⟨⟨Z922,Z5409,Z922,Z922⟩,⟨(R u96 Z1655 96),Z6156,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),Z6989,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3656,Z7706,Z3656,Z3656⟩⟩,⟨⟨(R u85 Z1175 85),Z5636,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1988,Z6408,Z1988,Z1988⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7142,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z4850⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4911,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u96 Z1229 96),Z5686,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,Z6506,Z2025,Z2025⟩,⟨(R Z2892 u118 118),Z7170,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u65 Z440 65),Z5140,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1384 u11 11),Z5823,(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨Z2217,(R Z6745 u68 68),Z2217,Z2217⟩,⟨Z3066,Z7420,Z3066,Z3066⟩⟩,⟨⟨Z663,Z5288,Z663,Z663⟩,⟨(R u96 Z1556 96),(R Z6003 u68 68),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2344,(R Z6862 u68 68),Z2344,Z2344⟩,⟨Z3331,Z7561,Z3331,Z3331⟩⟩,⟨⟨Z992,Z5487,Z992,Z992⟩,⟨Z1770,Z6212,Z1770,Z1770⟩,⟨(R u113 Z2508 113),Z7049,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3859,Z7802,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z247,Z4959,Z247,Z247⟩,⟨Z1283,Z5722,Z1283,Z1283⟩,⟨(R u112 Z2065 112),Z6600,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,Z7209,Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5183,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1420 32),Z5845,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2248 48),(R Z6782 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7459,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z724,Z5318,Z724,Z724⟩,⟨(R u32 Z1582 32),Z6050,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),Z6888,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3451,Z7602,Z3451,Z3451⟩⟩,⟨⟨(R Z1036 u68 68),Z5540,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1850,Z6316,Z1850,Z1850⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7086,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3884⟩⟩,⟨⟨⟨Z293,Z5062,Z293,Z293⟩,⟨Z1317,Z5747,Z1317,Z1317⟩,⟨Z2122,Z6668,Z2122,Z2122⟩,⟨Z2991,Z7244,Z2991,Z2991⟩⟩,⟨⟨Z511,Z5231,Z511,Z511⟩,⟨Z1466,Z5864,Z1466,Z1466⟩,⟨(R u112 Z2287 112),(R Z6803 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u54 Z3166 54),Z7492,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5381,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),Z6117,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),Z6960,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3579,Z7622,Z3579,Z3579⟩⟩,⟨⟨(R u85 Z1122 85),Z5603,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1924,Z6368,Z1924,Z1924⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z7106,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z4779⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5095,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1353,Z5794,Z1353,Z1353⟩,⟨Z2165,(R Z6718 u68 68),Z2165,Z2165⟩,⟨Z3028,Z7398,Z3028,Z3028⟩⟩,⟨⟨(R Z590 u11 11),Z5256,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u85 Z1510 85),(R Z5956 u68 68),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2327,(R Z6835 u68 68),Z2327,Z2327⟩,⟨Z3236,Z7535,Z3236,Z3236⟩⟩,⟨⟨Z928,Z5413,Z928,Z928⟩,⟨(R u98 Z1749 98),Z6164,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2471 48),Z7006,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3684,Z7714,Z3684,Z3684⟩⟩,⟨⟨(R u85 Z1186 85),Z5646,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1996,Z6422,Z1996,Z1996⟩,⟨Z2833,Z7146,Z2833,Z2833⟩,Z4873⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4923,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u96 Z1238 96),Z5699,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2029,Z6524,Z2029,Z2029⟩,⟨(R u113 Z2928 113),Z7191,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z5144,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u75 Z1394 75),Z5827,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2226,(R Z6751 u68 68),Z2226,Z2226⟩,⟨Z3080,Z7436,Z3080,Z3080⟩⟩,⟨⟨(R Z669 u69 69),Z5293,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1560 96),(R Z6018 u68 68),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2349 48),(R Z6867 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,Z7579,Z3339,Z3339⟩⟩,⟨⟨Z1008,Z5501,Z1008,Z1008⟩,⟨Z1796,Z6224,Z1796,Z1796⟩,⟨(R u113 Z2552 113),Z7069,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3863,Z7831,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z267,Z5001,Z267,Z267⟩,⟨Z1299,Z5727,Z1299,Z1299⟩,⟨(R u112 Z2073 112),Z6618,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7218,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z496,Z5189,Z496,Z496⟩,⟨(R u32 Z1431 32),Z5851,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),(R Z6787 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3135,Z7464,Z3135,Z3135⟩⟩,⟨⟨(R Z747 u11 11),Z5345,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1602 96),Z6076,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2389 112),Z6897,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3456,Z7606,Z3456,Z3456⟩⟩,⟨⟨(R Z1040 u68 68),Z5558,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1869 u68 68),Z6324,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2672,Z7091,Z2672,Z2672⟩,Z4735⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5066,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1335,Z5751,Z1335,Z1335⟩,⟨(R Z2133 u97 97),Z6696,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2996,Z7265,Z2996,Z2996⟩⟩,⟨⟨(R u75 Z545 75),Z5237,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1482,Z5868,Z1482,Z1482⟩,⟨Z2304,(R Z6809 u68 68),Z2304,Z2304⟩,⟨Z3181,Z7497,Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5389,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1647 96),Z6128,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),Z6965,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3614,Z7632,Z3614,Z3614⟩⟩,⟨⟨(R u85 Z1129 85),Z5618,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u98 Z1951 98),Z6380,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2787,Z7122,Z2787,Z2787⟩,Z4786⟩⟩,⟨⟨⟨Z357,Z5105,Z357,Z357⟩,⟨Z1357,Z5805,Z1357,Z1357⟩,⟨(R u98 Z2171 98),(R Z6724 u68 68),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3037,Z7404,Z3037,Z3037⟩⟩,⟨⟨Z618,Z5261,Z618,Z618⟩,⟨(R u32 Z1520 32),(R Z5964 u68 68),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2331,(R Z6848 u68 68),Z2331,Z2331⟩,⟨Z3260,Z7539,Z3260,Z3260⟩⟩,⟨⟨(R Z933 u81 81),Z5417,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u98 Z1753 98),Z6176,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u112 Z2475 112),Z7025,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3758,Z7727,Z3758,Z3758⟩⟩,⟨⟨(R u85 Z1190 85),Z5650,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2007,Z6434,Z2007,Z2007⟩,⟨(R (R Z2839 u115 115) u117 117),Z7151,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z4880⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z4932,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u96 Z1245 96),Z5704,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),Z6578,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2936 113),Z7196,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z459,Z5148,Z459,Z459⟩,⟨(R u75 Z1400 75),Z5831,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u75 Z2231 75),(R Z6757 u68 68),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3103,Z7441,Z3103,Z3103⟩⟩,⟨⟨Z678,Z5305,Z678,Z678⟩,⟨(R u32 Z1574 32),(R Z6028 u68 68),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2359 48),(R Z6872 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3397,Z7584,Z3397,Z3397⟩⟩,⟨⟨Z1015,Z5506,Z1015,Z1015⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6294,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2628,Z7075,Z2628,Z2628⟩,Z3875⟩⟩,⟨⟨⟨Z284,Z5039,Z284,Z284⟩,⟨(R Z1305 u81 81),Z5738,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2084,Z6628,Z2084,Z2084⟩,⟨Z2983,Z7223,Z2983,Z2983⟩⟩,⟨⟨Z502,Z5197,Z502,Z502⟩,⟨(R u96 Z1445 96),Z5855,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),(R Z6792 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3152 u117 117),Z7468,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u75 Z762 75),Z5363,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1606 96),Z6090,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2403 48),Z6911,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3510,Z7611,Z3510,Z3510⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5564,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6336,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2676 u115 115),Z7096,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z4758⟩⟩,⟨⟨⟨Z308,Z5070,Z308,Z308⟩,⟨Z1340,Z5765,Z1340,Z1340⟩,⟨Z2139,Z6704,Z2139,Z2139⟩,⟨Z3005,Z7271,Z3005,Z3005⟩⟩,⟨⟨(R u75 Z554 75),Z5242,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R Z1491 u21 21),Z5872,(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨Z2308,(R Z6814 u68 68),Z2308,Z2308⟩,⟨(R Z3210 u118 118),Z7514,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5394,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1651 96),Z6140,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),Z6983,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3618,Z7701,Z3618,Z3618⟩⟩,⟨⟨Z1148,Z5628,Z1148,Z1148⟩,⟨(R u98 Z1963 98),Z6392,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2807,Z7137,Z2807,Z2807⟩,Z4829⟩⟩,⟨⟨⟨Z378,Z5122,Z378,Z378⟩,⟨Z1362,Z5809,Z1362,Z1362⟩,⟨(R u98 Z2179 98),(R Z6734 u68 68),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3047 u115 115),Z7409,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z634,Z5265,Z634,Z634⟩,⟨(R u32 Z1531 32),(R Z5980 u68 68),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2335,(R Z6853 u68 68),Z2335,Z2335⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7544,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u3 Z944 3),Z5453,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u98 Z1757 98),Z6184,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u112 Z2479 112),Z7038,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3762,Z7779,Z3762,Z3762⟩⟩,⟨⟨Z1199,Z5654,Z1199,Z1199⟩,⟨Z2016,Z6442,Z2016,Z2016⟩,⟨(R u54 Z2844 54),Z7156,(R u54 Z2844 54),(R u54 Z2844 54)⟩,Z4900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z67 65),Z4906,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1218 32),Z5679,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2021,Z6500,Z2021,Z2021⟩,⟨(R Z2888 u118 118),Z7162,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R Z405 u68 68),Z5135,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1375,Z5814,Z1375,Z1375⟩,⟨Z2201,(R Z6741 u68 68),Z2201,Z2201⟩,⟨Z3054,Z7416,Z3054,Z3054⟩⟩,⟨⟨Z651,Z5280,Z651,Z651⟩,⟨(R u96 Z1547 96),(R Z6000 u68 68),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2341,(R Z6859 u68 68),Z2341,Z2341⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7550,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5478,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6204,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u112 Z2484 112),Z7045,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3831,Z7797,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z159,Z4942,Z159,Z159⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5713,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2058 112),Z6594,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,Z7206,Z2958,Z2958⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5167,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u75 Z1406 75),Z5837,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2242,(R Z6763 u68 68),Z2242,Z2242⟩,⟨Z3115,Z7455,Z3115,Z3115⟩⟩,⟨⟨Z720,Z5310,Z720,Z720⟩,⟨(R u32 Z1579 32),Z6044,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),(R Z6883 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3436,Z7598,Z3436,Z3436⟩⟩,⟨⟨Z1024,Z5529,Z1024,Z1024⟩,⟨(R u98 Z1845 98),Z6306,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7081,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3881⟩⟩,⟨⟨⟨Z290,Z5059,Z290,Z290⟩,⟨Z1313,Z5744,Z1313,Z1313⟩,⟨Z2110,Z6652,Z2110,Z2110⟩,⟨Z2988,Z7240,Z2988,Z2988⟩⟩,⟨⟨Z508,Z5224,Z508,Z508⟩,⟨(R u96 Z1456 96),Z5860,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),(R Z6799 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3158,Z7483,Z3158,Z3158⟩⟩,⟨⟨Z777,Z5372,Z777,Z777⟩,⟨(R u32 Z1631 32),Z6104,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2408 48),Z6943,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3536,Z7619,Z3536,Z3536⟩⟩,⟨⟨(R u54 Z1113 54),Z5584,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6346,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u54 Z2749 54),Z7103,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z4771⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5083,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1348,Z5786,Z1348,Z1348⟩,⟨Z2159,(R Z6714 u68 68),Z2159,Z2159⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7289,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5253,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u85 Z1506 85),Z5930,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2314,(R Z6831 u68 68),Z2314,Z2314⟩,⟨Z3233,Z7521,Z3233,Z3233⟩⟩,⟨⟨Z923,Z5410,Z923,Z923⟩,⟨(R u96 Z1656 96),Z6158,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),Z7001,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3660,Z7709,Z3660,Z3660⟩⟩,⟨⟨(R u85 Z1177 85),Z5643,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1989,Z6414,Z1989,Z1989⟩,⟨Z2821,Z7143,Z2821,Z2821⟩,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4913,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u96 Z1232 96),Z5692,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2026,Z6508,Z2026,Z2026⟩,⟨(R u113 Z2921 113),Z7172,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),Z5141,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1385 u11 11),Z5824,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u75 Z2219 75),(R Z6747 u68 68),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3075,Z7421,Z3075,Z3075⟩⟩,⟨⟨(R Z665 u69 69),Z5289,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1557 96),(R Z6004 u68 68),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2345,(R Z6863 u68 68),Z2345,Z2345⟩,⟨Z3333,Z7562,Z3333,Z3333⟩⟩,⟨⟨Z993,Z5492,Z993,Z993⟩,⟨(R u3 Z1774 3),Z6218,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z7050,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3860,Z7806,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z261,Z4981,Z261,Z261⟩,⟨Z1286,Z5723,Z1286,Z1286⟩,⟨(R u112 Z2067 112),Z6604,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7211,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z486,Z5184,Z486,Z486⟩,⟨(R u32 Z1425 32),Z5848,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2249 48),(R Z6784 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7460,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z738,Z5320,Z738,Z738⟩,⟨(R u96 Z1599 96),Z6058,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),Z6890,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3452,Z7603,Z3452,Z3452⟩⟩,⟨⟨Z1037,Z5541,Z1037,Z1037⟩,⟨Z1852,Z6318,Z1852,Z1852⟩,⟨Z2668,Z7087,Z2668,Z2668⟩,Z3885⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5063,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1326,Z5748,Z1326,Z1326⟩,⟨Z2128,Z6670,Z2128,Z2128⟩,⟨Z2993,Z7257,Z2993,Z2993⟩⟩,⟨⟨(R u75 Z539 75),Z5232,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨Z1476,Z5865,Z1476,Z1476⟩,⟨Z2295,(R Z6804 u68 68),Z2295,Z2295⟩,⟨(R u54 Z3167 54),Z7493,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5386,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),Z6118,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),Z6962,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3589,Z7627,Z3589,Z3589⟩⟩,⟨⟨(R u85 Z1124 85),Z5606,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u54 Z1932 54),Z6370,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z7119,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z4780⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5097,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1354,Z5798,Z1354,Z1354⟩,⟨(R u98 Z2167 98),(R Z6720 u68 68),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3031,Z7400,Z3031,Z3031⟩⟩,⟨⟨Z591,Z5258,Z591,Z591⟩,⟨Z1511,(R Z5958 u68 68),Z1511,Z1511⟩,⟨Z2328,(R Z6836 u68 68),Z2328,Z2328⟩,⟨Z3248,Z7536,Z3248,Z3248⟩⟩,⟨⟨(R Z930 u81 81),Z5414,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u98 Z1750 98),Z6166,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u112 Z2472 112),Z7007,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3688,Z7715,Z3688,Z3688⟩⟩,⟨⟨(R u85 Z1187 85),Z5647,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2002,Z6424,Z2002,Z2002⟩,⟨(R (R Z2834 u115 115) u117 117),Z7148,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z4874⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4924,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1241 96),Z5700,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2032 48),Z6528,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2930 113),Z7193,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u65 Z449 65),Z5145,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,Z5828,Z1395,Z1395⟩,⟨(R u75 Z2228 75),(R Z6753 u68 68),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3086,Z7437,Z3086,Z3086⟩⟩,⟨⟨(R Z670 u69 69),Z5298,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1561 96),(R Z6020 u68 68),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2350 48),(R Z6868 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3341,Z7580,Z3341,Z3341⟩⟩,⟨⟨Z1009,Z5503,Z1009,Z1009⟩,⟨(R (R Z1812 u97 97) u115 115),Z6226,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7071,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3864⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5007,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R Z1301 u81 81),Z5730,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2074 112),Z6620,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2978,Z7219,Z2978,Z2978⟩⟩,⟨⟨Z499,Z5190,Z499,Z499⟩,⟨(R u32 Z1432 32),Z5852,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),(R Z6789 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3141,Z7465,Z3141,Z3141⟩⟩,⟨⟨Z748,Z5348,Z748,Z748⟩,⟨(R u96 Z1603 96),Z6078,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2390 112),Z6900,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3460,Z7608,Z3460,Z3460⟩⟩,⟨⟨(R Z1041 u68 68),Z5560,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1871,Z6326,Z1871,Z1871⟩,⟨Z2673,Z7092,Z2673,Z2673⟩,Z4751⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5067,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1336,Z5752,Z1336,Z1336⟩,⟨(R Z2134 u97 97),Z6698,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2997,Z7266,Z2997,Z2997⟩⟩,⟨⟨(R u75 Z548 75),Z5238,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1485,Z5869,Z1485,Z1485⟩,⟨Z2305,(R Z6810 u68 68),Z2305,Z2305⟩,⟨(R Z3205 u118 118),Z7498,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5391,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1648 96),Z6134,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),Z6967,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3615,Z7697,Z3615,Z3615⟩⟩,⟨⟨Z1133,Z5623,Z1133,Z1133⟩,⟨Z1954,Z6387,Z1954,Z1954⟩,⟨Z2795,Z7124,Z2795,Z2795⟩,Z4803⟩⟩,⟨⟨⟨Z359,Z5110,Z359,Z359⟩,⟨Z1358,Z5806,Z1358,Z1358⟩,⟨Z2172,(R Z6730 u68 68),Z2172,Z2172⟩,⟨Z3041,Z7405,Z3041,Z3041⟩⟩,⟨⟨Z621,Z5262,Z621,Z621⟩,⟨(R u32 Z1521 32),(R Z5970 u68 68),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2332,(R Z6849 u68 68),Z2332,Z2332⟩,⟨Z3261,Z7540,Z3261,Z3261⟩⟩,⟨⟨(R Z934 u81 81),Z5436,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u98 Z1754 98),Z6178,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u112 Z2476 112),Z7026,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3759,Z7770,Z3759,Z3759⟩⟩,⟨⟨Z1191,Z5651,Z1191,Z1191⟩,⟨Z2010,Z6436,Z2010,Z2010⟩,⟨Z2840,Z7152,Z2840,Z2840⟩,Z4882⟩⟩⟩,⟨⟨⟨⟨(R u3 Z148 3),Z4933,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨(R u96 Z1247 96),Z5705,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),Z6580,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2937 113),Z7198,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z471,Z5152,Z471,Z471⟩,⟨Z1401,Z5832,Z1401,Z1401⟩,⟨Z2232,(R Z6758 u68 68),Z2232,Z2232⟩,⟨Z3104,Z7442,Z3104,Z3104⟩⟩,⟨⟨Z694,Z5306,Z694,Z694⟩,⟨(R u32 Z1575 32),Z6030,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2360 48),(R Z6873 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3399,Z7585,Z3399,Z3399⟩⟩,⟨⟨Z1016,Z5507,Z1016,Z1016⟩,⟨Z1818,Z6296,Z1818,Z1818⟩,⟨Z2645,Z7076,Z2645,Z2645⟩,Z3877⟩⟩,⟨⟨⟨Z285,Z5053,Z285,Z285⟩,⟨(R Z1306 u81 81),Z5740,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6632,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2984,Z7224,Z2984,Z2984⟩⟩,⟨⟨Z503,Z5203,Z503,Z503⟩,⟨(R u96 Z1446 96),Z5856,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),(R Z6793 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3153 u117 117),Z7471,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z765,Z5368,Z765,Z765⟩,⟨(R u96 Z1607 96),Z6092,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),Z6933,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3512,Z7612,Z3512,Z3512⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5565,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6338,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2677 u115 115),Z7098,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z4759⟩⟩,⟨⟨⟨Z309,Z5071,Z309,Z309⟩,⟨Z1341,Z5767,Z1341,Z1341⟩,⟨Z2140,Z6708,Z2140,Z2140⟩,⟨Z3006,Z7276,Z3006,Z3006⟩⟩,⟨⟨(R u75 Z557 75),Z5243,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u85 Z1497 85),Z5883,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2310,(R Z6815 u68 68),Z2310,Z2310⟩,⟨Z3211,Z7515,Z3211,Z3211⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5399,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1652 96),Z6142,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),Z6985,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3619,Z7702,Z3619,Z3619⟩⟩,⟨⟨Z1167,Z5630,Z1167,Z1167⟩,⟨(R u98 Z1968 98),Z6396,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7138,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4831⟩⟩,⟨⟨⟨Z379,Z5123,Z379,Z379⟩,⟨Z1364,Z5810,Z1364,Z1364⟩,⟨(R u98 Z2180 98),(R Z6735 u68 68),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R Z3049 u115 115),Z7410,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5266,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1532 32),(R Z5986 u68 68),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2336,(R Z6854 u68 68),Z2336,Z2336⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7545,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5459,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u98 Z1758 98),Z6190,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u112 Z2480 112),Z7039,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3763,Z7780,Z3763,Z3763⟩⟩,⟨⟨(R u32 Z1203 32),Z5656,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2017,Z6444,Z2017,Z2017⟩,⟨(R u54 Z2852 54),Z7157,(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z4901⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32110 ok32110)
