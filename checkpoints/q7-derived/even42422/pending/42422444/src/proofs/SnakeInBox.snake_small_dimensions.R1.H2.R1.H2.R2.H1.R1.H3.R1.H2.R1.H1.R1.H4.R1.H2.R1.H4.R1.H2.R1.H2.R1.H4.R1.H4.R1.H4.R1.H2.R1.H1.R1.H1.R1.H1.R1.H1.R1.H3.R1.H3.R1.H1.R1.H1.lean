import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s41595 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3522841) (lf 639585915219591176) (lf 548875)) (node (lf 101716168319113) (lf 1144008871808360492) (lf 7231925402294775332890) (lf 101716168319113)) (node (lf 128107132035269) (lf 9371927861033094037534) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777825) (lf 141296371925000) (lf 1777825) (lf 1777825))) (node (node (lf 9961593105864873598986) (lf 3195205) (lf 76973598736396) (lf 9961593105864873598986)) (node (lf 7583703057) (lf 6420151563962208682000) (lf 9224254840246463135794) (lf 7583703057)) (node (lf 1712209) (lf 8043618180232095678508) (lf 1712209) (lf 1712209)) (node (lf 1648379043718479918) (lf 97867339808788) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 31337759301653) (lf 3260783) (lf 7748326143371455447054) (lf 31337759301653)) (node (lf 8120639543) (lf 6641602569237720039448) (lf 111058459918410) (lf 8120639543)) (node (lf 135804653068499) (lf 9372062977818008420398) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440393817) (lf 1071946882073083940) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 87421577519247) (lf 1116971880478695440) (lf 1071964470836232212) (lf 87421577519247)) (node (lf 8523341879) (lf 8043681221830785957916) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029675162) (lf 9372026963314640552008) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099734106334) (lf 14093533217) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1188989886728896521) (lf 3178789) (lf 7231925392399170682888) (lf 1188989886728896521)) (node (lf 163831125229578) (lf 963869282075697204) (lf 945840591391571994) (lf 163831125229578)) (node (lf 129207314784459) (lf 8855256902879259574312) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911015) (lf 882794047046451212) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 3490125) (lf 693631316213841932) (lf 44531361898505)) (node (lf 102816619602099) (lf 8043492064049366286352) (lf 13154287684) (lf 102816619602099)) (node (lf 16174948557) (lf 8855364991469339918380) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762365821102) (lf 10805755926) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 32437673631771) (lf 3342709) (lf 7748515294555805351950) (lf 32437673631771)) (node (lf 16711622809) (lf 9372026936926361485336) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 9150422830154240180278) (lf 8120901717) (lf 8120901717)) (node (lf 68727731871803) (lf 945847192018108454) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319057) (lf 774704902311346204) (lf 1044950569250865172) (lf 1319057)) (node (lf 1056831) (lf 7379454321087469649950) (lf 1056831) (lf 1056831)) (node (lf 14832853149) (lf 9372062994310682837068) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 945866983227408458) (lf 3195139) (lf 3195139)))) (node (node (node (lf 122891) (lf 3162411) (lf 9127755784) (lf 122891)) (node (lf 846773498580074636) (lf 1135009369000796218) (lf 11006738468) (lf 846773498580074636)) (node (lf 114912724082885) (lf 8855364989270316662824) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789388489) (lf 738678859104550926) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7674566190327676371080) (lf 3473751) (lf 801717706734059532) (lf 7674566190327676371080)) (node (lf 846777897163571364) (lf 7527055287578597376016) (lf 13556875338) (lf 846777897163571364)) (node (lf 14631485651) (lf 9150404811357684154414) (lf 14631485651) (lf 14631485651)) (node (lf 68727597867093) (lf 882794047985975322) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119857371906203) (lf 3244411) (lf 8560199055398266290190) (lf 119857371906203)) (node (lf 855787295844221082) (lf 8043537106642709839900) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 67626206978131) (lf 8043681238323460374586) (lf 67626206978131) (lf 67626206978131)) (node (lf 1144052860663316666) (lf 1157540564901183538) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 30239724216359) (lf 783713201077731358) (lf 107762206408726) (lf 30239724216359)) (node (lf 1515681) (lf 8855220868584682405918) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 9298239996915272777818) (lf 6375989279) (lf 6375989279)) (node (lf 3178761) (lf 141302814310504) (lf 3178761) (lf 3178761)))) (node (node (node (lf 112711552868493) (lf 3277107) (lf 78074720927756) (lf 112711552868493)) (node (lf 131404458745999) (lf 1135020364117164099) (lf 111061815083046) (lf 131404458745999)) (node (lf 100949364644900102929465358) (lf 9371729710346070769708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 1071945231530573838) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447049751) (lf 3195235) (lf 945832894810177548) (lf 47832447049751)) (node (lf 135802102669479) (lf 9372080975723843518480) (lf 15972810860) (lf 135802102669479)) (node (lf 120960776315076) (lf 9371864819434403758126) (lf 120960776315076) (lf 120960776315076)) (node (lf 1684415537855774774) (lf 1157560354500165658) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 990895282853224602) (lf 3539327) (lf 1071941381091704852) (lf 990895282853224602)) (node (lf 12685107373) (lf 8043591149838238384156) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439131) (lf 9371927876426256826426) (lf 121510733439131) (lf 121510733439131)) (node (lf 140754468946108) (lf 1157536168062566468) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 57727112241189) (lf 963862685005930536) (lf 8560199059796312801302) (lf 57727112241189)) (node (lf 125907840344261) (lf 8855274911780210950174) (lf 125907840344261) (lf 125907840344261)) (node (lf 761945) (lf 747686057956655112) (lf 761945) (lf 761945)) (node (lf 3490065) (lf 1157560360137310318) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1368201) (lf 3375389) (lf 9076437670186895654920) (lf 1368201)) (node (lf 8560118009301034123428) (lf 918829986596020270) (lf 8560172040397571784730) (lf 8560118009301034123428)) (node (lf 128106595131529) (lf 6641602578033813061672) (lf 128106595131529) (lf 128106595131529)) (node (lf 2900034) (lf 1157503178955145228) (lf 2900034) (lf 2900034))) (node (node (lf 96217938927759) (lf 3375433) (lf 82472767504396) (lf 96217938927759)) (node (lf 16174686383) (lf 6420169578360718196752) (lf 11946262578) (lf 16174686383)) (node (lf 5436465169) (lf 9371783753541599313964) (lf 5436465169) (lf 5436465169)) (node (lf 132507192090799) (lf 127554154201108) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 48932092846101) (lf 3375473) (lf 6567779558648170446862) (lf 48932092846101)) (node (lf 3825541145) (lf 7379481339386699038744) (lf 1071972167820623954) (lf 3825541145)) (node (lf 1108007568621101266) (lf 8855274923874838855732) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 113643749955258445145505848) (lf 1157560355171254308) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8191075032088930599054) (lf 711652308504789016) (lf 13556596756) (lf 8191075032088930599054)) (node (lf 12819325111) (lf 9298077833243826683932) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 8855365009061525962828) (lf 6241869901) (lf 6241869901)) (node (lf 9445881518900173848766) (lf 15570575464) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13490135177) (lf 3309861) (lf 107761266884616) (lf 13490135177)) (node (lf 7315234853) (lf 1135006070465912884) (lf 91270471270436) (lf 7315234853)) (node (lf 128656686547147) (lf 8043618178033072422952) (lf 128656686547147) (lf 128656686547147)) (node (lf 66528037642313) (lf 945844441829752844) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82208726765350394861289480) (lf 3490127) (lf 7231862344203410636812) (lf 82208726765350394861289480)) (node (lf 12483723443) (lf 9150341744470226436112) (lf 8560199085085080240196) (lf 12483723443)) (node (lf 16174948497) (lf 9298113870836938735660) (lf 16174948497) (lf 16174948497)) (node (lf 62129856946281) (lf 88520753250326) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 50029859659787) (lf 3252619) (lf 882783600075374606) (lf 50029859659787)) (node (lf 4228341787) (lf 6641539521041959993372) (lf 4228341787) (lf 4228341787)) (node (lf 8120901657) (lf 9371864823832450269238) (lf 8120901657) (lf 8120901657)) (node (lf 1702428837122097210) (lf 91270270517286) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 160532187643941) (lf 900805692213452828) (lf 1126027458379579412) (lf 160532187643941)) (node (lf 1056817) (lf 6641602572536254922782) (lf 1056817) (lf 1056817)) (node (lf 16980353229) (lf 9298239990318203011150) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 1157555959674814538) (lf 3260675) (lf 3260675)))) (node (node (node (lf 614411) (lf 3309867) (lf 8560199052099731406856) (lf 614411)) (node (lf 3154436111) (lf 1080973869248479299) (lf 137449960325156) (lf 3154436111)) (node (lf 121509793849485) (lf 9150666016837537234984) (lf 121509793849485) (lf 121509793849485)) (node (lf 128108474212521) (lf 882794047180668942) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 29139004497941) (lf 3391835) (lf 882782500026875916) (lf 29139004497941)) (node (lf 103366241173668) (lf 7379517363785671557136) (lf 137452510462026) (lf 103366241173668)) (node (lf 46734814781461) (lf 7822257252446690033710) (lf 46734814781461) (lf 46734814781461)) (node (lf 1675407239156768852) (lf 17248239642) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1286173) (lf 3391869) (lf 945833994858676238) (lf 1286173)) (node (lf 1126003273486450842) (lf 6862963500321660567580) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 67626341195851) (lf 9371846811632964010042) (lf 67626341195851) (lf 67626341195851)) (node (lf 68727732084845) (lf 141299190431794) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 161631833538599) (lf 927828389891956766) (lf 8781532967083465801750) (lf 161631833538599)) (node (lf 2105505) (lf 7822230222052832739358) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 9372081028500401651824) (lf 17114587355) (lf 17114587355)) (node (lf 3244301) (lf 1108013062487457896) (lf 3244301) (lf 3244301)))) (node (node (node (lf 112161729937549) (lf 3424565) (lf 639588120685297676) (lf 112161729937549)) (node (lf 1071961176731410574) (lf 1080981565829988419) (lf 130853024677926) (lf 1071961176731410574)) (node (lf 114912858300559) (lf 7527082324569524437036) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930605) (lf 1107974028549603342) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1252047979033116695) (lf 3342691) (lf 945833992576466958) (lf 1252047979033116695)) (node (lf 100617327796375) (lf 6862891440528599253016) (lf 15972860014) (lf 100617327796375)) (node (lf 65426915254295) (lf 8855364992568851546158) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775440087) (lf 801730904430362660) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 17044242358287) (lf 756683906732064784) (lf 11140382740) (lf 17044242358287)) (node (lf 12685058205) (lf 6863008536317934354460) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066955) (lf 9298276008120105762874) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089087) (lf 107762944933956) (lf 2089087) (lf 2089087))) (node (node (lf 57727112224777) (lf 783720897659125804) (lf 1044917584707518486) (lf 57727112224777)) (node (lf 116561924391109) (lf 7600959365160463040542) (lf 116561924391109) (lf 116561924391109)) (node (lf 106390194915959185433296928) (lf 10805641224) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227925) (lf 137449758998644) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 91269532598408) (lf 3490077) (lf 7231799291609604079624) (lf 91269532598408)) (node (lf 8560118009301034107016) (lf 1080959575597277230) (lf 111061009776666) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 8043564134837543878696) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15705358564) (lf 1157507577001721868) (lf 15705358564) (lf 15705358564))) (node (node (lf 13892837519) (lf 3539273) (lf 9076473701182937939980) (lf 13892837519)) (node (lf 11879653521) (lf 8043483056850111528976) (lf 8560199075189475590194) (lf 11879653521)) (node (lf 7583965257) (lf 8855337969871575646252) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735727) (lf 141303216979988) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84628054252200188107194376) (lf 3482023) (lf 91268994875406) (lf 84628054252200188107194376)) (node (lf 12416639145) (lf 8855247886883911794712) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568621101206) (lf 9298113875234985246772) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 136905775325369) (lf 1157522971909570598) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1318945) (lf 810731500307120152) (lf 15972810772) (lf 1318945)) (node (lf 12819292335) (lf 9298113862040845713436) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 9371900864724097204300) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 15973228654) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110512261177481) (lf 3227943) (lf 882780301540491272) (lf 110512261177481)) (node (lf 90673421238059478307602444) (lf 1135007169977540662) (lf 107763145932836) (lf 90673421238059478307602444)) (node (lf 59928551710789) (lf 7600959370658021179432) (lf 59928551710789) (lf 59928551710789)) (node (lf 1621361844068098120) (lf 1071945231396356108) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 82209907429036952849055752) (lf 3227987) (lf 738667312487628812) (lf 82209907429036952849055752)) (node (lf 64324987412517) (lf 7379472327789397770256) (lf 9224317900536851087428) (lf 64324987412517)) (node (lf 1522263958689046594) (lf 9298239971626505338924) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 132507192074449) (lf 1157560354231730198) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10404368998033204142090) (lf 3408249) (lf 115458251046926) (lf 10404368998033204142090)) (node (lf 67623924949019) (lf 7600770212876601507868) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384921) (lf 8855401025763917086774) (lf 14564384921) (lf 14564384921)) (node (lf 139105067163867) (lf 141298385190950) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 125906229469349) (lf 963856087936163868) (lf 8781343815899115896854) (lf 125906229469349)) (node (lf 1564849) (lf 8043555122140730982430) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 9150548947436481200212) (lf 6376087639) (lf 6376087639)) (node (lf 3326211) (lf 1126010968322555978) (lf 3326211) (lf 3326211)))) (node (node (node (lf 42333143965709) (lf 3457325) (lf 8781596009781667708936) (lf 42333143965709)) (node (lf 61026049777679) (lf 1080976068271767619) (lf 1044925280752042020) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 9372080988917983051816) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835670185) (lf 909815644944941070) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1243022086335823893) (lf 3375457) (lf 9396125708) (lf 1243022086335823893)) (node (lf 30239992635415) (lf 7600959357463881646096) (lf 14093811794) (lf 30239992635415)) (node (lf 102762974726248130400518164) (lf 9297996778346138517550) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 945844442769276954) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069837) (lf 3506557) (lf 9224480000436622770190) (lf 51129237069837)) (node (lf 4094124077) (lf 6862972507520915324956) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 8043708259921224646714) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727329366109) (lf 1157560356110778418) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282306727) (lf 1134993975838007326) (lf 111060741341206) (lf 12282306727)) (node (lf 680003) (lf 7379517371482252951582) (lf 680003) (lf 680003)) (node (lf 14967038111) (lf 17247862817) (lf 14967038111) (lf 14967038111)) (node (lf 3162383) (lf 141303216980076) (lf 3162383) (lf 3162383)))) (node (node (node (lf 25840603766799) (lf 3375425) (lf 738667307118788620) (lf 25840603766799)) (node (lf 3288719405) (lf 1144034160575987779) (lf 945847188998209574) (lf 3288719405)) (node (lf 131405532717199) (lf 8043591158634331406380) (lf 131405532717199) (lf 131405532717199)) (node (lf 1639378441600868396) (lf 141297310679060) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 118209782161559) (lf 3342697) (lf 1107963581577723918) (lf 118209782161559)) (node (lf 135802505322647) (lf 6641539518842936737816) (lf 16778215540) (lf 135802505322647)) (node (lf 12618104422856315822162) (lf 9150548926545760272430) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 135805189939383) (lf 17248321572) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 52228882915343) (lf 837748700024881168) (lf 11945787412) (lf 52228882915343)) (node (lf 16980091037) (lf 7379535384781250838556) (lf 16980091037) (lf 16980091037)) (node (lf 122610245001371) (lf 9371864833728054919240) (lf 122610245001371) (lf 122610245001371)) (node (lf 115457138711704186634616894) (lf 141300398456900) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101716168335525) (lf 918828887084392492) (lf 90170288537626) (lf 101716168335525)) (node (lf 1646665) (lf 8043699237328807100446) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 945844441561317384) (lf 2105567) (lf 2105567)) (node (lf 3211543) (lf 630578715964833800) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 40134926016521) (lf 3440927) (lf 8781343808202534502408) (lf 40134926016521)) (node (lf 3959808011) (lf 819754092724666420) (lf 130852219371546) (lf 3959808011)) (node (lf 12175256454401242972170) (lf 9371729708147047514152) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 16040927463) (lf 1157515273583230988) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187857) (lf 3342667) (lf 84671790792716) (lf 1187857)) (node (lf 32439284441139) (lf 7379409277394614468624) (lf 115461874925636) (lf 32439284441139)) (node (lf 14027448521) (lf 9150503889449974857772) (lf 14027448521) (lf 14027448521)) (node (lf 140203773255855) (lf 1157509776696098838) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7969822190145161576584) (lf 3195253) (lf 801718806245687310) (lf 7969822190145161576584)) (node (lf 12416622745) (lf 9371765728147973521432) (lf 12416622745) (lf 12416622745)) (node (lf 5973401673) (lf 7600896327959819272246) (lf 5973401673) (lf 5973401673)) (node (lf 1153058409375531192) (lf 11141128230) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 270353) (lf 1134990677303123992) (lf 945866977925742612) (lf 270353)) (node (lf 17114325167) (lf 9298140883638609985564) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 9150666036628746534988) (lf 8389369885) (lf 8389369885)) (node (lf 2105593) (lf 16510099574) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1812045835) (lf 3408169) (lf 115457848393736) (lf 1812045835)) (node (lf 103365905588388) (lf 963872580610580538) (lf 9224254832549881741348) (lf 103365905588388)) (node (lf 59928551661581) (lf 9371846801737359360040) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803303) (lf 141296773791758) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 114910844559503) (lf 3391829) (lf 7453232280287582666764) (lf 114910844559503)) (node (lf 93091568025198314593337380) (lf 8855211853688846254096) (lf 1071964471239229508) (lf 93091568025198314593337380)) (node (lf 119861130461395) (lf 6863008546213539004462) (lf 119861130461395) (lf 119861130461395)) (node (lf 1153054011731804336) (lf 747686059164614682) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 120407194837147) (lf 3506553) (lf 9530408974) (lf 120407194837147)) (node (lf 138001394393267) (lf 9371657643955939688476) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885001) (lf 9372062982216054931510) (lf 16711885001) (lf 16711885001)) (node (lf 140204578660539) (lf 1157562554328760358) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 125355869667493) (lf 1134992876326379548) (lf 91269531746326) (lf 125355869667493)) (node (lf 1548465) (lf 6862972508620426952734) (lf 1548465) (lf 1548465)) (node (lf 6376054863) (lf 9372081013107238862932) (lf 6376054863) (lf 6376054863)) (node (lf 3482023) (lf 141301337981010) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9887797121270329483274) (lf 3522863) (lf 5682236762817187397644) (lf 9887797121270329483274)) (node (lf 131403519221927) (lf 963883575726948419) (lf 107763280150566) (lf 131403519221927)) (node (lf 61028197556239) (lf 7822203208151649861676) (lf 61028197556239) (lf 61028197556239)) (node (lf 9150634525732254580904) (lf 1044923633766301710) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1237015) (lf 3490145) (lf 137448349712396) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 9371864802941729341456) (lf 130857453863016) (lf 93696104730989123407855638)) (node (lf 990910679573217476) (lf 9150485876150976970798) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69826975031351) (lf 141297579819034) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85837127663781805736230924) (lf 3408255) (lf 945838390622994452) (lf 85837127663781805736230924)) (node (lf 4094009373) (lf 8043564128240474112028) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961242) (lf 8855401027962940342330) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 13154656324) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1035927981531660455) (lf 810740296400142376) (lf 130851950936086) (lf 1035927981531660455)) (node (lf 1459208065542299714) (lf 7379535385880762466334) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 778333) (lf 141296371138568) (lf 778333) (lf 778333)) (node (lf 3293455) (lf 137449758998636) (lf 3293455) (lf 3293455)))) (node (node (node (lf 43433863667727) (lf 3506497) (lf 909804095509004300) (lf 43433863667727)) (node (lf 3288702993) (lf 1135043453861691459) (lf 882803390747803698) (lf 3288702993)) (node (lf 1071971074416656526) (lf 9371765739143089799212) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 69826572574799) (lf 90170758299668) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14429905047) (lf 3309933) (lf 6051225688587089690638) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 8043492068447412797464) (lf 8781596046065551425610) (lf 9076653869361651925142)) (node (lf 12618104422856248672278) (lf 9371927869829187059758) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1117028512710705334) (lf 1044925284308811812) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 86441664234464075638292494) (lf 954842291477438480) (lf 13153894420) (lf 86441664234464075638292494)) (node (lf 4228341791) (lf 8855274910680699322396) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855771) (lf 8855401035659521736776) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204578889951) (lf 13556596769) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 128105521160359) (lf 981879282807103532) (lf 8560036932408750424090) (lf 128105521160359)) (node (lf 12101532530700077006856) (lf 8043744273325080887326) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 2105565) (lf 141296371859464) (lf 2105565) (lf 2105565)) (node (lf 3408153) (lf 76974940848136) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 17314627594) (lf 3195163) (lf 7231763262812585050120) (lf 17314627594)) (node (lf 128105521160357) (lf 819750794189783086) (lf 97866870046746) (lf 128105521160357)) (node (lf 114912455598217) (lf 9298239963929923944478) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105553) (lf 1125988426656464904) (lf 2105553) (lf 2105553))) (node (node (lf 10671497359) (lf 3227973) (lf 1125976880844013580) (lf 10671497359)) (node (lf 11879702701) (lf 7526956208386795044880) (lf 111062620389426) (lf 11879702701)) (node (lf 5436465229) (lf 8855274919476792344620) (lf 5436465229) (lf 5436465229)) (node (lf 1648386740299874350) (lf 1318932) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 48929945346069) (lf 3285391) (lf 693632415188598798) (lf 48929945346069)) (node (lf 3825639465) (lf 7527046284777389129752) (lf 1044950569519480914) (lf 3825639465)) (node (lf 122609976631447) (lf 9372080992216517935150) (lf 122609976631447) (lf 122609976631447)) (node (lf 66528440393785) (lf 1157555957124677668) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 122606218076311) (lf 1134986279256612880) (lf 107759924707348) (lf 122606218076311)) (node (lf 4228243487) (lf 7822338307344378200092) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029609626) (lf 9298276015816687157320) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099734106302) (lf 14094180434) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1188989886728962057) (lf 3195173) (lf 97865662087176) (lf 1188989886728962057)) (node (lf 1417261) (lf 981883680853614644) (lf 9076870025646728658970) (lf 1417261)) (node (lf 129207314800843) (lf 9150404808059149271080) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 882782501436162060) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175837705) (lf 3359055) (lf 9224065668171392303116) (lf 26939175837705)) (node (lf 102266796671155) (lf 6346436645261274316816) (lf 135253084520516) (lf 102266796671155)) (node (lf 14027432081) (lf 9298086849239174463532) (lf 14027432081) (lf 14027432081)) (node (lf 9372026984762097385646) (lf 17248206870) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 50029859676187) (lf 3162487) (lf 8560172033800502018062) (lf 50029859676187)) (node (lf 1531963) (lf 9372080980121890029592) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 8855337975369133785142) (lf 5973385241) (lf 5973385241)) (node (lf 69827243499579) (lf 1157540564095877158) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1351717) (lf 783712101566103580) (lf 115455969345556) (lf 1351717)) (node (lf 499761) (lf 8043537107742221467678) (lf 499761) (lf 499761)) (node (lf 14832804045) (lf 9372081008709192351820) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 1157552661139882058) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033287691) (lf 3195179) (lf 135249057988616) (lf 5033287691)) (node (lf 1433647) (lf 1144016568389754938) (lf 130852890460196) (lf 1433647)) (node (lf 114912724082829) (lf 9150512894450206359592) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388457) (lf 747686058359308302) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7674638256168252850316) (lf 3490135) (lf 801717707270930444) (lf 7674638256168252850316)) (node (lf 846777897163571364) (lf 7895990169053459496976) (lf 130855440597066) (lf 846777897163571364)) (node (lf 1744981) (lf 7379535394676855488558) (lf 1744981) (lf 1744981)) (node (lf 68727597867061) (lf 1157532866709061658) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 981886983952629915) (lf 3277179) (lf 909805197302775822) (lf 981886983952629915)) (node (lf 1126004373065261234) (lf 8855193845887406506012) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 67626206978075) (lf 8855337977568157040698) (lf 67626206978075) (lf 67626206978075)) (node (lf 1135045110511911098) (lf 1044932980890206258) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1324087980348211239) (lf 810734798842003486) (lf 7453367393773962166294) (lf 1324087980348211239)) (node (lf 2105529) (lf 9297942726354516951070) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 9372026973210245202010) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 1157555961688080488) (lf 3211529) (lf 3211529)))) (node (node (node (lf 112711552966797) (lf 3309875) (lf 7453124193896525578252) (lf 112711552966797)) (node (lf 855780697969049742) (lf 1144027563506122819) (lf 115459861659686) (lf 855780697969049742)) (node (lf 12322920488879407095822) (lf 6715425585324827770924) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16846250187) (lf 1157555955648282638) (lf 16846250187) (lf 16846250187))) (node (node (lf 1252030385236410391) (lf 3228003) (lf 882783596853755918) (lf 1252030385236410391)) (node (lf 105015642841255) (lf 6346382606463792283672) (lf 950380) (lf 105015642841255)) (node (lf 1761367) (lf 7822347324439237607470) (lf 1761367) (lf 1761367)) (node (lf 140204444672231) (lf 1125988427864424474) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8117414157133615939724) (lf 684626312694005776) (lf 11006148628) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 8855247889082935050268) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139083) (lf 9150666026733141884986) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606779068) (lf 945863684692525124) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 57728185999399) (lf 1080956277062393896) (lf 8781559988681230073878) (lf 57728185999399)) (node (lf 125908377215173) (lf 9150422816960100646942) (lf 125908377215173) (lf 125908377215173)) (node (lf 761937) (lf 1157516372826439688) (lf 761937) (lf 761937)) (node (lf 3522833) (lf 1126030759531855982) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1237135) (lf 3391773) (lf 801715503818244104) (lf 1237135)) (node (lf 8560081976655523119240) (lf 927837185984978990) (lf 8781532969282489057306) (lf 8560081976655523119240)) (node (lf 1044953874766045380) (lf 6862972514117985091624) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1892581) (lf 76974471151628) (lf 1892581) (lf 1892581))) (node (node (lf 113810124972175) (lf 3424585) (lf 8559964867118130970636) (lf 113810124972175)) (node (lf 11879686313) (lf 6862891436130552741904) (lf 130853829984306) (lf 11879686313)) (node (lf 5436448841) (lf 7527172396562072010796) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735783) (lf 141302814277652) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84628054144109948558278664) (lf 3408241) (lf 90169483231246) (lf 84628054144109948558278664)) (node (lf 8120639529) (lf 7600842268271616311320) (lf 8120639529) (lf 8120639529)) (node (lf 999917878962176150) (lf 8855355988668131672116) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 113643749955257345633878072) (lf 1125990077601628196) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8191210140627843104918) (lf 756688304778575896) (lf 14093533204) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 9371864809538799108124) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 9298086866831360507980) (lf 8389369947) (lf 8389369947)) (node (lf 2105473) (lf 17248878696) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13490266249) (lf 3326245) (lf 7453367386077380771848) (lf 13490266249)) (node (lf 7315365933) (lf 837769590745808950) (lf 747687705345048612) (lf 7315365933)) (node (lf 128657491853515) (lf 8855274917277769089064) (lf 128657491853515) (lf 128657491853515)) (node (lf 66528037642281) (lf 1157540562351046668) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82209907356971112272592904) (lf 3539279) (lf 90169349013516) (lf 82209907356971112272592904)) (node (lf 12483739827) (lf 6420241635954756255760) (lf 8781560013969997512772) (lf 12483739827)) (node (lf 1728595) (lf 8855419034664868462636) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991998988336) (lf 141297311383574) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 50031738740763) (lf 3277175) (lf 9076680867865308987406) (lf 50031738740763)) (node (lf 67624193450011) (lf 6715326497336932417564) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384981) (lf 7896134305132256542774) (lf 14564384981) (lf 14564384981)) (node (lf 1702429936633724986) (lf 141298385125414) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 160532187676709) (lf 918820090991370268) (lf 130849266565140) (lf 160532187676709)) (node (lf 96718788214909369626001440) (lf 6862963501421172195358) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 9372026966613175435342) (lf 14832738461) (lf 14832738461)) (node (lf 3285391) (lf 111061479882826) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155085) (lf 3326251) (lf 909801898767892488) (lf 1155085)) (node (lf 7449468967) (lf 1117002666804314179) (lf 945846088949710884) (lf 7449468967)) (node (lf 114912724033677) (lf 9298239969427482083368) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803273) (lf 1157532865903755278) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 46731190542357) (lf 3490139) (lf 111060070252556) (lf 46731190542357)) (node (lf 103366442524836) (lf 7896026197850478526480) (lf 127557442535506) (lf 103366442524836)) (node (lf 64327135158293) (lf 8043618181331607306286) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675407239156768820) (lf 909815645750247450) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 15944730714125) (lf 3416479) (lf 1044913186124136462) (lf 15944730714125)) (node (lf 1126004372998078618) (lf 7895981168451274506268) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 67626341195803) (lf 8043699252721969889338) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732084797) (lf 1071954578654478386) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 100617059377319) (lf 963857187447791646) (lf 882787998121885718) (lf 100617059377319)) (node (lf 9445588753034933305504) (lf 8043591150937750011934) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 9372081032898448162936) (lf 14967070879) (lf 14967070879)) (node (lf 3260685) (lf 1157560359734657128) (lf 3260685) (lf 3260685)))) (node (node (node (lf 112161730035853) (lf 3359031) (lf 9076437672385918910476) (lf 112161730035853)) (node (lf 8781505959783715618958) (lf 1135024762163740739) (lf 11141021734) (lf 8781505959783715618958)) (node (lf 131405666967695) (lf 7600869300864496861228) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722466349) (lf 1157560353694859278) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671562903) (lf 3178857) (lf 1044913185855012878) (lf 10671562903)) (node (lf 135801968418983) (lf 7526974227183351070744) (lf 135255903092846) (lf 135801968418983)) (node (lf 65427317907539) (lf 9150512897748741242926) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775308983) (lf 1157522971775352868) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 34636696870935) (lf 774698305241579536) (lf 945847186716147732) (lf 34636696870935)) (node (lf 16980091061) (lf 7896026204447548293148) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356819) (lf 9372062984415078187066) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243729007) (lf 141300398391364) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 89464347826477860678582280) (lf 810742495423397932) (lf 1071939182069121046) (lf 89464347826477860678582280)) (node (lf 125358017413317) (lf 8043681222930297585694) (lf 125358017413317) (lf 125358017413317)) (node (lf 1827037) (lf 17248092168) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 141304022384756) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1122313) (lf 3522845) (lf 82472499068936) (lf 1122313)) (node (lf 3959808045) (lf 1116988373153112110) (lf 115459056353306) (lf 3959808045)) (node (lf 1663051) (lf 8855220874082240544808) (lf 1663051) (lf 1663051)) (node (lf 15638241477) (lf 725164211797442572) (lf 15638241477) (lf 15638241477))) (node (node (lf 13892968591) (lf 3195211) (lf 9224047653772882788364) (lf 13892968591)) (node (lf 16174686377) (lf 6346391609265000529936) (lf 909824988512075826) (lf 16174686377)) (node (lf 5436416017) (lf 9150485875051465343020) (lf 5436416017) (lf 5436416017)) (node (lf 132507191861423) (lf 17247928340) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 828750302635278472) (lf 3506545) (lf 7231925395697705566222) (lf 828750302635278472)) (node (lf 12416639129) (lf 9150395792063801491480) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951382) (lf 9150666023434607001652) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315186392) (lf 882796797234806822) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 270367) (lf 927825091357073432) (lf 950292) (lf 270367)) (node (lf 12819292319) (lf 9150548916650155622428) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 8855419052257054507084) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 17248927854) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110512261243017) (lf 3260711) (lf 9076680864566774104072) (lf 110512261243017)) (node (lf 97318390243469) (lf 1144014369366499382) (lf 7453367401470543560740) (lf 97318390243469)) (node (lf 42336231399437) (lf 7896107275837910876200) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621361844068098088) (lf 1157555955514064908) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 79724190736521) (lf 3277139) (lf 6567788564747913576460) (lf 79724190736521)) (node (lf 64324987412501) (lf 7600833256674315042832) (lf 1044942872938086468) (lf 64324987412501)) (node (lf 1522266157712302146) (lf 9372026947921477763116) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 132507192074417) (lf 1125988427595989014) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10404369013426366930954) (lf 3424633) (lf 127552879132686) (lf 10404369013426366930954)) (node (lf 8254873627) (lf 7895918118056491204636) (lf 8254873627) (lf 8254873627)) (node (lf 14564368585) (lf 9150548930943806783542) (lf 14564368585) (lf 14564368585)) (node (lf 139105067032763) (lf 1107976778603741222) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 125906229502117) (lf 981870486714081308) (lf 90170020102166) (lf 125906229502117)) (node (lf 1564833) (lf 9297933719155262193694) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 9150666041026793046100) (lf 6376087631) (lf 6376087631)) (node (lf 3350935) (lf 1157562556744679498) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42334217707533) (lf 3506477) (lf 1071931485487726600) (lf 42334217707533)) (node (lf 61027123585039) (lf 1117004865827602499) (lf 7231925408891845099558) (lf 61027123585039)) (node (lf 990906280989769868) (lf 6641611587432091074604) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9150666052579048063176) (lf 1157536164438687758) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1243039678521868309) (lf 3408225) (lf 130851279847436) (lf 1243039678521868309)) (node (lf 65424633258023) (lf 9150485859658302554128) (lf 135254024044626) (lf 65424633258023)) (node (lf 119311307530437) (lf 9371783754641110941742) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511255) (lf 1157540563290570778) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85835946946058649289785356) (lf 3539325) (lf 882787994900283412) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 7527055294175667142684) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 8855364999165921312826) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727329366077) (lf 1125997774183022642) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 127005875314855) (lf 1144001175226966046) (lf 115458787917846) (lf 127005875314855)) (node (lf 1613893) (lf 7600878300367170224158) (lf 1613893) (lf 1613893)) (node (lf 17114587343) (lf 1157502079175065608) (lf 17114587343) (lf 17114587343)) (node (lf 3211535) (lf 10805477484) (lf 3211535) (lf 3211535)))) (node (node (node (lf 43432789811215) (lf 3408193) (lf 801717702841499660) (lf 43432789811215)) (node (lf 3288719401) (lf 1117024657037197379) (lf 107764085456946) (lf 3288719401)) (node (lf 131406606491791) (lf 8855247897879028072492) (lf 131406606491791) (lf 131406606491791)) (node (lf 1639371844329504812) (lf 88521021014036) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 12282224791) (lf 3178861) (lf 7231799294908138962958) (lf 12282224791)) (node (lf 135801968320663) (lf 6862900447727854010392) (lf 137455463252086) (lf 135801968320663)) (node (lf 12617996333166656897046) (lf 9371909855430677545006) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1144050661371723990) (lf 909817295487451172) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 52231030431771) (lf 900799095143686160) (lf 945853783786012692) (lf 52231030431771)) (node (lf 1564735) (lf 7600896313666168111132) (lf 1564735) (lf 1564735)) (node (lf 138003676356763) (lf 8855365006862502707272) (lf 138003676356763) (lf 138003676356763)) (node (lf 115457138711704186097745982) (lf 1157560357318737988) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 92919941079177) (lf 927836086473351212) (lf 6567788572444494970906) (lf 92919941079177)) (node (lf 57729259970569) (lf 9371864810638310735902) (lf 57729259970569) (lf 57729259970569)) (node (lf 1826977) (lf 1044923633363648520) (lf 1826977) (lf 1826977)) (node (lf 3277079) (lf 5534653800828964536328) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 40134926082057) (lf 3473695) (lf 90169080578056) (lf 40134926082057)) (node (lf 163831125229612) (lf 837768491234181172) (lf 10335715354) (lf 163831125229612)) (node (lf 12175256455500754599946) (lf 7822230227550390878248) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577798375) (lf 747686058225090572) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 3391821) (lf 7748326142271943819276) (lf 9346855575561)) (node (lf 168228903354419) (lf 7526983229984559317008) (lf 127556503011396) (lf 168228903354419)) (node (lf 16174948559) (lf 9298077842039919706156) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762366017742) (lf 747686058896179222) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 972878685320454280) (lf 3228021) (lf 8781451897892126474254) (lf 972878685320454280)) (node (lf 16711622837) (lf 8043618169236979400728) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 7896044233139708969014) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 17248337958) (lf 2056315) (lf 2056315))) (node (node (lf 1319071) (lf 1143997876692082712) (lf 1044946171204288532) (lf 1319071)) (node (lf 17114325151) (lf 9371927859933582409756) (lf 17114325151) (lf 17114325151)) (node (lf 14832853205) (lf 9298239989218691383372) (lf 14832853205) (lf 14832853205)) (node (lf 2105585) (lf 17248993398) (lf 2105585) (lf 2105585)))) (node (node (node (lf 106507) (lf 3424553) (lf 127552476479496) (lf 106507)) (node (lf 96768634421388) (lf 981886979388497978) (lf 111061680865316) (lf 96768634421388)) (node (lf 100344237589254090412032012) (lf 8855355982071061905448) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404873) (lf 1157507577135939598) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 97316510998665) (lf 3424597) (lf 747674511205515276) (lf 97316510998665)) (node (lf 93091568025198314593222676) (lf 9150359758868735950864) (lf 9224444001326417690692) (lf 93091568025198314593222676)) (node (lf 119861130461395) (lf 7379517380278345973806) (lf 119861130461395) (lf 119861130461395)) (node (lf 1153054011731607728) (lf 1157516374034399258) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 120409073885339) (lf 3539321) (lf 135249460641806) (lf 120409073885339)) (node (lf 105015911276699) (lf 6641584557038233780252) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564270233) (lf 9372080996614564446262) (lf 14564270233) (lf 14564270233)) (node (lf 138004481663163) (lf 11946696754) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 125356406538405) (lf 1144000075715338268) (lf 747680008763654166) (lf 125356406538405)) (node (lf 1548449) (lf 7379481342685233922078) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 9150666042126304673878) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 1157560358258262098) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9887797121271134789642) (lf 3162419) (lf 6051171644292049518604) (lf 9887797121271134789642)) (node (lf 131403519221903) (lf 981897974504865859) (lf 7748515307749944885286) (lf 131403519221903)) (node (lf 12322920488879407095882) (lf 7895990184446622285868) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 9150666052579047833768) (lf 1157552657113350158) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 30238650343447) (lf 3514795) (lf 8560199054298754662412) (lf 30238650343447)) (node (lf 93696104730989123407757334) (lf 7896134284241535614992) (lf 15570206824) (lf 93696104730989123407757334)) (node (lf 120960776315090) (lf 9371846805035894243374) (lf 120960776315090) (lf 120960776315090)) (node (lf 1684415537923154006) (lf 1071945232335880218) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 103914386186381) (lf 3441023) (lf 82471156891668) (lf 103914386186381)) (node (lf 8389107757) (lf 9297942725255005323292) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357895706) (lf 8855419042361449857082) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 13154394180) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1384489) (lf 900812289283219496) (lf 10067279894) (lf 1384489)) (node (lf 1459212463588810818) (lf 7600896314765679738910) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 778329) (lf 725164211529007112) (lf 778329) (lf 778329)) (node (lf 3408145) (lf 141304022384748) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9961448981879765196810) (lf 3522881) (lf 945832893064839180) (lf 9961448981879765196810)) (node (lf 7583703085) (lf 1144052852273938499) (lf 8781532982476628590642) (lf 7583703085)) (node (lf 8781650092566125297806) (lf 7379535393577343860780) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574767) (lf 141298250317844) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963870386419859607) (lf 3342701) (lf 6567734522651896659982) (lf 963870386419859607)) (node (lf 9076653869361651826838) (lf 6420223625954293252120) (lf 945866980207509578) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 9150666020136072118318) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050110474928310) (lf 1157552658589745188) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 86441664369572614550798358) (lf 963849490866397200) (lf 909834881834975252) (lf 86441664369572614550798358)) (node (lf 8523341883) (lf 9150422815860589019164) (lf 8523341883) (lf 8523341883)) (node (lf 138003407790235) (lf 9150548940839411433544) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578824383) (lf 13557309514) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 128104447402121) (lf 1080958476085649452) (lf 747682207786909722) (lf 128104447402121)) (node (lf 12101532535098123517960) (lf 8855419026968287068190) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1810593) (lf 1071945231127920648) (lf 1810593) (lf 1810593)) (node (lf 3424537) (lf 7453115184498247565320) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 1171593) (lf 3277083) (lf 78074452492296) (lf 1171593)) (node (lf 128104447385737) (lf 837765192699297838) (lf 7748434236359582302234) (lf 128104447385737)) (node (lf 128107668906181) (lf 9372026940224896368670) (lf 128107668906181) (lf 128107668906181)) (node (lf 1712289) (lf 1157562552315494408) (lf 1712289) (lf 1712289))) (node (node (lf 11745239183) (lf 3293509) (lf 6051207673089068548108) (lf 11745239183)) (node (lf 11879702697) (lf 7895891089861657165840) (lf 115460666966066) (lf 11879702697)) (node (lf 5436465225) (lf 9150422824656682041388) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735787) (lf 2105364) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 31337759301641) (lf 3309935) (lf 693632415725469710) (lf 31337759301641)) (node (lf 3825639449) (lf 7822194189957278826520) (lf 8781695129655400267858) (lf 3825639449)) (node (lf 135804116164759) (lf 9371765743541136310324) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528306077785) (lf 90170758955044) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 122606218076303) (lf 1143993478645571600) (lf 1107993268392067092) (lf 122606218076303)) (node (lf 8523341871) (lf 7896125283639350624284) (lf 8523341871) (lf 8523341871)) (node (lf 1810525) (lf 9372062992111659581512) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 14093918290) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11342585993) (lf 3227941) (lf 7453286321284087955464) (lf 11342585993)) (node (lf 4094009381) (lf 1080962874132160564) (lf 6567788577942053109796) (lf 4094009381)) (node (lf 1053962173398221003) (lf 9371765736944066543656) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1108016365787996326) (lf 10805673996) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 44531361882121) (lf 3440975) (lf 6125057699778824273932) (lf 44531361882121)) (node (lf 102266796671155) (lf 6420223621556246741008) (lf 137452107808836) (lf 102266796671155)) (node (lf 16174948553) (lf 9371873825534146887724) (lf 16174948553) (lf 16174948553)) (node (lf 9372022478413690945710) (lf 1044923634303172630) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 50029725442059) (lf 3211639) (lf 882783599538503694) (lf 50029725442059)) (node (lf 67624059232283) (lf 6346391615862070296604) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901705) (lf 9150485880549023481910) (lf 8120901705) (lf 8120901705)) (node (lf 1702429936701104218) (lf 1044926383820439590) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 29140078370853) (lf 819740898585133084) (lf 1071972167417741332) (lf 29140078370853)) (node (lf 466993) (lf 9150341752166807830558) (lf 466993) (lf 466993)) (node (lf 16980353237) (lf 9371927887421373104206) (lf 16980353237) (lf 16980353237)) (node (lf 3227907) (lf 111061479817290) (lf 3227907) (lf 3227907)))) (node (node (node (lf 221195) (lf 3244331) (lf 137448081276936) (lf 221195)) (node (lf 3288719399) (lf 927851479636181059) (lf 11006804004) (lf 3288719399)) (node (lf 121509793849541) (lf 8855401018067335692328) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835899593) (lf 1157516373229092878) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7674638256168252850312) (lf 3539287) (lf 107761535320076) (lf 7674638256168252850312)) (node (lf 103366442524850) (lf 8043564121643404345360) (lf 13556940874) (lf 103366442524850)) (node (lf 64327672045651) (lf 7527109347266800336942) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528305913909) (lf 10805788698) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 119859250954395) (lf 3309947) (lf 8781559984283183562766) (lf 119859250954395)) (node (lf 9224227824150620029082) (lf 6420241642551826022428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909905995) (lf 9150485882748046737466) (lf 52232909905995) (lf 52232909905995)) (node (lf 1144052309766652090) (lf 1157552659529269298) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 161631296618535) (lf 837756396606275614) (lf 7748515298953851863062) (lf 161631296618535)) (node (lf 1450145) (lf 9371729702649489375262) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 9298276037806919712880) (lf 14967070935) (lf 14967070935)) (node (lf 3293449) (lf 127554154299496) (lf 3293449) (lf 3293449)))) (node (node (node (lf 94568470151309) (lf 3326259) (lf 8559928838321111941132) (lf 94568470151309)) (node (lf 1071961176731410598) (lf 1117009263874179139) (lf 127554489745446) (lf 1071961176731410598)) (node (lf 12322920488879339945998) (lf 6862999537914772619308) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 137454927306954) (lf 88520216444942) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 1252047977422454807) (lf 3260771) (lf 9529622542) (lf 1252047977422454807)) (node (lf 105015642841239) (lf 6641530511643681980440) (lf 16509747308) (lf 105015642841239)) (node (lf 65426915254355) (lf 7896134300734210031662) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204444672215) (lf 1157562553523453978) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 990895282853224588) (lf 702640711203520528) (lf 801731996492808212) (lf 990895282853224588)) (node (lf 16980091067) (lf 9150395794262824747036) (lf 16980091067) (lf 16980091067)) (node (lf 121510733373595) (lf 9298239979323086733370) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606779068) (lf 1157540566109143108) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 57727112241161) (lf 1116985074618228776) (lf 9076707893861119770646) (lf 57727112241161)) (node (lf 125908377247941) (lf 9297996769550045495326) (lf 125908377247941) (lf 125908377247941)) (node (lf 1056861) (lf 801729253485199368) (lf 1056861) (lf 1056861)) (node (lf 3178773) (lf 1157562559160598638) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1368207) (lf 3440925) (lf 9126969352) (lf 1368207)) (node (lf 8560118005452542083208) (lf 963865983540813870) (lf 9076680874462378754074) (lf 8560118005452542083208)) (node (lf 972891882211803272) (lf 7379481348182792060968) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1925349) (lf 141296639574028) (lf 1925349) (lf 1925349))) (node (node (lf 113811198713999) (lf 3457353) (lf 675616917167456268) (lf 113811198713999)) (node (lf 11879686289) (lf 7600761199080276983824) (lf 11946328114) (lf 11879686289)) (node (lf 7583965261) (lf 7896107278036934131756) (lf 7583965261) (lf 7583965261)) (node (lf 132507192058031) (lf 10805411860) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84628054252200188107210772) (lf 3441009) (lf 8560027918612425900046) (lf 84628054252200188107210772)) (node (lf 8120639513) (lf 9297942723055982067736) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571222) (lf 9371864822732938641460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775456473) (lf 1157562554194542628) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8191210140627843104910) (lf 774702703288090648) (lf 15570108436) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 8043708243428550230044) (lf 12819325087) (lf 12819325087)) (node (lf 6241869853) (lf 9371873843126332932172) (lf 6241869853) (lf 6241869853)) (node (lf 1056895) (lf 1319020) (lf 1056895) (lf 1056895)))) (node (node (node (lf 92919001391241) (lf 3162407) (lf 882780301003620360) (lf 92919001391241)) (node (lf 7315234829) (lf 927841584031490102) (lf 7231925407792333471780) (lf 7315234829)) (node (lf 128657491869899) (lf 9150422822457658785832) (lf 128657491869899) (lf 128657491869899)) (node (lf 62129453998121) (lf 1044923633632083980) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82209907429036952849072140) (lf 3162451) (lf 7453223273088327909388) (lf 82209907429036952849072140)) (node (lf 1482805) (lf 6641602564839673528336) (lf 8781596042767016542276) (lf 1482805)) (node (lf 50033618231379) (lf 9298140892434703007788) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991730552880) (lf 1157555956185153558) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 50031738707979) (lf 3309943) (lf 9224254820455253835790) (lf 50031738707979)) (node (lf 3959840795) (lf 6862900449926877265948) (lf 3959840795) (lf 3959840795)) (node (lf 14564384969) (lf 8855364996966898057270) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140459) (lf 1071947981584711718) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 99517413531813) (lf 927827290380328988) (lf 7785512980) (lf 99517413531813)) (node (lf 1564861) (lf 7527046288075924013086) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 9372062995410194464846) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 141300801110090) (lf 3293443) (lf 3293443)))) (node (node (node (lf 15944059559947) (lf 3375405) (lf 8781559980984648679432) (lf 15944059559947)) (node (lf 7449600047) (lf 1135017065582231619) (lf 945846089486581796) (lf 7449600047)) (node (lf 121509793800333) (lf 9372026945722454507560) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803241) (lf 10805690382) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 46732801155093) (lf 3539291) (lf 115458116829196) (lf 46732801155093)) (node (lf 1499191) (lf 9371765723749927010320) (lf 14093746258) (lf 1499191)) (node (lf 64327135043605) (lf 8855274920576303972398) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675405039931916340) (lf 909811795781828634) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 33537051025429) (lf 3441021) (lf 9224416950041839468558) (lf 33537051025429)) (node (lf 1548349) (lf 8043555121041219354652) (lf 1548349) (lf 1548349)) (node (lf 67626072694859) (lf 8855355991966666555450) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732019293) (lf 1157555958064201778) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 11745435815) (lf 1080950779504255006) (lf 9076680872263355498518) (lf 11745435815)) (node (lf 565315) (lf 8855247890182446678046) (lf 565315) (lf 565315)) (node (lf 14967038159) (lf 88520216551438) (lf 14967038159) (lf 14967038159)) (node (lf 3293453) (lf 1126027460996972648) (lf 3293453) (lf 3293453)))) (node (node (node (lf 918828892453732493) (lf 3522875) (lf 9224011624975863758860) (lf 918828892453732493)) (node (lf 1071961176664227982) (lf 1080983764853276739) (lf 135251071254566) (lf 1071961176664227982)) (node (lf 131406606491851) (lf 7822230229749414133804) (lf 131406606491851) (lf 131406606491851)) (node (lf 68726792233005) (lf 1125988427059118094) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 100615985504407) (lf 3211625) (lf 78072573493262) (lf 100615985504407)) (node (lf 135801968418967) (lf 7895909108658213191704) (lf 137454926381166) (lf 135801968418967)) (node (lf 52232641470487) (lf 9298086850338686091310) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310323415) (lf 1157532867380150308) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 52228882915351) (lf 783705504496336912) (lf 91267250044948) (lf 52228882915351)) (node (lf 12684992669) (lf 8043600157037493141532) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066907) (lf 8855355999663247949896) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827243728991) (lf 1071964474259128388) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 89464347826477860678565896) (lf 837764093187670060) (lf 82471157596182) (lf 89464347826477860678565896)) (node (lf 125358554284229) (lf 9150485867354883948574) (lf 125358554284229) (lf 125358554284229)) (node (lf 1827033) (lf 909815644542287880) (lf 1827033) (lf 1827033)) (node (lf 3293461) (lf 1157562559697469558) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 22541666230281) (lf 3359007) (lf 7231817306008113594376) (lf 22541666230281)) (node (lf 3154485259) (lf 1135002771931029550) (lf 127553684439066) (lf 3154485259)) (node (lf 50033081294923) (lf 9150368779262130241576) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638241445) (lf 1157509776025010188) (lf 15638241445) (lf 15638241445))) (node (node (lf 113811198828687) (lf 3244363) (lf 6567734521552385032204) (lf 113811198828687)) (node (lf 16174686353) (lf 6420178585559972954128) (lf 945853786067976242) (lf 16174686353)) (node (lf 7583965201) (lf 7600977387255553949740) (lf 7583965201) (lf 7583965201)) (node (lf 140203773485231) (lf 141303753916436) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 972865490711134344) (lf 3539313) (lf 97866064740366) (lf 972865490711134344)) (node (lf 16711622839) (lf 9297969744653746339864) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 9298239976024551850036) (lf 1777753) (lf 1777753)) (node (lf 1153058410315055288) (lf 11140382753) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 270365) (lf 1080947480969371672) (lf 16509747220) (lf 270365)) (node (lf 17114325175) (lf 8855419025868775440412) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 9298140910026889052236) (lf 8389369933) (lf 8389369933)) (node (lf 2105599) (lf 1319028) (lf 2105599) (lf 2105599)))) (node (node (node (lf 900812294652559497) (lf 3309863) (lf 9224254817156718952456) (lf 900812294652559497)) (node (lf 103915460010125) (lf 918836583665786938) (lf 882795694166409252) (lf 103915460010125)) (node (lf 59928551710733) (lf 8043681228427855724584) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621357445551554600) (lf 1157562552583929868) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 97316511015053) (lf 3293523) (lf 7231871351402665394188) (lf 97316511015053)) (node (lf 64325524299797) (lf 7895981161854204739600) (lf 107759925035076) (lf 64325524299797)) (node (lf 1522266157846519874) (lf 9372080991117006307372) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 132507191877809) (lf 1157562553255018518) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10404369013426501148682) (lf 3449251) (lf 9530343438) (lf 10404369013426501148682)) (node (lf 94905178124558541550665754) (lf 8043492070646436053020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 9150666024534118629430) (lf 16711885013) (lf 16711885013)) (node (lf 140204578791643) (lf 1157560355305472038) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 98967590600869) (lf 1080949679992627228) (lf 738672810045767702) (lf 98967590600869)) (node (lf 2105535) (lf 9371720695450234617886) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 9298239993616737894484) (lf 8523604059) (lf 8523604059)) (node (lf 3416479) (lf 1044950573076250706) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42334217805837) (lf 3359023) (lf 639588114242846732) (lf 42334217805837)) (node (lf 91277957943850287122137102) (lf 1135019264605519939) (lf 97867675353126) (lf 91277957943850287122137102)) (node (lf 990906280989720716) (lf 7527055302971760164908) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9150666052579048063144) (lf 945844441963970574) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1243039680132481045) (lf 3440993) (lf 9396191244) (lf 1243039680132481045)) (node (lf 65424633258007) (lf 7600977371862391160848) (lf 137453047332946) (lf 65424633258007)) (node (lf 121510330785989) (lf 7600959373956556062766) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511223) (lf 1044923634571608090) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736280084) (lf 3359103) (lf 10066509844) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 7600842270470639566876) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961290) (lf 9371873833230728282170) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658419772) (lf 1157562555134066738) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15503532199) (lf 774711499381112872) (lf 127553416003606) (lf 15503532199)) (node (lf 46734412161093) (lf 8043600158137004769310) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972575) (lf 1157503178686709768) (lf 14966972575) (lf 14966972575)) (node (lf 3244303) (lf 17247928428) (lf 3244303) (lf 3244303)))) (node (node (node (lf 43433863553039) (lf 3440961) (lf 882782497342128140) (lf 43433863553039)) (node (lf 3288719377) (lf 1135039055815114819) (lf 7453367409167124955186) (lf 3288719377)) (node (lf 1071978771065200842) (lf 9150395803058917769260) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1639378441399271468) (lf 84671052595220) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 14429708439) (lf 3244397) (lf 82472901722126) (lf 14429708439)) (node (lf 7010591510958326464662) (lf 7600770210677578252312) (lf 8560235117180634153034) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 8855419035764380090414) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144050661371723958) (lf 1157536165915082788) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 34636696838159) (lf 918813493921603600) (lf 1044932977064558612) (lf 34636696838159)) (node (lf 4228341815) (lf 7896044218846057807900) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855819) (lf 9150512912042392404040) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711701987074490430) (lf 1126007669787672644) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 128104447402149) (lf 954857684640227372) (lf 7231871359099246788634) (lf 128104447402149)) (node (lf 12101532535098593321028) (lf 7896134291938117009438) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1810649) (lf 1157552656710696968) (lf 1810649) (lf 1810649)) (node (lf 3293463) (lf 5682227753418909384712) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1188972293469110281) (lf 3490079) (lf 91268592222216) (lf 1188972293469110281)) (node (lf 163830319906826) (lf 900818886352986164) (lf 135250265948186) (lf 163830319906826)) (node (lf 120410416455883) (lf 7379517376979811090472) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257831) (lf 1157516373094875148) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 3440973) (lf 693631315676971020) (lf 26939175854093)) (node (lf 168229171789875) (lf 7822131135164449013776) (lf 13154222148) (lf 168229171789875)) (node (lf 14027448465) (lf 9371864818334892130348) (lf 14027448465) (lf 14027448465)) (node (lf 9372026984762366017710) (lf 1157516373765963798) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269787) (lf 3277173) (lf 107761669537806) (lf 1269787)) (node (lf 12416524441) (lf 9371864807339775852568) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 8043618185729653817398) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979483) (lf 909818394999078950) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319069) (lf 711654507528044572) (lf 1071967769371164692) (lf 1319069)) (node (lf 516153) (lf 9372026939125384740892) (lf 516153) (lf 516153)) (node (lf 14832853197) (lf 9372026965513663807564) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 16778535034) (lf 3162371) (lf 3162371)))) (node (node (node (lf 5033271307) (lf 3457321) (lf 9127690248) (lf 5033271307)) (node (lf 103365905588364) (lf 1080966172667043898) (lf 115459727441956) (lf 103365905588364)) (node (lf 100344827939109294114947084) (lf 9298077839840896450600) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608430249) (lf 725164211931660302) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114908697043081) (lf 3359063) (lf 97865930522636) (lf 114908697043081)) (node (lf 101716973740197) (lf 6715398548333900709904) (lf 115462277578826) (lf 101716973740197)) (node (lf 14363033811) (lf 7600878309163263246382) (lf 14363033811) (lf 14363033811)) (node (lf 9445818464106941382832) (lf 801729254693158938) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120409073901723) (lf 3187075) (lf 137448483930126) (lf 120409073901723)) (node (lf 138001528610995) (lf 6862945485923151052828) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711884953) (lf 7527172404258653405242) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663447770) (lf 17248436274) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 125356406571173) (lf 756691603313459230) (lf 7231925400095752077334) (lf 125356406571173)) (node (lf 2105533) (lf 7600842271570151194654) (lf 2105533) (lf 2105533)) (node (lf 6376054815) (lf 9372026971011221946454) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 1157562557281550418) (lf 3547567) (lf 3547567)))) (node (node (node (lf 95118293082253) (lf 3195187) (lf 6567680478356856487948) (lf 95118293082253)) (node (lf 131404458746023) (lf 1080977167783411779) (lf 882796793678037030) (lf 131404458746023)) (node (lf 12322848423588720623630) (lf 8855220876281263800364) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 9150666052578913616040) (lf 88520216379406) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 47830836387863) (lf 3539297) (lf 909804098328018956) (lf 47830836387863)) (node (lf 101717107957927) (lf 8043708236831480463376) (lf 135255500439656) (lf 101717107957927)) (node (lf 118761551708356) (lf 8855355985369596788782) (lf 118761551708356) (lf 118761551708356)) (node (lf 1684415537923153974) (lf 1157555956453589018) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 121506572230797) (lf 3473791) (lf 10334978068) (lf 121506572230797)) (node (lf 8389107741) (lf 6862999529118679597084) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439179) (lf 9150566947541339553850) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067049149) (lf 17248583748) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 31338833174565) (lf 918826688061136936) (lf 135249997512726) (lf 31338833174565)) (node (lf 1459212463857246274) (lf 7896044219945569435678) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 778321) (lf 1157509775756574728) (lf 778321) (lf 778321)) (node (lf 3440913) (lf 130852689182830) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9961593097067841052682) (lf 3547567) (lf 1044912086343385100) (lf 9961593097067841052682)) (node (lf 3288670225) (lf 5756068777307456864272) (lf 882803391284674610) (lf 3288670225)) (node (lf 1071978771065200782) (lf 7527109346167288709164) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 62129856700463) (lf 91270269943828) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1253401) (lf 3211631) (lf 7231817309306648477710) (lf 1253401)) (node (lf 1515577) (lf 6641584554839210524696) (lf 8781695125257353756746) (lf 1515577)) (node (lf 119311441748119) (lf 9298239972726016966702) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 90170758889508) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550798350) (lf 981863889644314640) (lf 945863679390810132) (lf 86441664369572614550798350)) (node (lf 4228309039) (lf 9297996768450533867548) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029675210) (lf 9150566955237920948296) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204310388959) (lf 13557047370) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 97318121808009) (lf 1116987273641484332) (lf 8781397861293667696666) (lf 97318121808009)) (node (lf 12101532535098593320968) (lf 9150566932148176764958) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1777873) (lf 1157555955245629448) (lf 1777873) (lf 1777873)) (node (lf 3473689) (lf 7748263089678137262088) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 1237129) (lf 3293467) (lf 7453124191697502322696) (lf 1237129)) (node (lf 6789194545579406164104) (lf 900815587818102830) (lf 107762474844186) (lf 6789194545579406164104)) (node (lf 119310502109321) (lf 9372080983420424912926) (lf 119310502109321) (lf 119310502109321)) (node (lf 9445732885817342951584) (lf 725157614727577612) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 13892722831) (lf 3342661) (lf 7231799293808627335180) (lf 13892722831)) (node (lf 11879702673) (lf 5829873768000938803216) (lf 127555295051826) (lf 11879702673)) (node (lf 7583965263) (lf 9297996777246626889772) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090831) (lf 141301337702420) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 48929945346057) (lf 3342703) (lf 9224065669270903930894) (lf 48929945346057)) (node (lf 8120639541) (lf 9371720692151699734552) (lf 1071972167417954386) (lf 8120639541)) (node (lf 135804653068439) (lf 8043618184630142189620) (lf 135804653068439) (lf 135804653068439)) (node (lf 113643749955258445950812216) (lf 141298250973220) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7010483411371519295630) (lf 702645109250031640) (lf 1126007667169984532) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 8043699236229295472668) (lf 8523341855) (lf 8523341855)) (node (lf 6241869909) (lf 9372081006510169096264) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099197104318) (lf 17248698450) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13490069641) (lf 3260709) (lf 801715508247674888) (lf 13490069641)) (node (lf 3020201997) (lf 1116991671687995444) (lf 7231871364596804927524) (lf 3020201997)) (node (lf 119860593524939) (lf 7379535391378320605224) (lf 119860593524939) (lf 119860593524939)) (node (lf 1908841) (lf 909815644810723340) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398537) (lf 3457359) (lf 6567779557548658819084) (lf 44533509398537)) (node (lf 12215287987) (lf 7379454313390888255504) (lf 7748542345840383574084) (lf 12215287987)) (node (lf 14027399313) (lf 8855392013067104190508) (lf 14027399313) (lf 14027399313)) (node (lf 1974385) (lf 1157552657650221078) (lf 1974385) (lf 1974385))) (node (node (lf 50031738724379) (lf 3228023) (lf 8781532962685419290638) (lf 50031738724379)) (node (lf 67624193450035) (lf 6420178592157042720796) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973286937) (lf 9371846809433940754486) (lf 5973286937) (lf 5973286937)) (node (lf 1702429936701104186) (lf 1157552658723962918) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 160531650773029) (lf 837755297094647836) (lf 127551134302228) (lf 160531650773029)) (node (lf 1056825) (lf 6420241643651337650206) (lf 1056825) (lf 1056825)) (node (lf 14832803997) (lf 9150666037728258162766) (lf 14832803997) (lf 14832803997)) (node (lf 3252619) (lf 141300801044554) (lf 3252619) (lf 3252619)))) (node (node (node (lf 5033385995) (lf 3260715) (lf 7748542312855034740744) (lf 5033385995)) (node (lf 4228243495) (lf 963880277192015939) (lf 135250937036836) (lf 4228243495)) (node (lf 112713566560397) (lf 9150548923247225389096) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899561) (lf 801729253887852558) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7674638256168252833928) (lf 3359067) (lf 7453367388276404027404) (lf 7674638256168252833928)) (node (lf 101167217918116) (lf 8855220860888101011472) (lf 135253487173706) (lf 101167217918116)) (node (lf 64327135158341) (lf 7600896323561772761134) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329169461) (lf 10335821850) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119859250970779) (lf 3342715) (lf 9076707889463073259534) (lf 119859250970779)) (node (lf 1126004373065261210) (lf 6641602571436743295004) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626341195859) (lf 9298059835337991585850) (lf 67626341195859) (lf 67626341195859)) (node (lf 2072701) (lf 97867340283954) (lf 2072701) (lf 2072701))) (node (node (lf 161631833489447) (lf 900806791725080606) (lf 8560172038198548529174) (lf 161631833489447)) (node (lf 2105521) (lf 6862999530218191224862) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 9372063014101892137072) (lf 14967070927) (lf 14967070927)) (node (lf 3178765) (lf 141302814376040) (lf 3178765) (lf 3178765)))) (node (node (node (lf 112160656195725) (lf 3391797) (lf 639588120148426764) (lf 112160656195725)) (node (lf 1071953480082833550) (lf 1135023662652096579) (lf 11140956198) (lf 1071953480082833550)) (node (lf 131405666967755) (lf 7379508371979579588652) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930637) (lf 141296774578190) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1252047979033067543) (lf 3309923) (lf 909805195020632078) (lf 1252047979033067543)) (node (lf 135802505322675) (lf 6715317487938654404632) (lf 16778215532) (lf 135802505322675)) (node (lf 48934106587159) (lf 8043708253324154880046) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204444672183) (lf 747687708901818404) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1302559) (lf 711647910458277904) (lf 882796790993436692) (lf 1302559)) (node (lf 12685058221) (lf 9297969746852769595420) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139035) (lf 9372026955618059157562) (lf 138003542139035) (lf 138003542139035)) (node (lf 140754468700348) (lf 1044942876494856260) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 26940786647049) (lf 1134999473396146216) (lf 945838392905187350) (lf 26940786647049)) (node (lf 1026937276964864197) (lf 9371783745845017919518) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1056857) (lf 882794046778015752) (lf 1056857) (lf 1056857)) (node (lf 3195157) (lf 141303753916532) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1368215) (lf 3473693) (lf 74774575480840) (lf 1368215)) (node (lf 8560118009301034123400) (lf 981880382318731310) (lf 9224254827052323602458) (lf 8560118009301034123400)) (node (lf 1044953874766045320) (lf 7600842277067709333544) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1925351) (lf 725162012774154252) (lf 1925351) (lf 1925351))) (node (node (lf 11745353871) (lf 3490121) (lf 8781325796003048243212) (lf 11745353871)) (node (lf 16174686381) (lf 7895909104260166680592) (lf 137450899849266) (lf 16174686381)) (node (lf 5436448785) (lf 8043681230626878980140) (lf 5436448785) (lf 5436448785)) (node (lf 140203907735759) (lf 17247862804) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84628054252200188107210760) (lf 3457393) (lf 738668411462385678) (lf 84628054252200188107210760)) (node (lf 12416639157) (lf 7822230218754297856024) (lf 12416639157) (lf 12416639157)) (node (lf 1108004270019068054) (lf 8855392017465150701620) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775456441) (lf 801732003941990438) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8191210140627843072142) (lf 783709902542848024) (lf 884756) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 8043735265026314502172) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 9298113888429124780108) (lf 6241820749) (lf 6241820749)) (node (lf 1056893) (lf 2105452) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110511187435657) (lf 3211559) (lf 8781532959386884407304) (lf 110511187435657)) (node (lf 59926403915789) (lf 1080963973643788342) (lf 97867541135396) (lf 59926403915789)) (node (lf 1679437) (lf 9371783751342576058408) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 141296640294924) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907429036952849072136) (lf 3195219) (lf 7748371178268217606156) (lf 82209907429036952849072136)) (node (lf 29140480991253) (lf 6862963493724590800912) (lf 945863681672626244) (lf 29140480991253)) (node (lf 12470404365078758056002) (lf 9371927868729675431980) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 111225898279994892218925104) (lf 88520753315862) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10404224882845128286218) (lf 3375481) (lf 111060204470286) (lf 10404224882845128286218)) (node (lf 8254873651) (lf 7526983236581629083676) (lf 8254873651) (lf 8254873651)) (node (lf 16711885015) (lf 9371900852629469298742) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140443) (lf 1157555957258895398) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 125905692598437) (lf 954848888547205148) (lf 84672461881366) (lf 125905692598437)) (node (lf 1564857) (lf 7600833264370896437278) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 9372081009808703979598) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 1157560357721391178) (lf 3318163) (lf 3318163)))) (node (node (node (lf 24740957921293) (lf 3391789) (lf 945830695786921992) (lf 24740957921293)) (node (lf 7449468943) (lf 981896874993221699) (lf 9224317882944665042980) (lf 7449468943)) (node (lf 990906280989769924) (lf 9372062974519473537064) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132506789159081) (lf 17248141326) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46732801187861) (lf 3318163) (lf 127552744914956) (lf 46732801187861)) (node (lf 65425170161715) (lf 8043618164838932889616) (lf 130855977467986) (lf 65425170161715)) (node (lf 102762089264516544363790356) (lf 9150422825756193669166) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1675407238955171892) (lf 1157536165243994138) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 51129237069845) (lf 3473789) (lf 1125977980356362254) (lf 51129237069845)) (node (lf 4094124085) (lf 9297933718055750565916) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 9371864826031473524794) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019261) (lf 97867340349490) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 127005338443943) (lf 1116979577060089886) (lf 9224254824853300346902) (lf 127005338443943)) (node (lf 614467) (lf 6863008537417445982238) (lf 614467) (lf 614467)) (node (lf 17114587351) (lf 1319041) (lf 17114587351) (lf 17114587351)) (node (lf 3326221) (lf 1157562558757945448) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1171471) (lf 3350935) (lf 693631310173995020) (lf 1171471)) (node (lf 1450033) (lf 1135026961187029059) (lf 137450094542886) (lf 1450033)) (node (lf 122609439694991) (lf 7896017206044386557996) (lf 122609439694991) (lf 122609439694991)) (node (lf 1639378441600868428) (lf 1157562552718147598) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 118208171548823) (lf 3260777) (lf 78073110364174) (lf 118208171548823)) (node (lf 135802505322663) (lf 8043483061248158040088) (lf 16509747316) (lf 135802505322663)) (node (lf 65426781003799) (lf 9371873826633658515502) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310192311) (lf 11007172644) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 34636696870927) (lf 810727102260609040) (lf 882803388063301652) (lf 34636696870927)) (node (lf 16980091053) (lf 9371765730346996776988) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356811) (lf 9298077857433082495048) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186634747966) (lf 1157555959272161348) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 97318121824421) (lf 900814488306475052) (lf 7231862351899992031258) (lf 97318121824421)) (node (lf 125358554316997) (lf 7600977379558972555294) (lf 125358554316997) (lf 125358554316997)) (node (lf 1827025) (lf 1157536164036034568) (lf 1827025) (lf 1827025)) (node (lf 3326229) (lf 5239505895649074839560) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 40133852274697) (lf 3408159) (lf 84671522357256) (lf 40133852274697)) (node (lf 3959791627) (lf 1144009971319988270) (lf 10335649818) (lf 3959791627)) (node (lf 12175202411205714526218) (lf 9297942731852075089960) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15369543845) (lf 738678858970333196) (lf 15369543845) (lf 15369543845))) (node (node (lf 927837191354318991) (lf 3293515) (lf 7231817308207136849932) (lf 927837191354318991)) (node (lf 1466419) (lf 6862900443329807499280) (lf 111063828348996) (lf 1466419)) (node (lf 14027448525) (lf 8043699245025388494892) (lf 14027448525) (lf 14027448525)) (node (lf 140203773452495) (lf 137449758998548) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 972878685320454294) (lf 3178869) (lf 7453286324582622838798) (lf 972878685320454294)) (node (lf 12416622761) (lf 7600878297068635340824) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 9372026952319524274228) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302006923448) (lf 11141390374) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270361) (lf 1116976278525206552) (lf 16778215444) (lf 270361)) (node (lf 12819226783) (lf 9150566931048665137180) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 9371927886321861476428) (lf 6241755165) (lf 6241755165)) (node (lf 2105597) (lf 2105460) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1006739467) (lf 3326247) (lf 111059801817096) (lf 1006739467)) (node (lf 846773498580074636) (lf 927843783054745658) (lf 882795694703280164) (lf 846773498580074636)) (node (lf 44535388872717) (lf 9298059825442386935848) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621361843598065704) (lf 88520215658510) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 114908697059469) (lf 3342675) (lf 91268860657676) (lf 114908697059469)) (node (lf 64324987297813) (lf 8043555114444149587984) (lf 1126007667170312260) (lf 64324987297813)) (node (lf 120410953392339) (lf 7600869301964008489006) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731804368) (lf 1157515274522755098) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 102815008792731) (lf 3473785) (lf 130851414065166) (lf 102815008792731)) (node (lf 103916399648923) (lf 9297870667660967264284) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368537) (lf 9372026953419035902006) (lf 14564368537) (lf 14564368537)) (node (lf 140204578791611) (lf 1125991177113255974) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1026919682631073957) (lf 1116978477548462108) (lf 7231871356900223533078) (lf 1026919682631073957)) (node (lf 1548473) (lf 6715398556030482104350) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 9372026969911710318676) (lf 6376087583) (lf 6376087583)) (node (lf 3449251) (lf 1157552661676752978) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9887652997286160605194) (lf 3506479) (lf 5534662810227242549260) (lf 9887652997286160605194)) (node (lf 97318524477583) (lf 1144026463994478659) (lf 801732000385220646) (lf 97318524477583)) (node (lf 1695823) (lf 7600842279266732589100) (lf 1695823) (lf 1695823)) (node (lf 8855486620552901755048) (lf 1157540562485264398) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1243039680132513813) (lf 3473761) (lf 135249326424076) (lf 1243039680132513813)) (node (lf 65424633159703) (lf 7896125277042280857616) (lf 15570141288) (lf 65424633159703)) (node (lf 990910679573217476) (lf 8855337970971087274030) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 66528440148023) (lf 1157552657918656538) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663781805736280076) (lf 3383707) (lf 909809593067159572) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 7895990175650529263644) (lf 8389107765) (lf 8389107765)) (node (lf 104575551798932480008470554) (lf 8043744288718243676218) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658288700) (lf 13153894433) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282355879) (lf 783718698635870248) (lf 10067214358) (lf 12282355879)) (node (lf 11953868503918762827842) (lf 9371765731446508404766) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 17114587295) (lf 74775447896072) (lf 17114587295) (lf 17114587295)) (node (lf 3260687) (lf 141303753916524) (lf 3260687) (lf 3260687)))) (node (node (node (lf 43432789794827) (lf 3473729) (lf 9395404812) (lf 43432789794827)) (node (lf 7583703087) (lf 1144046255204073539) (lf 7748515314347014651954) (lf 7583703087)) (node (lf 999913480378728590) (lf 9371756731943835041836) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1957999) (lf 141297579147284) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 3260781) (lf 9076473702282449567758) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 7895918115857467949080) (lf 945866979670638666) (lf 9076653869361651925158)) (node (lf 12618104422856315822102) (lf 9298140893534214635566) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 1144050661371592886) (lf 1157540563961659428) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 52231030431767) (lf 927820693310562320) (lf 97864319909908) (lf 52231030431767)) (node (lf 4228341807) (lf 8043618171436002656284) (lf 4228341807) (lf 4228341807)) (node (lf 120410684874907) (lf 9371873840927309676616) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578889967) (lf 1157562556342026308) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 128104984289447) (lf 963864884029186092) (lf 91269800181786) (lf 128104984289447)) (node (lf 12101460473106039078920) (lf 8043708244528061857822) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1810641) (lf 88519813726216) (lf 1810641) (lf 1810641)) (node (lf 3375385) (lf 6567671468958578475016) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1188989885655154697) (lf 3522847) (lf 747672312182259720) (lf 1188989885655154697)) (node (lf 163831125213194) (lf 918833285130903604) (lf 137449289236506) (lf 163831125213194)) (node (lf 129206509478091) (lf 7896026211044618059816) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577847527) (lf 801729253753634828) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 3457357) (lf 8781343810401557757964) (lf 44531361898509)) (node (lf 168229171806259) (lf 7895918111459421437968) (lf 130855037943876) (lf 168229171806259)) (node (lf 14027432137) (lf 8043708252224643252268) (lf 14027432137) (lf 14027432137)) (node (lf 8855513644349823500462) (lf 1157522970835828758) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 17044376608779) (lf 3309941) (lf 7453367389375915655182) (lf 17044376608779)) (node (lf 16711622825) (lf 7896134288639582126104) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 8855274924974350483510) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979451) (lf 1157536166049300518) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319065) (lf 756690503801831452) (lf 111058459639828) (lf 1319065)) (node (lf 516145) (lf 6641584558137745408030) (lf 516145) (lf 516145)) (node (lf 16980353243) (lf 9298276018015710412876) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 17249026170) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1812062219) (lf 3522857) (lf 130851011411976) (lf 1812062219)) (node (lf 103365704188044) (lf 1116994970222878778) (lf 127554355527716) (lf 103365704188044)) (node (lf 100344827939109294114897932) (lf 9371864816135868874792) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803301) (lf 1157509776159227918) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 6493974569610265067656) (lf 3424599) (lf 7453286323483111211020) (lf 6493974569610265067656)) (node (lf 103915996995749) (lf 7379481334988652527632) (lf 127556905664586) (lf 103915996995749)) (node (lf 14631469267) (lf 7896026214343152943150) (lf 14631469267) (lf 14631469267)) (node (lf 1153054011328954544) (lf 1157522971104264218) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 102265185861787) (lf 3219847) (lf 7748542316153569624078) (lf 102265185861787)) (node (lf 138001260109979) (lf 7379454319987958022172) (lf 138001260109979) (lf 138001260109979)) (node (lf 1794139) (lf 7600959380553625829434) (lf 1794139) (lf 1794139)) (node (lf 1144052860663447738) (lf 1157536166854606898) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1368103) (lf 774706001822973982) (lf 97866601611286) (lf 1368103)) (node (lf 1515697) (lf 8043564129339985739806) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 9372081014206750490710) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 127554154233960) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112710479126669) (lf 3227955) (lf 7231763265011608305676) (lf 112710479126669)) (node (lf 131403384938639) (lf 1117005965339246659) (lf 882796794214907942) (lf 131403384938639)) (node (lf 12322920481182758551566) (lf 9297942734051098345516) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16846282987) (lf 141296774512654) (lf 16846282987) (lf 16846282987))) (node (node (lf 47832447000599) (lf 3162467) (lf 9224281840953506480140) (lf 47832447000599)) (node (lf 135802102669491) (lf 9372026932528314974224) (lf 137454523727976) (lf 135802102669491)) (node (lf 120960574963908) (lf 9298077843139431333934) (lf 120960574963908) (lf 120960574963908)) (node (lf 1684412239320891446) (lf 141297579884570) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 990879889489084556) (lf 3506559) (lf 945840589646282772) (lf 990879889489084556)) (node (lf 12685107381) (lf 7822230220953321111580) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139091) (lf 9298140900131284402234) (lf 138003542139091) (lf 138003542139091)) (node (lf 140754468946140) (lf 909834887673495620) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 22542605918217) (lf 927833887450095656) (lf 137449020801046) (lf 22542605918217)) (node (lf 117111747322053) (lf 8043618172535514284062) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056863) (lf 738678858701897736) (lf 1056863) (lf 1056863)) (node (lf 3457297) (lf 141303217029230) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9961593105863934074890) (lf 3178821) (lf 1071933684510261260) (lf 9961593105863934074890)) (node (lf 7583703081) (lf 6346364587667236257808) (lf 9076680887656518287410) (lf 7583703081)) (node (lf 1071978770998050958) (lf 7600896322462261133356) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 69826438094895) (lf 141298384551956) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13745439023113) (lf 3244399) (lf 84671925010446) (lf 13745439023113)) (node (lf 3825655833) (lf 8855193843688383250456) (lf 1044946172009840714) (lf 3825655833)) (node (lf 135804250415255) (lf 9372026949020989390894) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440393833) (lf 141298250907684) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86441664369572614550765582) (lf 1080943082922860560) (lf 107759387836436) (lf 86441664369572614550765582)) (node (lf 4228309023) (lf 9371783744745506291740) (lf 4228309023) (lf 4228309023)) (node (lf 8191345281055680184474) (lf 9298239987019668127816) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204310388927) (lf 17248632906) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 128104984289445) (lf 1135001672419401772) (lf 9076545766473557393434) (lf 128104984289445)) (node (lf 99135754527527676485861384) (lf 9298140884738121613342) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105561) (lf 88519813791752) (lf 2105561) (lf 2105561)) (node (lf 3490073) (lf 8781280757807751200776) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p41595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeaa990c60926420872a0ec6a90d01506e24c847697d310742294bbb97d201d40398bba97d32fa40388cd4a817502c1d553e9a7d21bd2a0cc47708fa198434e541792aa2022a0ac51b27e9504e3de88dca8231edc49953f58bd2202c4a588d282a74fd40a9540f839a098a46cc7bb11b217a2450c5ed08ed214e2ca866d046210fc42988db114150361d593db281721c44aac95712a91fc649f87f0a813184c1f65407867a0b8c15554058ca21c6270bce191c2e0f2aa01c663089d3c2e7858f0d079550060cf93ef0bfe0f2a434c1590576203449a8868a7ff06b41b382c2a7fb187430853fb86ce0a2c1e553f98c2e113a089c19f0225061e0cd8186a7ef0f7c20853f590220eac3dd88789cff39f473f83caa7e720149f8c903108d4fbe0cf8118a7db0e2c1a353eb83360e340c353e98c460042457c8af105d4f9e98a8892a7cb187c30853e392521f523bac78d0b761dd29f0c7770c3e1bea9efc65f0c214f763c685bf0ee94f6e3c68774a7b3252c40553d78f261ab49eac3ab121e244443b53d38f1e1e4c33853d19296242a9e7c92912814f362f488c712ae234245ec95711794f2e48488a392ae228a9e4c84111e724f4479479f8f3e23cc33753c7a72a07129e2c8e10c114f0e30f86f899bf20cc3f9c9030fe5317e3cd87970f2a36bc33d8da8985b1e5c62f8cde98571e6c3cb87951a0633fc3338ce0984f1e6c3cc8c2d184e18a461553c1808a4edc9a2535f88364d7c11047b3906e12d43d988b6a77f01049dec24904414eee9bb882ca77300141074dbb8f361e646dd53b58f66212a3d7c7af0cbe1e5c3ca873d1d924ed41e8930f0aea3e1a9dac65f0f2e1e5439f804506461cf429f93b526794ede9a48848a76b1e6c3ca824304921a84727845708e24c647bf53b388364d7c9a253858f6620da401c169026a020440187d3927e1f4a3d1c7a303914df6169938526f91eae43087ab27631ea40014d358f361e64316862f1a6936ee316862f1b7522be49f88ae940724a444a47af8f2e1e5450187af0e794ebe1ee93ad90fe1e7c3cec79d00054eae42281a70f4e20929d4c3d1098e4e4a415c7b310552396991821a8f5f1ebc4728f86a74f111c1f748e594061e5c3ca88e50e7d12ce1e884b2a74b06ac748d377108123961e8853f11ca3f7c748939291cb0f4419188e5264a3b7a472c3d1064614fc30488e311ca1e9c3d58845116612cc26593111ced4e8e1e893a2915b4d4c45653a3898e12ca9d0c039266d4cfe001933f03551f9649e87e49a5b19fc33d8d2ca73f001c1074e9189963a429cec8cf11694e6e1e886c727254e6648188b2a72f0f4430453958c1220bc49f88e0a72712cc9c8c8b30f564dea9c7c3410e7d4e3645a88cf10c54e2e12881c88f5f280c3cb87950aea1ebc39f538985a64dae304936b053d1e8e41787a310ba0a7a9c3c14b01ad4e160e49383a62a21729c0c7a3105e071a9bfc2d11d614df6169829ea6f72394304537990b64dde49e8820a6eb4dcc9b58608a6e70ac414e47c7927a1f1a9b8c3cf26ad4dbe159936d8c120a749b5c8e526cf240c43047a592521e9299ac02701891ebe191853f266a3b747d48045079e4d9c7e887af04464da6991821e8f5f3b7402285f907920ef49b5821f10921ebc44b9361086a4da29b5c5f907920ef411693699c66058403553679f520f3c2178dfd26c14d9630d8fe0a6c71b646805361879e012420c535b8d524d6a98ccdfd0835317e3cd87972632317a9afc84926bb233c44b535b8f362844304535990861e8c41781c4a6af106444a87a7265b1e940014dfda6662252501c7970f2a198c50187411bfa3e3a79fc2ab059a07226fecf3f079e14fc0df83b5078e0994307860d265a238447187a30f4e20bc4228895009210649ac824b26ae37f29acd31904394d4e49e887ea65b4d4479f4dfd837e0ed41e382650f361e6499682491cc6071c0ed86551f8607940028dfca65b4cb49a953578f321e5416686f51fc20b4c1558f4ca6ab00146f5535380920f3c4218893043a106498cc79b0f2e19ac3368cfc9e7f18347678fa91f4e092c79f9318a687072498fd343105d4c6698786089e7f011447088e30f461e9c4178845268a0874196822304523cfc77a82ab03720b340ed81c298bf317c3338c5c940706fc1da83c704ca198c30787990f2a0c8c98c86f5263e4d4c7d48faf04964c4442287a711c618243cc87951406285c36a8a12a6a70c8c9a7931ea6a30f3c304534f808e4d361e7934b8c12239c9a4c7af0f5a000a9a3c1a92683000c99fc821127a1e7299bc14b00b54c7e7679341079e4cfa98cc3bd076a0d04191860d059a0a8498c8ecf2682012499b5319859a4c7c98c9345808a088298cc2cd26314c7e022824b1f523f441e7931f0f5e20d442481c7043e076c1118229036e3c0a9a1c7a30f431e84001534184963b7299fc049267b18249908220a67724a44225339808a4cde98c8220a66b4c3c19193251d914cce3d3933191c61822997c7990f2e32dc67586c319d94cb63d1882f03914cae37982ed0a154ca61258f92a64f19ac3368dc0a64b4c44991c6092643211449488e2a63f3b243d6804500054c76125931ba6224c660e4931790864c5649f882ea627092c7565311808a092c110530f879e3dfa986c6230de912be1e884aea617124413f862d0d59) (ReplayFast.packedGroup 6 0x368c3618fd50f2a1e5c6d1879b1b3a0f1c1de8d38a8db0a5c1e183b50c3a186c7988fe705ee0b4c0bb53b9877a0f1c3ca879b1b3a1e5c6d18fc11a7319a411e8c9c9a6f21fc1ee48df91be1822697c015184934a67ef8795078e0ed41328f3104963382693c7990f2a36843cb8da307860ef436182cb1a193416405894b0ff131e63dc890e984b046c58e4bd787860ef41654b19801a0312566c3c7077a08e2485c149044619a4027806d1c5d197632e860b0cb5223649b883f922222321d1c3c707864ee20bbc79b0f321e5c3ca878b0bfe17e469d8d371a720e8c69384910a4a18a4697817718f209ec33486af121a1edc445890b107e0ffa485c90b00961e54a2f8b190746349c30183c9078e004c00b80c71599242e3ca879b1a6e0e8c69384910f3234e431487971a7605dc63c86690f1609ec357890b0f6a213c7ea86c31a0a0d6c1e183bd04622dbe0d182ca82ef1e543cd8d370f3234e41d18d270c521e5c69d83c3077a2f5c3618d0502ee34a43338fc105961e6c3cc81b3035a197241fc3d309c105de3ca87991a72517c58c830d032e0e8c69385250f3634dc248946d107e012c031806116de2b34140947b0fb61f743ef87b50f6e1ee440587fb10ee235c0bb810e907f51b43ca87991a721e5c69d8bd70d863414a2f8b19061a1e6c69b83a31a4e18a429284910c0617e41e383bd08aa09041e981a3035a0ffc612889104fe07b43de883e97af1e543cc8d3928be2c64186879b1a6e0e8c69386290a4a12443cb8d3b0f16180c2fc8fd50e16199c49b8d290f722234a3683ff17ae0f4c22a546d8f2a517c58c83a31a4e004c00b946d159951be10281b8a8cb0f1c1de8f6b835a08e25ebc04b0f2a1e6c69b87991a720e8c69386290a4a12443c5830d0e1624cc3db8bd7032e1f745b7805d159a0a040584bd780961e543cd8d370f3234e41d18d270c5214943cb8d3b0f1651d45eb8667159a01846944d2f8f2a1e6c69b87991a720e8c69386290f2e34ec69786c11ed65176a048fc69ed71e5c3ca8d3b0f3234e469786c10f3634dc1d18d270c52180c2fc83c3077a3dac694845500963f543348c7900c2018c5668b6f28fe0c2c183946518493dae33383d51ed50e8e301947d002617fc207862729060f4c3ca879b1a6e51bc694848d0f2e34ec33385950f3234e43c583c3077a5174025843f1136227c3da87b91216253c35783a304f609fc3ad8c79184a1b0ca32545d8f2a51bc694947d0026180c1e483c7018e51745665483a8fa004ca40c5ff0c061032a37d46f1f1d51de1ef84e0a8df51f400987950f3634dc3cb8d3b0c0617fc2fc866928de31e4a368acd28ee1154208804b00c6189c5b7947f09c234ba5ebc7970f2a34ec1ae85990f3634dc24a828103321e6469c878b07922f5aa3fc7970f2a34ec1ae85990f3634dc24a828103321e6469c878b07921b042908bd78e1624c449987b50f6e202c3ee88d502ae02b42f4811d02e201bca1d8bd6a8ef1e543cd8d370f2e34ec3348c7928de51f400987991a721e2c2ff85f907920f0c1de83d307be34bc36085210b2251fc313870b12621ed445c84d102362c640659476a8ff51f400986030bfe103aa3ec7950f3234e43cd8d370f2e34ec1e383c328fa189c3158c2528fe37e4108866918f206b468286c31c0151763ca879b1a6e1e5c69d86671c5e0144a2e547f8f2a1e6c69b87991a7251f4315802b18495176a2e8b6e82ef03643cb87951a761e2c2f883c9076a16641ae85e902ae0eac0bb811d03162f5aa3ed46f290251fca3e546f8f2a1e6469c85ff07920f0c186948328dd52063ca87991a7234bc3cb8d3b0d8238043ca87991a7234bc29087971a761b043c5870b12661edc3ee879b1a6e3e3c3338d290cd231e430185f9290251ec22a84091f8d51ee0258061159a0664a3d548386160c3461280331631520613f8281184a00c4566547f8f2a1e6c69b87971a760f7c69486671bf210247e0547d8bfe17e4270547b892a02c2a3cc3570eb551de5b7806302c951d61ae85990e161d6ca39c93128e3252c4a4546f82362c62a36c60307920f1c03080c6a8d7221c41581aaa8d320a4442c8cf11095196a328d04a8cf19dc1345465835a0b2aa31c7bd10013a5674a86ff1d1551861ec887f8c1221fc77fc93d11bd1a8e71782271dfd1a86351860f0d41517e2ff83c90786045c003811aa8bb17e41e483bd02c9516e19f82aaa8b30f3c0218416a8af3f441258f2a916712d43d4c0031166240c3d454558c3e1a6aa29c33f027d5146010882d0f8324f43e0544fa72a0722a26c7970f2a1cf42bc87aea8970b443d15449878e0ed4007800b04c54d4642287a711c64d42a23c2b7035551161119320a8871e542e98606a88316342d8943c969f0a2c0d6820686a351041aa8351169d51065a4835b16f950fe1d58709282221d2a16c49f285950f69fa8158a83317c43ca9418a8770ed42f8818ca87306740b045878f1a161c39194358bd250d43b854378bd24f6ca1ac95511a150ae0ce85a1285550ce0ce836307120f2aa18c4bd0afd50be141823ca85b0f7c206542b8b8e181aa14c53309b5506e24c85c71cf6506c303841d0a660fba35fc79b094a1afaa13c1cd040d50962f885f3079511461ef85a308a1508e3cd86be9cf7166c2ce83ee9cf339ec73c83caa843107423b541f90e6)) (q (ReplayFast.packedGroup 6 0x12c3cb8dc90bfe17e46d080171b02213c0348e930d8251dc6db484f80260f0c1e387950f3600546268dad040e068c00b8d811072189c3cc8dc7061a14a43cb8dc90f16368c5a78d170d86213c15d4dad8f361e542f883c9076a003400781cd1c72063c67f80711809368e3cb87950f3637242fc83c907860ef41ae835706aa2e7468b8d6702c22d3c09b800d039a301471c807119fd36860cb8111016236763fd89350fb9365e30185ff078e0f0c107840f10e536463cd87950bfe17c41e183b50a220bec6de80df02ed154e2a98dc29b1b1e543cd8603078e0f240628adf0bfe17c42448493091e36ac6c0817508ee111c2064d71849e3cba435c95710d5353e1e483c30bfe045a69cd3f502ad34be49c8d2991b61ffa693d3291e3534063cd87990f2a371c6d68d010cfa3e4a686c35d02b12c663619478929f253c7ae4ad98f361e5456c862916312b663cd879515b23602670c5e9015a30fc46b4cb5984a234264ec7fb126a235261fc7b90fbd03ae2ff85f107920f0c1da80eb27de00140c74c2b902a05f2612c95710292fce0888d0502b12e2e370885d124b24fc492494f9bd60fcc7c542538f361e5c3ca8253129e372258ec0c715bd2c663178c4c95b318ac61c4acd8a161bca52bc7990f2e1e546e586d71b7d253e3358cb484a71e6c3ca8252912b0f1c1e183bd076a0024007940090e71e6c3cc865d0f2a371c5908c4d1b0218bc00d8df490d33d449bf8f3484a7199c3368cb282eb05d43ca879b1b3a1e5c6d182530cd22b3464e48518c060f241e383c3004a2c64103484f8e16219c4a5893085830f0c1de82c0909b10241f5427b87ba51a40d4425382ea349c7ea42478f7a1f8a0bcc3c702ea1e543cb8da30f3636741de8241193a19a435141758f2a1e646d087971b461e6c6ce8175187e18ac0bc8c9d037219a430a8fc084630b3414d417982f206cc11187990f2a36843cd8d9d02ea30fc3158a570f2e368c11882471f821d247e7825304f633849ef87a7878e0ed4193c26505730034134427b8f321e546d0879b1b3a05d461f862b0c22197c7e1824f0496396c0068f2684a71e5c3ca860f0e7e1cf430483230a7e238c3d38845112a087c9b080451f4615ec76b42478f2a1e646d087971b4608c43608d9102f206cc3cd8175078e0ed4a3a86550c1e18641328ce128ae1d243a98795076a51d41e3826519c21e6c3cc81750cba36846ce8c3f0c5609fc18585ff0bf20f241e184e109b6102408d8b1d032e094c33e8f2f048e121c9eb42538f2a180c2f88d8d08ea10ac2ba8f9e846305e40d987990f2a36843cd8d9d02ea30fc3158fc728ea195430c8d2882f31e643ca8da10f3636740ba8c3f0c561e5c6d18d0d03761b0c30a8fc682eb094c02581a30f2a1e646d087971b461e6c6ce878b02ea35c429284910c5205e464e81ad035e34343618357060e1c2c49887b510ce0ae47e3946d0ca505e613d866906b608c435793d1109d05d6129804b03461e543cb8da30f3636740bc801300622b640cc8281092a02c43ed87b5109e05d468681ad193a19a41ad823082eb1e540bc8033163a00c456c87991b421e5c6d186c302e905e612987950f3236843cb8da30f36367430185ff07920f1c1e181790d8634340d68c9d0cd237e408d8e8f163a03fc0348eab001603120bcc2530096068c3cc87951b421e5c6d185ff07920f0c1938ad902f22e2c035859906ba06b46868307109a0324612484d832a21a20bcc603078e0f24062806f04a6012c0d187950f2e368c3cd8d9d0f1617fc2fc83c3077a017464e827b0cd20d6c6e88df90462213442887bf0f7220544a7811b1d1e05843ad8b1d01fe04742ec8eab02f206045f9432784a6026419381ad00d10c9e3ca85ff07920f0c6868c2502eb1e643ca8da1060e1e5c6d183570f363674140819903461e2c2fc83c9077a14a40ba80c91716058461587b510ce252415c8327075621d43db893310e50c9e14b87950f2e368c3c58d2f17e604dc09c8d4f1b2e0c9c2c587569a5f1e541e183b507060dfc6708177039a512417a4c2b8f321e546d083070f1624c4439c70b0c4e20e20bac7990f2a368429483070f2e368c1ab879b1b3a1254140819904a6012c0d1878b0be20f241da82bb10ce1ed43ed87f910e602b408683ab00de03640ba818f17e5094e1e383bd047a094a41cc6030bfe00ac20742538f2a1e646d0879b1b3a094c3148d710c5630fc4858ad90f2e368c2fc83c9077a32743348e2f009e20e2485c60307920f1c01880c684a71e542fc83c9077a094c485883982ca2e2a129d3b928ea1e5430a87991b421e5c6d1879b0c0617fc2fc83c9078e0f0c61f865d0caa183c12986c11b22136c2708409018e046c56c8b1d002a378c6fc944d0e923812129d3b90f3618543cc86550c321e546d08c3f06161974a3a81a30f2a1e5c6d183bd0bf20f240b28b8b06ba16640ca85ff078634e456c8253002634ba129c79b0f2a367424a827f0f2e368c3c583c7076a07b441c883b0f6a1edc4a487dd10ea24343ad80af07561ab4037825304d630aa69cc79b0f2a367413f87991b421e2c30183c9078e031c009802f03da2c7441e85290f7224dc385490b8f2a34e468693b90f2e368c3cd8d9d0c060f241e381ad040a3274063890b15b151d630a879b0f3218740fa86549a731e643ca8da10f2e) (q (ReplayFast.packedGroup 6 0x1e646e386030bf236040548db70d820aec22a817507aa3dc215dc61707d902a63ca879b05761d6c0548d17019230aa427c23d19651d6e21f879b0f2a1e646e38ad90cba001c75340a9887e1e543cd81ad03e6081465983a30f2a1e6c042860307920f1c0618adf009e38740548e08857710fc0d188530f6a219c3cb87950f3637241ae87991b8e0aec68b875b040a1e643ca85ff0bf20f0c1de8e71058a136c427850505da1bda3adc79b0f322b6432e8e8a8aa708b465942bb8d860c1c15d443f90a61ed43cb87950f3637243cc8dc70eb61b0c68b843f19fe02143ca879b0c060f1c1e480c715be1e5c6e48599032a214c3da880b0eb61e646e386c31a2e10fc686805102f22fcc6db85ff0aa64fda21fc79b0f2a2fcc6db8603078e0f2404280c715be226c3cb8dc90b3217fc2fc83c310e6046c2708b2107a60f7c0ba8051091e365c21f475b8f361e5442987b517e636dc30183c7079202140638adf1292202c3cb8dc906ba16643c585ff07861d6c6d1811b1642032468b88730aa610441ef817500a2365e1298dd3035a005462648738f2a1e6c1e483c30bfe046c59080c91a2e180c1e38085018e2b7c6c088731b2e06b40278cb29b471e543cd8603078e0f2404280c715be1e5c6e48599032a17e4686805102f211541ef8cff9b021e543cd8603078e0f2404280c715be17fc1e1811b1bb2005c5904bf38f2a1e6c30183c7079202140638adf1172202c3cb8dc90b3206543cc8dc70bf21b042908cff1a1a134402883d317e533fe3cd87950bfe0f241e180cb19fd365e3ca879b0c060f1c1e48085018e2b7c2ff83c31ba6005c67fc11b1641154ea3a87950f36180c1e383c9010a031c56f88530f6a226c40587971b920d742cc81950bf217c4a4083d307be05d4028848f02ae387421d811d0f5e104c71a85830aa52fce22a817890a71e5c3ca879b1b920d740ca80850f32371c30185ff0bf20f241e387f917e6345ca2f8b210a520c34087810d0026032c0638db715be005400b8c4d1b022f5c0d181ad1966013c270827907a60f7c0ba848f10a52fce3ca87990f36371c3fc8bf31857517c5904bf3860e065429480c9021924ce76b86ff1dc1213e74a8e92907b1e643ca862305d61bd240ac91110791ffe0cb8bf28ff70eac08788750f7f24d43fd416190ea0eaa054c79b0f2a0f1c1da806f0ffd02163ca879b0152213c005800d010a021c67f86a102c24c4c74e41618f2a1e6c054945f1642213c0418c05010e36ac2e0808519fe0e0c002800d1b2e189c005806f0f32371c1868529032e012c3cb8dc90f1617e41e483c3077a0ed46c880db0da205dc38482f5125e24c43df87b5102a202c0be811d02c22e742cc81211a1a359c06482a11a2d213e3ca87990f36371c30183c9078e0ed40628009004e009456c865d1cb63c9c3ffc263049233fa054c7950f362b7c05485f1000a0ed41e48007031e3014004945f16420f1c1318cff00e21ffc7228e3b0496364430f8e628fff1e6c3ca80a900120f1c1da800504c633fc69387df8f361e5430194190d4102a63ca879b15be517c59080a90f73360400b8dea86fb1e6c3cc8795078e0f0c30c86530c1a1854a13869c8153213c3ff87950f362b7c3cc8dc728be2c841868529032e1e5c6e4878b0bf20f241e183bd1072189c6d1806f001600340548dab09120df467f808f180a17043dc839f04f232cc5a78d170d8603243858b9d125e05843df811d18551ee63ca87990f36371ca2f8b21061a14a40cb804b0f160f0c1da80ad0fba1ee43db837f0fbd0df63ca87990f36371ca2f8b21061a14a40cb804b0f160f0c1da8275015a1f743dc87b706fa1f7e49981770e121b4417d40a99b460034037884f1072189c3ca879b28be2c8456f87ff0f32371c1868529032e012c3cb8dc90f1617fc0488093180a33fc1c182750f7202b405485dd091e03fc0ba817f285a20546db87bf0d8224bc38547b98f2a1e643cd8dc7061a14a40cb87971b921e2c1e187dd0fbe1edc3dc893310ee1c2c1d586c306b6345c5a78cb29b471e6c4278603107218f41e383b51b46503ca0c4da3909e1e543cd8adf1b56363467f80751c9d36361e383b5281d213e3ca879b15be517c59081970096313400a827d109e21cc6d187b70fba02c4054806f1b19368e13e80150f2a1e643cd8dc7061a14a40cb878b0c0617fc3fd883b1266043c06c840f0c4e07ac38481bf0da23642427c7950f362b7c626827d28be2c8400a87ff0f32371c1868529032e012c3cb8dc90f16180c2ff85f90be20f241e183bd076a00140038009006a063c602884f01621f743db87fb1266043c6c880dd01b61b446de81770e121c1c28582f50c4e1b04361840b1b6e345c1ef84b70542019c0a38160909f1e543cd945f16421e6430185ff0bf217c41e183bd091e12240ba8dab08ee11f4223840b0c32195430a82cb09c2345c0668db68fff1e543cd8adf0f32371ca2f8b21061a14a40cb878b0c0617fc2f8884f1b46123c244849302ea36ac6c08dd1189a00540888dd90ffe001400380090f7611dc7388939088e36446d6840a9ba31e6c3ca87971b921e646e385ff005650b46db86c11d25213e3ca879b28be2c841e383b504ea09f413c8cff189a32cc0e6884f1bb200141314dad8da2189c3844da38f2a1e6c56f87991b8e517c590830d0a52) (ReplayFast.packedGroup 6 0xf241e1837d001617fc002811916463a1475180ff1bd5243e002840e9217399c72d86ff1cd522e618581ec9137186432a4873888e019a3f1c7e310cf21f4448481f8196164c3ff47b58aee14221bec7970f2a1e646e580850f6a361c3148f8b0f2e1e542f883b506fa002400980850f32372c3da8d870c5212443c58603078e219c570828110e61ab433b847d04d6207a439c7970f2a1e646e58525010a18a4248891311b6223c1fe437d810a1e5c3ca87991b961ed46c386291f161e543cb8603078e0f240628ae10f6a1e6c3cc85f1076a19741be847d103e0734135481f8f2e1e546d780851a0619f445c437d8f361e641be865c8f6b1e6c30185ff0f6a21cc40f840f0c32226ca0c481f8f6a21cc33b80850f2a1e5c44a8ae1092a0a040cc87991b961e2c1e485ff0be20ed40098007005600a40c78c511646301c315830b0a521ab44878911126e1ff4384810f0da2207a44dc79b0f32180c2ff83c7076a103c2068613281e19523dac7950f2e22545708daf0f6a226ca2488b98f2e1e546d7879b1a061a8403a8e6291371e5c3ca8daf11361ed444a8ae10f360f242ff85f107860ed408c818f1646301c0398dd51cc600543508d8d18a1226e3da8085090e1e543cb889515c20a040cc87991b961e2c1e485f1076a004c003802b031e3144603862b00e61ab405789130fc3236c3f048958792180c1e393348f6b1e5c3ca80850f3217fc2f883c7076a19dc33e8d0304d622540eb800f00122c8c69d93e90f6921ce30185f108f9219e3cd87990792180c1e380c5004e009432e485385021254056481f81ba14446df47b58a221ed2408c62b1f15202e77d82291f811fe630d86108f6b1e5c3ca8a570f6a36fa3dec197061a14a40868d2f0e151eee4a887b991b620423dbc3cd28c11ed606f8eb084a7094c5cd8b7f02562ce2129c25317ce048c6b0463d9dba1aa476b450d87be115221fc43f06660cb47aa44d18f7a207a21fcee5065e3afa21bd3d50d5d104604287990f2a35ac3158c2e84a7049c0908c0082f30ccc10f40a983823c9a042c79b0f2a17e41e483bd010a02a40b28b9c815302a404286030bf2094c229817881d7065407542c18a42065418680cb01d704446828154815303ac160879b0f2a10dc6e18577015203643cd87950bfe17c41e483c3076a00140c7850b180a36f406e850c81d71e6c3ca82c1023a10440758db688231e543cc879b1b8e0f1c1da83bd078602a406c940116420c342948603079202140638adf0f2e37241ae8599032a1e2c2ff86c101962fcc0aa87b5101a1fe449887b702221c2c45d80170c4e13446c083d3082103ae3ca879b078e0ed41de83c301520364a008b210c060f2404280c715be0b0421b8dc30aee17fc2f8843f0f72005462688390c7a142c0758dbd01ba30123dcc7950f36180c1e383c9010a031c56f85ff1ba60144a168178887f1e543cd83c7076a0ef41e180d928022c8430183c9010a031c3dc8ade886f02a406c87950f3617c41e483b5086e16cc2db8dab180a02440c744378a7e0b040a481450a7e0b0408e80a901b21e6c3ca85ff07920f0c21f87bb022e10dc59080c91a2e0a840bb80df1b7a202c3cc87950bfe17c430786f50a2103ae2f880d9076a0f240c7879b0f321e542ff80eb001a2c8428586f31b21202e2f880a901b20ed41e482c1029205040c7809108591eee1de83b5068510de05480d9010a1e6c3ca85ff07920f0c08b8e0d086e2c823adc3c3076a0bd431182f8887f14fc3cb87950eb50b0605480d9010a1e6c3cb87950be20f241da818b180a0b046e181230b6e38543dd8b2101b605dc21b80c91a2e10fc772875b8cc61cf221fc7970f2a1e6c6e483bd076a1c6c3908d6705420d1221bc7950f321e6c6e3830d0a521e5c6e4835d0b320654042878b0c060f241e3815510161ed43fc88d3022217a400980a516390b0605480d90f2a1e6c2ff83c90786143421b87950f360ed42f880a901b20f240c58c050f2e17e406e8dbd05821d6c6db84b70b02198c39f42c18f2a1e6c21b843f058236dc3adc0cb1ced10de3ca879b076a17c405480d90792062c60283bd02da04846b3875b1b6e1eec59080cb086e1c6c1a347bb815203646a7475b8f2a1e6c1da85f1015203641e4818b180a04846b3843f0bfe0f0c160850d822e2c82160c7950f360ed42f880a901b20f240c58c050f2e37243cc8dc70f1617fc2fc8529061a037406d8dbd02ee12dc28685810da21bc438d86110aa61b0c26b8d170c2e0a84160455386ba16643ab94730e0d10de3cb87950f3637241ae8599032a02143cc8dc70f16180c1e483c70d8214843ab8949129a25443da87b70f761fe446988bb102217a42688d0d086e05e420e8dab0912121456f8d81018e242c0178013189a2c841858110887f0ef41da8663068d02a605480850f361e541e383c3077a0ed41208cb3087e154c1148e168aa710fc3ca879b010a0ef41e380a90482154a21fc7950f3602a442987b512921e5c6e485990f32371c3c58b1917ae345a054c0a9087e214c3da88b90f2e1e543cd8dc90b3202143cc8dc70c0617e41e383bd0eb611541e983df0c2e36dc360852109a2032c5908033109f08f40dc475b82ea094e04283c7077a1d6c1298e2e8eb702143cd8795078e0ef402a884e84a708f412940a98f2e1e543cd8dc9010a)))) (q (q (ReplayFast.packedGroup 6 0x2c2858577112e349c6088f8b182e34d467d4c178c5618b466c4c118f2e1e5460c8c170e3a304244bc79b0f323f946808fcf112e304e67d8c131a6b18bc66b47b5876a0f0c3da82fb0016393a3dac3c7076a348c1328461108a17fc2f887b50016144469386d71f35340e2bb84c08f6b183c30185ff0be2398c7228e6b08fa092c36b87b50859302e0c0814688c3302c3118f9f08c2340c7cd876b010a1aa47c74d039a46302c0068e6299871e6c3cc85ff0be2358c36a86d31a3e3564174851098431b549b54c0b88c2189c1de83b5068e348c3cd8799078e0f0c1328c211b1a340c6678ccd0c5618a46058cc31a3300ac1074d039a46349a662cd0d0f361e546a9867b1aa930861e383b504ca0ef41a38ee51fca3ce46808c21087e0aac16681c9106e21bc474935b1fb530863cd8799199e3334988862b26b11186230861d1f15212e425872b10de251a230c4610c363e2a230c3b51a6a0ef41a38d8908c11db649f882f1e7d11861e383b51a4609941de8347108a104c21f8c2108c2349c356c3b507860bdc3cd87970f2a334c6688ccd19721c74665841d198a199c6c84461876a0f0c17b87950d5a340c2308f2f0ed634346aa46ad8f361e643ca8cc719a6333c6668cb90daa19e47f04461876a0f0c17b879b0f16340c12582451e9a0b4c0bb8d1f1a321db424386ad27961182610cf391a02308269ac3bd076a0d1c6918795078e39bc73182691cb638fc30e861b06663914735824b0ed6334a691c6210c3e18647278d231e3534969c884b49a47243c1d18f8b1f36348c16b800b1d45348e1e183b51a7630763cd8799183a34d4691862b1a4922d645a84b49b470ccc99c4c2390d20b4c16b8e9e98433fb49be8f54983b1e6c3cc8c21184618a460e4d958c3234ce30185ff000e103a698c6210c3232fe1e383c3273d31069ca81c6983f34c460f862b1a6521164228c411ca63ecc7d48cbf0c3a188c7d18faf0ed602143548fa6997f21147d4879b0f320f1c1da82651e3e092c65f861b1f460e8c4878d95181a304c3148c14997f21147d48f1f04960f1c1da82651f5e31362ff85f107860ed4005851105f61b5a620c8450c0617c41e383b50092313430d862304ca11d47278c410746243c7cf8d931f163e4c78d8cbf06460884421893f105e07140f29354997f1e6c3cb8cbf0cf2333438f8cfc9b2701241e787970f2a33bc676871f0e3a4d7a621c32f289531063118d269863310462186291861313e3cc879515b2313a680cfe504963ce2626ce4f001a3132679c76b0d051b5e3cc87950dad33563cd879919d633a43148cd4997f2b646804c4d908a393c3cc87950bfe17c41e383c3076a0994005851105f6349c7cd86d7989a1b5c36a86d3197d1b5e3ca8799189a05dc36b8cf291fb24fc47e4d039fc2092c79a48978d523f6a422c6190c4233049878d030486211444b8f1e91c318a462348979b2a4f1a422cd0304864c3c660861f0c4218640248da3267a35dc48783a300920c8c1978d891e223d1430488e111ce238c49f88cf125220bc44b884503924d8410e8d931b21368e3108f390c3e3fb4024930f1b463d546c48323267936261e183b51b11368e169944e9b2f23a43044d039a063dfa6cacfa303ca00146f74d89855634ee00582fa9a071e6c3ca86a108ae4c3c66086210c3201246818d89074634ec30488e711c6233c4948897108a105c10f890f1f1e364e3cd87990f2e19b43358d7f9b8a312c3178d7e921f180c2ff890e9a7734ec9b44d919e563f5c1698f489b13012498c8d778e461c8408c4d3b8446182c7e0822903723bea681c60b0c0617fc6fe8417085e3f6c2188f77121e0faa5e0c5f90be2160c1de83b5068e1e5c6bb8d911f663b3c1998d891f46340c69d8bc09a073ea41e383b504ca073c3118d03082136267d483c7076a187430d82651b123eba6c8cf9f00920f3c99e8d8d86663b226c4c76b178135de9878d771f663b3c6c3c333278135de9878f9f0092187c3108619267a0ccc76b8ebb1dc21824470893f105e07140e481e505ae37740038e989ad7182c1f54d678e921bfc6b44d61808a4da25e0c795023233e43908cd2958f19e456380731781317662e867918ad2d2663e8b4900a22aba6a7c6030be2330423d4d3b99961c746684d2f9c6608b47e84d1799021c7c6564d0d8cfe19f40424d059dba0ccc7f24ad595822b5403c8a9a9a071dac7d74ac599fe2a8403c8ac499ff01cc03a8bbe99e336546c98669192d32560ba879b0f2e362433c8c950cd2362a660c60f0c0617c423b8cb295a333546bb867b1ae51f565dd8ad08f4b05a404080030f4a1f5265ac3cf276532ce3cd8795078e0ed4350869b0c42098a433c19501960c24088480182220ff443388008d5f1e4c13f862d0d5d327614680c2920b1a0420b935d120931462e48788989b33049b18cf0985f0b4c19781c918574c5c10d4c0789520a54062476586e21d92602c4972841300624f859d0c0d2fce3c986ac97af067c077818e973b129c0614b9b8b4a1d8a5bfc19d02c92ce6146823c96470d743ac484d8c262132590c0f106260df258ec5eb0bde114a58cc52d0b9a12643034ae18bd232d40bf4adf832a0d4c093815494af147406e810c92a30664028859702b1253615882b722e1252618685290bd23274086437d8a62045a08cc7950f2e) (q (ReplayFast.packedGroup 6 0x3c4609932f196e2c2c25b87bd019a338a44ac3a30f66225c2f8860300de11f41e383b504c60ef444a8d53068e0aac1668c39105f0e8c44b8f1b039201de417893f10863e7c1de83b5068e0f24037943b1b1a225c1e383b500de098c5dc8077044122561d187b3112e02a430787970f2a238444a873f0e7a5134554c3230a7e3aec78f8041196922561d187b3112e2f023d9c1650d5b18647c54411859a0c8c1554165878e0ed41d1806f04c605942088625112e1b5c31380a90c1e180c2f8847d181e23846a98d59112918961e383b5074601bc131879b0f2a187c3508cc11e6a3d446088d5304923fb419786ac882302a41e383b5074601bc131860f0c0617c4208862508fa225c6b88c0e8c4b059431383c7076a0e8c0378263015217fc2f8861f19823cd468182490a2234cc36b44118c4e0f1c1da83a300de098c30185f1082211f444b8ac7181e354c4704411874601bc30f8cc11aa61eca0b2c6d102ca189c1d1806f015217fc2f88625198230446a98411087e340c2bb851101ea051a208c3a300de189c36886251982354c0b28c11076a0f0c17b83c704c61e642088ad31a661b5c60e8c2715521b5460c862d1a892b4e20886d1076a0f0c17b87990bfe17c443485111a421b4c60f41658da2189c1d1806f0c1e0594659862482cb0e8c0378d4f1aa602a43688627078e0ed41d1806f04c617fc2f887b31a06144469986d7155203e405486270be21b442ff8d030a2234cc3da8577183a1b54569860f015215dc2158d03079217e41de8007129e03d4223816502812b4e3cc87971b061c746be47b38c4e0f1c1da83a300de098c1e4860307860ef4a1d834705560bec69986d715521ecc00380c49553092479c47b38dae1e6460c87b30c5218b455447b398321ed43cc87970f662b4a61bc61d0c0617fc66c47b38f6618ac38f8c3698631bfc36f4bc589e6229c48888c0974b1e6c6188ba50c5e18ac6b94ba58f361e646d3862d1ae921165d28844958f311444ac5f10c060e8c037847d079250ec6998895158e303c5de8ed702d23a9a563c3c9074601bca1d879b0f2a35ec5638ec91d4605a45e24d7b879201bca1d87971fca3b747568fdf1fa205a43a48bc29af318649b24d7191c235662bb842c9aab32f43cc879519de1b546754d538152183c698c7970f2a15d439e492b920624aa674c7291287240c4a14ba58db23072554cba500e22aa2607c79b0f32303c675862b19d133ee3cc879519de1b4c67547af8af61eba395c9470e5502a6054862319f6003c2304cfb815217c42ff86230a120754301861d1f1617fc4228cd98012103a54fc07500f22a7a623c67b1fc131167c586d78f321b5a618c79b0f3230c260fc79b0f32307a608c60f0f2e1e541de83b506860d04408c57b0e791ece3cc8cfb184d02a61d185ff0be202a430f861b112e3044271850b197e204478d860f0be2180c1d1806f08fa2384216853f1f163e1c1e887b3038a07940038dea90230e8c44b806f076a0f1c13585f10c0611f43cd879919d233ac4088c0e98230e8c054861f112e1e643ca86f7059a304261cc7970f2a33bc6768cc7182f1c7c7cf4c1586464efa609c5f10c060e8c037847d0c1e1e5c3ca842d11c233bc6768ce7265e1c747f548e9877a0ed43d7834691c323847c940a981523e6a41bd323277d1b5e6098c17182a18a460640a98bfe17c428483a300de0f1c1da82630152225c36b82cd1f263c6c9c5883710de23a49cb8f8697db1e6c3cb8ce90cd233b244bc2491ae102a61d185ff0be214243058619112e02a41668cbf1e3609240e4882f127e210c5f681b9074609240208c33844608725f6c3a300823e3c10e82291de121163cc8845186502a66ca8619078e0ed41d1806f04c61b5c6988bed183a30e40544bed84923c9a44bc5ff0be214241e183b505f60f1c1da83a300de098c36b88970c3209242ff85f909b61e641e383c3077a0ed47938f231e62311c73f48e188b23dfa422c799108a36ec4704ad397da33640388ad298731e643da86d50db23112054c7990f2a354c3da80a91871354e36a86d91af530ce4228d7b0c5630ca69dc3cd1eb920860d586091dfe208269ac7490d5229d22aac5550ee2232c46d895e91c71d243048729279e238a696c79b0f2a2b4247fc92911fd349e49e8821034d348e98a88809a030fc40ed865c92831cac999894098271e6c3cc8c1299f718ac6a24c4f9eaa0b4475a4c4d8662512a611c3310f45118644b8f9a874711841d18c4d0c461e54307879718461cfa626c3b507461e54307879708c21cfc39e87990bfe17c41de83410af2393c005875b0a161bda623c4cb0dfe36c2622cdbb188d225e7c384ef1d4521163cd8896874721142308e4f0c1e1e543cb873f0e7a0e8c7c98c23078e0ed4132879b0c0617c41e183bd05ee0d042bd8475001621a40bb8d2d189a3e6a1d1c7950c1e1e5c39f83a318470cfc3d78f1a921f115c12186a0874718641e183b505ee243c1d18f8b183a002c434cc231d3a21a416a8f1098331ed43cd879915b21c7c6138d630c5e350a56cc79b0f321e5c6bf4897988a36ec6bc446188c221160068e4e8f6b1e643ca808515b2313c3168d8488c3348c23088450f6a393c44b82cd0de2340c6938c119e363e1c1e8944e912f186c48783a3078e0ed4132879b0f321e542ff85f10dee) (ReplayFast.packedGroup 6 0x8b421a867492af0cfc154494ba73a12c24a4c4b1127f22b41ee493d855a0aa249ad35d083524a6024891d87a24d2a48bc6ab18f2234a400c527100124460ca943c82a706540a94905832a51022c3c37b0b0d240e1e789048aa71e3c2a948f5832e252240fc523103d0b062c982c091db01dca0c48678a46219a46dc19714ad233e3c78b2291970c5c9fd487d8f3250121eec3cd07b91c2e3c8870a8e131e443844157832a055a0aac19502a905660ca81588ee31e343b847738f1a1dca3b7c78d0edd02ae0cc80aa87af0f341eb43db879a0f6a1ecc3cd07b11c1e3c887068eab1e3c3aa40b1833202c2056c199015904460cb81108217065c085410d832e0432087c197021d1d5e3c787568eb31e3c3ac4417879e105a20cc3cf0831106e1e7841a8d571e4c355486d90fa21b242cc87d10b1204e43e88129187236c46548a991b6230a447c8db115121be46d888e903b236c40e400390de000a432c86f10c91fbe43787ee8f9f21bc3e74807919e201a3fac8cf0fe91fb646787ec8f9b233c3e647c5919e1f12453c911114d227e488889e917f24d445f48bb926a22ea445c935111523264a588c8918f255c46348eb92062472402c90310091fae48187ea91cf24a447a47c992521f2246ec93f11d91f0e49f87c291af24f448b48d5927a23aa304c8e70c1117a646e85e891a7235c2f448d191aa17a243cc8d30bd121de46885e8875721e41d547b190ee0eaa001c7b100052c863cd80770f2a1a6a2aac78f0b6a1c742c5855489630f4425844b587a212d20bdc19302f505f60c9817c815f0664057417f832605fa585c6630c491abe24886ae95bf17445eb4ad38b8e3012566c79518a12b1e3cb8b9a8ecb1e5c3b24aa983423272474c1a117390df60cf837c91c30d84a1748538332214a45ac58d15bd1f7e03b87de912f14cca164895862e2d3a228c49f08a121ee18b93fe90eb343462f40c78342031a060c1a1018102fe0d080be818b068406240c38342030a0afc19d02bd058e0ce8162831f066c0c7418b8336062a35ec79b0d791aee3cd86ba8d731e6c35c46b78f361ada438c7932615046e0cf811a822b067c08a4117833e045a3b3c7970ecd1c663cc87188f131e543c447178f321c5a38ac7990e291c4e3cc87128313066c0c4418d833606323c3c7950f0d1e163ca87848f071e543c147818f2a1e023b1c7970ec51d863cb87608ebf1e5c3af48618342301a42ac19f164107ae0f583ab10ea20ee49a883a908b0a7c3d6821e905f1d1c3a14811875617a4a09887a8fb321c41d547bd875621f443d47b5853e08843d6d3f110c111fe30488e7119e1eb402483cf000511e6024934c84db11fc2f7847884cf099c1d8826c8f6710c49b847a592ae21523c5c6f505e62b323adc0770f321e5437a82cd0eb503c603b87990f2a17fc2f880f08eb71824473936b119e35dc45a46ad8f2e1e5439f465b8e923f1a312c7970f2a20421d1c8cf0fb1075603b879b0f32180c2ff83c70786081c206865a82cb185416540f1a6561bd2054c8450f6901de0b281d501e205940ed80a9074601bc30786030be20f1c1de83b504c61ecc1a186ad0c4e1e2c312875b08fa225c3d288e11e36356403b81c48f4b1e5c3ca8cc719de33b465e871f189e3ce2312c0f10f661ab4313878b077a0ed41a180a9074601bc2ff85f10c3e1894660851105ee340c21f478b997e059217bc3b507860bdc3cc85ff0be221a428881771a361b4c69040f182ca07543c580a9074601bc30786030be211f407888e11e36354c6ac88e905560b3441740f187461e2c44b85f10c0601bc23e83b5078e09ac05481650c1e0f0c3d28d590f7a03c43138d1919a91ef630787970f2a0cfc39f47a587461e2c44b85f10c0601bc23e8797076a0f1c1358ced0f2a33bc1de87a5068e331c3de871f18ae2fb47ed47bd877a0ed41d1878b112e1e941a382a928ca05923d2c0a90746183c3cb87950e7e1cf4a268d5315511e2e0548165074601bc307860b0bfe17e42f883c707861864310861f197e083c28884c1097a00ac27083eb180a32ca1e4c03f0f4905961d1806f078e0ed40b2861d0c4209a41e48c3718890f260b286210c3a0e8c3c581650be2180c1d1806f0c4211f4054860f0792356461b88e117490f261de83b507921ecc1a181650be2180c1d1806f0c4211f421f8cc51f250f260b285f10c060e8c037862108fa187461b83c91aa623845d28f8a8793059461b83c7076a0e8c037862104d2187462281650c4218741d183c90f17093c7e143c982ca02a461b85f10c060e8c037862108fa188c30783c9077a0ed43da8ba511c201e46868d591a0a3f84a1d83471986309c3168bd882cb05943c586ad0f6702a430787970f2a0ef41da873f0e7a15e41a046ad87461ab444b85f10c0601bc23e83c7076a098c054860f0f2e1e541e183bd06861ecc6ac88e119de33b46638f8b0e3e186c7f682f71aa91ece1de83b506860e8c35688970be2180c037847d078e098c3cd87990f2a10fc6638ccd199e334c7c5882f0cf21b546bc478b82ca02a41d1806f0c1e1e5c3ca86030be21ecc23e88951ab203c42bc873c81e317c430183a300de11f41e383b504c6225c4708f8b0c3603c47d78d931fd903c62f88603074601bc23e879919d602a43c583c3076a1b446aa8cfb05f630e467280d90542))) (q (ReplayFast.packedGroup 6 0x21a64348fd10f321e5c30a8fdf1ace3f0a434cfd11e0608a46b041778c1a34c41e383bd076a05dc5908d59068e21a421f800b04d23e4c662ccc5198d347e69f86791a9121a60bb886898fb320c643866718f931fe30b8cb90d4631fc642c2cb055131fe1de83c704720ed41a3879b0f321e5c3ca83c3087e0b0c63f8c89190632146438c650cf24cba65cc447085105de65c850502ed308621f83bd076a0d0c3cd87990f2e1e546a18d471a92351469e86671fae30847a44cb980ee1e643ca86f302ef18343cd860302ee003c9ea88ec988f185c16548698c1a34c41da83bd1ab20d1c15585ff0bf203e421484bd05ef0f9427041778c1a34c403b879b0f2a17fc2f883c3077a0ed4006800b27aa0bec288869d098215dc1a382ab10d210fc17b81771a3e311c65c544f882650eaa26c24f082d512e3a988109adf1e6c3cb8d6d0cd235ba78fc0091e3d5106197936aa87b024c23b4fdb8cda08727d4c4791f5138661e383c3077a0ed47ed82291e151a8e3518229045a3862a1dc4791efd0d6e1ad8810a85b24bc4aa877099bb0f1c1da82650f363dc47988fdf0862092c66e490f879e10c40248d970c124ed49ae821d0836243c6868f6ea84f3ecc2188f769a7306541ac80551a7150860bd84d10bd150666e18674921f1e6c3ca8049043a243c20d541391ae237aa07cc3f1035502e0f081c4a80b4edc99a5401856e06a249ac04912694d7e9af829c882f012420b53ff83c2069c9dd81c4a7f707149c288f0a7ef13bc61853f5859a0ab41534d9583b6394a20bcd95082d4fc60068264a7d30f4499853d580ee1e6c3ca83c7076a099413184710d352c2e111821a8d5b0ef41da86ad16160d0236dc6ff0db54f460b480809b970f343cc87970f2a182446f888526ee0f740d584c70d8a1b1c9b28dca9097212c11053cd9286211a9dcc4c712954ece2ff85f9096e135a9d6c251038912be26384aea75721fc1ed5397849607129c8d3ab043d24d6110893510914e36125944ea7034e140e4537f849607229bec54d09694de633c8cfc9e571b74495937a9bbb0f4479548b19bba22c2666c4c7099a3a1a663ccc70f361e546668cd298a300dc62853659f761dac7de4ccd8cf233329b1cfcf0ed63f2a9afd38d09654d6e0d39355a702208a99cd31f038d3916127824b1c8931763cd879518b934b61259320994b31e44ae4c618092106a62ecca118ba3182650cd0d0f361e54650867b1949336e3cd87951a5a343466b867919b54cd601d821ca6674ed4110532f8d863f7a104c3c7078608440048208a6571a643c45329862a1c5a98dc19911a6234461f87bf015e0e9408853138b4e0d8c0b1530b8b36160a8b6c36d04793f0614486ba9f4f0e5c0c64f9b80660c7408d4f558d52370c3394f5188b2093c7064e4b9c92392c3034f3f8af212fa79cc6ff0c65383602483cf26624cec50188ff1c193cd615482a706460b3498d4f2f850e031a753c5d308e93a967538ea507953cae2778cd49e4f14c408d4f1184964f1a77fc4ef09613836706821c9bab10c46ea4efb898614fc25f4ed385a6071a764ce05072a3b243b34ecf85ae071a764c5eb0f113afe2bc84c099d7088c6754ebb87720efc1624eb585aa0a7a098d3b1100a04c2758c36705060f2a715c7450e7e167c6fa4e299c5638a41e54ea39da63b441e54e9f8a7e4d8274ec4c70d9d3a6637f86ca9d2b08741118e8f8372076c0e24e8b8942508a742c4c722d939de15f8cc29ce314dc08b4e638942396e14786ba9ca70ab40dd4dbb85a6071c0ed8dba9c7f24ac4194dbb9b7606ea71dd3cd0ab138e63a9858b102138d60e392629c67502c3b94e2f862e083a70ec6170d7e0a4c14781b89553128c5544b23899a2c8a70bc22d00b136566ca88989c1b105c33586809c131024a044e058e861cfc1ca8acc9bfb1d146fcc73d06ca1d9a6fac36b0ecd37ae18a87149bc720946eed33b043d374e6e9821e9bb3076c9e34dd58832374629f8dd09ba70c8c3a24dd1897e130c1ee4dc983ca071a6e3c55f0ad6181a6e1c8f311bd36fe05a80649b7b4eb41ec4dbb855a0a6a6dbc049079e4eba6d8c4a10d7536be35486349b5b05040ce815d0c0d36ae26584b087470e8c4244da78e2a19526cad3b50439364e18688109b23077c0d34d89849e08726c2c24f2641360e20b867d0ce535fe16b81c89afb20741d54d7ba822256a6bcc249039135d62318d71914e234a6aac4c307dd354e309940907d614ac2d186069a9f195c329831f1a6714bc38a4d218c26184268dc1df278d3466124821c99f708a40d54cef973a1dca672c61704463394675c1db03713396217866b07d60fc431a4ce387e6405a66cc6ff0d99252e4a5860899ab03fc07387f32761333e9a488630535330e19c82a89983234c41f83fc997f0acc14d4cb78c2e06f265ac5ad06e22dfa659c8d710b5327622683ee98bf0e4c0c74c5181360162627c229184d311607f80d0987313bc8d94c3789920f72613c1e9034d307e996879d26764ddc10f8c1d835624f6191893c98274e744144c118f9a2122607c36f0ecd301e1578c06929313244a44c07853630169bc81aa85d30ba4a2d4bed865a21125ecc32d17af0a7410f8bc1855a088c0de46df8dfe4f1449286de97730d8411e4b9d91b2257a5cdc61707dd2d3e37f84cb0d992c8e21883dc94af) (q (ReplayFast.packedGroup 6 0x1dac08c87490786184c30a8f711e0e0f3446f937726a6069c68083d885ef3eec1e882f68787021408c86a90cb50bde46f88f30cea08ae3a48fe681533e3c0bb860d0f2e1e54054873d08560f0c2178fed04563c3470c82f6878701dc3ca87990de6138c3cb860d01521cf40bb8fbd1f1e10ac21783c31c3210fc1e88613098910fe3ca87970c1a02a439e8177085610bc21f44c59eaa3f3a21fcf771f7a0f447f584c71a6d0f0e3ca87970c1a1cf47de83d10c2e3ddc9dc8fea85ef3ef41e88f551f9e184c7bb8dcb1fd502a617b80a884573ef43cd87990bfe17e430b86151eee135c7f58fcf098e1aa437f8db281531ab421f853f1f1e05dc306879b0f2e1e542fc85f1078e0f0c1de83b50b021cfc3d780a91e463a8c115933b26620f347b286170c2608e477b8fb70452093635489fa84570c8c0bb9345049e003472b40a9864613141e883230cee1f7c9e2937b11ba4e641158ed70c7a3b7c4998f390c62076c1f887970f321e6c6e284b52736138c68982a1015108ae1e8933126764dec9cc8805008a12d49a284b3043e04d409984ef09d6093c1268593045608b4114817f102e4f640ac84c909963c1c30b8f708fbf184c30a83d126f64cc49cc933b0fbe087c1148eed27463c1a3efc04509663b0c2638ede898b3b840228fe7098a184c30a8f731e12131c11488b10965131602283d11f964dec99886a9100a4e6499d8085026a04cc259821f070e170c26584c5045608b43b8941702b11ab60bb860d0f2e1e542fc85f1077a0ed417b938f0b010bde17b8f9e887f14fc0bb80770f321e5437984e3087e3ef4312c3d11a4910fe3cc80770f2a1bcc0bb85ff0be2142c30686ad00ee1e643ca82ed0de90bde306862483ab13bc69241779f1e18342ff85f9087e1f7c17b81770cee18346988797078e0ef41da834711da3e7c0ea867b100608e44348eb704522f3c76f48699f2e0ef43cb85f90e922904471812328722df2401c6170c2a34ec9e0863c83ab183469882f711da3e7c1da83bd068e05dc0b381d50f2a0f1c08c86670cd21d240ba8c89083a08f403182531dbd0bde0ea860d1a620ef41da8803068e0bdc20e886911db36343068d311f3d21a63cd87990f2e180c2ff83c7077a35946b18d4d0cda320c11c81af0c2e18540d98d090d863fac7e3840b18310bde25f860d0bfe17e417b842a900718342ff85f9087f15dc66382f7097d05de0ea81770be20ed421f880311da21a43068d310f361e5c601890b0aee2fec38e8f9e92171e6c3cb8c03077a0ed41a38ee50e3e2f82476c43f0fbe19dc3068d310f2e0f1c1de88ed12163b9431e86151dbe08e475b874904522eca485c8030fbe19ec47681770c1a34c43cb86030bfe17e42f883bd076a15dc6638141028e130425f83430a220f9441e845527aa018c5e18669174d23b60ea81770be20ed44344803887e1f7c33b81d502ee17c41da80850232199c0ba841d100621a6048818e9007021408c866702ea19a43ca83c7077a2ed411c823d00c618540a0863c887f05dc3068d310f2a17c41e383bd076a04740c583471006021408c8be70cd210fc5da88690551200e3068d31076a0ef408e834702ee17c40c587df0f361e5c4018c03182e2f82434c1b30471200e1da83bd023a0d1c2f8818b0cf63e7c19989c51b0d1f7e30680770f361e543ef869d1f251f7e3ef860d190e331c1e383bd27aa34f4401823911d9200e0ea8cc50c2a183469883b5190e331c1de834710d21e643cb8e5f1cde200c733890b0e9235a2434c7df03aa18346438cc71a6201dc3cc87950c0617fc1e383bd076a0d1c43493d511da08e430b8615036634ec20582a903ae002437a894f184123b62fc83bd287201aa434c06f0f36180c4764803864607543068c87198e05dc698879b0c060f0c1da843f18fe0aac17d81d711d91f7e0ea8cdb0a7e18346438cc708ae05dc69883bd076a21a4037834718fa1f7c12193d5100610fc0eb82aa90070f1c1de823d0c0601bc06185f902c634144018ed916923852682c3c7077a08f47558e11169308b45a44803807e200a63ec3c7077a08f41da83470be2062c7568edd1a5e05a46828baa90d318346438cc703aa34c463e886908e2393a434c3c7077a08f41da83471fca3b746978fe11a0a27b44344c7d878e0ef411e860d1a620ed46438cc7068e01dc3cd87970f2a31fc69f93d50d3a3f446978c7c9a7f1e6403b87950dea0b343068d31190e331c63f879b107a34f434e8edd1a5e3d3402288449a7b1e6403b879503ae1bd266dc60d190e10aa663c5770855321e0ea8c87198b11c47c94c878c06075420e84c102ee183403b879b0f321e542ff85f10a2223b437a81d727a90e8e1d1808098ff01dc3cd8795087e20f49ea869d1a092f3e3a48c8696432f745e780df15e51b5e9a983dc83ab183469883bd076a35641a3860d1ab22c8469883c3077a31fc662860d1ab234c421f82a9055618346988d59164234141e383b51a7a1b5c0ea894f19b6075c13241d58f361e6430a81d503a2197236bcd3d0c1a2c8468283c7077a0ed4002800904d2391436b8239198d1b5e30a81b11f3e1b5c1998ed69a7b18345908d050c0617fc1e383bd076a102c2068615000a08e41348cc798ba38641998ed904523ada662c3b50c1a2c841e38cc7064e331268fcd1f1a85331e3068b211f25) (ReplayFast.packedGroup 6 0x3e7c05480770c2225243b583c7077a0c9c11c821304f608ac3cb86ad19450c9e7cf89490ed619dca1d879b0f2e0f1c1da8fe70e92253c6e0842310ea0c9c32d494f8cee50ec3cb83c7076a1aa433d867926c651d41328ced084633da4a4c67728761e541e383bd076a021408c81750cd2107c2108da5195e343411c8cf904ca51d41e149339f3e3e5c1de83b5068624cc7cf832f1e7924ce3a487971482238a13dd43b083e108c13d490f888e2132485c3cd269523b62e183872869038e3f980e291631cec09f487f856618f2434d3c511ba36ba428cb3301b62bb241ccb2b01ba2b9a405cb8717e204846a548038af205023f1cb251762049c5d547df896e15fa20bc07300e2105a0bbc1771a1d1ede0ab87af90a630fc407443f83b618da0bac43f02e909ee3cd879704f6325c6568667195509ee111879b0f2e4c9c13d47a7861a14a43848bf318f224da3c5c1e503891d6e19982208daf08a40d346a385a20a6a324d3b5043d180e9a08d908bff0f346cb45f98f361e5c0428cfd0e3a33d22f8cd5f02422e62275c03f27a11316020933c87af1f4c03f41778cd231b2054c60d0f361e5403b81770d3a1a6c05486030be250f213dc79b0f2e33c20bbc17707ae192441c41f3a87201b20bbc0a91efe0f5c0ed80a90c0617e42f883c7077a0ed40bb86130c2a113c7c7823903e6214403484750d4631740e6826483e70ef41e38239079e1e643cb8fdf1e063dbc2188229193607cc64c42098fc60ff20f9c6c30d8209ea0bbc20909d60f5c10481b10c0602a42fc93f9035e185c0f984c51fa23dbc21886d70bfe18a40bb45ff8f321e5c6cf8669193113167c781f307ae08240d88603015217e49fc86170f361e643cb85ff0d521b5c2628d151b8a1b142708db48daf1e6c3cc87971b3636643618d0a83e7180c05485f904124fe430b83d71faa3f7c36b86a903e6337236bc79b1faa3dc470086a908620fcc6b6420984120f5a023c047083519be21887b688c3504446843e191ce19c21ebcf8f07ae02a4230860d0f2e1e54987866f0e7e0c8c1f08d0d1de208a447243e187ae0ef41e382390152180c2f884751f1e11843cd87970bf20f846518da90d5219ac6c5844f0c26202a1f0c3d7077a0f1c11c80a90c0617c423a8f8f08c217e436b866d192a113c1f08613174a202a36bc3d7077a0f1c11c80a90c0617c423a86d708c119be1eb83bd078e08e405486030be211d47c784610cde3bd411486d78f4e3172356c79b0f2e1b5a337c3d71f1e11843378d0d1de20124114821d26761ab236bc1190cf232c2356c0a9261e4cc2337c3d7077a0f1c11c80a90c0617c423a8f8f08c217e43378ca110ea38643368749192a113c1f083e5174a5172337cf8f1c1a118231ed37b095f4d9c14d43d79f1e02a430a861708c2513c7d186a907ae3e8c30185ff08162b621ebc0a90c2e3d8430185f927f23eb430a8fa30d520f5c1e6860d0f2e1e5433687491f661cf439f8323095e237c99888d5267618c410d83f304963c7c6f744af815218547d18fad0c2e01dc3cd87990f2a1bfc36186c11f5e1bcc9d98d0f0366329a1ebc3cd0f361e642578d9918761b0431783d689d718547c544c58862185c7b880a90c1a1e5c3ca866d0e92509c39e853f121d0f5e43f83d6895f1e6c3cc87971b3630f43158d9e88c302a47d441779ade322a078c62d034d02a605481770c1a01dc3cd87951f261a749ea84c501e21184306879b0f2a01dc0548f9328921a72078c0f10c1a1e6c3ca807701523e4c34e869b08e2393c02082431f1e0f443cb933126f64cec9cc821d044208a41918ef10e7e185c7cf8f5d1f2e35dc25744c580ee1e643ca85ff0be21e2a17bc04100fd084e2758fd681e305dc7c340a982ee3e3c05480f10d5a03c417b8f8f02ee13143548fb70c2a084a262c0f102ee3ee417b8f8f0f361e5c2ff85f904523bdc30b84d71eca33346da421384523bda078c2f701523e3c30683d101e21aa4262933111ce23fc9e7866f085e10ac21484570a7e1a041098728898b02a47c780f10d5202143b58749098a3f9a275c2291e11131635480850e3a13aa078c0a905ee3e3c03b87990f2a131430980f10cd21d2433680851ee21dac7f386f309c618f2078c0a902321dac2fc84c50bfe05dc30984d707a20bdc7c7879b0f2e03c47f38f73098e36d446f866b0dad03c6262861501520f4417b8f8f02ee01dc3cc87950de6138c3ad80f104523baa32dc1190f361e5c9bc8cec898b02a41e88f8f02ee01dc3cc879507861dac7e586f309c61d6c0788f4485ef02a47c784c5078602a40bb8f8f098a04643a48fb9087e01dc3ca879905ee1bcc27186131ee218f64a48e92898b05dc7c780a9098a0bdc31e865b1f6e1aa433886ad8e923ee232dc177098a184c30a8f651f723bdc1e688df26ee511c743463d82ee23ec43288e70f3201dc3ca86f5059a02a47c7863d01e23d0231ec79b0f2e4cc41e6829f1eca1c7c3098a750d523eda262c2f701523e3c26284eb0e3a19d447393e88c4b239c33944eb80ee1e543cc86f309c61892262c60d085e10ac29f83d100ee1e543cc82f70de6138c69242f781523e3c0bb871b05ee10fc9b283d10ed61e5c2ff85f9078e0ef47f38749098a184c30a8f7309ae131c11c8ca8898b3f2c3548dc30ce110fe042866702310bde3cd879905ee))))) (q (q (q (ReplayFast.packedGroup 6 0x37126ecc77728a937160228ec4961700ec7124acb9eb237640028dc5085210bc30285fb1ace0f64441933b08aa06840cd819d027e0c8c04b8243161636ca109c1a10336376404b82431b8a2b2c0ce8001008a00ec76a8e2d027e36cc19182129bb301047264dc58342067421086611b96019c6e24dcb8342066c1e283b327e2025a6e3c323027d363628480fa95eb066c0cf8af501be2fd2565cdc71596002c6e24acb9b1a372c6e38acb001a3712565c3b307820bec25586010be614240d0819d1c4a3e647508f1709de0b5c5654dc79b9618041e08715085210bc6c681a1033a18141e283b3000214fc4398db50c2a371c6c580050486103400682650c3219640ed8dd9278e3c4a6ecc8ad1f29372e214861b0c22370c30a8db49b8f371c45680411cc9371e30085f30c0a17ec0208e4a9b8b389401b8e4c9b8718142fd8d2108a937066e18f8295972b2c0268b6a9b371d2426682b70d9d36366cd819b033a011401d8dc11b66088c6e28ed1027e0c8c6c64dc5808a370e2bb8ec49b830f041dd83c5076638a42bb8e129b6b0eec1e282391b6706840ce80649b5b01240208e509b53301414e4d9b9b3606840ce80671b39369616881c89b37366c6cfc049008a3b2a6cdcd9b1b3b012401d8e269b3706740d08065044610bc0cd819d00923e844018fb11f4a3eac0008d998e9250626c6c3c107760f141d9803b008215dc7148e551b16090c10d93b50002365a6c5c1a10336067404b841d00cd35de0aa817b184a20226b7c7bf02c135b62e1838702f935ae1ae87569ad30ddc1d54d6787e637a26b2c3390e7d33de24e8cf68fbf166c2e287de9ac706046058d61827e08fe2d08b7e847708ec1dc823e9aa70efc1db830f047a06d26a6c281092a2fca289c30d0a52043c6ce80ae8a1f144c2f6850e9a9714b42844d4980e20e0c0bf4d4786220a140e5820e9a8b175c0c74d43879a0f3c94b4d3d9a860aac9f5838d031a140c69e4d438726305c69fc18d1a7b172c2604d3b888e35aa11ac233046a0b1a698c3950b9e1bbc3c44d2f86d62b1a692c6230c21345633084710851344e29787129a231fbc4434d0f851a06e2686c49b0d6d342e30b81ba9a131d843b385eb0b3e1e243a24d05a22a4a2c22c92829a030e6c2eb818c99fb167c3b14cf983ea185418d81ba99ef0a1c04680c2915b131c4564cf58b921ce43c24cf18a7214d415d4c5d87323172676c3950f0933761c7878499b71a6c669c6a519a30a24a114ccd8b8a0b24296852b057533161e385cd057614ac1644cb18c2e2e6c21583eb0a66171c2cd8499059130862e28c20995f1aa43394cad8e921b3a654c5ab16fd329e2d38b7e994706f418b81b8840308040dd4ca187e60f6264dc52b0a21008604d80208d7b129435e4c998b460b2264bc1b906ce06ea64ac1f50371322e1b481bc99131bd437d8c878a5e1c6263fc5d30f0d31f61b1806498bb174c995402381fe008a61ec53b1f3530ee2e385cd098130b62ba84c0984314b41e5492b88b2106a480c92b1201306e5bf814298330d8c09d9438982f0e4c07b8c118ba2063a601c28b06c20b1a600c4cd07b52fc60fa861d0cb12f9e75c814b1cf922b645683dc963f010400148ad915a12ca57bc343027d2a160d0819b033e2c7c542807315ed2f3e24d869305121af25e1c4a50d6d2ed62e88188976714ac5d5c5cd05912e9630f87770de52e1e39c82aa96cf0f3c98c4b4985a24ce259dc36d28712cce331842a96571bac6f54b198a5e1c5a576c505097921f618f887c81db03b408b4307860e1b0c3834ae78b9e0e54377878495b30dbc3b1494f8a7a0c8408d4949852a031a320c53d022d18ee32086890c2218ec34686bc8d131a2435d46418c82508a499c1170236213426e84e10a0a166c26048e5845a385c6089334919714f438c487595fa306c0658b3a907b18540db479b880a19623ccc57508551e5e2fb85f50bd6003428587950d5a16842d384be8f2b16742d184be8d5b01ac033828d018901de03b8eb08cb701dc6a9460780ee36b22fcc0771b8d0f2e03b8c00878f01dc58c43c380ee506a1dec07728550d2e03b88ca869301dca1942c980ee181a163c077079502a61a483ad0695021616483b7058d01dea1d80850cc602a403b8610876b17c45ff43279a222c540658b668573048c5be427b8cc21842115cceb043505d66688cd30e3a332a042c0851f1d0466043847c810b0214a1d80a900ee18443308f92810b02a403b86111f3e08ac6bb81190e921c740428669287605d420f827b1f3e1e541e383bd078651d411c8a011942239213dc1750cee3e7ca1d80a900ee1e6c3cc83c7077a0ed41328c5d047a111c7b883c31e620f3432a824b1bb104667cf822b1aee19dca1d8797078e0ed413d811904ca0c9c50a841f185a084e11188e4823309ec7cf822b1aee14fc33b83c7076a04647cf822b1aee02a403b879b0f321e5c3ca83bd076a1bd441e82cd068633446b28a4103961aa432a936b1e89046608c82b90bf104667cf81190ed61e5c1e383bd0d524d8ca3a82390426086c4ff932284f73e7c08c876b045635dc3cd8797077a0ed4125867b049e35941a18f1b107a0034735422b8cee3e7ca1d80a900ee1e6c3cb83c7076a24cc3088949045620f4132827b064e108c67b867b1b810c9e43a865a84f73e7c3a48f968457) (q (ReplayFast.packedGroup 6 0x6740d08a9103362cd405385f3032218141e283b31fb20c1c3c282530b861c1c3139423172a0a043548e328e0f066c0ce8b350b861e3c0d08a9103221c1c5ca8281092a1ef4408893b0ea21c2a383c19b033a2cd42e1878f03422a440c88605078a1aec33b877312b6257c4b094110f7a1c2c13a875116b22364349848917190c1e3c7819d03422a44053819b0322181436883070c4e1c24497893b12aa1ef413c827505022d345ac8b951cb61a4433b876f04a50c1e36880a71fb21e3c0ce81a1152218040cd81910c0a17ec1e294231f9a2e5435482810c5218ac33386690f7a2e045a0880b169a258449d876f1dea0c1c1298b8f16c221ec1ef84d70a970aac37784c082eb1d1c49b8601078205d43a08719014e06740d08a9103362cd41d08e03002e00545c0865116810e8600280071cda05a47594325806a005470141758e8e17cc1d981750f121e1416cc65f0e8505d61aa878f0336067459a837903422a4449b80a7032218141e2819f0da21b9c3728b6d01f6036c17f8eb30eee1aec5ca8281065a1f6443582d8814f17cc1d9871b02ea1e1419286e70dca029c199819b033e03ec2fd83bb0e361d8c5ef8d5f1aae34740708ea90e923aba053c71b0be60ecc3c286d10f0e17ec1dd8763033606440cf85430aa2152c1d083b505721e3c0538123122a2c845ee851d11a222fc27a40a78f1e066c0cf80fb034206440ce8b2d15162da45ba80db05fe0dfc28e84f51d52231445e874f28c61f6443b80a7021d0e860cd819d0e0d0c960ba85fb07761c6c3b1819b033a0c941d087078256049c3908b3687431c6c2f983b30f0a1b443c381a1033a2bcc1d08707122a048c545849509122de43478b728e0f0ed4294830d0bf60eec38d876305721e3c2a58543034206440ce8605078a118446c86271272508c383874b10222a5c0918a8b05022de254bc1a103362a5c1408be0874317ec1dd871b0ec60ae41da85f307661e1c33b87850da22bbc1d04af3833606745f1812316f50ae60cd819d05712bbe0d0819d122a048c1c18a8b16a212543488b78922b06840cd8a97092a12245f0868f17b50ed60cd819d033e2ba40918af287430e7c1ce83a10a96150c0cd8191033a18141e2852908c2236431389391226508c38387490d562f840918b78864b1c6c2f983b302ea1e1c33b87850da217ec1dd87630342066c0c88605078a067c1da942315de0c945ef8acf1abe2c6c6ae8d5b0f1e0d7418685290502125448a824728c61ef40b7816b0657214c0a5810c864b06840cd8191064a0cac49b812117fa2ffc5508be517f52bbe0d08191033a067c5bb8b99172e2a445778b95064a0cac5f2c78f061a14a414084950f7a245649d89150e0e1d2435543b58e3617cc1d981750f0a1b443c385fb07761d8c313833307692be6090859917fd24de0cd819d033e2be40908aee88c31e44186852908c21c221dac6770342066c0c8819d033e2f7c5678d5f16ee2c6c6ae878f0b320c342948709126e24e463c8d4d1ab61a3c6a885c1091223620bac5fb07761c6c3b181a1033606440ce8605078a067c129878d076a2f945ef8acf1abe2ddc58d85c30b3235f47a28279050209f413a8d171ab630a40ba8e5b2846193432786931aba35046a88529002e124c03988d3263630fc0a580aa9e8b06745bb85fb07761c6c3b18d5f0b320d740cd8bdf0b860e1c0cf8b1b03422b3c3c681910c0a0f147a287bd12c224ec9ed86d11e92356ca1186271e9a35743258d410926149c4084f4d8bf60eec38d87631abe067c58d85290e161d247c64f4983221ef448a819f163606845678601078212546a688110c4e14a438b8d5c9e8b066c5ef85c3033e2c6c0d08acf0f1a18040c88309061a0c146148d5d1a0e3d046ad84951dca189c3288bf31a82244c29388d89e8318141e28f3d8c9a508a6bec5fb07761c6c3b1819b033a094c1da8be516ee357c1ae8bdf0b860e1c0d08acf0f1a18141e286770d76356c33d8281092a05d40cf8b1b03422b3c0cd8bdf03220f141d9826504d201bc6be8d1d039630a400a83090f6302bc61f87b09afb036c17f8d7d02fd0ed60cd819d0e461c7c1da4be58336067438e82b985722f9279cc3bb078a08e26b2c2eb054e0bac32f87771aca188437a93e1063614bc310861102ca1c626b2c3391aca0dac1524f31861e0bea791c5a128713c7e2d08b3a9e371ea42594f0d866e0aa2784c227034d34660208d189e0f0c64781c53702353bde12786809deb148436087069de316840b14eed81ee17440c54eeb8a3216e42f44ee586361c62146c28d018d3b861148da89dbf01140014eb180863ac276ed3a5043d0e8e1d182209db310ac24b842c9daf1d8c1b28ed1857e0aa2765cadf0a6203bc1d781169d8716742294eb791ba208a758c3cf08b24c62756c5d70f093aae2ce82bb093e3332749c2a9061e0aaa743c447084d39f63318dfc9cdf108c20e8cb09767125c3ca84c1176612fa735c4d32811399e26484b29cbf19842164e57867a0b9c1554e4f844e4e1c0d58e4b8fd6209a69bc3cd1a6d391630d8d209c5b16a43af4e1987a24e4a109c21300923dea70ac1f50cad384630285fb089e37ba706c22f034d38060d593bb0391084e5858213083a37be0d0819d00cd2b2e5658037007e384a565ce07007238f2109c2130342067458588731596) (ReplayFast.packedGroup 6 0x2a2c0c8830d0a521c2c46c875309121ef45b982750d262d42094c16b034206740b08123151616dc05386010782066c0c88605078a04a45bc86bb0eaa1a3c3ab8b5116e6025c0ba82b904ea01c42448e5d1cda1e3c3bb8e690e2a399457987010e06512a094c16b033a058409183b5014e18041e0819b033e05b40b9812915e61d2c1ce8b6901f6036c75987770e2904a633b81a1033a048c5458b5100e212541408793134e04a42db83b5032214a40ba88d910ee215c4898c2504aa2fcc6a4862b01b64ce20b9c161024606740b585f3077617ec1d9817282db05ac0b081230be606741dd85fb076605b40b9c7890da207b4579817302c20ed4294830d034206740918a8b092a0a043c9816b0b6e06441dd85fb078a1184408862b167a1d9c15c835106ae3dac5ae41ed834206740918a8b092a0a043c985b7076a066c0c883bb0bf6067c3a5839d16d203ec5ba80db05fe3aa428e87671d5e38e415c416d834206740918a8b092a1e4c2db83b5032219dc34c8b7300e605d40b68af30e960e745b48b7501b61474570416d8a5205b20bac19d077617ec0b9c58b0ece2df20b6c1a1033a2a2c24a8793032235d20b5c1a1033a05840918a8b134e04a41da80a703360e7c1c3816f02d60e0c1bf825316a22da43aa874b16f22bcc24a8513002a4d2459e88350eae072c0e187591e6e1a543bb880a82c3066c0ce817517be05b46ad8161070e0e0c1298755199505860ce817516ee066c5ef8605078a05b46ad86bb0eae17c41ae85990cee067c58d81611aba14a418681ed03422b3c053819102e6094c2e1877312be258446c87bd091209d46a88693199505ce30283c50d760684567819b17be06443aa868f1996354413a85c1091220420b6c19f02ea2c6c0b08d5d03da06745bb81a1159e066c5ef8191077617ec1aa82810a520c341ae82d902e605c40b683ab0fc234a419542d986ba166424a82810a520c3440885e902de05ac1238853029623d20b0c1ed02ea067c58d819d16ee0684567819b17be029c30083c103220eec2fd816106120bfc6148d1d1e821d2c6ad8253092a1d9c38a887d0be21b446a085990a4e23b20f6c17503362f7c0ce83bb0bf61e3c1aa416182ea179c2ee82d9033e2c6c0ce8b7703422b3c0cd8bdf014e18041e08191077617ec1e283ab283e05843f0830728e220ec6a08353185200543b387190be2189c3258599119e07b46ad81a3092a19a40588c81009609021a9c1750bce177416c83528bcf066c5ef819d070e0dfc129874b1a3917760ce817516ee066c5ef83bb0bf60d741aac7670be10d4e0cf8b1b033a2ddc0d08acf0c0206441d5830710fa3502183cd290fc2149c1aa42d983422b3c13e828118523d046ad4175814e06840cd8191033a24dc0ba812106a62a8416c85db0bce1474293852917f22fac5fe8307073a094c2ee87b10f7a09f41408ba30e0e2fea3d8c60103360c2443e8ba28bbb18041e089610ee21b4438a439d8c020f043728714860f066c0ce837506f62f543a5825285b3066c0ba812103422a841a98937014e0f040c8819d07760b645d1801504fa0c241ce82530bba2fec3c98495060e0dd45ea874b17fa18ac3d88da1016203243ee8bcb10762dbc45c47b1861209f400a819b033a0eec1e2804b009e052c3f1811104821ff40d1881511710c1e184827d002a0eac13c87e1060d17760d0819b1542064430283c50d761a3c3aa8bf7012e2efc2448cff06ee37343d8439d926e0c240d0819b02422a8413e801506a6064430283c50f1a0dec13c87bd0756052c4b087e10162177424a877317f60ca633b86ba85b3066c0ba812103422a8449b80a7032206741dd85fb05b20ca41ce82ff061a2f545fe8f4117f612543a5825310f61b443758bf90b761dc44af88d90ece2be243dc6011bd51d2e30086e71bd50ca6194874a901717cc1d987430f091d661e283b304c91d5e1dd85fb0ecd1d5630283c50e9f1a4435d474b82ea048416c81a103362a840538191033a0eec30285fb078a1d2c13a8281177e2fec34486bb0e0e19dc349869117d62fdc1298745092616fc3b1877315f22e723a5c17502420b640d0819b15420d4c49b8601032205841d587bf0fc20d545f5874b10fa2ff23a5c1750242066c49b81a11542064416c835302c21efc1d587e106aa2fac3838bfb0f7a254c1dd85fb0ece05d41a98121014e066c0ce83bb078a2be45ff88cf0eae1b0c3348bcb1ed61f8a383c605078a193ca114355802e124c0888307829602c216cc19b0f261e445fd8f4117f905d60ce83bb0bf605d43b38b9884f3005413e8d6f022105d60cd819d166a0de40d08a91126e18143a3835502ea2e5c1868529060e1d04383862705b209e413a8281169a2d645ca86911cb50b663a387410a520c343c785f303220ecc3de893b0e121b4416c87888e0f1d1c1868529060e1d043c7819d03422a442f981910c0a0f141d99423172a0a0424a87bd075624ec3f08d290e0e1c249eb86d10cee1e22383c953033a0f143029423172a1d1c053819b0bf618a45c087070eaa1d643608595171e202c1ef94030e851c1e0ce83c50c0a508c5ca86291702254c0d08a91092a14a4186878f1366066c59a80a70322199c40587070eae17a436086c302e205b46cb8853021a1fbc9c347078c0206743028591171e0f7c20543078f1e))) (q (ReplayFast.packedGroup 6 0x13349d74f718076089c99f4f6fa396185c8da4f6b8eee1d127b2d0850c2e421a7b0c4451cf907ae13981ea9ebb00ec9a540f1845e03c27a6c227288d393e15b8e4e9e9308bca234f458fca216a7a0c28f28453cd626484c721013c6e6b7861725653bd68868617224536a6158832d044e36a2776c2af210135f601c934889bf137c9c18d7c9dd704d440388629dc3218c14e4beb85662faa759c21700051a8e15986a29d5f4d547364ead841e06d231ac6a903ca4fec31a4ea9905639b259ac4cd056e2cd274ec57b08590f2612783c89cdb0abc0d44e6b85a239a60ef8e4ba6aa06a271cc03f269538ce9f180809c2f16840354e058a7e20bc3674e0384522d726f5d20f065a4a026ecc041269537361578b2699f70abc67d4d7d83c235f26dec53f26bd36863a48e9c9b270cb410f4d7d85a2071a6bbc32f043d35d6306860b19b52cde2638b369adf48d4309925097f32fe43394b8b85aa2e2a6adc2b70996356a6b5c2b301a9357e20383e89827304ca004d5d81fe0adc26581e91ab7035472594009aaf132c78d4d119a220f72312c62511052dde26682b716ed177634085dd2815354e07f8afe9aa34d0462740f181e219ca6a4c2eb0df13516306860b19a71ddc669887a9a83011480a4d39898e13248c94d099a123812694c52b09b134762f585f50a15345e03280690b5650e2683c2c7284a18042854cffa2820fcc8034cf5868e0aaa673c28f052a01a2665c367047132ce18c853127dd32c60a48132992b0d7c1554c7b91d61b3a614c52b09c12ffe17581d897fb1d243944bfb835619d45fcc8e710492dde3a486cf16ee24825fbc3cd27552f2e176945a978f51ac1ee4b5d808a0cb49b44b3b865a3b8257cc44315f12ca659d8068860f2d741838b29024e2f2a183c12b060d2d765ae8d0702462f1a5f8c36328712fae196829c975710b476c8baa97cb17ac2f684e097c717dc2fe84e097c31ddc39e4bdf8b9606225eed13b0dfe44ca5edc313022d1e5e0048796961f04545874bd9872e063a5eac28701892efe25e84c10b3613825d1c4fb059112be0d484af104d2e661cc8786972f167c3af4b95827e160a5c7c4c1097e14ac27085eb0a212e3661d84769703173423e4a9187ba2a442594b7d99661b3a5bdc3650ec12de69a9870696ef20ac67d431f863e1c625bac2eb054d2dce2168ed90ba611f25b8c33326212dbe2cd85a308552db629a871295df2bbc545914895df131c5774b69a27213348724b6188ce110c2144b598aea1e645a6cbb308592d0645784b0967b14fc26044df85621a8a26ec4df0bea137259bc2b1166b0f349bd8d971a6e23ac41586cf0cda06aa23fc3cd08fd2cb647588269657153470c4b27865e3b82590c045065a1eac9b94b1b8d9a138c16686fd0df12be622482c895e716040534aef899a43a256ec045121522b621488ad08592b3e2638aa19c322a5e69b8a918a7e10bc2154a8b898e132487749538b3e303a456c53f085e22b24a5c24b1e6925260228bd882e7065c0b9493b87a2252a49bc3cd1b790d4e0cb8352865706641954175833205d2092c197024904b60cc812c874701041d1463b851218ea472c03b11c924ce29b8932922f165c69c4801832e20022c3c5b50b0d11860cb8460922b121477548f5996210a2476c3cd2659233e01d8e1691971e4447a43558cee0d5245cc3111aa521f632f93e48f37184c3cd4797801e1e5a1abc52906ad08362cc8d6a841708341df820a90f7197c6ec486b880a39aa076c31301d91a26141868890af185464a483b845a4cd240ac61517e11e663318798873b0e3c1ce480b87263bb23fdc5351dc91fde1cd8eac8fc30e6c6a247dd8a7221f23d8c32111951d962978b2a8eb312a44a44641864219023abc38f19e91d562d48ad88ea7185c1f5474b8b5a1d92383c3f307b51c0e1b78ac68be30d7c16545e7899638622eec8ff1061162e17682a68a2714943148708886f0a0c13143b584ee2fca1d0c2850722072c13142db821e0b6c43587f6873f183c305844107d61264214439d8e7217243c34357861a1c221aac1bf033606741e283b300de09441358b26864b1c8c19243538a520c343fd435183960992195c281092a10da192c37b0ee10c1e0908b6085b3237c46b86ce85734cc499d8d1884f3186469042538342066c5fb8add00e2339a0f6c4711cbd06461e283b304c6188413441758502125448b41738a52364a0b6c76b0dc105ae06d8d76814f029c0cd819d02863b120b0c01718f504b6184827882531164a264125861a14a4a1f40a782c2029c0958127025a06740cd899d2695029e0cd80a702c206745968125138a4d2a053c3bb0bf61d9c0b981a1033a05840918a8b02da2de424a8281033604a4129878d02d616dc1da80a703220ae43a0858b1fb23f8c3548fcd02ea2bcc1868529102223643a989390e1505d60d0819d15160e847018017002a2dc43288b3c82e706840ce816102462a2c0b68b79092a0a040cd812904a61e340b585b7076a029c30083c103220eec2fd86770ee625744af8c7917e6189c0b987630572162c46c85290e322bca0b9c65f0e8905b60cd819d0252094c3c6816b034205840918a8b0b6e0ed40538605078a067c35d94230cee189c3ab877305721d044ad895f12c2162c7ec941102da2bcc7a0864b064a2cf20b6c1a1033a) (q (ReplayFast.packedGroup 6 0x38dc020821e99af24947cc8f951d424fdc7c14bbb87820eec1e283b31cb237cc7448ea51f923ed476a803f1bb92b4630085f303360eec30283b30842198ca5e4a998c0a3ce41118a992986396a54cc605001210bc2f983b3298611f47c88a990c3a188c3c48f8d1f1218141e98601081a359c3548ad119ae19fc6c04a998c0a0f4c3008009081a0f3470a8f8d1eaa3e223eacbbb0faa2afc03c8a988fab06840cd87d4a987188430854c18a7e0c8c05354bf8c0217cc0cd83bb0c0a0ecc0538607068152f60538607068d4e5630a9394a9770a2c10754b98dea1cdca5bc38f068d52d618e837c822b14dc08a54b38b46136aa58c2bd054d52be3098658a95b188c37c4d0f8c2e07f468780348b5b0e342d654ab8fca3f2aa54d495022d32561758c9516e9529e2e484c097ff188c5ff54a5898212fc29585cd0a21528e5df84e12942171425f54a1801e07641758510a93f1d843b3855f0b4a12fa643c511177d2c6658c8b750ff6321c25e4b198e2e2c64a4ec5350979526e47588eea9331e2456685cf0981525e18c82a6a92b14c4a49c53709795246986925b1dcb14bc772548f8522031aa37c61528dd523629585a50591522e1b58762a81b16fc3c682810cf250329e1c78727861e12104c525003218bc10480aea91310542c4948790f223242ad4ca58cf22fcc6528772a90b0a1c350548385520bd2a40c4150ab51fa600287e8a8ff12b42ac547d87120beaa3dc617037150fe02f943ea8f317dc5bf45ab8946017c2d58452a8771bcc17d47e9895250ea3e4c7c90fd145b6145916ca8ef169c26d547586d22dfaa39c369194d51c61c1817ca63b0f449a44fd19fa20872842c4392639335666a93b1059a1fac84282a6a8db184c2008656a8d7166c2e482c8826b00fc09a5469898230a425f541f96de507a7e0d4651cde4c2c5cd469389361a4c7e054658b3a10742c1545f857a517616f82a6a8af0bb437d527195da1414176858b000e497e78380faa4b70bac31186fa9e630aac79882a8a2d7224c8b3c8fd19e53a16742925b24be132c8b34e85a4e23a148b55271899a1324938544f9cf61602a26c6a50d421864a11544b827e16b61c982aa82c716b40b154498b4e50e2a1fc5ab02c550f61dc943890b321644b0543b852a030aa1ac1f5286718540dd468983ea187442b868903b150ae29c8712a84f019c24e80870d5950965d2887d27c20c543098718969b183c5a6842aa83f14ac5d54be18cbe2f82694c59b096e34a2a0dc59b0a5617141645403a8060fb2a0bc03d08661062a01c3ef184212fa64cc3ed07d614ac64c53fb888e0faa9f8c6150c214fa60488146a7ab0f349c950878932421a459c3d1116505d63c9817486571e4c195463b894a18ea5acc66316b13aae7558b9a96c319845b053d1a62a35e2040c0810a7e4f2619193c182ce051a9dcc24900823f8a9d9c28b06de08f29d7c00d225d4eae22a8426a7471fac069535b83c24d6a9cdc4a51cb54e5610281baa33f1324263919e9b770b4c6bc4a91a70a36ea45bc8b7110e131c5484fbd8cc63ef274ec6631d394e4e16893c526964dac98a821903912f5e99d936717ad4e3e125822a985706540cb80d2845730ac156829d10ba217c98a933b04560712615c1bb037a076c1118c2b03894e2e29586f8a70712849aa53798f1a1e3c39353658b9e2e629b1c65926ab0a4c35d5345855a035a9a1c66127c924fe238893e82f301140bc53418cc21aea997c5ef0b014cae3b58724a64f0a4406253238b9e1e0298fc39b0f1124fe2648429085a10bc29f893ea63b00ec9d75319a63e4e2a49fc93f1ccd4c3e07f80e6961f036400980ff161d4ace01d9062826b05a409a5251849e08823d1c2d1065e1e8a759c82b10ca06ac759829c906f0cbc41b4af3876617ec1dd834515e546d615991b4a41f21948dac32f05392fe65fc81a6a29313247d6475b808a1d6a8a0c5cf0f0d448e4158cfa8fe700fc0b487f3276144361588b269f6300fc0b48fb127613e967d286f2968335fc2778b408ce323cc33847f38fe603a285fc5a30b4e1ab284ac6630859421e2fb85ef093e16042134b79879a2de446f508581fe0ab406a4e9584963a52840caf90592159421347ab8f563ad280ad3c505ae4c549bf4cad856632b27f6d3951fd9401e1c787889fdb0b4431e8d95038d3fae18d8b1892934cc46cb933b10ca25227f3c6630c213f9619682d126393f8e16893429fc348f430a92ca9fbf0acc9224fc783c23f1a63fc3990d3231fa7ecc2d1199d3f5e1af82c49fab0fcc49b488d911a0ff27e8d3c90ce508c615982309a2313346884fcf84520872688c4331a213f3626687069f9703fc06a4daf9d6e36ba7e3d31f27593bae775829e9f874e546bc4fbd8af610aa727d18f242e393c8684fbb807642fa7dcd1370d5244ca312c62507b9240e22c89029f6f1e1c37a4fb3879a4eba7d8c80502693ebe19693109f5b13bc49d4fab9ae2116a3d1c24b0f453ea61148d929f4b1be41ca8c7e9f470f346ec4fa1899612ca7cfc3150e313e6e1c6818a9e370a3c35c45dd8d52177235fc87b1a8a1ad435f4d6f9ade185478d4ea99d52365a44ec88b11393e5e114832d1b261eb49b94f93898e24ea6c9c0451b253e3ea0883569f171ddc39f4d119a224e1a7c3c03b008a42527bfc2b305393dde116821e9ee7) (ReplayFast.packedGroup 6 0x9243ea80171585200e57b819f0c0217cc0cd8d8d078a0ecc00782630afa06840ce88031c86386c54f841d000e03e46f0809b151e2ad402a8ad6953f003c0d0819b000e03e46f08b5701362a7c56d4803833e18042f9819b1006363256ac1a1033606743758ad517de31540278b5297df01c403a8bee90070f141d9800f04c603e44018e4c96af06840ce8b571586013c62d4803834206741248b571586316c0278e248afb2d7c2f9819b033a17ec401857f28a615f2401c00b0252371c3028b8d078a0ecc00782631ca218140038db31bda389c76188029b8f002c5af8129001e18141e283b3171a098c7268f170a7e06840ce8dc726c210bc375806d1c49371e44988991b8b4c546ded3b51b5b35e420893be9a5710bc9ab4cd39e2e2f4e5e993be96bf2d7c79d41919b6606446f74bc990e62e560948db296bf003c78b8b5f001639345ca93d110b92e5678b8b5f1d0632fc7ca4b5f96be066c0cf82cd05a62e5407d4b65833606740a04b558c3a34821aac1df268d09ae78b8f910be606840ce8605078a0ecc726847d04d609441aa8a8900e62d525afce8316be2d947c18f9503360674265813f02820c8c6de4b5f9d8a3e0c5af8b6585663e525afc29707760f0416285fb0c02136c5af84cb1f292d7e0cd819d16be2f24091812126bd2bce2f98af296272d940658b12972b14147cc4b31879a0f3c7af4af58862335a559c61f0dea1a143294a8d84924f1a458c43526e1200e0d0819b0dd6026c56a46eb8342066c3758803116201545498079155522c60d0819b033a2a2403c8a869007066c0ce805300e6014459246eb8d2a01445984695834206745598055151904a6401800d0252200c69586231e7218042f983c10c0a11dc3758b9511622bd46e282eb163218445ba86f90dea06b434a94a0972b200c69586230c1a2e52458c6050c46197c66946eb9b5a1bac1218d1f28891bae79c880303ea18540948d2b17fe21f457a4129900634ac3118f39001206840ce83bb0c0a0f141d98dc704d204a430a81f51ace2ffc57a88b1047a1aec03386551c2a1bac70fc897097904a61e283b30be6181423a8dc704d23ce44018009044618042078e1f0faa2eec30b83eb085e3dec0948f909c3f39346e3c00d100534ae401800d1a5537162f9819b033a17ec5db857d028135de22c824f19e534ae401800f1d42200c0078d2b0c0217cc288860508ee00246f48e4d1f323a0c7c180ff09de2a12695c6011006003c2f985111a3e3ce46d682230bf612f4260853f09c2185c7bd8d770c424f7c70f8bb697eb17cc3028477033632f45428d2b01b62fd25ddcbbb1eb135de7268eb11f21359e0fa861d03b1341e124824f1e5932f67bd8d8b1f212fb668c8bd3a62e35e24a5ce611c86252c71e48039b8a002c7bd804917a6088c5f68e9b197a3c3c57a865f10063ae41968d93108e2e549b3861f1d6a3cca401ce9b1e1e0f041d982f5033606741dd83c51006341c9f08f3305aa371c4224cbd9ef6012468f82230336067465e8d77176d32f67bd804917a6347c111865f172a187c6b383b31e612fb67bd804917a6088c1d98ea11d4a2edc32f8bed197a212410f83231e62187c5ca4bed9d8a088c79d82d117d93a967bd80491a3e088c70fc19b033a35da708c3230435383e00d80191501371668f8dad269532f668f93489663066c0ce8b5500e22cc25e9c3bb078a08f40d0819d00ce10bc2f9860508ea372c1118f9117a604a47264bd39a3e3c7415c8e50976f17cc1dd85fb07662f4a55eccbd157a01cc5db4af787760f1411e4803833606741dd83b310062bda5e9c3470b06029a5cacf3907760f145ca48b19e720eec1e288b1172b184411e86171c2122c62f9819b033a0eec2fd83c5047a52fc458857e95eb17cc0cd819d077617ec1d98343172a029a562c19b15ea2f4a129c1a103362b141294d8b88b239326c0c24927fd35de09f8d6786464da243ac2b703d221d268fc3cf1ef5335e1e68f72986f07a40f28ee695a317cc302861f08f92a662f98605126f186423e48819c3e383c709832d1f611f560d0819b0fa91bc612481c483233ce40c883d31c222b44111842f0c0217ec44086f109c212fa378c3d31c22088c30085f307760ecc2bb8575068e24dc15482ab036618445df80f90de2144249bc3d31c2215d42bb8213079a24dc9db8d931aee3b8a49bcebd1ea64edc0bc488191020f3449b8f210572395249bc3cd126e084c001932d110e4cec61b83c107760f141d98e371a3239fa49bc3cd0c0217cc0cd8605014e181c191893700064cb4443933b186e360249bc045008238f2440c3d31c220f340d0819b110211c404b842d0486084c990488187a6384430085f3033618141e283b304ca362c053860706463e44440824b1e2d22061e6821b109237149a44191801a22040c88f3907a6384456893f111023ce41e98e110322075c004842f17762a640d982a7126e52fa54ccad10c21220679c800907a63844568842f1532182c30a81af1776220419180a7126f084c49b4881977618042fd83d309c2003c0ec83c50c0a508c2068e1115a210bc1dd83b3110212fc25e94a315a615dc2ba869f06822b9c68f8f9091032eec1ec8887059a0f3444082eb0006084ca5f4bbb9ace3e22440c3cd0c0217cc0cd860507b2220444380030426181c66b8bba9b03)))) (q (q (ReplayFast.packedGroup 6 0x1a8e68f8003113211ee9b08f7a85eb0eec1d98341014e2edc07c83c108460bd42f981a1033618141e287df27c2099423a809701f2084c68f934910c60f041d982f5082e1f7c23d8e431c6e391c3518e64884706443118611034206741dd83c507660d04053888110e610843308423047a372c54f4881825236cc0c8862307760ecc1a080a70c222edc3028ec30e6a21f409485f307820fbc3ef82c50df606f423a8d1f0c0a0eec1d98341014e3b0c09482130a7e00340eb8881265a2b5499d8e3d1c8239747d48e4688f732f42f9860508f6105c0cf8ac517ea038406e8b1695a3105c0cd8f1d1d723cb422c8169049e2ef2560c1910c2e18142fd8fe708a52a062f983b305561bdc39c93c2832306445408f5881a303fc9d887eb01a12a6e01d8e12950f09249ac8d18832306447ac4a7d80a2015453f4131834206740cf813115c6014c53e412f882e4ec4402812e832306445438fbd15ba3b123b6d32504961e84191876c9527496c1758b8680f7005403d4a87879a06840ce812900da36749a54a83950e2a4a098c19d033e2bac0d0819f1606013c541412f82d204bca608130950f06840cd819d150e2cbc0278a9a950f06840cd819d00aa014c5434aa3879a000a0c8c19115822a8a561c1a10336000c99e88990486106c22b809695832b045988ad0952706840cd819d175a2c940288a9295830644560841703360eec1d98ac31c922b441e88f63150a0d1c760816913892b460c88ac100764cb499d821f045a3da2561c03b0342066c561800d1e264cf4121824b012e11c47b64acb9f062a14762419195820f340c8803b26922124564c21f045a3e320c8c1911c492b0e1e68f5895830c8c0cd819d027e2b0476083331ee92b0619180a70426242a098c16902612af675c83331e6d2aae1258eda954f35e471e4aa5814e17cc0cd819d0bf604fc2c0488181f222047034aa39bde388254fc2691c4a2b547264a99868e029a54ac34705512a260cd819d027d2a162bb8b64909f3d341138de28dd706740cf83270d822c4a34ac3f10575105e07c8ea084c703e430085f30bf6142c25b86ed1cf905360a7814d102108dea2881c682cb077c0d440f981f205940948db31c4903e600581650096367411b80f9014e0c8c42783cf04c63904113936884c70f1411b8007001e0ecc131884f02ca012c6ce812901f2029c1918eef0342066c0ce8227043e21243e686951bc209245558ba7168a014420b4695844e17cc0d0819b0c0a026c3758c51152601e423b8694909f08dc0b2812903420f141d98e511de6003c1318f1d04921bac0038dec846f003c07c819b033a050411b4253836a1854107423781f20ecc0b282370c0217cc30285fb078a138400584771ef6393476284bf04c6094c2a78f82846f059409480f90336067430b81b9046e07d400581411b662edc2be826b84d6200e7628e83029638922bec61927bd08de0b281290c2e06e41e083c5001e4e7a0b2c0f9014e0f040d0819b033a0eec1e283b30016003c0038141068e198c215842d0afa083c0b2823710e6185c42742378c02181420783c1078a083c217819b033a05041d98263177608dc4018a811e2607946f34a818c0a17ec0c8845490073b5472c8f671d123f1401f8cd6846f066c0ce8ba1167e30d411b81231c7908de0d0819b181a2e840388aa682cb03e405383b30776066c0ce8141068e198c302800b0be610b423e81650d2e17ec73e4165878a181400580f9014e0ecc1dd819b033a05041a38663085610b42f9847d0afa508c2fd8f391b6611545658601000e003c1318323033e184434e83e50eee12fc6c682cd02ca08da2beca990afa36d46e142379c86390472c8e07044e4d6a0b2c3c5077608dc1e08207034205947948de11dce3c9470d8229186e026c55141659bd205940e3883126764ef23eacc0d154a005c57d457d95324fc20b2c1df03ca3be207cc00b0afa2d7c00783bb076603e425585770aea0d1c15582cd1b8239347ce833319a503e60078f17033e066c07c84e3000e03ec166800f0afa05947268213033e066c27180fb059a35e498e883482cb0f141d98263042606840ce8e551be209246bc883126761f54110816510e606447b147d58336067460a813e8dd7026c1138aaa82cb0f040d0819b033a0eec1e283b31caa38a4751824901362a240908a9481f3003c78b80071bd22d7c007857d033e18042f9819b01f20b346c680070b160f141d98263100639340d083bb0c0a3894124809b02ca2afc206840f0c362a147228ac1084608f4375416583420f141d98263033e2a0440183c107e2059400d87d5041e2a9207ccb5f001e15f407c82ed0b16001c72683c50766098c40186010776181454f840d081e186c7228a850cc2108c11e8abd15aa093c7184a9f878a0ecc1318a9f02ca2b241f58ac3083a187c6838abd8342066c55e4ac987820eec6234ac38c2210841f547d58c36184c54283ea82cb200c3ea8bbb15a2108c0b28610953f06840cd8ac9197601c45e8416587820eec0b247d587760f143ea8bbb1c4a186c542823d15a92a162108dc2900718040d0819d0c0a21cc3568db30322103479c841d084206cc72487d50c22186c5dd40f9878a0ecc00782630afa18042f981a103360674302819f1b1a200c4398067000e064420e80f91e2639246f3840d150a) (q (ReplayFast.packedGroup 6 0x9ae01c8e6e84c700e4610421380723aaa108c0391765068601c8c02833f00e4666419d807233120cdc03911e901de01c8076832300e432d4177807217e2099c039079504c601c83c6825f00e41e141298072510a08fc0390695041e01c82c8820b00e416340f9807210b476c84c108da2e8a053c2ed0555011e030828c8073011c29f80390426011a01cc105007206440d0819b033a4cb499d80a710e63894083813e814f029c7bd8417023e13b427381050006226407c8dcf007204740d0819d033e11ec094841b085e01b42418e250262245c0288a7e823f029c08293b10fd6000c44c80f909c600e408e81a1033a067c7c18acb1ef63a0c20c842f097a04a4261806d01a629f47124105807204741e88acb1a3d03e60c881a1033a2f24053841701ba00e408e83bb078a389407c8acb07a24cb499d823d00722a140cd8f8d045a087c5d883230af62a9207cc417014e03740948f7b1a3e34ac54140a7807204740538acb032206740d08873161622ca053c1a1033a029c68f8f7b1c9a010c0018899083210bc094806d1c4a10d47c640a780722a241918b650426347c5618f7a808f2d9401cc0a7176e06440ce81a110e600e4023860101f217cc2888417033606740cf8803130e267406e89b080733b140c8819d034221cc71280392695029e0238f99008e180407c85f30a2204146168191033a0684439812f082e3e0c2778f83032206740d088731c4a047c45988490a7e029c083c323159104165ca83c10c02011c082871501f204bc68f8417033606741d9819f1f32389408388031f2a04a4099800d05f63c5c16b88388267011c7cc860101f217cc2888191082e0f040d0819b033a0ecc0cf8b4b10a22a3c5c98053044e2dac37f8b851dde0bec7c483df102904be0228a9a820b011c30080f90be6144408284b91f063b147bd8e251f1a01142a788b0820f3b14401812f1c990416023860101f217cc28885fb2861011e0828107026605dc2f983c10776181468f80470c1a197c6cf812908ea098c165821103721cec0ed82ab059a0bac99c82f484c717cc0828107026605dc30280470cbe11d46cf8d1f0342066c1e283b3054e2dd4166826505ea4d2404b88351af2252a108c133032204140238107014e1cdc0bb81290c1a183c0de81b905421bd43ee87531b662b02023c107026605dc0c883c1077617ec02384c109c6367c13582cb0c2e184437687670e79011e0c881330426041408381771a3e0b0c549800311324d2441a8e450c020f0438c8a81059a14fc10882630342066c1e283b304ca025c17a8aa7039209247288e611b16011a17ac1a103360f141d98265012e2b4472142c38426041c099817703220f041dd84e3096e09ac1658b9b085e084c29f86a284d7041408381911c8a04cc108826302ee347c20b81a103360f141d982a716ea0b341329349012e20d44a587f3154e2b42131c6051a8a21f2108c1911c8a05dc2f98605078a11d45c6861f0eee508c049869c82ef15d461684bf166606441f282631fcd04ce7628f83008a247208fd31d1f05041e1dd83b3153204141dd83b3020e0bac67a4107823e0ecc2f98191020e17ec2c19343033a068443983c504ca05dc40183b307760d1c08385f30bf6160c9a182130a7e105c0ce819f026608444c38de901fe3a0a108c10507660eec1a382a9055a041c2f985fb0b064d0c10993b10fd608446ed826b1ce508469d887eb042209ac1998e9684d7311420b42118eda37ea099c19d134e2d449d88aab100a04ca0bbc3b307760d1c20b83c1033a0f140cf8e1b1cfe37845f38abd01fe2ba208fc191020e17cc2fd8583268606740d08873000a09aa083c1910c2e04141e083bb07660b2c54a4105820a047c2118009020d0416082819101f218042f98af30a16509208fc105077617ec3b383b3014e2f841a2410783220bd430983c10c2e180438c860b020e1be416684de820f04140c882f50c260f0430b83c5077617ec3b3860d076612dc08f8341020e05dc7c58f0a82ef064417a86170c2612dc08f860d020a0f041e2860528460eec2fd87670c021c6416183b3068208e408381771f163fa20bbc2b102ee39cc59d8e8c82ef105c300819d033e1bac1938b0f02ee37da08fc3c1078a08441dd82c3033a067c6f28ee91e863d3c43a8e80820f06440ce81a10be617ec38d858310e63bbc7ca8ec51b523892082c42303220bd4309860107821c6430b86d10be60ecc082871b0f0e4c34166800909bd041600483c50c0a06443099423077617ec3b383c10c2e0b0c20b83b3033e08440828107023e3bf477c8f011bbe39e435482b301fe2c4208fc3c50c0a508c20b819b033a067c15884af0aa63efc76a8df31d1203fc5788b1516222b944c88669023e4cfa2a9c2b1033606740f48ddb1bee37ec3548a25179a2d8c0909374895f105c0cd819f15fa12bc06d8b9e820f0f041e282110c0a508c20b819f1bca3ba47a18f471e963a040f486a91aa504161e286050322184ca1183bb0bf61d9c30083c10e32185c20b819d033e3c147e98fdd1f8a37fc35481e915fe2d0c6258c49020a041c2a944df9f2a3bbc79d8f891bd20ac40f484ae88470bd40c886130c2e105c7ca8eef1e763c5c26f8f8885eb0bd49a18423082e3cec7c88f171fca3b1217ac19105ea0fbc21783bb07660d04053853f1b3e) (ReplayFast.packedGroup 6 0x1cc0be881b18f2353433b867918ee1cbc3c3409d89020dbc1b2836b18ca0dc45a381210f2206541db874709ee027461288770a4a146c2948c6718de2c0424f837d0fd231a204ec4810bee31941bc81210f2206540be809d27b221e4292851b18ce31bc09884a718d601cc556409d98ca0de4090817d02f6120427b84c30f2227ac1a6815702aa00dc1d093491602247c0b985290202065c04e8939155a12a42538c7318ce18a4367870a89ef31940908791032a0d34636852110f217a49ec84d102aa0e8454a44d986de0d941b58c6506f20dc45a381210f2206541a683b909ee31bc3ec84d910124f644aa8c25118e05f40378073155a03140098a9918da14841608879160212140178c6695330dbc1b2836b18ca0de41b88b4702420bd41dd8c710b9e31dc547c7230ee611642ad47d986d60dbc27b8c6f06e22d1c2c98aa70a5631b226cc36b06de13dc637836518ca0de41b88b4702421e440ca83b7069a055426c8c6d152a14841be83a101b219045478aac89b30dac1b784f718de0d94632837906e22d1c0908791076e0d342d282f50a560eec63885cf18ee1f642948b0106fa036428184d88fb30dbc1b2836b18ca1c8c1bc8371168e04841a683b915322a7c3b944f786de0d941b58c6506f20dc45a381210f2206541db834d0772146c5558817184a13449ec84f702ae245443b804b18ce12242438483155a31cc63480c70fb216a428644f787720edc1b5836f06e22d1c1b28c6502420de45558819117e146c1d685930b1a31b46388aa70bda14dc58080dd09ee1b443698c770e5e1e12553c36f06d60dc45a3858d18e2161455381069557146c3c8819502fa05ec037807301b203745568b01018a00b4009802f1812319c317848507fa20fc46985931ce231b254cc19512b2257c9ec881d11b2055c0be8489009601bc54c4aa786de0d941b58c6506f20dc45a381210b8a17246378c770da62a9c9ee895f103a05ec06c80e101ba318c5ed8b00954f0dbc1b583b9153d2a962d785d30b8e173463b8c7118de1c8c3698770953f19dc33c86bb18e513660bd881727b230943c8819502ae136454f88770a4a14a46338b0107be046c634802f00a22ab254fc4850906319c1ef8c688fd303641b7836506d631941bc817b102e4f642688c250bfa12042fb8371168e06541a6859702ae014455684a9094e12746398c6718d61e4c48a887718de14942938c7516022a0428284da831b04840938ba918e2172c0c64641869a205c9ec815700961344612836f06d6033c2618a95076e0ee4320811b005e319c28f88110bd21e4c3f48c7290230dbc1b583b90902122c2488c6918e61f662d48e8b1c121152320c5fd0a7a14ec29880c718ea319c637802d0f22302448a830b18d61f6467b827318a50e8663283790242064c1db834d077205ec0be80d900de045c089864106fa17f428a853b18ea31bc633879101c2318c1d08aad005a030c604804b061618bc0ab880d0f72204ca0883ab122a1c241398c6b0da21b4c6298c5d18ed0e863c8806f18ca0de40908193069a01c42498c5310f24f640ab809d10220c2c1d08c089537122c43c93d902ae012c0288a9981862ab254aca951602032c6364a95819e03245824a9380e209d40574a8f8326122403985c115c10c86190853d27dd0e361c6818e9513175c0c54a858b46127c0834a838946011a540c53d06421c5253fc6d90ee11aae24686aa88c716e42314197832e14a446c4a7d8dca34ca2fcc4950bf1252e4a59241045a42aa4a5c229044e434248bc49717d1241606e810e91eb140426048b3a44646c416b91fc91630d7c1c581049103134c08348758c1a183c6a74863a74e0bd474348518932103a41cc429100b04bc21548038cc21fce223819a8fc72e2c75a47bb8a721cee24c81068dd7089ca0246a38f76055232dc2b720e518162b1842a8c03089c85d45fb8cee1dca2f9c5b3090652221d3c0c5074e022c0468ba6874f2ebc0448c56860b09dc6b441618a2a17b42fe819709c6058406480cb18e231946368c6718e616c409385350f2617a44688c751026222c3148157009617cc1fe41618a2a17f4182801302c232ac2fd8793018a031c02589110b7a16e45d8808b193d058600985150bfa065c2d883a7120a17a40258813018e22d40b08aae874f1e4c6418127028a39d2182c515032e18042d883050bd21e4c1d38c83024e03aa182c81328c622d4088830518c9180628a85ed032e32046388c8f19560c143c980eb0222047409087fd28c61f8c61f8915031a327c037808b156e17e614080ae8be7065c00980c70be617e42fd858d0b6218043c8887927b218140648c67002e2ab2302c8cb01b203740aa811d03161f8a300cc93002e2aea2fdcc8f002e2ada2fcc5f91922125455845f9802e124455c45f3991a005c55a4553a4e21414053813d098113b611381aa89cf012401d90b889bf172c2e884c0883711648b5841a895f0ccc425447b88f6409c15b900a88f70ac4157900e88470bac15544198cbe3daa20bc497079710041f541918c260fac2258190878f14ac28443c5807212f21e1c499094a21ea01cc03928050f0601c8c98877700e4a4643b38072507a1a5c03917550d1601c8b4c868300e47e04327807251aa17ac03928350b2601c9080858f00e45ac42c380722be211ac0390469))) (q (ReplayFast.packedGroup 6 0x1e341bd8485122a146446c886d1026257c19a815714fe00ec14d80590f8e216a04fc42f06d60dbc1b28c6506e22d1c40b85af005e319c0ca83b7069a124c04f80a302aa03ac5808527019602bc5d485cb0bae31c463b87230f1a234443b888b118e0fdc6db855a815f17b42d785eb06f202bc0398c6b0252173463b8c6f0f1a0374a1040af82fa206c6128c3f10ee0ea405740eb86e20dbc1b58b4706ca31940178c67076e027c24985af032a0ee40768ba9074203ac40d85e1187e31d42fc80af18e609f479e8c0881db17b42d785cb0bae17440768c7118ee31bc63187230f1a0dec28c8b9d14fd03ae24985ed0b5e17ac0ca8073074231ac61281290b9a31dc637878d0a3221da051c49318ca2d1c40b85ed0b5e17ac0ca8809102604344aa88c702d62ea40398c6b0252173463b8c6f0f1a14642f4409f8bda0136009801702362c02017c37106de0dac5a3836518ca0edc1a6802f01d62ab40518107102e06340aa815700960144634804d0026046c2868a94809b0d341b5836f06ca31941b88b47032a00bc0758aad0146041c40b818d02ae01340288c69013e16bc1dc817b18ee175c0948ba918d60de40be8489103630fc2fc8a9318e61d3c629417b869a0dac1b7836518ca0dc45a38195005e03ac55680a3020e205c0c68157009a0144634809f0b5e1e340bd85cb0b8e098c5d48c6b18de35b426c84891036309463a8877187e14742fc8b0118e6192c3d8417b869a0dac1b7836518ca0dc45a38195005e03ac55680a3020e205c0c68157009a0144634809f009616bc638872302f6156c2098b1c82f70dbc1b2836b18ca0dec1dc88cd1186091c4af85f90ee60ca4639409f8096041c2d789eb013e05ec5d485cb0bae17446388c7718de0dec3918307119a230c436895f066a29fc667417b820e16bc1bc807318d604c409485c718de31dc638878d0e460c1c46688c71186134443b895f02f613a43b843078ab2156c256841308a231b20c6cc65168e041c40b85af1012255461288c7021a05ac5d4837900e605ec63581310252171c6378c7718e21c8c3b884ef0ab105ae2d785cb0bae17546388c7718d60dec547410d9012231c6128955102631945a388170b5e06541838c6f0a922ea42e585d70baa31c463b8c6b0f1a0dec39187710912156427285e881470dac1b780eb155a00bc1b88b4706ca31941a683b9075a17b428a85390a5a14ec3858c7518de2c04186810d00de028c3ff8111009601443fe8c69187e17e46399423080a1152086c0a502aa20343df810d11b603640c78ba8814b04740c640a386d60dbc29d8b010a7231d418687910a5a31bc1b88b470e1614542f6819506ca31941db834d07720eb4037816b00a2028c0528c6906a6055445a811d024231c45d4818b01b2232c2dc85bb18d631dc397946486a720343dc93d90f7e0eac43c88db06ee16e4182cba918a60254635416b8a762c0400a8c09002614e463a830d0a5a31bc385851502b22024406880f0f4a1efc61f810d10a6037c6398c630c9e351c10786bd18a606fc33b837704ea0952075c37106de0dac5a3819506ca31941a683b9075a123c580816b0bda145429c852d0e1631d46378791061a03ac00980c7018a012c0ac880d0f72204c3df88db175202240458c5318d60ddc18285b9075631cc2f4827309063024634864f1d1503ae186879101d61ffc08e8121009606345d480c70112062c0188c5301b230241bb827306a505ae1b5836f091e2c040178371168e0d941a683b9020e05ac47480c700de004c0188c09061220643208a94903331945a3881701d6055428e880918de309418348178242049c5d485cb18e119061b7836b077205ac063802f020e123c58083b70c8213841ef884d18d21c6463a87910a5212ac2d7837106de0dac5a3819506ca31941dc875f28461c6c2b58c7318e212340938e3a8fd3231c2ac4641805e50a20b5c027005e041c2d7836b06de123c5808371168e0d9463283b7069a0ee41d680c500160034041806b29062ea444b8c6302420de454a816a860f16bc63285d10b8a2ea4183854986f205f2247c3b70a761902017c37106de0dac5a3836518ca0edc1a683b9075a17ac2fa85a90eba16942cf8c6918e2049c3ec880d101e4f643df8c3f005e19045a38c6d1602123c03580c6891f004c0188867181100be5a38c69005e3194638812718da06540368aad00a2123c3f48b0120de420c70585230e4621e463b85470a921e1c83d90790cc2331a3f4c11b002600cc058827d181100be54a811b187a004c0178c09155a0144247827d01611f660ab815500a22a545568641805e046a2f0c13306de0dac04e84d918d60d94632837906e22d1c0908195069a205c40e93d912be055c0aa8aa50bc2319c38581070b5216946348c6d00a21904556470b8a6614ec54a45e1869a04cc1b7836506d631941b88b470242205c9ec81570096134404e84d918d61e440ca83b90a4a17a4249848b09222ab46348c73018616a435d847108a504ce1b7836b013a1364635836518ca0de41b88b4702420ee42c285e10b2616346368c710b8e0bd40838c6f0a6e14cc5808c6701ba0c340bd88190f7e24140098017155a021c062409d86de0d941b58c6506f20dc45a38121075a17bc2fe809d0b2e16346348c710266128c250849718ce2ab46398c6b0c52) (q (ReplayFast.packedGroup 6 0x552088c30d032a23440b989110f7e0a040258111155a004c06342c18b761b4c46c895f0ee21c6c3af418d86de0dac0178c67014631cc248809f0b4a0eec0838c6f0a6e16ec3698461160103b6313836f06d600bc63380a318e6124404f810d031a167c0838307160205ec0768c7718da0eec29a8c6f18ea16ec369846081db0dac1b7802f013e0434051818d0b3e041c1838b010a2a03b433b8c6718e612441b88b47032a0d94632834d07720eb40bd8c7706f60b04297875f18de1c6c2dd8cee858331dc1bd86190cee189c6338c730922065463a8653061a18349eb869d05022ab404680c5014a004c16043078a2a19dc1b7836b18ce31cc2488371168e06541b28c650a7a14c463a8c6f02f631dc1bd85bb0da650da0c6c0ed0c4e0dbc1b58c71031a09f633b836f06d600bc63380a318e6124404f810d06e22d1c1b28c65076e0d341dc81070b5216946348c6d07aa147c0948c770d32314c1da89130f7221bc45a83ff152a004c08d418d86de0d941b58c6506e22d1c638812701da115c33b8627005e319c0518c730922027c0868195069a0ee41d685f50a2a04b463681590a6231bc25685b10ebe21dc38d87e882b331b428a8c65168e31c40938c6718e612440ca8b01152a058445a8c6f101e4f642978c7910f231d46a683b50b6e0b045568013074d04b61b7836b005e319c0518c730922027c1b88b4706ca0d341dc83ad077604b2076c6770c4e0dbc1b5802f18ce028c6398491013e04341b88b4706ca31941a683b9075a31ac0768c7101d616941dd8107025b31bc29b8161160103b62cf861902f61a6c32f875e81d731b428f8491032a049c2d988d90bd2244c40988711a9a22d40ab8c09155a2a54025802d291d028e04f810d06de0dac0178c6706e22d1c0ca836518ca0edc1dc80a318ea14940758c77025a19dc348868f18a631ac24280ed2846189c0ac8c6f02f631c42d984f70bd22ea440988b5152a05f6077837c82f7167c0b5c72f0ebd056624285b911a221dc44588a307fa118c009806f00ea05ea07bc32f254903b61b7836b005e319c0758c77013e04b40518c75021a0ee42d283bb020e31bc29b8b01061a508c1b8836f06d62d1c0ca836518ca0d34342868b0d221a3c6298c6b06ee24543de861104e6190c60440eb86de0dac0518c75013e0d9463283b906f603b408394230d76189c33b80eb077614dc6378b010b761b4c9ed8d7b06ad03ae1dc836f06d605ac63486bb0cee508c313809f01da041c075836518ca0dec0178c67014631d429280f718de16ec36993db12b65044384830b18121d7c321857c81ef0dbc1b58c6d06ca31941bd8371168e0edc1a683ad0a622c0454a81590daa318c07b8ba90242170c2f082c102fa004c00b806f02f7218455640f7982e03dc00682fa82b30dec1ab892f126225549ec93dd116a05646358c710096245a0b5c09f01da041c075836f06d6028c63a802f18ce0dc45a3834d077210bc0b585c30b7e16ec5d48c6b18de0eec2988c6d16022a541ea808b18c61b548c283e70c26508a045cc171016022c08e8aad002e0b020b5c36f06d600bc633848b013e03b4083836518ca0dec0518c750a4a04341b88b47032a0d342f4887710262554096867727b61b4c36a8c6f18c60eec29884f7152a2ea40aa811d101504a62458195024e1c8c2f985b5153631ac2f4806f102613442a48157175201440458aac81db0dbc1b2836b18ca0dec0178c67014631d4292809f021a0dc45a38195077216a42cf8c690d7631c424586770e4616d467740eb86de0dac0178c67014631d4292809f06e22d1c0ca836518ca1b4407581070b5216942cf812881d7028c07580ed025b0ee435d40ed8c36189c2fa86d106de0d941b58c6506f61da463a86770ebe1c6c379876f0a62256c7c78b0081470ee4a1183b9015e027c086836f06d600bc63386390c9a30240518c770c221aec33b86870cbe31ac07685bf06de0d941b58c6506f6027c1b88b470da21c349ee8107172e25642d48c71119231a40938723290104a66348c6d18e2122c2c340ed86de0d941b58c6506f60dc45a38195076e0d346998715150231bc28a853516022a542dd8c6d00360c24096881f02222ab402587bf0eb2204446840a38c720ee405783ad01da028a086c36b06de0ee41d687930f1a1e446398c7718ea028c05780eb0c7203b638687850e5a1842075c3b9284502be31f942281470edc1d681070eba1e1c38c86190d0a18fc308409f86de0dac0178c6706e22d1c1b28c65069a0ee42f585ed102e027c63480af01461e4c3c68c7318ee175c09485c918d631c40a184151d9a4d0421240af8bda17ac1b7836b076e147c29285190a4e31b463a8c6f16021c5438c85070a024fbc42684d68147122c40b85af032a2a6c2f4806f09a215245d485cb0bae17546388c7718d61c8ca44409f86d60dbc1b28c6506e22d1c40b85ed0b5e17ac0178c67032a0d341dc842f013e2ab40518ba906f202bc4b080eb01da17a4242849118d631cc09485c718ee31c435d87230bf503b61b5836f06ca31941b88b47102e1e3463b85c902863b1a075c5ed0b5e0dbc1b2836b18ca0edc292851918ea31bc38a85c50b9e1b446388c770e461dc2057c34d0772204c26881570a92012c03780c28147205c2d781950b96175c2ea85d118e231dc6358c6f0e46) (ReplayFast.packedGroup 6 0x274251849f092e2ab46338c6b0b6602bc637851911a2222c02683f707a62f8a057c36f06d6028c638802f013a125c63585b3093e319c2518aad06ca31941b88b47024e16343c985fd0bde12042fb8195075a02bc63a85250c52236443b8913118e353433b867918ee1e1c38d810a815f0dbc1b2836b18ca0dc45a380a318e202bc45a802f013a125c63585b309462ab42c687930bfa12042fb8195076e0d3438a8a7d09b61b4463b850506f619e4a54940d286e042458040af86de0dac0518c71005e027424b8c6b0b66127c6338371168e16343c985fd090206541b28c65076e20249ec895510f2149463a871514fa1b441928c76813b0dbc1b2836b18ca0dc45a380a318e2049c2c6802f09020d341d68c69013a16c42d985b718de31ac5d4849d09322ab463380510502055c3db880f00de30fc56f80b1002e2c0204ec36f06d631a41b28c6506e22d1c0518c71024e16343c9802f090206541a680af18ea02745d480ed155a01440868157282a31ba076c36b06de0d946328371168e00bc24085fd0f26028c63881270b1a17dc0ca84a7093a319c6358525082a21dc46380ed0aad04363c9819500a2055c3db93d900de21e47658529160102be1b7836b015e31dc051802f076e29f42fe85f70982136a057c36f06ca0dac6328371168e028c63881270b1a00bc2fe85f7076e0dec39185b5015e31d438a86d10ee22564464810b8ab203b625584da815f16d41b7836506d63194391837b06e22d1c2c68793005e12040ca83b7013a2ea4057895f11b2065c28d8b0102fa31ba057c7710ee61b4c36a86790cf631bc6318c6b18a6025460b40a3805e17f42fb837106de0dac5a3836518ca028c63a80ed0e361cbc63b837b021631a42cb80af18de12dc26d410b8902128c24f8497155a319c63582810c5216fc65240ed805e17dc3af40eb8f0e4d0c3c240af8a361e4c01784810bee0dc41b7836b168e06541b28c6506f60b02051c02f0bee1d7c1db802f0bfa1c5436887190bee0dbc1b5836518ca1c6c39787310ff231dc722864506f6135c63384ab096e31bc28c85bb0ee2027e4ad88bf09e100be1b5836f06e22d1c1b28c65076e0ee401785850bb2178c2c9858d18da31c404f8c7706f6028c63a8535020e1c5438c85c70da2189c63580af18e619e49ed895d18f22fcc13f8b9718121cc432387f8815f02bc35d887d172d028e1b7836506d6319404f8c7706f60dc45a3802f0b1a31c42c98c6d05ea31bc2cb8c690bca17642c2834d07720eb409986d31752172c08385330a6e2c040518c731d162e5c313871b285a0d5a051c30d18ce31bc3698c6506f618a42898125125e0a0413b8955155a314c9ed808928cd027e1b7836b06e22d1c017858d011705ec638402f86e20dbc1b58b4706ca31941db834d075a00bc633809f021a028c63980ed011631dc08581070eba16942cf87870e3231c433b8c750c5209f40758c6a82170dbc1b5808b18ee00bc63380a318e612441b88b4706ca0d341dc83ad0bea042c297853d18de2c040b5816082170dbc1b5810b18da14540458c7701da00bc63380a318e6124404f810d06e22d1c0ca83ad18ea18a408888d90bd221dc49c89131026231c0948c6f025a1e1c3c286770da22fcc1d28708825b0dc41b7836b168e0d94632871b0e5e31c4093947e82530dc41b7836b168e0d94632834d075a14c45808a95116a04a43978c7082230dbc1b5808b18ee027c1b88365075a044433b87870f121cbc63885b10b6e31bc5d484ff028a062a088c36f06d600bc63380a318e631d4314810b011631dc076809f021a0dc45a3836518ca0d341dc83ad022231bc2988b01152a04a43978c710b660562094c78515ce46a43688357054a24c48ba93d906620552088c36f06d617d42d8816b18e1042e1b7836b011631dc0178c67014631cc248809f075a0eec29a812d0a6e31bc63a872f160218a43c387850cee1b443d3846104ee16e4629869918d5022e1b7836b014631cc04f802f18ce04a4083808b0a6a31d4314818c8117027c094810706de0dac0178c67014631cc248810d06e22d1c1b28c65069a0ee41d6810b18ea18a4045410b8a2a0654297853d18de2c0454a85bb11a217a448887bf1026012c0aa811d02422ea40c580d90216004c00b80c7155903b6076836f06d600bc63380a318e6124404f810d06e22d1c0ca836518ca0d341d6811118ea05cc63b837b0252041c28a852f0a7a14d43af8c6f152a1c6c2dd88d90bd2257c409877302aa19e433d8121060a0292094c09f021a0dbc1b5802f18ce0dc45a3836518ca0d341dc85a90b4a167c6348c6d18e2147c0944173875a1e1c3c4875d0e1a041a088c0ed0c4e0dbc1b5802f18ce028c6398491013e04341b88b47032a0d94632834d075a14940458c7702f61e1c3c48c710eba1cb4368861b024e041c690811108aa012c0ab880d27b2504443c83570b622c042988c6e822331946388127075a1e1c38d8525032a31a42f98c6b166611d2045c36f06d600bc6338525013e04341b88b4706ca31941a683b90116041c2d4859f18d204a4638408b86de0dac0c68c6d06ca31941bd802f18ce14940518c730922027c0868371168e06541a683b9075a17d41608c6f0a622c0454a81110b7e170c6358ba90116318c36a812506ae0a0413b8931155a314c9ec808d014a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9c1548323059a2f4a1ccc33317f90dbe31181f105c2076219cc2eb29590966a2f823484af041411a81ff0371073e0e783fd0732105412c810506c222c40e681b4839f0dbc12b860b039e06e212bc36f0732105412b878722821e0c2f68d4910ae1c6212bc3fd073a0e64228873704ae2dcc1b7839907fa1144142947b04ae0a1c19c833f06461da40da82ad1a2e118489c90e520c243fc88e8d11225d1186a3d8461253e4b8490c92e92586464401f8af488c351ec121846308c21a0c22c804111da4a5a231d33b06c5118648393b506c50ff61cc841508c20dbc15482bf020a0a1415582eb0f060ff40dc44618732105412c8ed102090dbe1cc8415050604141b7823511c201dc15282eb03962b343c18c970c1a1d0a228c339020a099420ac2dd29610ffe15e807687fb183468443d58bfa22821e0c043125502b6056940f0a910eee43b83ab917a13ca1d4c5c7092e041a1d3c5390e290e962e683c0874318549fe41a1871206f40dd831103410df629a938a86f71ea4258429b85363d147e54379a95214dc5ed949686e310e4116867486c7010492843578c1a182c214842d1d16167434d87570efa1ce42c043538c2e06f40dc82ad03b63f2c01184c30d290cd625f84bd0aba13ec08343298aee111c220844509a6041c19285d11a050c960a3814106c632a2184c08d17a90c1e73d8106860b089c10e430184964cd2160c291017d09fe3bb865f10f6336c35a8e8a84fb1bfc74c949b0c6d09d645f895a84ab338c90a419782820e340a2418f9d6e18da0c6d23d05624b420bfc3f3207105662bb8159098105f659681aa82f702dc0334173a8261b320b5d2c702c314148e841598c1a15dc09641558aea12fa0a9c4bd0aba04c2099c4c1025b0ecc25f40f98cc210ac3ca80f882530f3c21a8d98824f0e6c5444125800e063a08bc6630c09009e2538027018904460798c5e821b14b4428410ba7b6216412a4109867a1d141ca82aa81db0dfc2e0817e81870eb41dc8268816350bc14183ad04d102be14380c281570e643c240a589aa12fa051c38903410276149864f0d79022e14a9484809b1014a04402f8c522234289402d86de0dac1b28371076e0d346328b47032a00bc24085fd013a31b42c980af009a2ab425484a7093a128c6398c6718d631a43c983d501162a5408b811b01da004c01688d3181220fc31683fe81170dbc1b5802f009a2ab42538c67013a31b42518c6907aa12a46398793093a0d341db836518ca0dc45a380af0b2617bc24085f7032a022c2f488d1102622ec0aa88b5099e047463884ab0afe1604398842881170dbc1b5802f009a2ab424e8c6b094e319c2548c7306e22d1c04e8c6d0b2617bc240819506ca31941db834d075a16fc2dc85b30b8231dc6378c7117521cbc53e8ae70f0e1e1463a8c630cee1b44180862906ea144c9eb893104ee4f64629815501120292026c09d005e0dac1b78371168e0d9463283b7069a0eb4055804d0bbe022c633849f093212946348c6b18e601444a885bf0b7216cc140880f18ee31bc6388c3f0e5e29f44298ae718ea01bc6318301014a0dd40a9408b875a0d341db837106d60dbc1b28c65005e0274055804d168e02bc6368593090202c40528155101a203ca0888bb113e022c639810918d6125c0518c6900a20f54267843b0a8a010c5b34109805e17bc1b5836f076e0eb42df85b90b66170463b8c6f18e22ea43978a7d182e1e1463a8c630da20c04289408b869a0dc41b7836b013a0d9401780ab075a31941db804d093631ac2df85b3011631da058c3ad069a0edc1b8836b06de0d94632802f013a02ac02685df0bde12042fb8b47032a01bc0518c6b0b7e16e42d98c7718de31c43978a7d15ce1e1c63a8c630cee0c041ba80b118e612843488c691a2a314c028858304ea04740a940b1850218a49eb40a3892e126c6348c7300a21ebc4a8404d968e02bc63685930bfa028c08d8b01009a1e4c6eb8c73002e1294633404d8bfa12040ca89110bd201444098c6902aa127c0528c6700de013498d40a3968e31b42c98481032a004c0588c730f26234c2f48c3f102617e40518154816302646368b47094a128463383e918d201b41ea805120e902ae04c83ad069a0edc6328b47015e31b42c985fd0902065454a81170236004c0588c73094a126c2508c6707d231ac634806d07aa03b40288e23015617a2058ca95076e17f408d8013022e03641d6834d18ca02bc6368593090206543c980b100a231a424f849718ce31ac076887711a6309445e883f07422ea40778c6f07ee132427940ed8b72170463780ef175102c6140879318da164c2f784810bee065405580b10bd21f6c9ec8157023a048409380a5175231c40778c6f286216e42348c6a815f31b42c985fd0bb6147c29085230a2e319c63a8b0118de127c24c84a7094a29f46348c6b155a31cc63b837b0cf202bc3ec812102fa2ea2057c809101e255463c93db1a9a1b443138716813b00bc2fe836f06d60edc04e8c73094a128463380af0a4a149c63a8b010e2a24cc3d840af86e20dbc1b58b47005e027463984a118d2165c2548aad00a2129463385fd09020d9463283b7069a0eb402680ab015e22441e983f6815f2f8c01740ab9026091c0ab80ab014701bc052409d805e17f4240837106de0dac5a38195076e1e4c0518c710b1a) (ReplayFast.packedGroup 6 0x523c3ac83bf1b4d014e07f8962809f014c027805113e1014e4d5805313410d6e2e285cd08490bf651a897100a2269a167c09b2051079e1e6845708ce0e8c127929e81df0f3c81b80fd1ef23df41e69297098612dc08a8f071e064b148c4894f01b203bc15382fd063a05ac9418d0b1ad60acc91d87eb0fda288c50c89d91386289c50f8827123e0b3c0f385b70e021624a23835b0d9d2aae37f89b69553100c1f542d9899a0b62488c89912212a9e9c28dbc954b15dc1a24a9fa36e40440f291c695374f1c46f82151a4d2a6626387a6952b0aac1af82a684a315a412840ab8156336a549cdeb06660cbc90040ab81561e1434f83b11d152a3e25084549513198421446e185ae1b846bf4a8585ae3b3c370ce3f0dc12a062668d3694ff010402290f892c307bc0f8810492bb06ac5e3882909864d7474f84be92b7112c03445c18b82116a4acc3ed29660faa0a9c60d187611d44aa8153097d25565b78533020d254611493908e73182c15582a70e723b9437a494d83524fd40e349398e1e0b2a49ac31b0595058e3a58fbd02c524ce0f082d71c9524c615587430e82197c698436ba93e0dac661492f897e0aa4a398144925705649a14917879a3aca48ac2270c0524464438dd4920b112c1f449038a621c5a474c06115510eee2dc8519077518ee197911886230c4418b82a683970c440e5450b8d52189c2178441195e1adc47c89fb26910dbe296850a83f3183c0fc860d0e1e19541b7863b102919be81c923d0c2e4a647f0817f079a4b3433788e912064af4898926303ca21a49678d15085e5182481c8e911db003489848e9a47a185c7d1929891b7002443048d988b2093c49a4137812e002c7cd813700cd23463068dfc919f3ef42bd8f60919b1bfc79548cb96de14cc464c46f020d231e199864c918707949cb48bb87a2355a45ac3d10c160acc265887f163636aa458c04500764262450c4471a29226e2368106911b1d2453a487b889a0fa243cc60d1c0a12ca436c6a92595118e5f5832d08c5219e19983a290bf304c7d047ad9f5e1eb45f5464b845a192a2a7c54f1f41216e1698e6890b34ec43f58fca90a70574227446388c6217a428c6592706194a427d3630ca51f563ea8e0f157e005458442518aba041a021c04304a2240a40fc6b311352076299832689af1c5c25b844109ad11de24b84769037167458e858288ef173423b48198a320fda40bc5a11831072e14281cb040d039e0738cdf0391204619787490e15203e28382a8901b07a40d446eb80761baa17fc60d15650b6e17f82da901701046c247a98f520a9a27ac5bb09e909fe30f827e895f0114257441b8086106a017c491005d20262dc845c8fff00ec427435d85d65242104c493041108361ae820c895b105c25645918b7216423fec33b28951fa620a8b188683171c1a047df8082362220bc613082d1f6e024821c8fb3171ca3240a38622028a2c3c3650b0d0ea62ce83a88f8f14cc54247bf8bae4c7a3dcc6f90b9e1bd2018c4a700624c9a3dbc9f3137e01cc03c896b015e27a23d7c105046a07fca3d47a9800e002c25e8d3d24bd1e9e1e6908486f70f441bd47a58afe0bd23cfc03b20f91e4e0028ad28d0f1a1c113822920cd1e3623c90b88f070cb499e47758eee3222399c7330ede0bd2292c52d094e041a017c525005d1dce2df84cb099a49da3b7c52b096e1f7c26b844107d51cce25b94288d0b1ccc946894d245d196e2388e9c8b1b1a142c6865b214d09961dc82648ebb40fc869809b226d1a8e11490ae8b3311e4897420d841a1664351474fa37249b427792628e671ccc15782b123251cce7ef91628e6305dc2604489892612542448d728e5b173c8034077871601da38bc59d0b8a041a0eac3d103a913d636c84f507011c2e5be829c8e1330149b9439d85da029c282839d0dab0a9c26084bd0a4e1bec30d87fa8d7b1ddca5b46998b8a14442fa85828d2b198c2ba84248d17283c4be84a3015d1a1e82d822d221d1a1614b858d05660ac4838464d86c6093c8b388428c970f3c21a8f548c8b237c354879e8c832134704840928de4e5410280610c7f00d418cc3191ce118e63e388ce8bbf17bc33085de86a30a141c883508c0b0c7408945fb8ae23a1a2f9c6171fd9179602093ad262e36222f1d397262e0c022f0c0411f9d023e0478397872e30422c9c59322b6472c26491e68b27164c8ac84cd2389164e26584c722a5042e1c2827102150e0636c83808b23121422d458f8b1e17842c88593171117862c78b830b32363a2c7c58f0b2a165c5c845df88da336a2ecc3cd246106de75d81b68b7f45cc8bb84c722dd0e061c0877489eb09d427a458da1623bb486145878e6633f214ac4a9052a508c2c2c6190d75063e0f4818f189d15fe2f785fd0a15156e01e93708ab304c41f545578566035a2a4c441020d1516a15871309a60fb229cc1e11c9514a629a87fb26520a9a293c2ab0df21bdc30f839c8a470f4446f45218ad217bc2f593aa8a3f15a42f785eb098217349d545178df21bd41c791408a271354083450da8263362283c1a1054d13fe0338f1f00d113de175945a89d3526439e44e59e7e130c2bc8957067e0ab406b8149028913662fb90be899f11a421444ad8c260e92255d3a7088e123e3068428890715b447a4461855a342a228c1db1a150c2624e830887fb)) (q (ReplayFast.packedGroup 6 0x7ee4b883cf0abe1b1c39c8d43247607ec28184fd0d7f0f3c96392c100424b2496287490d7e041c26a8733014a3824a15859f0bcb179495f46bf8896100c42683c683f70f3c96392c100424b248e881fb0a5a102428892bf0bd650ac35f41fb879e4b1c0ed83c7258a07ec930918905ae0adc72547398abe1b1c102802b078d1b1e1e790368abf157c363473389aa21ea0f9c3b9051607ca363c01300420f3c96492c1258e4afc1e3852d081e17dc68986bfa58a1d7c35f43c7879e4afc96392c1079a4a5c01092c91a260f1c96246bf8e92179637f8a788abf25c401083cf079a4b2494b92c10c26135c2af81910a064624a5a91d101fe1d7c96285638e9226622afc3cd079e4a5c43592c100424b240098401020e171428191d1097e0454284c75f258a46243a4850781fe266226bc4d519390f1e3a486ff14f21d7c2d283c680a752d402943c78b520fa21afc22d0bc506360c68a73149618b44f2418d831a276c31489e2831b18bc3158a48822f045c03989810d82260a08bc9cf0d822742078c1691392259c03a89c081cb0c6c69940b98172025a010c0e5004203c42af81170cc61cf42d48798822f03c4010855f079e0f34052929681e3008407283cf000203c473e88d1258a462408b923b031a088c60787410646087c42488470fda4d9c1af8f7f25050d7e1e79189067a12fc19f84c32422141c1e782ad057a4e1c11a90ca831b234473e8ca3037a06e46fa81db0e7a1d0432f832306be4b0c162833d067e2584908926126224c5c9cb4117879e39f496292c1056e045c114802c822f1d04191873881e30f3c0108575079a4a5c25b821324764b0411480210aea0f3c1e69297096e084c1e28613257e183491d92c52582039407892c71a261bfc53289fd181e1cfc53c83230d8e1ce2078c0210aea0f3c07890cb079a4a5c25b8213078a184c95f923b258213ec0bb890507e204c420186bf206e4b0c61381e91b5d03c60108575079e0f3494b84b70af2084c1e7923b258208bc025921113564622010c3cf07a24af41e692990042111408b402187a20f3494c83cf257a008491e86170cc64b3407885c50af6084c0cf826b0a560f1c26b84cf0ede32e4722887d1a4a44c420190cd25964b3c9319039045a07942f240f187a20f3c95e80e51cf900861e683d125324b341e792bd01ca00040788829104a1f3499d8509219a08bc0c68021119e39f490985c50f4a0dbc3a1418d879e0f4495e866301ca00042b18dd280430f441e792bd01ca39f401083cf07a24af42bd83cd25321ccc1f7826307d900861e883cf257a15ec90985c5259a03c44118509219a08bc41487cd0f86198c1e692990002184c965818d000e40e40f480210a5a1d0e1f4842f0e774cdc8c54021879a0f4494c83cf257a041c2a484cf07d244c41f880208db7100c0834509879e0f4495e8663079a4a6465c8447022e04c41f4818d8a56136a078c3cf07a24af433183cd25324b340788cb9088e1734215811702620fa40c887a5000e4b2c627903881e30f44968873b259903961e783cd07a2138c3b485cf01ca063495e92cd25320f1c96892d30a12352c15d852f247a1cdc30992cb0dfe1b6c52589271246239c9bb83e9085e111c07890cc8e7743347a4918a8e6f0f441e683ed253106360728769079e0f3427182c7252e4b14963818d0c26185c95f923b0db6248c9bb9189079e4afc15b9401101a0784396d03709cb0024930418d81ca0f3c16392c7258a4b041e692970b9e1da42719189031a3cfc2bc84c30a56135408387ad09ca4afc2be872d0f121efc1d68c1a89cb3cfc26183cf0dfe1b6c49689230fda235c27286cd05664a0a0c6c2c7079e0f3494b918901ca4b1c96292c10b9e1da427192110e76130c29584b709aa041c3d690cb02be1cdc0a5818d0f7e197c3a147ad879e4b1c96283cd252e112c1f584a508024afc38986ff0db6294c53989230cce235c3644737879e48448c480e5258e4b141e692972196057c0a589b30256269c39b872d0e8709e495f871315551cee16383cf079a0f1494b418d879e4b1c96283cd252e14ac26a81070e6a112c1f58401031a4afa39ac3cf24224624865815f0ddf052c4ce46958a92135434a873b07d51b96095812313da4c4c4d0418d8e26219a072c3cd07a21bb40728fe7031a185c39a418d8dde039437282ad054e0b1c1e8818d25091b9637680e51fce1d0c30b86e48e870f341e88735858e4a62372c6ed01ca1bbc1e886e5058e48f2372c6630eee0f341e882c7259a4a6496782290e72348419192cb05561aa40428a251e3627aa072c7770dca1bb437786d10b9e0f3c1e683d109c64af494b92c1258a05ac27d8735096e13548c4810701ca184430b923b056e08a439c83230e8600b601687668e730004231c2291db903961e783cd252e462496192c10c1a1cdc15592830566118c90880e508060fac00488510942498495f82d10d5228ba072c3cf2312130c81b80ff1f961f9c3f893c101c9118e1e787ad08c64ebc93047358dda1bbc39a83cf07a24af479f9211258a4b041e692970c22348430b84bf24761ce47cb92828e6b0f3c1e892bd0e6a12fa370c24b0dc1270e1e683d1253126ae0af823b029626824b8c3cf07a24af22a4c4450a91253e0b489c090cf1bfc4e7470182d2219a09ac3330eb64fcc09a43a3818e) (q (ReplayFast.packedGroup 6 0x1440cf90d28abf123c01745318cce27ea1f0c3e121c2089c92543e1845a1a8a0cfc0210cf219f4500936513d103361e889fb140227e44f9871d0cf219d49834031806200cc01781db004200041e88d1d25aa4b342bf80cd0c2e06740cf8863219a08b42138e5f259e4d542f1926303ea07bc965850b0d5208f49d98a7514da0d843908a3c85170a2c5dc40cd87a24b340ed923d07c20332287cd1d088e32e421581310f4a0fa2284c7cd0e750f861e8923d0062143c966802125aa076c19183d104520cbc0d3928510464c5415582cd05d638d2018c00b07a244c401883e10a0f003c93143e187a2433496681db045a2a1a1afd0cd259a076c91e822f150d0c760078007041500c6019802f07a2003c00392630062184c30b820a8063111c1e8913103b64fec018806904462a1a08dd3fb088e513c21584270932198423e40a382624fea019c3cd014647040078032819b00044a84033879a0f4494c80a3238213f42818021254a4a7401781db24b20334330811b038a00cc41892072676331c41d82c32189046e1e6824900164472019c033038903361e6925907a24a6405191c10a0a4a8c01092a526464a7c3b5824b142e002c13340a3805e076c01083cd00020f440669299253a4a9428084fb0236115c051925905824a7c9cb824b10624cec47f8b711076087411086810d06481c862866b0e4615dc1618a4e85830f3422b83d1253211c4495911d240e0924380427d820e2dbc19a40a3819a046c1e683d1253213ec2808021005e028c94f846704a203e208dc0cd079a0f4494c8021254a0364017811b24b2188c13e929f0cc23564903800d223a2ed40b481fb138a02a464a81cd0d7a1a9213ec3cd0236496406683d1253213ec280802f0042028e33b83cd253a028c1118229045a48c486281f503de0b0c94d86b900d61aa43a58a510cda29d2051c3cd254a07ec33b8623253a076c000821f2722210c91888dd03ea07bc94d86b90d5218cc51e89fb0dfa028c28b41fb879a0c8c197842324e5046e06683cd07a24a6427d850100424a9494e802f03b6046c86281fb06be4a7a0fdc1db005e0f3494e8021254a03341e892990a0213ec08d90c50cc2356490383cd045a0ccc5438179223a211c0f6894303ef14fc5fe92a082370f341e892990586109c21485770cc2481c94f9397049600ca066c3cd254600841e692a501b200bc0668293023614442f585ef0b8a4d041a5411b819a0a4c01785fd26aa4d04a1186190c861842074c67d142d033601080cd2646076c1e684e3253a4a7c3b58a8514ee4964354929b03ea07dc2ec83cd253a0004114939114020c8c1978ccb055249ca066c021079a138c066876915ce173c3c2838f055649cc19787e2819b0f3401780d90a1e19840ed84e3019a11c488e80e924b218840e6869c81d3198476782d7106a1fd40748169240e04062bb8132819b19841e68d590d361a84903862104864964767803390624cec3ad402f9a8625c401784fb0a5614b402683c6805f25c408d84d50bee17ac01781010066076c01083cf25924b0481b91d1022e523c865827d2476383441187c30582184c25f92c503f6103c5cb874901990b0626a83cf2312008c1f8879507cd09f630b83c482370f3c017810123a240dc0198021079e4b0428492c882070f3c0d491d0805f002c0174101800a00ba019c9710a620c746a180330236040ca5a85030d7d00ce18e8531023625c4a5a8505079e350c8658101006638241e3402f805e350a067c3cf1f5503364cc8017149900be01781db079e4b1c1f080cf1c124afc08692c5078e344c37f83f1006629944cb827d019a4622086c3cf2582008428392c8819f0f841e7810d219644bc9608021259240dc160809b019e260c283c7492589033e4bc8021079e1d2c4b29189019e032c4b78963062e3c9a1f0c3cf021a432c89792c100424b24017897109aa4b143af8749020240dc16083978136260a080c3cf258200849648971258a1d2426a875f04820f1c309810084830f3c96292c7081250ac2f24101879e4b0401092c9258a1d248c483c707d60814217923b045e014e15b8bfa805f04344b88021079e1b44280850509f6058496492c1225e432c02984d503524b14083875f231252d40098749080626645268101005e0fac23b84a314c2260c0398075072e2742017c1db079e184c30b831f247629e41178e0d005e0f844124053879e04344b890cb2582008496484fb00a63824962831f0e920f1430b84bf24762e5c1178a7914ce27fc362828b04820d9c514443b82d21bba029c3cf021a25c4865912f02c2141481b82c10136014c8c441fb879e4b0496492c50e92260c5cb84be821b25c401083cf079a07ec280850509f605849649297258244bc9628749020606a408b85f70ebe043208bc10709ae1ccc309840e821b299c4828401021a00c43ee8a611306045c03a8397872e28520d4c3cf206e4b0496492c50e920f3494b84d5022a1d7c283918882070f3c4b892c100424b2428084fb079a4a5c962874902c214140258013035212dc26a81070ebe4624a5a84810896100c537899914aa2934081858907ee227421d41a9879e4b0496483cd252e4b143a481db1c120c7c2af860b0c2e12fc91d853f172e299c53c86c5035220949e787250ed21bd41668e4b09c9157e26b86db07d9) (ReplayFast.packedGroup 6 0x67c3aa85130529067e4fd819f13e50a563198a7484270f341e88213253108262508e630e2e041c4fc85a90e3a27fa0fdc0ed079a0f4494c8021254a142c096842f0002198410482950d4e1284339871711f607b49da911d043e05e468c920724b2356400781fb29490a5633081d90ed20b3c30c869b092e0a52167c209079a03b43308021254a07643b4812d005e4a6c137818d052a119ca2a869b0d424a8c9948feb0c42090c1539259185e49ca14ac0ed079a082438b866107a204cc94c426f893e102a104c0ed005e0f34296852f04121a9c1604209805e03b409683cd0bfa14b429783d1253213f48e084fb2546082433081d90ed2142c21780011fa2090c352841d294908261e686190c424a6c92c818d05ae3a2c14a8f4117da09bc4ea89fd13de08244b542c1831a197494d41d981da15142ef8661079a0f4494c8021254a173c573850b025a00bc21780010bc61e1430f84fb0a0a0b0c8e090c503b249641608d59240e05e442487cd266e45e20ecc3cd03b20034121911d00120b3c47245e3879a00043bf838f25460aac939832f108a0b5416991c1001e49622efc3cd07a24a6401092a50b9e2b9c017929f22822e64991838f0dda141415581d9238249cc3d192588a8b008407683cd254a04b4500875514f6142c289c7492541142e1e680ed25390fe61e6862d0d5e1244489886f07f112b63a489d0825b088c076802f00420f341e8929d253204b425b8421083a17141318229045a48c48628443058606e419a852f0c161854055929b0d6e06321a8c99901b628c2096c0ed079a0f4494c929d044600bc11492310372183409640ed888200c41a880ec8767098c25f40ed888200c429685490ba2098c223802f004210bc1e892cd25aa03b422983d1000223ec9da821f02f20c8c0a39212821b00c4131852d085e00bc010800107a2043422385490ba20ecc96a90cd01da12b447c88fb0f9a4ed402d821f02f205241918143242512b61e892cd00424b54229c6750e924b421d9c03106a3098c1ef84be821b00c4296840f079e0f4495e810d0a02084e3ca8106821b00840868e2d048103b6111947b07c100c6018852b0b46041c0768213088e0f3c1e892bd0a020f1a109c0ed0062168c29581070ba2173c1f283a505ea00bc010845304260ca428085030ebe15140298c97037250bc7a08b39012e063489991d501e24852109c03107ca168c22980ed0a56041c217802f06a2084c5b6435187a24b2c01c818d1e8206e2109c3d1259a433411692cb0b9e00bc00087fb0dd2342c2ef823b0a164b3a076c0310b4614ac08385d107ca0e9417a8021079e0f440768447257a4b24960850302061d7c96291d1000a1d248978a6113a201cc0b48983242216ac0a040ed8062168c29581070b9e0f9417a802107a2114c07692d5259a43341168213047627e4500871d0e4627fc4f6830b86ca1d8a109c02f192e06e411e83bf051e195c32e861b1a6503b62e885cf0b460f940178021065214043af8053192e06e40dd823d01ca032e147865c80a708ec4a589f9137e27fc50086e50e3a487a018d40900620f3c1e892bd097e0f1c27d8716806300cc15d842f005e0084223844500a6502425f857704a2240c297815f0062252c4f989d513ea27bc4fe898d13421214185862f0036032c4004053a812111422382bb085e014c38b834b0c1a0fb201cc3d10071014e01783d10a5e00e69668213247900ce15d83d1006600e491e85cd0a9214bc0298447085e00bc076821387a24334965822f031a1a9c7a08bf913de18bc4fe40ed8a5e00bc01083d10f36197430d86191cc64b5486692d3259e4c8c117876b1401014e1e892cc807325c4019c7950b9a041c27d8351095a0f1a018c2231e82063496f92d7231a4b6c91f874900a500be0178033006200e42e680ed04d2084c1a8c41d097d084e0198031007217340768269005e084c296813104a20292134c52b0a25084e1f4803281db00e40198499092e0fa40198039092e12640178031096e0ecc058c60d07d500e6010802f006600c405885fd0bda14b429584bf00722e5c3068cb90c26182c15d84fb085202ac9aa823b129627fc4f989fb033e190a01cc031006602c42958038816300c4019802f0426152428185d10b9e16bc2208717088a111c01083cf0ebe178c72f94b504d218cc058806f0d7e298c4e9899b090e03a422e8351115628cc26880db01d91afe33d86790d46282c4e4899323be0d4406d8a2c8c6729ec33c8a6084d34bb497090d30c8608b453d8a6f13fe1c8c1458a408163008401780330062084c22087170a9214042e784450ebe178c72f82690ba2111c321863314c619ec3518a0b25ce44f405886690f6d190e32192ec8c6703a413380b103ea252c0cf4269863e179431986430d46298c53880e90e420a14134838b14851a8e38e867914b5190e970874925d118ce53d8a6114f219e497592e90dfe4b622f2d2e725da1aa496f45e3804200cc0178213088a1d7c2a485cf08821c5c223842f1cbe00049aa8a5d14da29d453b871d25ce4364976822d0cfe3f42109c02f0426109a2ecc04f0eba434435490ce81d319e4074455f8476252c4f9896b13f6067c3ae42138066157c018802f085219842e28577096e15741288213274e0f9c11d894b02be14942bfc4a513e227cc4d0896b13f6)))) (q (q (ReplayFast.packedGroup 6 0x10b42c8443b879e0f34244841f0b7201cc22d89c7085b22944458818819f0f341f6805901da00e494f8387185a4a9468192071eb63d5c00983cf090217bc25084a316c2431494e841f019e176c22d88ab048e10b428c8a4912e617e403780731f4e271a216ca6912f610b42fc40cf879e0f340678a4707ee2224451845f085b01bc7d381d8819f0f3c1e685b9019e116c3a68151114a222c1fd8a4d0e9626a220fc3cd07a229645228a5d12ee14641fb8889112222f412385f900de3e9c4e4817102d213ca20ec3d10b7213c21fdc48510310fb633b8009000a099a1c3c05913850d7e3548a10862725dc4bf867913090c2e2698250846f29744e6807312fd07664bd8a5900e6272a0cfc60b07d905be8c791970e92464a095c12b065a0ccc947412ba4060cbc90f40eb9d7603a61b3823c80b303b402c844100fa027e12884c080fb134c25e4059888e0f4496690cd045a01f422383d1219a4b3401c842f00020164942809f019b00041e8821f1b260cbc909857b25a9016603e853f088e0f4486692cd007203b421792d100b215ec2b892d5172e15243a48a6114d627fc33a823b11f623dc30b8cf1276a250c53c883b0e4a1b4c33f92d326864b3a02cc3d125a210bc01c8447259a01f40668323219a1114076800124260ccc96a856f0a92016433a850911f101661e89213219a000402c84c30a6a462c0af814b266e26dc3e586c30fd6035a02cc3d124260aa41e892cd0ea2145486682ad00b233c415f823f2316052c4d786c1136d01661e890cd1f0a3e049668001247a08ec0d589f313ee20a441285b90f9a4cec4738059107619cc24a867d019d03361e890cd0002087c04fc84910821f34479867525a21d2496a8e9d0e76484a03ec44707a243349668445007210bc000822d00fa027c9098e9d1cbe10b496a92cf0c1a04ac94287fd02820514191821f108223cc33a86730d4e1a8c07580cd14c6238407440eb8bae03aa095c03907a2027c9098e9d25aa4b3422390cd045a10bc000832f043e21044798452824b003c8e9409f87a24b3422390cd045a10bc000812525aa027c0bc41258072425204fc509109101f61e890cd045a00040a4805b0f9a212447c821f107619d4339815f07a23a7472f92d5259e1c8433e8a5a8073027c223803908de17542e9846d0bd6107c20e80ed07a20c940af816f00fa4334898918b2426052c4ce89b30256269c6fc814b133a26cc09589a713760f4496a876b061604920b7c15f07a24b3c8699191243230b40a5875f0c8626e2092c14b079e0f444ce89bb136626e40b78554824744f489a906121fe44e40a58749137103868aa816922b9027e20e80ed079a0f44260929880730f3401c83d1253201f620e80ed098100e620e849701da10bc1e88447088a15240ec92cd219a08dc07092cb013e01f491e83fb207200142a483d101da125c20e8447088a076421792cd219a03849658237013e01f491e83fb2072101c11791310012498c0f0835f0072275429e88e9006901f60ec851519e201f40488125075a001c5bf819e80fb0f44966809100f9027e0768497083a111c2a481d907a203849658237219a4b3428a842f079e0c4c81c83fb247a33c403e806f03da4b3c68686a914da29a453b89cd14e616d41c386d309e2155446288a914ea13444af8d6d0ee2048c38d874b136901f61e89039219a115c23e9131018219dc04d807d12fa25ec4c289810b6e0e1c369809f27b50fee1e8822f03d2309c5fc88290d521f349678c5108e244c2189c0ed083a111c222854903b20f448668007000a10ec8e940e181da125c20e84470a92076420280e11c1214d400283d10012498c23e91310c3252bc102835e81c303b424b841d088e11142a481d907a210148c58627046e4334966851508ae10bc81c80e102ce0c4c03e913103da02540c092cf23a603fc1fd84910a7a181432e4491932a266c33d898e87f74d547318db128f60efc4a58113131901f6000809b00fa18e43e8431387a240e48c590cd079a484c0af814b136226ec4d485bb062613cc460883f09220fd2189c0d901fe062c4c383af022503862a480ed083a111c22281d907f60c941e89039231603fc06c90cd2426057c0a589b1133a261c07081130626269211bc44707a203b420e84450a9207648668507046e474c8c583252426057c0a589b1133a03740708169130e26948988313000a044a21dd13123160c94909815f0875102e1e881e103d2498c0049038846f0f44866849701b20fec965840b09260f441f884070a7640e407d800b001e0b3489892630136079411b449387a203641fd92cb219a462c192921302be052c4d489b50c5218b44db899f19e20c721fdc3d1219a14541e68627080a462c192921302be052c4d889b3135216c427988c1107e0fec1fa80130923124424989b50eb22592283c3d101da125c20e854903b2024423e868f0d2e141c9658613080a194c29a87368a0f02443f0849708fa1a5c1e880ed083a111c2a481d922624334966841f045a18441e88617247a3604283440b8d1e1ada167d0d90296487a109c1070b4612ea104c97f12e618a44c041fb996e328c7eb41d989a612ea0cfc197031104b61e789e714c2293422d93cb10e103b60ec87690a1604b40768021079a0f44952929903f64a7c3b592a30a0213ec1048213092e) (q (ReplayFast.packedGroup 6 0x3760238497021a018406e84d301db0ea426040dd8072011c0308497021a033e24b84bb0b8e11d2030c03912e1011e01c83cf07a24af401c8047001601841e79283258a462426191d1079e033c168800d24c1033e15983cf053601c2030c4bd001600e41e791d100be018406783b30061033e01c83cf0bee127c25180a100e3001481b4061804200e400281a8808f0f3c1e68039252e011c002803900c212f475f800b020501861e7804700c200e40029037093e01c43ca80a1879e0084964802f25824b143af8749019d0186002879500b2002c0304047808e01bc240844b093e037401080a081bb17bc3ca80390b0612fc00580050205033e4c18a4d0032279a050c039079e4b0486592c524223df47bc87950982206c1b5815f2312052c4d689b1135226e42dc851910121d446b840718946017c023c00b000a018425e84d3008d018601c80210062040c1d9405f8072350a02cc4c1097a15b444040478072130425e8177020500e60768039070e340c02f8047098212f42b48071013e128c1288535079a03b401c8387008e13042b484bd0f8e01c402c8d0300be027c251825122f252543ca8c2d00c2028403c829106220014006800b2052081c8e08ed701fe4a744c689990cd22652050c38701da13040388059079a1e5461684a104a252548bc83cd25424a94002800b2052470407f929d0ebe158a04fc097001616b40c5406180b200e40768387185a0f3402384c10ad212f43e38071254a340c90384210f2a017c04f80790942398c147944d08aa01840058127012d027e11183cd0002076c1999391246206bc0d6880e80f30f34160407180b20f3488e809f008e03b401c83871a0634f42608569097a1f1c1e8807914b2272452285bd03260e0c038851912ee128c474825113e6525429a82711326297c06e8791061a13cc46287bd069a0d64a1f89ac80f3027c02380ed070e340c69e8795185a01641e68079254a4a8494e875f0959027e02380ed00720e1c6818d3d098215a425e87c700be01641e683d1141628344e08a070b7a1464242809f00e625b42518251292a14d44c78a1301ba0c3427988c51182518c41f810f07ea004c31488611421027e1e6911c808f017c01c80ed070e30b46818059079a011c04f8a9301520282057c67f0cfa29da050c3cd138a281451b80792239027e023805f007203b41c38c2d1a0601641e6809f01522a4c06c8d01014228ac1c98d3e81430f445218a05146e28e433f86d90b720e0413a84f8813f011c07683871a0634046168059079e0f341e88bdf0312061c9f585eb06e60eb41c98a931456290c51d8a390db215543b18a40808f017c01c80ed070e30b4681805900de011c04b800b013d011e0768387185a340c02c83cd0946002c002800d240e4a9481492732382011c92c833105a20a7c42e9315038e37240ed81df253648c430a81b8813f0f3c1e6812701522a4c5028a43146e28e41c2867f0b721194447895f27b60e0436886d3145628fc1c9831505f1017e02f8059079a03b41c38c2d254a340c903809f01420b3412183cd0eb6210c98a81c900fd02861558a9527d9027e1e692a5240e49cc1988247001a4964168800b238101fe006925880bf03b402f83871c3e03b41c3807f0ad2130203fc05f013e01641e6911d205203b401c83871a063e9c0ec807f05864314067809b0a3225ca03fc07f01da00e41c38d031f4e017c04f8059079a4474814853d015e028400b8a4500e6271a050c98900e6264a04fc4a317a901fe07683871a063e9c02c83cd223a017c04f8bd501da00e41c38059079a44746818fa7013e01fc28a805f2052481c0ec80af014205444e38017292626220a8c3cd07a205c4039816909e6291452f88c1107e0fd4313862919a22972057c3cd00b200e428a929d01da44740ec85f5070e30b49528d03240e3d6c7ab83cf07a225cc4bb8967090a16e40b484f3077623043a688a7130616440578762819f03b401c8059079a44740ec805f20520e1c61692a51a06481c7ad8f5704860f3c1e890c5013625cc4bb8967090a16e40b484f3077623042a18151114e1a2c4b285911de202be33b80c2813f017c02c83cd205203b401c83871a06481c1e884810942128c22181d9218a026c4b9897712ce082428c83f50b7205a41d5888880bf017c24f80ed070e027c076838700be14cc25e405f87da004c0768039070e340c02c83cf079a4a7c06780af00fe145402f8a59148e12141fb88891146117c2e0806f1f4e272a02fc0ed070e033c1e683ed00b24a7c057807f00be1a4434682130979091e12180010f69084e2fa8c2d079a4a9429a92a10de64a743af92a30e9229ec3698a7880ff0944109405f81da00e41e683ed00b24a7c06780af070e30b49528d03240e01fc02f40af870e00e42b48e5e80ff0f3494f866104860f440f6825f0a7e094492c85150eb612bc4218769262a51540e492a305ae13d202fc0ed00720e1c681801307da01641e69207048e0fec04c80cf253e30b495282430002447405788e90586017c94e8e5f0a2a14fc20f8a5d139201fc4f989ad0fae19a40908ce8883f0f3c1e6842d0b720f3c1e88a49138e121c2e0816917890fee0448fa6848f0f3c1e684450912107c2dc845b114a22ac445824707f629242fc806f1f4e10ea222c3cf079a25cc4bb842d890a) (ReplayFast.packedGroup 6 0x38601883d101c2064c0d4c15125a1038601886611a2a0f448c5816f21ca331c26a82491a7a1d7c8b489d1001e03820c9c03107a2064c0d4874902a24b320d4c03107a2054496a41938cc200c468a83d1032644c481c8b6f0492498c1e884db0ebe14dc007899901fe474a0c9c03102a3134c02f414f81de005412183d1259e40fc09692ed029e054426184d523224ba497086430ebe064c2b48577061612642538a61130601d40c39137013e4a2a0c9c3d1259e00c42608131084d061e159881082a340fc1e892cf01da04b4321875f00622e6c921814f07a24b3c25e84bf005e14b44f3825103d2100496c414f80620fa41e892cf025a4ba401887532486464415b84c307d6190c30986cf25b22484415880c825b00c43cc40ef802a00c41e8812d01de4b3c974814f0ea60fa492184c32322500415b882711d61b3c1638642829f00c41e892cf019e100c128842707a24b3c12880a502621302077c0ef0029053601083d100624b443a9923d07d2213496581070a6a462c5d282b7000e002496991d31266498a0a5c661085504b6018884d002a0f4400480ef259e4b6493480cf03c2490c3a98b9b080613541288107049244dc237842681df002401883d11a2a03bc9318249226103be067805e81db157405240cf89a6357a02fc661085210ac2338250802b00c41e783d1257a4b0c00a884d257e4b1405084c309a6135402f923b0c2e1d4c1f88403020e16bc06781db1a161fec07693df2592522c9608e1d0e9229d43158a7881db0ab413983cf23124b147be8f7907a24af4018861f0c424b1c93086ff19b2078c0e08a531232247c46e89250fda18c461886dd01aa035c24684e3070a14740a680592421033e018875307e20f3c962884d257e033c30f8621258e498437f863711e223bc9c288eb1da6071c66c93f52505033e01887530806041c30b83cf07a24af496293df25924b04067875f0e92140412040cf879e4b04201810700624b1442692c90ebe1d2412089e70efa0c7c379405f879e0f4495e80a1231213542618031258a213495f82b700be033ca00882711d6336436786cd258e1bf45d280ed2591033e1e780ce80bf0f3c9628021005e4b04964875f00bd033e0f084e481430f3c1e892bd00624b1442692bf17360fa491d840708064b0425f84bd02ee00bc9648b9700bf00243a4926103c2279a00ac3cf258600c481b80150ea648ec02f92bf07d207a41e783d1257a130c8c492c5056e500441488270fda23ac7e58cd90d9a4744963816b0dfa187c37c800f059a14e4930405f806200e630983ea802b00c4050861307de0f3c96180a10c2615f41e792c101421004961903700be0f4495e84d5020e16bc01c92c50c32184c964875f02061d2406c8a6b019e003c4f3926103be070491d8a311a16325c783830f13320b1400a82e505da260c3d783a2819f00c452a862707a21f743278a7914ea146c24683b509e622fc4864039879e0f4495e8021007209a428181028073184c01c40a1879e4b0c81b805f048600c420792bf0bee120424c84a7094a1a840508021005e2b9c96080cf173648ec0f489e313ba199c33589e715b22752067c3cf00424b24960802f206e0f4495e803101de4b143af87491306279c00a89988143017c20780a1079e4b1496184a50486126435084a709024afc1e892bd0062033c963942b0dfe294c539898114be09dc03a845f225e228c04b89090fee1304355872f0cce29e2067c3cf258a129c24c85f707a24af41e192c925821d7c08187491306298403a800b225d02861e783d1097a4af202fc3cf07a24af4269805f00c314b425e405f879e0f4495e84d300620f9c30984bd09f60f1a01cc03107dd00ce18584c080630f3c1e88039257a017c01c83cf00664b140508021005e018496092c90e9212fc3ca83df0ebe00c45268a6f13ce298424084a10b6629d4316812d257e19dc14a946d0cba1b8c99140a1898200ce01c83cf006644bc067805f0b3a2b4c2b6857925924b1405080590896128c9608b9721961d245308983013601d40399037142a27440038bd881430f3c01c92c5019e15e4964859d00be00bc13184b725822e5c01887490942128c5268a7513ce028431690371c124afa06ec00102d20b5477540cf80be03741ef80cf0979037606780dd098104363b3874081db1d2496040dd80be033c06e803901da172c2b58039079e4b240198ad3258a48448978f7d1ef20f448c492c1172e1d245268a6b14c22744242807302d20eec4c1814f0b5626e2076c59d021e50c206ec3cf0072017c22590cb0946125c2f785f7242200cc897918902be052c4d6896500e601d439a8fa71345033e01c83cf006644bc02f802100c24b0496480cf006217dc251875f258a02843a49037130629840398007176a2742067c039079e008496492c1242200cc897805f093e14b40868409206e4b143a480cf089a16a486580c1072d033e1e7802125924b049628749020e1d7c2e8850313a205a48e84061806600e423b40478e920a52019c3cf079a00e494b8061008e125c06e861300660f7c26983a501d900ce0308047092e033c1d98032819f033c06e806110d605420b8c0ff23a1033e01c8061008e125c23a85cd019d03760238497021a018406e8473021e12f20a8c061008e125c239810f075212ea087c5a31101))) (q (ReplayFast.packedGroup 6 0xf3494e812d254a00540008221108e250c0fb83cd253a04b4952805500f2144c03a40b1802a00c434086830cce1c74527409d8cc21094233889a80eb0f34018807502964a7a03ac015142a0e2c00083cd0442211c4a1812d254a1c9c94e876b254601d4353803306c20a0c11c810528be0d0a03cc365158d01d600080150442210c47e80310d02115c2134055802a0f3494e8031140a013c51e8693084d013e0188a350cd6199c4f687031481011e018842a806700c402a80330cd219b45284033806229543358a74805b0214342802c802b013c023807900620054057809d008e013c868807524824b8c8c782b70476252c01987ff13d615dc191892f010900ce00a84c3013a01d49208e4f25c500560238075009e00cc03c80150cee00c4058409d808e01d4027803300f2005433b8031013a02c607683e907de183425e84bf026214b41ad852504a232e420184cf0abd027602780790062011c0968075006613543af809d015f135405780b1061613fc253849d091e0faa058c4d309aa13041a58e87026202c2057c57702b213042ac8e8681430fa41f7849902a5027611d894b00a9011e03a804f006601e41e7923b015e028426a9189258a0adc023802d806200b2023c3cf009e01e405092c509a613540578033002a00c46fa80c107d6033404e8107004204c42e78047259103361f88075079e48ec03c9189258a0adc05780150806100481b92bf03d236bc40640c180f2013c05084d5015e37d403a8033002a00c41e7861307c64afc3fd86a9031a294453a83170cda0b2c1b38054814302bc03a83cf2476013c03c8031014212f425f9037004200bc96483ef258a2e5c3098749257e07a44f3402d943e2894333866b005a28a2057c3cf2581027603c804f0066005404e84c1097a13542698107064e171c0578a5c813b01e402780150cfa19ec04e8a63098212f42698326813b013c00a867708ea171c2604075879e0274960809d00f200c43a9804f0066005433b8243079e0f4406080211d7e03342408499094e100495f86a914d229744bf80af0b7201d4897845d012e229409387bf117e036436884f8819b0304010804f00f200c43a98b9b0a661cc2060c3cf009e01e4018809d258a2e6c26a87530066005433b92c90ebe1d2453a867d0cf6298453d84991d4d027603c80310ea62e6c299804f002a19dc06080cd0802094404e84c08183030400a824f22690336060804f025a01e40188b9b09aa00cc00a86770ebe093c89e91391f722232060c04f025a01e40188753173614cc26a84c3002a090c125807f084e0c2c2b48577001a129c937926b24ce45a404f818724a901fe23488c880ab00c44ff853113e1013e1e8807f002a093c4764039809e25d44b2805512d500ce0188079002a19dc01c803280ff0f44931824b002900ce03f8079002a19dc01880330ea60fac30686130d7234341dc83bf08520f3c93092bf24764b140f0918905960adc4ec4033802a01fc1e7803304964982019c031002a19dc03c80cd094a01fc04e8bc327361aec426947b19ce00cc1e89263259a433481c923d045e077c4ea409d85ea109c2e6847d04d2002c1b7407f80f2005433b803100fe030425280cd05ea003404e8b81084d030603c80150cee00c41f480e1013901fe03c8031002a19dc03f80dd01c20334252800d0012236c9cd947b00d200cc06040e187d618343098d0d0851037603c803101ba02741f440dd806201e400a8677013a03361f78613178502761e79189002a19dc0068009001e44bc136903710c2474408a80ff132601d44b1407f80f200c400a86770073027414980390d7101e603c8015079a093c88e4079802a0f34125807e802b0f3c1e68015252e0f3400a929f00f20f340188d15223a0924004925880c314cc0304079879a00c468a911d0486033407080dd00f2092492c4079879a0f4494c84c10ad200c43308cc71a2a34f48149207223a188400791c102d201e4078896708ce255412889c70a6e005c4c440798cc200c468a88610d3e1a74233881d064e031429a829100f1037606683d1079a00c43309299198e04b454980ef24b2188400783cd07a249cc01886612532331c903812d1a2a44748e0816901ba1094054846d0312271206ec3cd223a481c8e08169000214fc5ef80dd1dd6272c95182cd01be1be4190898881df0f340188d1504924472070c0cd079a0f4425e9298819b00c433083cd07a24a646638d1506b6017c01783cd2052481c88e83d1253214b429784fd00f206248e0886102d2271c4b380191379005600a80ef029e038412180cd02a300c4076866107d20fbc30584bf097a15a42968131020e129434f40cd87a24b441e8803101c23454898824924c60f449668031173648f411490390cc23454214842b0b8e119c06093a70d5a0fa430985a107e204c496587bb184e063c41286ff26764b4c0668339250903061e892cd247a08a481c9131219a08ec060809b12d5047e2f585ed09b5038601883d101c2047c7de812d24264b34968928507a200c468a86611f2e48f433788390ea5047e01883d1035200c40a880e10cc200c41e892cd250a4b54886819b2479038633080311a2a0f44070812d04f244c496692d123160f4496590390492498c3108d650c224b4c33786ff280e14a415b822903d227f4513811f13c9) (q (ReplayFast.packedGroup 6 0x4a64018802d109a0054015804712da00c400c83cd07a24a64015802d002a4334504805113460db4a3c884d2072026c8988d15259a396c508866702c62852023c28d094e1d4c11d402d80320f44966801907a200ac86683cd25320054018802d1422011c91e822f047627a2023ce1d0ea500b600c83d1259600c400a8a0900560f3494c866b0cce27a450a93b30476275c6858b9b0c561fec509402b80320f341e89299002a00ac5b092cf259a00b40278cb90c1a4fec20084a5008d013e016801907a20f3494c802b259a2d8496780150936105c023c86d142100b600c83d1079a4a6401592cd16c24b3c00a8031005a198c65c819b08ae1a4c20b923d2596177420586a924c607344f1402d80320f441e69299005617bc9668b61259e4b545cc804727f6100484384a5094e4b2c01688730d521d2c09d8a7514ee1c7c51e404787a2006496a83cd253200ac9668b61259e17dc306861319724b443af92cb179e34d2015c019079a0f4494c803100563ef496a802d0ae2159408392cd25a21d7c0238749009e14cc29a83eb149a29e4306861319724b2c5e7862914e9013e00c83d1079a4a64015802d0ae24b340188fbd25aa159408392d10e92011c3af83e909564e9c02687bb0a5a31fc30592cb14f21bcc37f92d2808f00641e892cd25aa0054968875f0e922852016c3d1003200c47de92d5079a4a6400a8e870856115c966860d0cc24e9c967802d1412283c023884311fa1a0c34080b10e46285403c804e808f00540188001043a0884111866d00d61d2c060402d80320f44018842b0cc24b3c96683cd25323a1c22b8fbd25aa00540008c7f0d2600b496586a9283a29dc53689070e464cca016c019079a0f4494c8e87006210ac30693fb274e14cc426830928ee21ca015c019079a0f4494c80150062484c0158e870856115c966860d0cc2198c9d392cf25aa1d6c199884311fa1a0405886a7009e01e40198a1506c24fb2015c019079a0f4494c8031005a34543308803197248f496685c7008e04bc30992cb0816014c5e7802b13ba278c333866b13ce254c4ea402b80560734105405380320f448989213002a275c18e91d30312253a023c019079a0f4494c802d0cc232e42e38803247a00c468a801507d60fa4309859b2596160427f840b029a0c2499389d6805b00641e683d12532005401892cf005a0fac966860d0c2632e496586b70b8e11f4049835e805b00641e892cf24260f3494c802d008e11f465c860d0cc6046a023c01907a244c429f8015006200042b792d5026a1d6c19991d31092001c4038cb10d5900b600c83cd07a24a64006800524c640e401685eb08de50a4255402d87e200641e683d12532005496686352596184c2028306803300640168577097d00b600c812d002a0f3401692a5253a481c3ad8333108e250c0fb84be805b00b40188a89003200b4255802d003200c42138569173603b40af823b129610a4018860d097a0f9c29685250afe041a016c0190062011c0508031008e00b400c80ed00ea09440298031008e00b400c80ed00ea094406785150ad204b43af8b9b0cee34540a8818918fe1a4c18484ff02be08ec4a5858f137e00cc50089fb12d6170c0ba4075897604c41f44055866a15a425f4047805a115c00c812d002a00c41e692a5240e1d6c42187d311fa011c8e084eb223a3454237929f19e60cd49514047825a0f349528015240e1d6c42188fd005a115c00c8aed254633cc94f8661008e0944029c4fd097900b622b8019025a0f342338469005a4a94903929f223a0ccc46381e7254605a457691c0805b126401883e8803304b4018805509aa1d7c00c8577061600b4135849b093a13fc0af823b129600cc4f889a112d60144868402d80aa00641858577006200b40298073816e13fa029c03100aa0064185802d099e183c68a806f090212dc2bb8569025a13543af815f00ea12942538053094e027c5cc807280eb00c41e787530476252c4f789f1134227cc4fb89ff0a3220242ca81950b721e3c6b8407388020034005807305520aac3fd830f072250ea039c38b04ca0d1a016c0190aee04b402a84d50ebe0c2c018802d0ea6129425384ff02be014c69e84030802120425b853f09a6005402f807506460aac04e8a09141a268c5088a0b138225b403985b902420a0402880ac813b075c1334075802a00c404e8a41142a29d403a8982813b0054018800102de190c09182370bca212c3b48679062628dc505807591c21762029c031025602a451a8a4105fa28f433390d0805b006425b8055061615dc2b4853f09aa04b401880af09021d7c00a803107a2057c11d894b13d227c44d089f313ee27fc7d38595032a1e3c0b789bf02460b3c039896b0952129c01989ef242e04d41dd40198062109c018805509aa1304098801902b20faa00cc12d0062015426984d5013a01fc00c80750982173401681310ea609a424e875f1a7a2fc44398052805b0e3c3c3401980aa130426a8031005e17341348131093612743a9802d010a1a1450e89d912de289400c83f8818300545378a150e4631fc53d407589aa005401882a90556130418788550eca00bc2e682690262126c24e8753031a197401a82cb2076030c3ea4055825a00c41e692a500aa0c8c197833324e6481c1558577028e05142608427182e169c295807e80ab) (ReplayFast.packedGroup 6 0x415c420780023fb20fcc0011f8d07de0008e0283cf000441b41e3800238e20ecc0010791075e000880a839b000443f41c580024cfa0d7c0011ee106b60008b20835300046a841a180023b7a0cac0011b31064e0009418831f00045a4418d80022c7a0c4c00110d105d60008c1e82e700043d0416980021e720b1c0012659058600093b082bf000446f415380024cc20a8c0010c11053e00093c480070004001414d800220820a5c00126dd04ee000936a826b00049c4413192621302096c229049217847488d90821f0a9c08782aa824f079406d412380020d52090d3cf1235046e0009348822b11e4908410f952a0d1c1d782ca820710cc2ad8efb1a6d03f687f8005202d03ee16980be81e30ab473440ef80023762074c0011b321d242178d550d9d0386000939281bf13bc16b930f19be3b3a06ec00101b6365431e40db80023102067c00103be4f1446f931526ee071c9fa8164819b188c30b861103ea07e46858c970589030e30a87f881834e547048319040a21342048641163a043c251803480ef359c03b8856817f00049c640b1800205ca056ca9529720aaa054c00126310276000944081271c1c691878a811f2f9498540898002365a042c0011e2101e60008d2c80eb00049bd4057880e1b6a029caa904d1014630f8777174a14d4023404f849e000426240338b921bea018c47f225d00be00093c6805735840a3402980024db2011c229044e4302010c0011b0d00663238ee4802f00049a540159f8600061e783cd00324a5c0158019002a00c41e780010046130c26992c500524b0400b802f0d9e1d24964802100660874420937703561cc491d84010ea500ce00b861300320f3c9608023258a130c014802f0d9e1d24964857d0e8e00540188223045219b4019923b14120a2435d84a50ea500be00c83cf258200a40119189098600540188001123e246c3f6933b01ae087441d8149044601ac865401780320f3c96080290056008c96284d309aa130c00b92c7002a00c400092bf0e261bfc66c8a53144e246c6fa933b1fb629e2014c3cf00324b148c482ad05660adc941923b054e0aa430b81a08047006401883cf173648ec9608023002a000411493a50439008e011801500020ab41548323044200ac01184bf05520c8c00c83cf258214fc01492c9108e250c5fe92c48047008c014c02b004212f2011c019079e4b049418031173648ec00c83cf258a0ac459392c8802f00ac00c8015079e005c01081612592008c930802918864a0a014c017005e00641e792c100424b249628749005600e44f3802324c214042828015006200a40e4882d11ae013c261826902061b3c8c48403056e1d4c91d404f803200c41e78b9b07de48ec30981e1257d00e63af8b97014900a600c83cf002e4b0401092c9258a1d2401581610a0a005401882cd152a0a9ca4f8a150052266406d808f13a100a618c8cb300520fa2011c019079e005c01092c9258200ac27d81610a021414017862300462dd464a94a105d60024006949f258a32cc5ec874906a22742011c019079e462400c83cf002e00849649283065e0f3c00c92c525060acc960802125921d24018870b09862e6c0428a2916f6286a00bc017005600641e784c1097a135426981070e620c9c2b685cb2592484401180470c46498402786d50dee4a0c3d8803901f64742027c019079e00ac25e84d30982005c1938023008e188c93084d5020e15b49088731259200541668da2808f1bcc7cf86fa807300546264023879e006401584c1002e12f426984d5020e15b4908873125920c9c0188015109a186c37d82cd00460bcca2b926118464a0a011c019020600aa00bc02b097a005c01886130795005e26185fd090200641e792bf002e12642019037004600e438c87fb062a342c153923b0d0a07a44ec4039879e00640189189258a1b447be8f79002a00e493081e50f1627744f289e113be20d441687050b7210743f69377117a500443b923b0b2e4d14685402387e200641e792bf0bfa17bc8c492c5005600540ed831f187a00e4930878b106a20cc3e293670046474402382cd05da32fc94140478df21bdc07d861f00160e6c6808ebf0f0d00e600c83cf0672188c94186f905660b34179829b23a1005e00c83cf257e130c2fe803123124b1400a875324760adc01c801703b650044118827262a4d9ca0592610672188c94182310df1005e00c83cf00621d4c91d8015031a12a400b80fd01aa1f9c3f59315104e502c406872c802f00641e78035206e07a44b489db002e262a01cc019079e4afc26192c50da21bf418f87190f621fec18a86cd054e26445108a1d13b2286449092830a3a006c0f080df10ca0a741ba82da805b15b40a3402b92e200660168039050600641e8802b219a0f3494c8015259a08ec074883b1a16210c0ed9315038a0734931403980320f4401590cd008e00e465a801907a200b41e6929900624b340198693051210a4306866126820f2c35c4039806200e2023c01907a200c4016802b19ee0a1c86683cd253210a433092cd259e08b4023884d25961ae412640478132000400c83d100564334018802d19ee4b341168015107621243e68057029210a43318427050e3cbc3ac80bf0bee17bc01980890b02161c09f402d80320f4401590cd002a00b44f4822d259900b600c83cd07a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3c40ee80a881e3008c4ab945b0afa03c415682cd209a412c12582291c010a0e01d828287b736fc08240bf817e413208ec11d0046069623c92bc823b069408e8929002a008c815917b03be0f6c93a8eaf05a2002c8e143db804640ac07881ac823b11e40d281ad023a008c38d83db081d0cae0ef832a87b740dc8c48f7d1ef2077c26483db1cd9103e0d680232506255c156811d0e3640dc8c48f7d1ef2059426483da88170cfc4ab81811ac60da4a294407a70e1fac03a439785b643220d6c023022a4d3c1cb8023022a01140d6811b10923ea4980439780460454022928305b64b021c1c2b10e11089612d81048443002c00a41a5800a0052054c0052049005600a80230b310056112801501520924020811b106a2124a0583828153008c12480410442046c41a88491b760e5c96087db277e069420380a90c26102c43e92e08153010408d8849072e02a2205d1dd000e410a112c023002a102c23c911f044a439a1edc3db1051102e01183fb08fe0824114929c880f010409143fb8492010408d88490bc24b021edc885273a0f741ed84b1096616c42c485190916521a0e1c041123906960d2829903850e6e2638878802b11e400a438191ae057a01fcebf0af20cfc1b58930802b008c01f8115002a445c4ab82ad22860536114814c802b008c1c08023007e0454a2d82cd00290e061ad929284231164a2c403fa69e00fc011912e807f0e0401f821087030e6c1c040a988b202a21fcc8af1d9d0fde3bb865f08320fd639f859f0ecd0fb632f827887c70b6c8a143cf8176345a0e3c11b106a071a1c1c39725ad084619683a8838f07840e341f99c560aa20e3c1c727ea0a52011c2c7004504b6309840527f5008e0968023247906261f98188825b008c096838303f215ec7de800b1d3a084407091d2870704b401181f90af63a747de821107a24a120fcc2c706be008c909412d858e008c898802306be04b474e84570af60f9a096c0410492058c99d85e12441008e096802303f23ef4223838307a2002c918922f27aa46ca1c1c12d06ff02240c6910a83bb077c0008016825b008c0fc8fbd088e04b432d83d10016077494f927323820b4405f41dd80160f4432d800503ba4f54809828923b107769449023251608a40ee412d804607e47de844701e604b41bf929d24e6470411482d1180e45e21bfc0f307024f5487a835b23ad04b601181f9000e03cc7de844706fe4474814812d25390dfe1bf81df07020a6c1c18b3722690dfe077900483f30d7c0fc91f0831307940c441f986be008c0fc8663070e198c223842b0a7e04bc90a921b03c2217c8ae432b8452000414f430183c20a32112c2af122e17fa0fcc35f240e07e4037835f0cc603f4144921908e222b490d41f986be03bc87f41dd83be36449dd93968153092c0208209079e063414d817303f202a4112837f120e07743e98ef706560bda11bc22d0601008e011835f07c647c4855865b07a200ec921922f0016092c11b91b287c7008c1f18e9d0af6115c1f6905b07cf01041f343ed8046442c1f1803b1d3a115c2bd83e78492097c9e483ce87c7008c53f891c80470f7c01183d1057242f48688089105633ec83b43df9162005a1e8c57b1d3a0cfc9f440f192ae03c4a2d402385720f340798023002e0104070800120ae077c0038fee804741740118208879b0d7c1e6808881e715ec74e866301e60cfc1e885d30e890f46a2d833f18be051a1e7c041049238cc0b140f38af6516c19f80f3028d0f360c68003079300ec82c43c7845a0c221ddc94b00f10ed612580bf0822097a1d9c14f1b8a02221d5c1e501090e1e2238cb9070e10aa062c6ad287a03121d4c24904bd0e9600591cc8747011416d426385a6098a132c24b04c90e6e022839a8213198c2ba81088737046c1cd439f8b9e39f2084c36b021213a21cdc849106a36b21cbc2490bc10e1e04384fe870b10bc68a4383a5c608a41c1412f888e32e42158613025e0faa1c0d28904520e021c1c20922710e061049114862f001481d41a78452078418b81a686eb0dd43058d3b088e201465c43758c1634ec9d38cb9073e232a126c04504990dce81c828984960a221b7d131000a40e21b3cb3523150d962808be509710bd617a81c686bf011400b435b845208221acc2ad059a14e21aac11b10910d46024824b046d0d3611381748697076c5ff4343856e053219ac2b7050d0cc6277937c864f4e6403a432189921c1a0eac54d03a90be602482f8863f0124219822726a2087c49e895c863b087c9e68bfc863308a40248174838b0adc0e243179056022218ac2cd01b50c4e2e4804681e30b34078431188960faa186c22906131924044430782363b8217ec51705550be6001891085db029c176851685eb046c41a42f382be4ddc36b42db845205d216cc24b04bd00060008a9a859f000416c42c18002143215cc0011eb90a7e000860285370004546429580024d1a149c00111990a360008ea88513000468d428780022162141c00112290a0600086de84ef00043c1427580021912068c00101a109ce00085f284e30004471426d80021eaa135c0011281099600086ea84c70004667425f80024cf2126c0010ed9091e0008d7c8483000466a423b80023ec211bc0011fc508c60008fd8845f00045ae422180024ee2109c0011291082e00090148413) (q (ReplayFast.packedGroup 6 0x2221a6c2b92179038e07f80e302c10d2615b8fca85ef00ec25942eda5da37348c842d785724332127c469288d090601d834c841b0e9c32b41e38bfa1c340b6c405109d04b60a3834902810476a2484be81cf039c0f1812d007e0832073c1e301ce442c0b6800902390886110800f0a21047609680e7221649248b181e3023a05b61d99228823b442c80d824f008205b491d811d08ba47c20b6c04102da0bdc923853f001e2dd425f84112365047680d910b008215dc00784c1097e09048d940e781ce47c4022800d05ae48a2073c1e3001a48a408e80e685af0ed40f140e7825a19dc914824b22c6078c14b923b0756002c2bb8aa5236613042718005203603fc07382cd05ae0a9c1558a95248e24e428b4211809213e2096c6770259070e277849e825b14a409681e301e60832096c211025a48a408e81e2825b04b488581c3247904b691e812d03c60a5c10883ab2452492412582ed0c364904291808911ae4e140e49245059a1d2423742ed842248a41259163247a48c4264924716821472096c211245248f48b1812d23e249242a88b7110924e747d09244825b084491481e3000a0a5c1d5923b249248f41a8924705da12a409690aa86a348a400591b31872127a17bc3c1112623f446c8d770646108c9234211801a0dfa106c35f23e1078e29481e30a42008c004922883c714841a8901b221608340f191f0841b01040c6811b02e6226442487d30fbe149c111824f0a5a48ec22c821101360bdc217820d215514b67de844712950d469178521001a48a4011923b06a21472294c4792475149e2ff92308a4b022412193808a431484917924908ce442a290c00d249248bc91487a30a3b002c8d9451b8a6a1bca267c443099d06461e284d3032213042b681170797112c1e541918a02142c0c8409b806e026a28ac4bf19361302289c33303421caa288c577097e130429585110b9a1482286c01700824422192cfbd0af60c92285c40104d1142628080588a0f141426043d7870614442e8814081034cec50180808137026c1eb817289f300ec85644f580763dda279c15f0e9219c21e3c03b078d13c6907808889d70cbc0a544db899632b2237c2a709e20bf2096c613088e04b49fd93a70022100423782c928ee509a237c46f0bf50bb630d82ed0b16029c38785f086ab0d540bc432981fe2c1a123c247045a21240bc42218aee0e74050800f097e1304497822106520cdc5bf84270b9a065a25ac4d30e6112ae35386a087570eac91d922f2452008c92484ab247a136c291815100ea235c9ce894309d6187c92292410e9212d4394872509c60c8c3b482a90de613c615686fd0d9513ae044938502a64cec29f81ed1b5a442a26dd2290956136a274c075273213962648a971ccd136e8b1923f0046492491e9247248a148c46b86ff09961b243a492408957198408091f109b648c491f8151110a078c8858d15085e328425544db8cc204048f88151048e078c85588a1221513469df93170de10eae914922f075648fa262c03b121512e621781948757490c1d5901b000a0ecc88544ab800a406a1cec577097e130429584d506520e72050c447015e0284255439d80fe109a1b1c505073a1302106c09900d1020602483c108b2093c040836280b7083402d44b3844e087a0d7c2b1035d00a615780288963219454840438d52010a257c35f242112b61168128895300ec1da449f8ed61b8224dc47924651256116819489270c8c184449183ca00ba247c22d00f1123630b84508913088c1a941fd83fa06e2243c35f02291216a00916e890313343d3447780823eca23ac041023511b699194a70f0111a65968d9a874f0e9c32a4467865e013a232c2ab182e050a22fc33304e1023e260808f09791176199825e88b70b4c06e4135865e04d2229c1db01b5114608d8425906a212474a418f831e1094118444d837652ec0de444584c63b4c212c2ad08a110761048ceb0535106e0dd916d0379104626182ad050d103e45c82fa86d706a4614405180a212f20b6c16d049e138c59e841a8483130c271824083f7185c0fd429189a61a52110c5eb044105ae1e9816a83e70a440f9403986d600e21e8c52709810e0e25b87a481e70f4407940158346005213bc04504ed05b622c816d08221932110c561044212fa0b6c16d120235da180c227070508862d38196835317ac0ae8561032d02a6005840e802b02a4011822108f206a400a919b084a0b4475781df06b10886011841d060211e41109156885b00148064301860206a220ec0e10351007607f801c838f001481041a9838e107400a80232506105c02481a92511071e0e3841d81524a1c20e8015015200fc0118115008a05a408d9377106a0014216894c883b1074054802325ea012416d9302887707840004359800a41220e3c023038e01141ac442d83be40ea212c00b23c10d6608a895706b2516a20fc04502291076494802301524afc0f082f32581105e0029022881f001480941ad8c3218420b5c5bf0ee6132494a40a9835a02a401f8015004611e4002928323120abc75f816b1cd640da0b5d03710b605aa054c0a9002a008c23c829f801603848e8411d80920ed2054c0a9023903c61da9050815302a40248015035a001430980f120460a7c114928881e3255c2be82ad02460ed481f40a9802a06b400286130046) (ReplayFast.packedGroup 6 0x198c03d92a104620acc8bc407b858e3a742bd92a108ae01ec83a809b21c501ee1598307064601ec1f3912081af45e433180d725420acc11880450076425a118c11b060e098c41a832d241a11443fc88c32411035e32d857b2542035c0fdc03b2189035e159811b04620c1c1918c0b084a472203dc2b304c605cc3e981690fca046c45d84cb0a7e35ac06b84250292050c0b381fb049201ec14d41fba256106489340eb81da15dc19480eb28ea07ec0a24381a1ca079c8cb4215842a0d32135c38109b508562408017008200ec10a8587065e41b400582730b29085601d80410b460854836827308d10856330819b085e00ec020832f045608541358565029641a2135c32f0456090c23881ed0a7e054c103826b11ce165c3b484ab0ce5168e01d804921ba41e427590de8b434ad48da92b68b3f4ac495791b522f916660248fba844b09841124597a11a002c8334595a1260c648474591802e163e024857f8076432a262c555002d12060c0929d218a03dc1e344698016424a0c0c1811ff240348208481207906060c08615098a05444428325a0ee43547e690ce84ef0ae47fc4181869a15fc15c846927aa42242c790d3049609dc84c8e9d1f7a0c9424b8183030211f22c7c469002e0104458865b20c115fe15c857f2179162e005908a8aff4364197857f0b0f4e3c869457fa0ee11e486581e720c234542178a8121a9026e124809a8adf11e48234565a0aa079c841456387720d84756455f808243fa2add3b5270a43ec88d80451d2915668458ff31186423a2aac0490076431a247c049091d1516940927904e249f2189c5ed0b8a0c4a063c0c7012d150e0b08163065e2f5a1fcd385255214dc6e4800520550cc61fc8330886722149ae84328a7b41843d39134862f0c5c899453ba1960f1c96043e98ef60fa2219c4331ba2505a29cd12f0016474229bcaa7223d00be0449385037e00bc6d28a9e8a67010401d90568a5f010401d905e8a2f08d40dc4093a58a40dc263809288a321f490543f58c3e1dd211bd29d253e08dc86243e987ea1d121e1c03b08a109fe27d817708d60f0c13f83e88a1b022420e84b1227512a604493b509ea0c8c32f815311ce10d42ad8a570a7e20ba24fc6630fe505ee225817a891f00ec86e446d83f2450c8a2848f20c5118e7de844108c611f474e44638bd615bc3bc8e7c86e70dcc967445da0864d0c81f43e5a1ae4d0c86943e3800a44d21ebc2a728fa0aa21d3c70f14fa39141a5c6a10cc90d268ea901311864762194c1bd1a16106c145814486330cbc9c74315a3be081c94742a3862a0a8a13cc66104f10a56022835483c7186c0f1427b8c1e52e212ec25d054d02be22380ae825f228409741f9808212a200cc1a3003106660068030832f0664670417d867e07e2084c0230a51017e330861f0c22042402a85fd0882017a084c4d307ca017a031c8f5032d00c61bf801988ba05f4018806301de0064897913500920a52031c45d02fa00c417582ab16ea188c64a827b007e24d428b403188ba05f4077810904f600fc03180312239018e286857708da130425f800f098614ac1eb8511294a00242138379085e018c69b912b225a43cc893912521c6400c3b58229065109ee22e80ef0695042622e817d021203bc89a827b227a0e9c87f850d063109ee0be80ef04430b1c2cc4109821208843328b5501de44d424f9132844311740be80ef021200fc20f847907c50426077845d02fa042405082210d0e054c0af933b26ee09ec82c817920d90886050822084f7089c60e82f684bb12f43fd83d080330bac1558d65192a2dd4286827b068e1af412e925b261a00645ff429585d60a9c14a82aa83a30b8c16e81d1103e04120bec47901de44bc077817d226107a619d810482fb07a40be84630a5e198489c84c7116e1fbc004900506924392231cfa302f9097e16d913483d31174231862305d60a9c54a81e904be24d417e425f85d60aac19182a7055a03cc87f804504bd118e0be80ef227614bc8a490e4852b0ab4191846283d30bac15382ab055a0c8c14a417d88ba03bc88e913102fa07a489a853306330c648974533801e43d49a18613001244e489990051aba4392298c2b920c105f60f4845d0a6244f41758623227244d4153874904520ab40be846e8a6313dc1a5d0ff074644d20f4d13122760d2c0f4852f801e43d20f4d13d03d2075489741e9801240140f491330c263eb400b84c300764e9c83041e983d20bcc89a434b8b321174079835f21fd0a56020825f84be0a54121834a88f70b6c966439f8eee11ec25f42af855e245a040d3e301010a4626a8575185a0e7c14843c9808a0f22296c42f0e92064a293c00f21ed14860a48323028914360ac827a89f3088c184447b97c2169446841918c2606421b5c50709820dac25f42b188f606aa062c0c516521ab20a6c2b1029909ee310827a86eb183c1ba40f98a7e03e2259c0ef222904be330812e814b44f4197802980524392051c57702b2340c05280a31d0d0b2623e82c8861b0cbc18644a980924aca22ec4a908ba1432254c45d25124a3411480891056511c8b8449f811220ac6278009200911a623c90ca88bb03bc885913506a2439222cc2b3169d108e31093de882302d468b440588f24a0a0c9c2290325039e073924287833e1c00b43a7866601141864351a246))) (q (ReplayFast.packedGroup 6 0x2ba00ec01d00ba102200ec05d037e00b402982c7001600747988347076e019200ec00b171e15a464385fd058e0eb41d8808f284603941558395072201b415582cd003a053c04493150392086400140e580162e3c2b48c870bfa0ec4a1183ad011e0b1c19194b707160074036c06d09fd00765c7853f0132021c350801d01ca088c035842f02a2022444283d903420952072c15301124cec0d0821b0496486200ec01d01ca079494d405d805a185402e80af815e0f1202ec615101e0afc086808f037e00b402981a905560b34172839100222e3c2b48c870bfa0184229805c8353185440782bf021a0ec404781bf005a014c1c481a900221ea428184fd0586509c033842910c2009c43a41a98c2a203c15f810d071600b416394b70762023c0df805300162e3c2b48c870bfa018402e81db112a345c0358087084251340df80db011202140d088b2803b03940a880850f8a472400e918080bb15a430a82c703720174541806d8fb2027a02ecd15284e396c214860f0cad014e163945f00a6017403282a9014e0afc208801080cb0d1c15f856280bb0eb41738291011e0a9c155825d09f63b94161827b284e10a2029c2c70c2a186c4079343057e0d8c047810d00220b9c15582fd296e1c3436a85010586509c0338427016e0942016c02d090e014c0038005035251a42b68065190e0184a4a805d07aa17f42bc81bf089e06c47988785066e205c036806b057a3d0421b82a707fa1a84166811c83630ec419d942305560b341ca83910d420ecc08ec14f262a072405dc24b226d01769ca820528de0af401a823500ba1ff2032c007000a06a4a34945f2952085411a946f00ca0aa415f81fd020a06c405d8069023a00d2032c337102e041405d8064842b0b9c10a406d846a041405d806c849308d41e78104823b0184137402d805a00fc243410d8c2a203c15e8256805b043430a880f057e0af412b802d05ce0aac19d848681cb40b481882712069023e791811c805b06fc01683cd090d00b61d8810d0c2a203c029806f0016023c19d802d0556321c16685fd00c20ab412484c3097a039406d81db0cb2161432e408f971e1a64047410d80a61064142860b084a0d2412c8561088a517c11a83db059a115c9fc84a300ca056c292810c88af01ac034815b016a04121edc2ab152a205c1ed44519a52146c270444580a61064142860b084a0d2412c85610ada002c0df8f310f0a0c8c40b8c870bfa4fe4a13806b1aea088c0d982a7059a053c0a993152676087c9bf804925850d260298419050a182c212800b00de0eb43fe833b05560aa4166839507220ab40d9810d016e021c6ba8249098612f42718151029e1fd498a81c90692092c8c8930f207d092614d816f04920a1c8149037207a10c47d944258016023c21282590d321714a2f8583046a1e5470b4259801612fca348be50f2a169c28a825900d5109604783af088a1a64173834d09f61092222c3af097e2f9429584450a290a1620c8053101e0afc15e845108ae08d408281b9016a36fc142810d82ba01a4086844f097e125c22dc139012d115e228880f057a10640df83b10b5a1ff419d820f0556051c0dc82cd072214fc02e809708ae05449ae8c61257e049c81b4451901e0af415f84190016014c0df808f083e10441d8820f0372088c22d84bf08a21a6222dc41f17ca4c2c28a845185ce124c1554411846a1044082444585ce0d34212c71905f91066029840987660c460f98b69223907ce88e913316f24012086cbe3021a01944298068821b023ca248c290f2a01b2029c617078a135c40784d3057e0af4029840903e607f419e82ab072a04340bbc4d70ad605dc02b83108813185c40782bd057e0f1426987af07960cf4a4f817712621cc20f9c0530c2e203c15e82bf078a134ca4f803f289207cc0bd81770e6224c419e8105046a36fa0f9c053037e185c40782ad078a130c0f983b11cae0cf471782ab28f60b341118bed081107ce029803f0c2e203c15f949f057a0ab41e284d30986135c082823528f6076c0f9844b02ee1cc408b893111ea0c8c2688409a26644e4160913a87cf4544160914c879b0cec139801085230b9c280825c805b16b419d802c84d31ac4a3640538c2e203c15e82bf078a0a441318005065207f4173825d0a02014c225826883fb041411a81fc869b187c173877f19110ca630b880f055a0f142618329076644e2194c41d060f2f74058429ba3be476c13b91d68523098c060c0070181098e30b880f055a0f14261826302dd09de3a4827682df464c0b7827798f601d2139c2e50555098e30b880f055a0f14261841d002e092602490370a7252ac0af4231800a117210ac33b055501ee0c7807b05721074002905c83f30814a3793950812213470488e90c7d063e00b807b000e038400285328303002c83040d7860e2f04184407b80f609da04dc53f0a4101ee03d8617030249cc30b81a301c2005c01d8f65001614ba03dc34d042a060403d809b01ae063a0aac29102a9063e286887d08c60f3206bc181042a01ec04d8663002e00ec06b845b001609cc84840d7807621f43fc85870432081c248858a8137026c0fc8181042a01ec08d8835084a11149a680d7083a451a06bc87d083a451204dc181042a01ec005858f0236063c41a8425088a11e48f1887d23c901ee26280d70a5e) (q (ReplayFast.packedGroup 6 0x35405680ca81ab0ff42984095802206f40dd81db05160a8a026c0111a16076c04a82a28023006c1568011009a185c30a813d002e00ec86284c902fd032e04493b50a464d4c00b803b046e0c947fc404d80220134156801b01960f0c0bf8f3501e9032e15c90d2815f092c053c14f01124c549da81c91d1e0b341118e1105550136026841d0a61013600882ad01a6006c00e81bf0016029c09f804d015e044c24680d520fe08b48d540af8196011401d80ae819706fc08d8169091a21243e087e521a6032c19988b3244640646ee91b08197087c27a822323d60d4c829404d857e015c15e804d0306066ca59889719e21ff408281ff019651ea0c1c2bd057e183c01687fd0282041404881ff084e52cc678879a82ff039486a413d829e4c5409e413f802e053c01d93150ab2435c0e190d28227011401d906e81ab0d542469160815f428426580ae814f007400880d503c6256430d86d1057a034c0058113057e1d840538651002e51ec01d942f0339035606a80d2827b005c01d879f1fe2230c83f40d58da2053c98a801700760f9486788c31ff1029e15f8057003a184417e802d059a0a840a2814f0112036c98a93b503b60724a3d824b044605e400b803b213d00b62108e7b004f0faca1483ee80230af415f80d3003a009c30586170c2a00441d983110c1611c401680ad03d20d5a008c2bd057e0d3408280ad037e004405383230a6201041d440ad8cc207b468a847104b61674547869e805b19840f68d1508e208fc2ce84550bde12842c0813f0fee1a6a013c0d3003a06fc02e80ad004e1074188402783da34542ce800b00ba4d0c15f802708aa00b499740ad81a64d0c02e80ad057e06fc01383b101aa0d1c15582cd081e002c20e9001024e43aa06ad3430cc206fc0cd802d085e002c20e905521da125487740ad81a64d0c02e801b083a0afc15681bf004e005c1d8803b015a002c207802d19e902b683484cb015900b61d8840f00220aac0f6847104b61d5c09e802c8037060c00e80d325aa00748c5801d003600141d99130803700740bf8615040210bc0fd92d102a2221403a87eb18021334967808503b606ec156827701aa006c82741fb9a2a07ea100ca8125a106d60da801683f71074898417f82fe4b420c1c18301a6007494c8185803a185c08cd3a710064fec08f94290bee39ec2d38e87023221ca0c1c01d05ad013630a806507de01342a48571028206140c18010836b011401d909a83534714005912082e3012427c40d388f2034c8c44157800a439a069c1a5036a11e40d4919f258a3de47be92c900963e4c9d48a8100ea02245fb85b10a3215442a087eb11d60634245912f11a617a444f8813087a368415a815701a600140058171206d06a60d48479252d06d60d281a9036a07e62bf8016836b11fc0da918320ea461c256917e836b4a842658b2b254906c615e820082ff13345fb817f259506b630a82bd040606ea0d4c1a512524b1496092c92312185c2658277055a203a0d2c01d034905ce0b0817306121fac3e184888183153445d4095996e0a2c68540658c2e106c1b4805680c7047c58e83ee80af329c65483ee803b00740328057067e15e4497405780ca04c400e8057018215dc0ac84bf0a3e24bc3b08ca7028206a41c685110da2018c25f837928d21e5421380950572067686a907721b243441f290891ff21d2412580ff161903d60fd8016818300742c840638262329c002806280af0194098801d0c2e0f1465380570aee0e7426084650282137c07a838c80af015c131800501820ca202bc617101e0ab4032801d078a154c1bc8057035a030c0ce8664835b130c0b7829b03f20c8c15581ad059a130429f81b521aa123c96281b1208106d60da92c904ee4b020fcc1f921aa0f1c97141f982de0a6c29d81b580920a1c7fc9045095a40f202bc1310c2e203c15e8215020a0f1426a8d0f0806142402b41b1836a0a1c8d381b1235906d68f691e9036310d46e493e726c106b61c1892e833b185c30f8131101e0af410a8105078a13540ff86b328f6207ca36942f00b206741d341a98aee12fc0808661001651a45f1879508fa109a01ec03d0f4e3bec3d94131857e3c32072c0e521b1047686782c121ad039613b90d0817b0c4c47a40afa14609dc84e40ada0ca0b04835408b800e07e2036c6150af9019600e83de80bb19840d6403584b600b60458096804f08f471781b8804b0cf4098401d805a014c00e857702b251a4407844902ba0af403587fd046900760168053037e00740028007004a2e3c2b48c870bfa009c15582a91e620b341ca8391057e0ec404783b3023a053c330944d262a1e4c0e4806b044600d410c8016804f00b41638053003a001c0128026806b054c1d9933b043e011487f4027971e0c8c29f800502a60ecc9e7913d07c62ff489c4025a8be009415582a905ce0afc1244025a8be009c02982c7004a00d411a8c7d068d00d61d68035011e01542218066804b517c0138053058e02f40128055006a08d41a382bf036900d6173838f04ba32246948344804f001c00280530c2a4e54102946f057a08cca548027171e15a464385fd00c200d4474805d0c2224dc214405d8c1e0172013d395057e0434047946f0466081430a800500a6186c06182e7015a1c345df85010586019c05e802700bb4d0432b40538c2e) (ReplayFast.packedGroup 6 0x74258802e80e701cc88e407b809a0074001818f003e046403d8075011a4d9c2d0807f049603dc115402f809a000c0c7849f040e198c048824b000a002c8e687f9005d024600591c8811b107410381a880ff4ae413592ba80f7081c20e807526ce167c2d08073225a09ac894407383da14fc70c800b0b25007e02682c7000600740c7804d003e1074103821300e601ec8938319225901ee9d380a30986441c8828187220501ce005806323920c648e7406380da4e9a00fc003003a063c026866110064f9420e820701ba0b4c056401d809a000c00e806302d6007c3318003011234dc0d0842f15423ef49024063809a0b1c00fc003003a0134944928d251e1d2454082cf085e10741569115037634540ed8085251500760019273009a00740318003088e127c9d3880327f6066c01384c3023e0fc401685f70b4e16947438873013211f4944928d251e4a2c059808d029e1d2413b824b20461f0c5ad80c9003d018e026800300c601cc20e814f0112444c98a800b237a01ec0f6927b010a082c9bf81db24fe068416681bb192e0d9490082c5154a0b1c1d7831b1f6d01ee29f85770aea2a4c2a24073809a4e9c40180a300da000c20e855b011101b626980a301da111c03f8e8700e60c2a031c00324e6000c02680eb00060f02026c479009a02240c6912e809b11e414f80032505012e0c89290808f3bd489090e32252116445a912a808743f45f590e280570efc75d844c803b000c03d401b8566133440840119c8a0bfc37c87b90a15000e008801b01e6000c04481a122b9000e00d800300860074008866301e6011c025401d8022006c079801d0055010e00d8011093e010a023c3b5008a011a025c4e906be482a023c4e9240d010e07983de8007000c008801b01e60074015801b0022198c06a8017008213a4026402b86be484a001c02b0036004424f80f300060544089931c800700ac00d801101e6127c30b841d057202240a8939d00860f24001404383da14fc7d090d48057007400d8011093e03cc0da401b81220044015806d0c2a06b400d804b1cee04140ff80430372183c1118093083e124c68482aa803700ac0d68091002201b40d281bf08f2006c0448151270a4e7400b841f28b60b3417d839303920ec4096824b0a7e467473392aa803711e40df80110056024400e84af035a01b430a813128b60cfc04982fb0726183c00d806500c6011c0a1401b8762516c1c981ad0ffa04b40ae8573003502462438011005611e4a2d82df0262395c08281ff0c2a06e411a81f8808f159c00dc6150036041c678816c808718540ff81b9051e0832015c043002200ac73b860d008e024c2434047890e010c00880951cee06fca2d8957067e0af40238090812b121c053801d002200ac30b804308f202548cf8e77037e516c4ab833f057a011c17d800b076633fc5fb40a788f200ac30b9296812b4bec97a9199254e13341d98b79227e00148234093a8b60cfc764817c808700ac04a8093008611e405383b302ad029e243801d0c2e137400881bf12ae0cfc00281b304ce029c26480af04960ed462c8217199102be1d99144814f14dc0444043812600740218005076644fa021c093012a00ac30b801d015e468c8d091a522fa0014218804321d1024e243801d002200ac30b8095014e11e4049945b12ae0cfc16682ad0112054403a80db07f24e7447581e507364bfa049d04d209240ac1258092814f029c97a92f7208e4be40c492a6814f029c057915f049a4692057c04900060ed4443930726122c8c95640a78092516c16680f105ea0ed40f29304812b0044015860d0eee05f42434087867a011a015c0110056255c243402b8056121a025c33d04e5011e32f83e88057004415e804b057e00ac0fe945b072a05f432f800508f21074053824b228900ae243808700960af415f8011037e516c19f804708f20ecc236840b05f60e4c0154047867e516c5e580050056305c3f0811102fa17b43078046810f121c008945b00960af415f81bf0cbe021c0be877b0123001c17d404b890e0044a2d82cd012a012c23c809101b6053c0f2931526fe4bf204ac4870022516c1668095002e012405f409580960246008945b059a0af432f817d0ef608d422981b88097012c243408787ee0a841fa404b802211e4025945b059a005c01d812721b5012e15c8ffa803717f420089588023012c04380d30096001400d8095002213241d98aa10c1a02ec0534087800a0ecc872401181a600440c2804b000a0ecc88e404b81a6006c00880950096021c0a793152322403469c816f010a230c15681db28664632043c01101a6006c04a804b030a45e2025c18501ea1324550804b0c1a02bc976404b8992007426e804b0a46054c04483b3002e2a8449d8e1917ee34dc3f293cf0342183429f85410a8e1464217848b1856029c21382450496086489b93790122021c43b8197184a51c454e40f5830a4a94814814f262a4a7c94e92a1010a230c26581db253609dc30a8e52812b034c00d8011030a025406ad179076634e487283851a6d032e0059152812b061404a40ad874a44aa04ac66100ea0ecc9cc84e5009b01d49cc911d03da14fc02640118022005c020803b000a4182026ce671f424a82008c01105724362008c01b01a606fc008804d012a182c30a82a9054e22e41c48563020a)))) (q (q (ReplayFast.packedGroup 6 0x13612888f4806f42dc01b9110808f13ec13e401180220134044882b25120d6c11491151b22105a008c04d002201440234059800e001487a405181de033c02c80ef02a6239c0a8939d0fda13246158e671a6e2fdc49d848b0b1214642d8805104520bcc9e981e11981016621690e4808f0044026805900ba011c077808907a6242c0d0800103be03f41b781010aee198426084bf171e13f42818be300160b22023c0cf01de02249c2882b07a6068407e8051045206ac15682a7059a4dfc023836725a1011e368804702b208c202ec04d0022033c07780150572435486c907716ee014202cc011009a242c23f80010096077c038405187c640f2026c0030022013491e800300ba0dfc07391630cc224fa026c0030212000c9248003245e11e491d804d008a47c4080866101cd0136001923b06fe046c1da8945248619840f681010a7e4914920839923e1012e0248041225d011e2bb836a802303bc02380112229011e0088027008703bc892800306fe08a4044882b00060dfc87194472251009e013801101de011c89b913500060dfc02182f304ca077c830890f2009011e89a8043025e14c2021c00306fe069c899403581de4472013c011076644bc024800304be0dfa008c011004e01b420280052046077c1418085217a22849454027808e00460088035004d00b611c8ccb06c20aa2013c06300230044013802d002a010c005800500960134450805103be0bcc97292e125ce070c8eb40518152410c82281c3207d0136002800b002a01340ef805105e601648c491970662455202cc0df23ad014697992c7232a153402488bb25dd013681b80a920860754822404b800a012c4508372809707742b74043800a0ae4039402d802200b400180e7037e014400180e711420132016c00301ce0044025802303da345429f842f005a0ae483885e7216100b6926924f24960f840ca40278022000c021802300f60164450844700160dd400280270c1a0e1c28784cf197210aca138fa502b6205c1de87111909009e2238375274e1844013802d0b4e509c74340739ff2077c17990d080b30014001802300e6016401d90d520ee0adc26580e480b3000c02c407388f600ec0ee8ffc80870044039800b000a010c02492c52312474481b92bd01fe077c6ad4073800606fc073804d00a30fb423c83aa809b000c0288003247a49148b1923b0182492201ac005006900460018011009a48b4036d27d011220ac0e381df09090136008804d000a011c03f806c809b0044002804c80db0224415806d044e3644158406d80063fdc2c68164809b011c00b804903ba4092008c01100da01cc0028063011a013406790330416002c808408d80c6198408080cf1a820b6c816407380da004403d8003004600141ce810f059a01fc046827900e502360018023000a0e7408782cd00fe0234039c0cf00e5023633081ed08e234542b484410a9202ac1858061033d01fe45080a080f7104c00181bf075609e40734073811209049c2937f1ffd01b602e80cf000a005c024903680bb000c2944051809248ea025c0030422005a008c00500220144001804b0022014401a80030046104c0df92390756039c91b862700ba07b44958d6f0a7e117c8f74063800648c2028c005073a0144031806d0c1a133c02a40518782000c02f80e7073a028400b803b008a033c7fa40118006004400a9231002a000c073887d07da0e7c02884b704fd00460028003002249cc01a9230809b033c817401180221994722800301ce005c024843b2522012421d804c80b3252c0ba4035819e40a2008c011000a00d4001804ba4f248b41959020806b00d4025804903ba40aa025c03505b6033c81640358006126a00fc2ad003d00460088035000a011c00b8049083e10ec0254047800648ba01ac011000a00d40238049083e10ec0c8804d819e0d62023c00500870b6c067903c806b00440028017000606fc024841f03220eaa008c011000a166415c8003214e16340918ff6802300440018555006a010c91c82db256d010e1208003246648dc2569234806b000c1cb90a88023000c021861310d60f1426a8011059a001402381070a02016420f8034808f184c30f86b1080211ac134865303961b9c35040118c3e0a9c54a8935002100d608d88350c3e0bd40e481db048609a408384df0efa11cc01a80c68087005c0018211009200ec21d90da805f4e843e49386803f130c13b401d8c2e0552001c00300860074026801f0c1a0384044818d00e62bbc5509130800700740268003003e0b1c0ac804701c200bc1c0404781120684095814b2435010e00e8617003e010c30a81a302be01d404488d72732011c00580e12381011e0c680468087000c00f801d0c2e01340d182c702b22a4c0a9807502764cec9b382d1277e0a7403d82b30196010a03dcf6f001644a200fc00322e20074306804d0006007c03d816b00ea34dc9cc842f085614fc733928480f7056404481a12405007e30b800324e5007600e801f040e1074872802f8016455200fc01d000645c200ec04d003a007c20e802f0cc60b1c070821300e62bbc69b8aa1085e3ef4880407387a6002c2c98aa123a500be20e807526ce00bc89c82b3053a0cbc89e402f81c2002c001831509d6476a00fc01f0006013403d801d031e127c103841d01120234039911d00f6) (q (ReplayFast.packedGroup 6 0x9d202cc0590126034e07781548127003402c801101c203dc932926924ce1aa406990b7027a08b40498673098623e447d84bf08664ed407a816b02f215dc8fb40d38022499c17c816901e9016603880588167498409380152475016602c80b30442023400d800f24ce3d4406940b388f20b1c961405980b24a7c7d1913680b304cc00d808908ce4e1489980d900b2230c0594133a54a3e8c89e411d838a459207cc749065e04fa00cc019222103b6930804906aa045206bc3af076e0d1c74940d5a3fe0b048fc40d1823a435204ac2eb16ea02540cc405980b24012064c68509e1009e14b83d3004e48a2062c2cb07ad02b600d804f019101c6005801a809f003c00d40459ace215c1218c32803701c400682b90036418415c801b0082060c056804502b20b1c2a190d8808b0ae400d9099065a01040b78183009e09b411d90d301f2435a00dc183008a15dc0ac8071001202b40b782c7003601042a180c501a24112062c0ad030601140ac80d480370a5c056818300e2002400680ed058e447489a913d21ca006c89c4045830601c40048297015a0034076818702de0b1c09580d7018a0114217853f0266068411d8947226a44e45fe913c8267481c87f9017243e01040b28fd52429035e2218184808b0a5c0c18071001202b400680ed030e031421784bf09860114903847721fd01160c18297015a01c4004800d01da0b1c0228fb301ae18340994187801215743cb84d90975061614b82c7025617dc0c284290c1a061c0358223045e157c1844187a8720db464541858bee509c24e8b2881db02a422380ed0ea60314253849909fe3a1a068c0d1232d060e038801702ff003402540ad833201c6056817f00e205a6051801680e305fc85b8169065e01c20bfc0cf015b02b40b7417d86fe05de00180aa82df476c0b791b9001a03bc87a416f88f2474400180232366477c88691d682db0024055416ba4c205a6163926e82cb18542a140f78176496206bc0f701ad058e23c92c682c30a5c00883a324b9056e05d922682af48a40849259063e42da0aac0a72229053e30d82df0e1e0bf2019c8f50a0200ca07ec4a50d7502c607e861503ea1874106939b0162396a0a3c5fd0e2903f630a80fd19f24e6c40a405780ae05120a1c4cb22d104fe3b5872681fb07c430e80fc827b42dc21c9266827708b40eb40c981de0322054c1590151021e1d68086825f0ebc1a6412d83ce0042093c00324c100c6053803082470664914411f857242ca08cc3bf076e08f46514113855234bc25f4111828e05143fb815d28d23a1426e8db88213033c05182db24cd028e084922924ce011402091f7222215dc16380a3001600148b4926f24b2407493584cd00362de492a926502622e3c10a810c821301148fb82c7014645a4937925924ce08a4127926a820349ac19a828724520ab4159880f24a903fe0f781b6809b21ac722861b0c2e0afc1e2810509aa07fc0dc828f07fe51b4083804d11ea17242b5856d06820d2a07eccf90ca9020630b800324aa108c945801d25060124006800f02c6088468291bf03b2020490140f580224982078c27724d503ae07f93a302c103969359229060242da070c01124a9037e2638d3681a30c8c0a281470292059c068829901c5037685b82c724de037c29f857701ba0ccc8fb40df897e130c3d3926681bb00ec93380db845a0c7206ac04101ad034e1639260819f11e4930402f845a10d401740258c2e0f142698e77036205dc01281fc819b3d4488840cb84521802036c4c305760fc415686c500d9032600591108183001405540bf8366517411a401f901e007c1e240ab81de444204ac2bf012a0d7405582aa816317f438a8814806344c405f913d21ca00c489783272272132c2a790ff09ee0ba489d8eff21e900c689c80310cc60e8403a939901820ab487284cb1b5602c418384e30dfa0ce2060c0310cc644e40609061093e2b3c88e40c1806244d406083c7223a0c8c30b8d0b054a074c7f340bfa26200c400480c9223a02fc89c84c7286a07ca05fc009019244748029135055a44e454590e51b42247c3f680be819300c489c8617226a203c156827709964392060ca992271029e05380c9018200c404ac1f50129032606480090181032606080a70062105430e81f50742185410680c7102a0184252840d286a1a24a3d82bf03a2396a063cd33293a1c52053c0a7018302ec88840a7814e088401887e90c2e203c15f80c10c4602541ae82eb05fa1dfc4b040c1801200c40538617101e0f1426182ad227208841f3827702be452c46b87e519b240248788fcb0a4d029e05d91112272088488e913d2266030416682eb2276057c14088d709c6029c260853f04e244d2060d139054e0024156900521ca0fcc2668c01110e1fbc05fc00f1f9643d205dc297002102ce0079110815f07d404a80cc815b038400840ab839e0e3c4b08bfe8153028c07540a786460aa415582ad059a3a6438f829281330ab413b4095882a0bac5ba8bff0556073c03b835c81271aa411684390c49024632f839f27c90236001801506fd021620f80848057113401582c5041e325a042c8d702d101fe0d18198808f04cc12880470e220b7c1e840238006008a03dc4b5097901ce15c90b680e30f1c933406d887e342a031c003247e005496f405d8876005a028c1a123f5) (ReplayFast.packedGroup 6 0x7600a801b0c2e046400c926b000e4d0c43e83c509ce49bc0058065098613542699255101e0ab48b482bf044a0074083846b0042041400f86b50d421da40138323028a14fc01687490d9e0484392402d8032407c14391ba804f006493580270e92407c0b991ba804f1b3c090872680431dfc09786b10d41007e082818b0171007630b880f000e187c01980bd05ce013200dc0150032001c00d926102d607b42bb801d24ba42d412391f4803b006400d9261002a0374935401b802a006400d90bb0206497200dc019000e49ac00a801b216a08b409484a924dd006e00c803d216d005600a8019004a033a00ac0190016006c070800b000e0b1c0f685770ad22d842388661003a006406b83d7002a0afc20883b104c251346768cdd0555005606b8019021e005417d401d8032001c30f801d082607b468a805f16c214fc2ae8577085e015426184510ed2007c012926b02d60064005802100360f74929402580e2004200fc007003a07b42ae805f0c3e2d8402a84510efe1da426193431a2a10bc2bb85690a7e19842098019008e007c05d801924d605ac01083dd02b605848fa40218032220c44393cf0e4a1d24028401f800a104405f8024803b001400c8007003a000c005801b003e185c92a802f28be008408b80b70796256c09782348043006400e800b0036000c00f92550c2e203c15f945f000e187c241803305ce104200fc01d0016006c00c81270006007c0108007003a001400c945f046a0094082841104b602d46df845702ba113c24b845b28d100961dc82bf04a6203a010c01d0016006c00c81270006009425f801f000e1dfc0108501075a021c17382150556023c2c183230f2a05c40354025800e00743bf80210a0213ec00c8003000a09841d8926b0016187c26184b718522f8c04887950b4e49bca13806b00ce513411180830c1a181c012880f05ce0ab437a86fd010a1b32012c01b00320a548f94021800e187c26084bd0b36114200ec025000e1b4403780190cee002c00e9261004e00b42f785af0906140447a811500f614fc93780ed0042042c289402d805e00140168116805f13ec03e402d800e11ac05b817b089601a4016825b051e025c04f81370d4204e42a54027803249ac00d922524ae0124114811c804b002c00c801d24c2055c00d8019003f495c17c9252803b006c0084019801e003400d80d2802b0eb41d782e505ce0312003c015003a001c00c8007003a003c00d928b0332215c006822303ae055200ac01d000e005404a800f05c20bbc00d801f24e64a2494680250c2a07d428b90bd007610e466b9170804b01fc917401f815e066200ac007003a00540cc81f50c2a187405880ff107a0c3c106801f028e1aea00ac00705ba00540cc401f841a03f432c4015803a187430a800903ea083406380b1102a51ec252801480330aac1538199057a01da00ac0610819001e00392e124d2000c0089243002a0bb2003c019000e007c00880fb02c5007e0678007803e0064163800724ce49bc936876b24d61d2403a894301f24cac39380e10a7e0c8c19980a1022604448fb4007858e000c008801b000e039c1449045026a410a00fc0250826007c933926b216e08b401d815f03ae0c240a988f322224cec0b5832f0e9205e4070837123ee0e7407b401f800600444a5801b0412007c01d8180804b163c00f858f24ce498485b822d086a05440af815326ba23cc99d8d830439007e00183ba8033007400f80e10036141c0128027005e15dc03886650096030c4a5837f00f2075c00c402f804e009400f80e10036141c29f812b116200bc001926724d642dc06d926e805f009c4588025003e04ac07082d901c9009e012801f01c2006c5768507003a009c30983cb1c8a0c2c3324027803e038400d8025003a186c2828aed177e17b429a837d0de60bc43c34025803e038400d85070a7e141475f85750166002c110808d11b20cb48fb401f817649ac05d80730176007c0849228803f02ec933801d0c361854061880f057e043472b82e724de19943a480a1014611bc07b8aa31241007602c804f052e00e405d80270c2e203c1e282ad0986014c933926524d645a400f82c124de49b401f801d06c647dc07a841f237200bc08090b7004a4072029c04f052e00340aa809500b2009c30b83c50986203c156808101a2014c054809325d24b8c7a892c48153016402780270c2e203c1568095078a130c04080d100a60a5c006815525ae4b647a892be8127016402780270c2e203c1568095078a130c04080d100a60a5c006815505824bac9728f51258d020602c804f012a05443f68297001a05540138617078a130c40782ad010202a4160809325c902a6974813b25c5024e1168059009e009c30b880f055a0f14261809502a21fb4040815f11ae03a416092eb25e6192c0eb82c7275d020696b92db231a09dc9c392df007e4852013c081009e02ec02c819924d6009c114834322d1020602780bb0332499a027c08125c24b5c0449385009e499c001824b28164902027c081009e4a22040c0812516006c007926902be000c9bb924319f64642040c0590102038400d80930006185c10991f70152002c066926081270204070809301ce0534935801525e1024e06480e081030164040804f250d020602786a9251a0664040928f02be1d2427988d519ca))) (q (ReplayFast.packedGroup 5 0x3400a800900220acc00b80090016003c006803b0082418424f84f122790026004800b001a12ca007c00b001a00d40778019098e003c29e40199f4644e2007c413000a01d43f58089001234e40078e191a6e14fc2178427284e052400c818d227100662ab80118016003400e400fa22a3e8c939400b800645a41af800323ee0024070926b001649bc2bd8fbd085e037c0a592590646127c00d400b800649ac00484eb01c10026209800500060024008800b00421854007926b24da007c10a934324ce04c40a7810503fe145c00190b7007645a43d383c711764964191853f00ad003e30a8415012a07d400792ef208647748ca84cb00320b34171851721ae00ec07588bb01c6052429f8167028100860058011004202549779195012a4b7420980052086132c01192a3001a00c4007804123ba03ac0b9809b1175008e2658b788043000c9359169099649940048413000a49bc80e8151110a0c8492c8617101e0264933400b800600849359169000e01d49cc80030da205dc6d5800b0e9d008600680ef0061007e001814324d500660068013006211d44244013808a0034020803080230d7c00191f72436025490e915d0996003c8d784ef06f6010400690fe80130d7c20980050006198c0798e7723ee405c90d8095280e0e8490e8961242a0544442915d09960c841608461240d0006002800900020044001802324920274168851c800307740119045000240f2004c0230012411409690048013000c1bf81df05e603bc89a400580320024009800500c604b418b400580060174002837e801300240604019800a05b4002801100060dfc00c804301120abc00ec0ef21c900660028009003a03d4008808b121e0dfc004862700263c5478c8037216e046c00c401d81160dfc4268009003e243c00e401f86fe10bc4a5801f24ce00dc85b81f706a202240c9830d035e1f3c02d401f811a0824052401da4c20fec897401b80ca051200cc84910523c2427682f7060a0c0c1a7837703d500560779138800f006c0038019011a005400e80012279007600c801506b6006e0038019011a005407780a72232453c31d80288033006400380aa802b0064003817c800308a4008832f061a02740448001276a070410d4007804a005400c801b000e42ec915803b019601c40ba9256800f11e400a801b00320074852822d24d6001c930816b0972345200ec01924d6001c23c926102d614b468a401b815a001400a80190036185c00e880f023d007600e80150036185c08c801924d6001c156801f07da0b1c1e2878d0056130c8b4803f080e035200fc01b0c2e0f1400c84c324ce006493782ad01e1) (q (ReplayFast.packedGroup 2 0xc0d1800924c64b44005800d250a19bc15981cd09e24b543318d2525a60b54092400d800e002496892cd02be235403a88eb00160d7c909800324c6025407992d325aa1d2400692cb0dfe3a6436484cd00da4a62006c0070006498c20a8089276a18540fa801305c60ae428b90cc8017001c8c580098016) (ReplayFast.packedGroup 1 0x23c8003033200048b4812324ce08a41a1926a800300140018199000248ec81b80f503be0a348c44003802e001c0bf8003019e001e0038413000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41595 : (runProg 6 (evenMask 217) (s41595,get4 s41595 0) p41595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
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
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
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
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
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
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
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
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h35 h50 h51 h53 h57 h67 h74 h85 h99 h118 h121 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s41595 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3439,(R Z6731 u74 74),(R u1 Z14 1)⟩,⟨Z1029,Z4367,Z7434,Z1029⟩,⟨Z1856,Z5306,Z1856,Z1856⟩,⟨(R u112 Z2483 112),(R Z6020 u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3633,(R (R Z6914 u74 74) u122 122),(R Z326 u3 3)⟩,⟨(R u32 Z1221 32),Z4737,Z7696,(R u32 Z1221 32)⟩,⟨Z2030,Z5459,Z2030,Z2030⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6190 u74 74),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z568,Z3822,Z7075,Z568⟩,⟨(R u32 Z1420 32),Z4953,(R (R Z7809 u118 118) u122 122),(R u32 Z1420 32)⟩,⟨Z2227,Z5585,Z2227,Z2227⟩,⟨Z3055,Z6386,Z3055,Z3055⟩⟩,⟨⟨Z761,Z4039,(R Z7253 u74 74),Z761⟩,⟨(R u32 Z1579 32),Z5152,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2344,Z5785,Z2344,Z2344⟩,⟨Z3258,(R (R Z6573 u35 35) u99 99),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3488,Z6829,(R (R Z164 u2 2) u3 3)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4447,(R Z7469 u118 118),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1905,Z5359,Z1905,Z1905⟩,⟨(R u113 Z2614 113),Z6062,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z3677,(R Z6943 u122 122),Z360⟩,⟨Z1281,Z4779,(R (R (R Z7738 u35 35) u99 99) u122 122),Z1281⟩,⟨(R u112 Z2070 112),Z5484,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2837,(R (R Z6258 u35 35) u99 99),Z2837,Z2837⟩⟩,⟨⟨Z621,Z3849,Z7130,Z621⟩,⟨(R u96 Z1458 96),Z5053,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),Z5660,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3115,Z6422,Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4131,(R Z7272 u74 74),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1631 32),Z5198,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2378 112),Z5815,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3319,Z6602,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3517,(R (R (R Z6853 u35 35) u99 99) u122 122),(R u21 (R u1 Z206 1) 21)⟩,⟨(R Z1147 u118 118),Z4547,(R (R (R Z7534 u35 35) u99 99) u118 118),(R Z1147 u118 118)⟩,⟨Z1951,Z5393,Z1951,Z1951⟩,⟨Z2666,Z6114,Z2666,Z2666⟩⟩,⟨⟨Z401,Z3721,(R Z6987 u118 118),Z401⟩,⟨(R Z1354 u74 74),Z4817,(R (R (R Z7771 u35 35) u99 99) u118 118),(R Z1354 u74 74)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5529,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2958,Z6310,Z2958,Z2958⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3869,Z7146,(R (R Z666 u69 69) u73 73)⟩,⟨(R Z1513 u85 85),Z5083,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2301,Z5712,Z2301,Z2301⟩,⟨(R Z3154 u121 121),Z6508,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z941,Z4199,(R (R Z7353 u35 35) u99 99),Z941⟩,⟨(R u96 Z1653 96),Z5231,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),Z5864,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3351,(R Z6656 u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z289,Z3559,(R (R Z6892 u35 35) u99 99),Z289⟩,⟨Z1194,Z4643,(R (R Z7597 u35 35) u99 99),Z1194⟩,⟨Z2001,Z5430,Z2001,Z2001⟩,⟨(R u113 Z2719 113),Z6154,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z531,Z3767,(R Z7017 u118 118),Z531⟩,⟨Z1395,Z4903,(R (R (R Z7787 u35 35) u99 99) u118 118),Z1395⟩,⟨(R (R Z2188 u74 74) u122 122),Z5558,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6344,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z720 u74 74),Z3886,(R Z7198 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1547 96),Z5122,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2328,Z5746,Z2328,Z2328⟩,⟨(R (R Z3206 u118 118) u122 122),Z6540,(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩⟩,⟨⟨Z993,Z4291,Z7371,Z993⟩,⟨Z1750,Z5264,Z1750,Z1750⟩,⟨(R u48 Z2461 48),Z5978,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3397,Z6696,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3451,Z6746,(R u67 (R u65 Z117 65) 67)⟩,⟨Z1037,Z4387,Z7447,Z1037⟩,⟨Z1860,Z5314,Z1860,Z1860⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6032,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩⟩,⟨⟨Z334,Z3652,(R (R Z6923 u35 35) u99 99),Z334⟩,⟨(R u96 Z1236 96),Z4754,(R (R (R Z7700 u35 35) u99 99) u118 118),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),Z5463,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2817,(R Z6210 u74 74),Z2817,Z2817⟩⟩,⟨⟨Z581,Z3826,Z7084,Z581⟩,⟨(R u32 Z1430 32),Z4969,(R Z7827 u122 122),(R u32 Z1430 32)⟩,⟨(R Z2236 u99 99),Z5604,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3077,Z6396,Z3077,Z3077⟩⟩,⟨⟨Z772,Z4055,(R (R (R Z7257 u35 35) u74 74) u99 99),Z772⟩,⟨(R u96 Z1599 96),Z5163,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2350 48),Z5792,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3262,(R (R Z6578 u35 35) u99 99),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3495,(R (R Z6839 u35 35) u99 99),(R u67 Z176 67)⟩,⟨(R u21 Z1102 21),Z4463,(R (R Z7492 u35 35) u99 99),(R u21 Z1102 21)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5368,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2645,Z6074,Z2645,Z2645⟩⟩,⟨⟨Z374,Z3686,Z6949,Z374⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z4796,Z7742,(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2076 112),Z5492,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2841,(R Z6274 u118 118),Z2841,Z2841⟩⟩,⟨⟨Z633,Z3854,(R Z7134 u122 122),Z633⟩,⟨(R u21 Z1480 21),Z5060,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2261 48),Z5679,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6430 u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4151,(R Z7282 u74 74),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1640 32),Z5209,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2388 112),Z5833,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3323,Z6616,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3524,Z6857,(R u21 (R u1 Z213 1) 21)⟩,⟨(R u21 Z1160 21),Z4575,(R (R Z7538 u35 35) u99 99),(R u21 Z1160 21)⟩,⟨Z1959,Z5412,Z1959,Z1959⟩,⟨Z2670,Z6130,Z2670,Z2670⟩⟩,⟨⟨Z471,Z3735,(R Z6996 u118 118),Z471⟩,⟨(R (R Z1358 u74 74) u122 122),Z4839,(R (R Z7775 u35 35) u99 99),(R (R Z1358 u74 74) u122 122)⟩,⟨Z2145,Z5535,Z2145,Z2145⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6316 u35 35) u99 99),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z671,Z3874,(R Z7155 u122 122),Z671⟩,⟨(R Z1517 u85 85),Z5091,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2309,Z5716,Z2309,Z2309⟩,⟨Z3163,(R Z6516 u118 118),Z3163,Z3163⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4223,Z7358,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1657 96),Z5240,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),Z5871,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3375,Z6666,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3566,(R Z6898 u122 122),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1198 u85 85),Z4679,(R (R Z7601 u35 35) u99 99),(R Z1198 u85 85)⟩,⟨Z2007,Z5434,Z2007,Z2007⟩,⟨Z2749,Z6162,Z2749,Z2749⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3774,(R Z7046 u74 74),(R (R Z538 u3 3) u9 9)⟩,⟨Z1400,Z4910,(R (R (R Z7791 u35 35) u99 99) u122 122),Z1400⟩,⟨Z2199,Z5562,Z2199,Z2199⟩,⟨Z3033,Z6358,Z3033,Z3033⟩⟩,⟨⟨Z735,Z3987,(R (R (R Z7218 u35 35) u74 74) u99 99),Z735⟩,⟨(R u96 Z1557 96),Z5127,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2332,Z5750,Z2332,Z2332⟩,⟨Z3211,(R Z6550 u118 118),Z3211,Z3211⟩⟩,⟨⟨Z1005,Z4315,(R Z7385 u122 122),Z1005⟩,⟨(R (R Z1760 u66 66) u97 97),Z5269,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2471 48),(R (R Z5994 u35 35) u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3415,(R Z6706 u122 122),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3456,Z6769,(R (R u67 Z139 67) u99 99)⟩,⟨Z1041,Z4407,(R (R Z7453 u35 35) u99 99),Z1041⟩,⟨Z1870,Z5335,Z1870,Z1870⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6040,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨(R u67 Z344 67),Z3660,Z6930,(R u67 Z344 67)⟩,⟨(R u96 Z1244 96),Z4763,Z7706,(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),Z5469,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2822,(R Z6220 u74 74),Z2822,Z2822⟩⟩,⟨⟨Z591,Z3830,(R (R Z7098 u35 35) u99 99),Z591⟩,⟨(R u96 Z1444 96),Z4987,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2240 u99 99),Z5636,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3088,Z6408,Z3088,Z3088⟩⟩,⟨⟨Z777,Z4071,(R (R (R Z7261 u35 35) u74 74) u99 99),Z777⟩,⟨(R u96 Z1603 96),Z5176,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),Z5801,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6586 u35 35) u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z186,Z3501,(R Z6845 u122 122),Z186⟩,⟨Z1121,Z4507,(R (R Z7522 u35 35) u99 99),Z1121⟩,⟨Z1930,Z5374,Z1930,Z1930⟩,⟨(R (R Z2649 u50 50) u51 51),Z6086,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z379,Z3701,(R Z6956 u122 122),Z379⟩,⟨Z1316,Z4803,Z7753,Z1316⟩,⟨(R (R Z2107 u9 9) u57 57),Z5504,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2872,Z6288,Z2872,Z2872⟩⟩,⟨⟨(R Z640 u9 9),Z3859,(R (R Z7138 u35 35) u99 99),(R Z640 u9 9)⟩,⟨Z1485,Z5065,Z1485,Z1485⟩,⟨(R u112 Z2275 112),Z5694,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3139,(R Z6440 u122 122),Z3139,Z3139⟩⟩,⟨⟨Z924,Z4167,Z7303,Z924⟩,⟨(R u96 Z1645 96),Z5217,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),Z5840,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3327,Z6626,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z262,Z3531,Z6865,Z262⟩,⟨Z1167,Z4607,(R Z7552 u118 118),Z1167⟩,⟨Z1972,Z5417,Z1972,Z1972⟩,⟨Z2674,Z6138,Z2674,Z2674⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3758,(R (R (R Z7004 u35 35) u99 99) u118 118),(R (R Z480 u2 2) u9 9)⟩,⟨Z1374,Z4860,(R (R (R Z7779 u35 35) u99 99) u122 122),Z1374⟩,⟨Z2162,Z5540,Z2162,Z2162⟩,⟨Z2999,Z6322,Z2999,Z2999⟩⟩,⟨⟨Z680,Z3878,Z7172,Z680⟩,⟨(R u32 Z1521 32),Z5104,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,Z5727,Z2314,Z2314⟩,⟨Z3175,Z6528,Z3175,Z3175⟩⟩,⟨⟨(R u67 Z970 67),Z4247,(R (R Z7362 u35 35) u99 99),(R u67 Z970 67)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5248,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2434 112),(R Z5934 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3382,(R Z6676 u118 118),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z308,Z3614,(R Z6903 u74 74),Z308⟩,⟨(R u32 Z1203 32),Z4707,(R Z7615 u122 122),(R u32 Z1203 32)⟩,⟨Z2019,Z5438,Z2019,Z2019⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6172 u74 74),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z548,Z3800,(R Z7051 u74 74),Z548⟩,⟨Z1405,Z4924,(R (R (R Z7795 u35 35) u99 99) u122 122),Z1405⟩,⟨(R Z2210 u35 35),Z5574,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3045,(R (R Z6368 u35 35) u99 99),Z3045,Z3045⟩⟩,⟨⟨Z739,Z4007,(R (R (R Z7239 u35 35) u74 74) u99 99),Z739⟩,⟨(R u96 Z1561 96),Z5138,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2336,Z5760,Z2336,Z2336⟩,⟨Z3234,(R Z6560 u122 122),Z3234,Z3234⟩⟩,⟨⟨Z1017,Z4335,(R (R Z7402 u35 35) u99 99),Z1017⟩,⟨Z1818,Z5280,Z1818,Z1818⟩,⟨(R u112 Z2475 112),Z6002,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3424,(R Z6714 u74 74),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3463,Z6789,Z160⟩,⟨(R u21 Z1056 21),Z4423,(R (R Z7457 u35 35) u99 99),(R u21 Z1056 21)⟩,⟨(R Z1896 u53 53),Z5339,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R u113 Z2602 113),Z6048,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z353,Z3670,(R (R Z6937 u35 35) u99 99),Z353⟩,⟨Z1255,Z4774,(R (R Z7734 u35 35) u99 99),Z1255⟩,⟨(R u112 Z2061 112),Z5478,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2833,Z6236,Z2833,Z2833⟩⟩,⟨⟨Z616,Z3843,(R Z7123 u118 118),Z616⟩,⟨(R u96 Z1451 96),Z5001,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2247 48),Z5655,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3104 u122 122),(R (R Z6415 u35 35) u99 99),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4115,(R Z7265 u74 74),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1607 96),Z5185,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2364 48),Z5811,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6594 u35 35) u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3509,(R (R Z6849 u35 35) u99 99),(R u1 Z199 1)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4531,Z7530,(R (R Z1143 u85 85) u118 118)⟩,⟨Z1943,Z5381,Z1943,Z1943⟩,⟨Z2659,(R Z6104 u74 74),Z2659,Z2659⟩⟩,⟨⟨Z389,Z3708,Z6963,Z389⟩,⟨Z1329,Z4809,(R Z7763 u122 122),Z1329⟩,⟨(R (R Z2130 u97 97) u121 121),Z5521,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R Z2888 u118 118),Z6298,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z648,Z3863,(R (R (R Z7142 u35 35) u99 99) u122 122),Z648⟩,⟨Z1499,Z5072,Z1499,Z1499⟩,⟨(R u112 Z2285 112),Z5706,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3147,Z6448,Z3147,Z3147⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4183,(R (R Z7323 u35 35) u99 99),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1649 96),Z5224,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2406 48),Z5852,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3335,(R Z6644 u122 122),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3543,Z6886,(R Z270 u2 2)⟩,⟨Z1181,Z4627,(R (R Z7588 u35 35) u99 99),Z1181⟩,⟨Z1993,Z5424,Z1993,Z1993⟩,⟨Z2678,Z6146,Z2678,Z2678⟩⟩,⟨⟨Z512,Z3762,(R (R Z7008 u35 35) u99 99),Z512⟩,⟨Z1383,Z4875,(R (R Z7783 u35 35) u99 99),Z1383⟩,⟨(R Z2184 u74 74),Z5548,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3018,(R Z6332 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z697,Z3882,(R Z7181 u74 74),Z697⟩,⟨(R u32 Z1533 32),Z5110,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2318,Z5739,Z2318,Z2318⟩,⟨Z3182,(R (R Z6534 u35 35) u99 99),Z3182,Z3182⟩⟩,⟨⟨(R Z984 u81 81),Z4263,(R (R Z7366 u35 35) u99 99),(R Z984 u81 81)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5258,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2456 48),(R Z5964 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3388,(R Z6686 u118 118),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z320,Z3618,(R Z6909 u74 74),Z320⟩,⟨(R u32 Z1215 32),Z4723,(R Z7692 u118 118),(R u32 Z1215 32)⟩,⟨(R Z2026 u99 99),Z5453,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2795,(R Z6178 u74 74),Z2795,Z2795⟩⟩,⟨⟨(R u67 Z558 67),Z3816,Z7068,(R u67 Z558 67)⟩,⟨Z1409,Z4932,Z7799,Z1409⟩,⟨(R Z2215 u35 35),Z5580,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R Z3049 u121 121),Z6378,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z746,Z4023,(R (R (R Z7248 u35 35) u74 74) u99 99),Z746⟩,⟨(R u32 Z1575 32),Z5144,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2340,Z5775,Z2340,Z2340⟩,⟨Z3249,(R (R Z6569 u35 35) u99 99),Z3249,Z3249⟩⟩,⟨⟨Z1024,Z4351,Z7417,Z1024⟩,⟨(R Z1841 u35 35),Z5298,(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨(R u112 Z2479 112),(R Z6012 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3433,(R (R Z6722 u35 35) u99 99),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3443,Z6738,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1030,Z4375,(R (R Z7435 u35 35) u99 99),Z1030⟩,⟨Z1857,Z5308,Z1857,Z1857⟩,⟨(R u112 Z2484 112),Z6026,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u67 Z331 67),Z3635,(R Z6916 u74 74),(R u67 Z331 67)⟩,⟨(R u96 Z1229 96),Z4742,(R (R Z7697 u35 35) u99 99),(R u96 Z1229 96)⟩,⟨(R u48 Z2032 48),Z5460,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R (R Z6198 u35 35) u74 74) u99 99),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z569,Z3823,(R Z7077 u118 118),Z569⟩,⟨(R u32 Z1424 32),Z4957,(R Z7818 u118 118),(R u32 Z1424 32)⟩,⟨Z2228,Z5586,Z2228,Z2228⟩,⟨Z3056,Z6388,Z3056,Z3056⟩⟩,⟨⟨Z763,Z4043,(R (R Z7254 u74 74) u122 122),Z763⟩,⟨(R u32 Z1580 32),Z5158,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2345,Z5786,Z2345,Z2345⟩,⟨Z3259,(R (R Z6574 u35 35) u99 99),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3489,(R (R Z6830 u35 35) u99 99),(R (R Z165 u2 2) u3 3)⟩,⟨Z1095,Z4451,Z7484,Z1095⟩,⟨Z1911,Z5360,Z1911,Z1911⟩,⟨(R u113 Z2616 113),Z6063,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z365,Z3680,Z6945,Z365⟩,⟨(R (R Z1301 u73 73) u81 81),Z4784,(R (R Z7739 u35 35) u99 99),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),Z5486,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2838,(R (R Z6260 u35 35) u99 99),Z2838,Z2838⟩⟩,⟨⟨Z622,Z3850,Z7131,Z622⟩,⟨Z1466,Z5056,Z1466,Z1466⟩,⟨(R u48 Z2255 48),Z5668,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3121,Z6424,Z3121,Z3121⟩⟩,⟨⟨Z883,Z4135,(R (R Z7273 u74 74) u118 118),Z883⟩,⟨(R u32 Z1633 32),Z5203,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2385 112),Z5816,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3320,Z6608,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3519,(R (R Z6854 u35 35) u99 99),(R u1 Z207 1)⟩,⟨Z1148,Z4551,(R (R Z7535 u35 35) u99 99),Z1148⟩,⟨Z1954,Z5394,Z1954,Z1954⟩,⟨Z2667,Z6118,Z2667,Z2667⟩⟩,⟨⟨Z403,Z3722,(R Z6989 u122 122),Z403⟩,⟨(R Z1355 u122 122),Z4820,(R (R Z7772 u35 35) u99 99),(R Z1355 u122 122)⟩,⟨Z2136,Z5532,Z2136,Z2136⟩,⟨Z2959,Z6312,Z2959,Z2959⟩⟩,⟨⟨(R Z668 u69 69),Z3870,(R Z7147 u118 118),(R Z668 u69 69)⟩,⟨(R Z1514 u85 85),Z5084,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2305,Z5713,Z2305,Z2305⟩,⟨(R Z3156 u121 121),Z6510,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4203,Z7354,(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z5233,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),Z5865,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3352,Z6660,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z293,Z3560,Z6893,Z293⟩,⟨(R Z1195 u85 85),Z4647,(R (R Z7598 u35 35) u99 99),(R Z1195 u85 85)⟩,⟨(R Z2002 u35 35),Z5431,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u113 Z2724 113),Z6156,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3769,(R Z7043 u74 74),(R (R Z533 u3 3) u9 9)⟩,⟨Z1397,Z4906,(R (R (R (R Z7788 u35 35) u99 99) u118 118) u122 122),Z1397⟩,⟨Z2189,Z5559,Z2189,Z2189⟩,⟨Z3030,Z6346,Z3030,Z3030⟩⟩,⟨⟨Z721,Z3975,(R (R (R Z7206 u35 35) u74 74) u99 99),Z721⟩,⟨(R u96 Z1548 96),Z5123,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2329,Z5747,Z2329,Z2329⟩,⟨(R Z3207 u122 122),Z6542,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z998,Z4299,Z7373,Z998⟩,⟨Z1752,Z5265,Z1752,Z1752⟩,⟨(R u48 Z2462 48),Z5980,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3399,Z6698,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3452,(R Z6753 u74 74),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1038,Z4391,Z7449,Z1038⟩,⟨(R Z1865 u99 99),Z5329,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u113 Z2506 113),(R Z6035 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z335,Z3654,Z6926,Z335⟩,⟨(R u96 Z1238 96),Z4757,(R (R Z7701 u35 35) u99 99),(R u96 Z1238 96)⟩,⟨(R u48 Z2041 48),Z5464,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2818,(R Z6212 u74 74),Z2818,Z2818⟩⟩,⟨⟨Z587,Z3827,(R (R Z7086 u35 35) u99 99),Z587⟩,⟨(R u32 Z1431 32),Z4971,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2237 u99 99),Z5621,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3078,Z6398,Z3078,Z3078⟩⟩,⟨⟨Z773,Z4059,(R (R (R Z7258 u35 35) u74 74) u99 99),Z773⟩,⟨(R u96 Z1600 96),Z5164,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),Z5794,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3264,(R (R Z6580 u35 35) u99 99),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3496,Z6840,(R u67 Z177 67)⟩,⟨(R u21 Z1104 21),Z4471,(R Z7496 u118 118),(R u21 Z1104 21)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5369,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2646,Z6076,Z2646,Z2646⟩⟩,⟨⟨Z375,Z3688,(R (R Z6950 u35 35) u99 99),Z375⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z4799,Z7744,(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2083,Z5499,Z2083,Z2083⟩,⟨Z2864,(R Z6276 u118 118),Z2864,Z2864⟩⟩,⟨⟨Z634,Z3855,Z7135,Z634⟩,⟨Z1482,Z5061,Z1482,Z1482⟩,⟨(R u112 Z2269 112),Z5681,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6432 u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4155,(R (R Z7283 u74 74) u118 118),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z5211,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),Z5834,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3324,(R Z6618 u122 122),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z247,Z3525,(R Z6858 u118 118),Z247⟩,⟨(R u21 Z1161 21),Z4579,(R Z7547 u118 118),(R u21 Z1161 21)⟩,⟨Z1963,Z5413,Z1963,Z1963⟩,⟨Z2671,Z6132,Z2671,Z2671⟩⟩,⟨⟨Z472,Z3739,(R (R Z7001 u35 35) u99 99),Z472⟩,⟨(R (R Z1359 u74 74) u122 122),Z4843,(R (R Z7776 u35 35) u99 99),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2146,Z5537,Z2146,Z2146⟩,⟨(R (R Z2968 u50 50) u57 57),Z6318,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z676,Z3875,(R Z7158 u118 118),Z676⟩,⟨(R Z1518 u85 85),Z5096,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2311,Z5720,Z2311,Z2311⟩,⟨Z3165,Z6518,Z3165,Z3165⟩⟩,⟨⟨Z967,Z4231,(R Z7359 u122 122),Z967⟩,⟨(R u96 Z1658 96),Z5242,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),Z5872,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3376,Z6668,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3572,Z6899,(R (R Z298 u66 66) u69 69)⟩,⟨Z1199,Z4687,(R (R (R Z7602 u35 35) u99 99) u122 122),Z1199⟩,⟨Z2013,Z5435,Z2013,Z2013⟩,⟨Z2750,Z6164,Z2750,Z2750⟩⟩,⟨⟨(R u67 Z543 67),Z3793,(R Z7047 u74 74),(R u67 Z543 67)⟩,⟨Z1401,Z4912,(R (R Z7792 u35 35) u99 99),Z1401⟩,⟨Z2201,Z5563,Z2201,Z2201⟩,⟨Z3035,Z6360,Z3035,Z3035⟩⟩,⟨⟨Z736,Z3991,(R Z7220 u74 74),Z736⟩,⟨(R u96 Z1558 96),Z5132,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2333,Z5751,Z2333,Z2333⟩,⟨Z3222,(R Z6552 u118 118),Z3222,Z3222⟩⟩,⟨⟨Z1014,Z4319,(R Z7388 u118 118),Z1014⟩,⟨(R (R Z1761 u66 66) u97 97),Z5272,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2472 112),(R (R Z5996 u35 35) u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3417,(R Z6708 u122 122),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3458,(R (R Z6770 u35 35) u99 99),Z141⟩,⟨(R u21 Z1044 21),Z4411,(R (R Z7454 u35 35) u99 99),(R u21 Z1044 21)⟩,⟨Z1871,Z5336,Z1871,Z1871⟩,⟨(R u113 Z2551 113),Z6042,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u67 Z345 67),Z3663,Z6931,(R u67 Z345 67)⟩,⟨(R u96 Z1245 96),Z4769,(R Z7707 u118 118),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),Z5470,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2823,(R (R Z6224 u74 74) u122 122),Z2823,Z2823⟩⟩,⟨⟨(R Z612 u74 74),Z3831,Z7118,(R Z612 u74 74)⟩,⟨(R u96 Z1445 96),Z4988,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2241 u99 99),Z5647,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3099 u122 122),Z6410,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4091,(R (R (R (R Z7262 u35 35) u74 74) u99 99) u122 122),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1604 96),Z5180,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),Z5807,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6588 u35 35) u99 99),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z187,Z3503,Z6846,Z187⟩,⟨Z1133,Z4511,Z7523,Z1133⟩,⟨Z1931,Z5376,Z1931,Z1931⟩,⟨(R (R Z2650 u50 50) u51 51),Z6088,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z380,Z3703,Z6960,Z380⟩,⟨Z1317,Z4805,(R Z7754 u118 118),Z1317⟩,⟨(R (R Z2108 u9 9) u57 57),Z5505,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2873,Z6290,Z2873,Z2873⟩⟩,⟨⟨(R Z643 u9 9),Z3860,(R (R Z7139 u35 35) u99 99),(R Z643 u9 9)⟩,⟨(R u21 Z1486 21),Z5067,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2279 112),Z5695,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3141,Z6442,Z3141,Z3141⟩⟩,⟨⟨Z927,Z4171,(R (R Z7311 u35 35) u99 99),Z927⟩,⟨(R u96 Z1646 96),Z5220,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),Z5847,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3328,Z6628,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z263,Z3533,(R Z6874 u118 118),Z263⟩,⟨Z1168,Z4611,Z7578,Z1168⟩,⟨(R Z1974 u118 118),Z5418,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2675,Z6140,Z2675,Z2675⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3759,(R (R Z7005 u35 35) u99 99),(R (R Z481 u2 2) u9 9)⟩,⟨Z1375,Z4865,(R (R Z7780 u35 35) u99 99),Z1375⟩,⟨Z2164,Z5541,Z2164,Z2164⟩,⟨Z3005,Z6324,Z3005,Z3005⟩⟩,⟨⟨Z692,Z3879,(R Z7178 u74 74),Z692⟩,⟨(R u32 Z1522 32),Z5106,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,Z5728,Z2315,Z2315⟩,⟨Z3176,Z6530,Z3176,Z3176⟩⟩,⟨⟨Z971,Z4251,(R (R Z7363 u35 35) u99 99),Z971⟩,⟨Z1712,Z5250,Z1712,Z1712⟩,⟨(R u112 Z2435 112),Z5956,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3384,(R (R Z6678 u118 118) u122 122),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z309,Z3615,(R Z6906 u74 74),Z309⟩,⟨(R u32 Z1206 32),Z4711,(R (R Z7688 u35 35) u99 99),(R u32 Z1206 32)⟩,⟨Z2023,Z5439,Z2023,Z2023⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6174 u74 74),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u67 Z555 67),Z3810,Z7058,(R u67 Z555 67)⟩,⟨Z1406,Z4926,(R (R Z7796 u35 35) u99 99),Z1406⟩,⟨(R Z2211 u35 35),Z5576,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R Z3046 u121 121),Z6370,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z740,Z4011,(R Z7241 u74 74),Z740⟩,⟨Z1572,Z5140,Z1572,Z1572⟩,⟨Z2337,Z5764,Z2337,Z2337⟩,⟨Z3235,Z6564,Z3235,Z3235⟩⟩,⟨⟨Z1018,Z4339,Z7412,Z1018⟩,⟨Z1834,Z5284,Z1834,Z1834⟩,⟨(R u112 Z2476 112),Z6006,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3427,Z6715,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3464,(R (R Z6797 u35 35) u99 99),Z161⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4427,(R (R (R Z7458 u35 35) u99 99) u122 122),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1897 u53 53),Z5345,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u113 Z2603 113),Z6050,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,Z3672,Z6939,Z354⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4775,(R (R Z7735 u35 35) u99 99),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z5479,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2834,Z6242,Z2834,Z2834⟩⟩,⟨⟨(R Z617 u74 74),Z3845,Z7124,(R Z617 u74 74)⟩,⟨(R u96 Z1452 96),Z5007,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),Z5657,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3105,(R (R Z6416 u35 35) u99 99),Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4119,(R Z7266 u74 74),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1608 96),Z5186,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2375 112),Z5812,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6596 u35 35) u99 99),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3510,(R (R Z6850 u35 35) u99 99),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4535,(R (R Z7531 u35 35) u99 99),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1946,Z5386,Z1946,Z1946⟩,⟨Z2660,Z6108,Z2660,Z2660⟩⟩,⟨⟨Z391,Z3710,(R Z6966 u118 118),Z391⟩,⟨Z1333,Z4810,Z7765,Z1333⟩,⟨(R (R Z2131 u73 73) u97 97),Z5522,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z2890 u118 118),Z6300,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z654,Z3864,(R (R Z7143 u35 35) u99 99),Z654⟩,⟨Z1504,Z5075,Z1504,Z1504⟩,⟨(R u112 Z2286 112),Z5707,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3151,(R (R Z6498 u35 35) u99 99),Z3151,Z3151⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4187,(R Z7327 u118 118),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1650 96),Z5225,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),Z5857,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3337,Z6648,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3553,Z6887,(R Z272 u2 2)⟩,⟨Z1184,Z4631,Z7590,Z1184⟩,⟨(R Z1998 u35 35),Z5425,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2679,Z6148,Z2679,Z2679⟩⟩,⟨⟨Z518,Z3763,Z7010,Z518⟩,⟨Z1385,Z4877,(R (R (R Z7784 u35 35) u99 99) u122 122),Z1385⟩,⟨(R (R Z2185 u74 74) u122 122),Z5550,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6334,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z705,Z3883,(R (R Z7185 u74 74) u122 122),Z705⟩,⟨(R u32 Z1534 32),Z5113,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2319,Z5743,Z2319,Z2319⟩,⟨Z3184,(R (R Z6535 u35 35) u99 99),Z3184,Z3184⟩⟩,⟨⟨Z989,Z4275,(R (R (R Z7367 u35 35) u99 99) u122 122),Z989⟩,⟨(R (R Z1736 u2 2) u50 50),Z5260,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2457 48),Z5970,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3393,(R Z6688 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3619,(R Z6910 u74 74),(R Z321 u3 3)⟩,⟨(R u32 Z1216 32),Z4731,Z7693,(R u32 Z1216 32)⟩,⟨Z2027,Z5454,Z2027,Z2027⟩,⟨Z2796,(R Z6180 u74 74),Z2796,Z2796⟩⟩,⟨⟨(R Z561 u73 73),Z3817,Z7071,(R Z561 u73 73)⟩,⟨Z1411,Z4938,(R Z7800 u122 122),Z1411⟩,⟨Z2218,Z5581,Z2218,Z2218⟩,⟨(R Z3051 u121 121),Z6380,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z747,Z4027,(R Z7249 u74 74),Z747⟩,⟨(R u32 Z1576 32),Z5145,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2341,Z5776,Z2341,Z2341⟩,⟨Z3252,(R (R Z6570 u35 35) u99 99),Z3252,Z3252⟩⟩,⟨⟨Z1025,Z4355,(R Z7418 u118 118),Z1025⟩,⟨(R Z1842 u35 35),Z5303,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u112 Z2480 112),Z6014,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3434,Z6723,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3446,(R (R Z6739 u35 35) u99 99),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1031,Z4379,Z7437,Z1031⟩,⟨Z1858,Z5309,Z1858,Z1858⟩,⟨(R u112 Z2485 112),Z6028,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u67 Z332 67),Z3639,Z6918,(R u67 Z332 67)⟩,⟨(R u96 Z1232 96),Z4745,(R (R Z7698 u35 35) u99 99),(R u96 Z1232 96)⟩,⟨(R u48 Z2035 48),Z5461,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2815,(R (R (R Z6200 u35 35) u74 74) u99 99),Z2815,Z2815⟩⟩,⟨⟨Z573,Z3824,(R Z7079 u122 122),Z573⟩,⟨(R u32 Z1425 32),Z4959,Z7819,(R u32 Z1425 32)⟩,⟨Z2231,Z5597,Z2231,Z2231⟩,⟨Z3066,(R Z6390 u122 122),Z3066,Z3066⟩⟩,⟨⟨Z765,Z4047,(R Z7255 u74 74),Z765⟩,⟨(R u32 Z1581 32),Z5159,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2348,Z5787,Z2348,Z2348⟩,⟨Z3260,(R (R Z6575 u35 35) u99 99),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3491,Z6831,(R u67 Z173 67)⟩,⟨(R u21 Z1100 21),Z4455,Z7490,(R u21 Z1100 21)⟩,⟨(R Z1918 u97 97),Z5362,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2626 u99 99),(R (R Z6066 u35 35) u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z366,Z3683,Z6946,Z366⟩,⟨(R (R Z1302 u81 81) u121 121),Z4785,(R (R Z7740 u35 35) u99 99),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2073 112),Z5487,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2839,Z6270,Z2839,Z2839⟩⟩,⟨⟨Z627,Z3852,(R Z7132 u118 118),Z627⟩,⟨Z1476,Z5058,Z1476,Z1476⟩,⟨(R u48 Z2259 48),Z5669,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z6426,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z894,Z4143,(R Z7274 u74 74),Z894⟩,⟨(R u32 Z1636 32),Z5205,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2386 112),Z5831,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3321,(R Z6610 u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3521,(R (R Z6855 u35 35) u99 99),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u21 Z1149 21),Z4559,(R (R (R Z7536 u35 35) u99 99) u122 122),(R u21 Z1149 21)⟩,⟨Z1955,Z5404,Z1955,Z1955⟩,⟨Z2668,Z6120,Z2668,Z2668⟩⟩,⟨⟨Z404,Z3724,(R (R Z6992 u35 35) u99 99),Z404⟩,⟨(R (R Z1356 u74 74) u122 122),Z4821,(R (R (R Z7773 u35 35) u99 99) u122 122),(R (R Z1356 u74 74) u122 122)⟩,⟨Z2142,Z5533,Z2142,Z2142⟩,⟨Z2962,(R (R Z6314 u35 35) u99 99),Z2962,Z2962⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3871,Z7148,(R (R Z669 u69 69) u73 73)⟩,⟨Z1515,Z5088,Z1515,Z1515⟩,⟨Z2306,Z5714,Z2306,Z2306⟩,⟨(R Z3157 u121 121),Z6512,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4211,Z7355,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z5234,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),Z5869,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3357,(R Z6662 u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3561,Z6895,(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1196 u85 85),Z4663,(R (R Z7599 u35 35) u99 99),(R Z1196 u85 85)⟩,⟨(R Z2003 u35 35),Z5432,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6158 u122 122),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3771,(R (R (R Z7044 u35 35) u74 74) u99 99),(R (R Z534 u3 3) u9 9)⟩,⟨Z1398,Z4908,(R (R (R Z7789 u35 35) u99 99) u118 118),Z1398⟩,⟨Z2192,Z5560,Z2192,Z2192⟩,⟨Z3031,Z6348,Z3031,Z3031⟩⟩,⟨⟨(R Z723 u74 74),Z3979,(R Z7216 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1549 96),Z5124,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2330,Z5748,Z2330,Z2330⟩,⟨(R Z3208 u118 118),Z6544,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z999,Z4303,Z7375,Z999⟩,⟨Z1755,Z5266,Z1755,Z1755⟩,⟨(R u48 Z2463 48),Z5986,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3412,Z6700,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3454,(R (R (R Z6755 u35 35) u74 74) u99 99),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1039,Z4399,Z7451,Z1039⟩,⟨(R Z1866 u99 99),Z5330,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2507 113),(R Z6036 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z336,Z3656,(R Z6927 u118 118),Z336⟩,⟨(R u96 Z1241 96),Z4760,(R (R (R Z7702 u35 35) u99 99) u122 122),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),Z5467,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2820,(R (R Z6214 u74 74) u118 118),Z2820,Z2820⟩⟩,⟨⟨Z588,Z3828,Z7089,Z588⟩,⟨(R u32 Z1432 32),Z4977,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2238,Z5624,Z2238,Z2238⟩,⟨Z3086,Z6400,Z3086,Z3086⟩⟩,⟨⟨Z774,Z4063,(R (R (R Z7259 u35 35) u74 74) u99 99),Z774⟩,⟨(R u96 Z1601 96),Z5167,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2352 48),Z5795,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z6582 u35 35) u99 99) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z184,Z3498,(R Z6843 u118 118),Z184⟩,⟨(R u21 Z1105 21),Z4483,Z7512,(R u21 Z1105 21)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5370,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2647,Z6078,Z2647,Z2647⟩⟩,⟨⟨Z377,Z3697,Z6951,Z377⟩,⟨Z1307,Z4800,Z7750,Z1307⟩,⟨Z2084,Z5501,Z2084,Z2084⟩,⟨Z2865,Z6280,Z2865,Z2865⟩⟩,⟨⟨Z638,Z3856,Z7136,Z638⟩,⟨(R u21 Z1483 21),Z5062,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2273 112),Z5683,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3133,Z6434,Z3133,Z3133⟩⟩,⟨⟨Z920,Z4159,(R (R (R Z7284 u74 74) u118 118) u122 122),Z920⟩,⟨(R u96 Z1643 96),Z5213,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),Z5836,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3325,(R Z6620 u122 122),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z249,Z3527,Z6859,Z249⟩,⟨(R u21 Z1163 21),Z4583,(R Z7549 u122 122),(R u21 Z1163 21)⟩,⟨Z1968,Z5414,Z1968,Z1968⟩,⟨Z2672,(R (R Z6134 u35 35) u99 99),Z2672,Z2672⟩⟩,⟨⟨Z475,Z3741,(R (R Z7002 u35 35) u99 99),Z475⟩,⟨Z1360,Z4848,(R (R (R Z7777 u35 35) u99 99) u118 118),Z1360⟩,⟨Z2156,Z5538,Z2156,Z2156⟩,⟨(R (R Z2970 u50 50) u57 57),Z6319,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z677,Z3876,Z7162,Z677⟩,⟨Z1519,Z5097,Z1519,Z1519⟩,⟨Z2312,Z5721,Z2312,Z2312⟩,⟨Z3166,Z6520,Z3166,Z3166⟩⟩,⟨⟨(R u67 Z968 67),Z4239,Z7360,(R u67 Z968 67)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5243,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2432 112),Z5883,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3378,Z6670,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3596,Z6900,(R Z299 u66 66)⟩,⟨(R Z1200 u85 85),Z4695,(R (R Z7603 u35 35) u99 99),(R Z1200 u85 85)⟩,⟨Z2017,Z5436,Z2017,Z2017⟩,⟨Z2754,Z6166,Z2754,Z2754⟩⟩,⟨⟨Z544,Z3794,(R (R Z7048 u74 74) u118 118),Z544⟩,⟨Z1402,Z4915,(R (R Z7793 u35 35) u99 99),Z1402⟩,⟨Z2202,Z5564,Z2202,Z2202⟩,⟨Z3042,Z6364,Z3042,Z3042⟩⟩,⟨⟨Z737,Z3995,(R (R Z7224 u74 74) u122 122),Z737⟩,⟨(R u96 Z1559 96),Z5133,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2334,Z5757,Z2334,Z2334⟩,⟨Z3223,Z6554,Z3223,Z3223⟩⟩,⟨⟨Z1015,Z4327,(R (R Z7389 u118 118) u122 122),Z1015⟩,⟨(R (R Z1762 u66 66) u97 97),Z5274,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2473 112),Z5998,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3418,Z6712,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3460,Z6783,Z158⟩,⟨(R u21 Z1045 21),Z4415,(R (R Z7455 u35 35) u99 99),(R u21 Z1045 21)⟩,⟨Z1873,Z5337,Z1873,Z1873⟩,⟨(R u113 Z2552 113),Z6044,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z346,Z3665,Z6935,Z346⟩,⟨(R u96 Z1247 96),Z4770,(R Z7715 u122 122),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),Z5473,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2828,(R Z6228 u74 74),Z2828,Z2828⟩⟩,⟨⟨(R Z613 u74 74),Z3832,(R (R Z7119 u35 35) u99 99),(R Z613 u74 74)⟩,⟨(R u96 Z1446 96),Z4989,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2242,Z5648,Z2242,Z2242⟩,⟨(R Z3101 u122 122),(R (R Z6413 u35 35) u99 99),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4107,(R (R (R Z7263 u35 35) u74 74) u99 99),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1605 96),Z5183,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2362 48),Z5809,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z6590 u35 35) u99 99) u122 122),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3505,Z6847,(R Z193 u66 66)⟩,⟨Z1138,Z4519,(R Z7526 u118 118),Z1138⟩,⟨Z1934,Z5377,Z1934,Z1934⟩,⟨(R (R Z2651 u50 50) u51 51),Z6100,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z382,Z3704,Z6961,Z382⟩,⟨Z1326,Z4807,(R (R Z7760 u118 118) u122 122),Z1326⟩,⟨(R (R Z2109 u9 9) u57 57),Z5508,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2876,Z6292,Z2876,Z2876⟩⟩,⟨⟨(R Z644 u9 9),Z3861,(R (R (R Z7140 u35 35) u99 99) u118 118),(R Z644 u9 9)⟩,⟨Z1489,Z5068,Z1489,Z1489⟩,⟨(R u112 Z2280 112),Z5702,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3145,Z6444,Z3145,Z3145⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4175,(R Z7317 u122 122),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1647 96),Z5221,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),Z5848,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3331,Z6630,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z267,Z3536,(R Z6884 u74 74),Z267⟩,⟨Z1173,Z4615,(R (R Z7579 u35 35) u99 99),Z1173⟩,⟨(R Z1976 u118 118),Z5422,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2676,Z6142,Z2676,Z2676⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3760,(R (R (R Z7006 u35 35) u99 99) u122 122),(R (R Z483 u2 2) u9 9)⟩,⟨Z1376,Z4868,(R (R Z7781 u35 35) u99 99),Z1376⟩,⟨Z2167,Z5543,Z2167,Z2167⟩,⟨Z3006,Z6326,Z3006,Z3006⟩⟩,⟨⟨Z694,Z3880,(R (R (R Z7179 u35 35) u74 74) u99 99),Z694⟩,⟨(R u32 Z1523 32),Z5107,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2316,Z5731,Z2316,Z2316⟩,⟨Z3180,Z6532,Z3180,Z3180⟩⟩,⟨⟨(R u67 Z972 67),Z4255,(R (R Z7364 u35 35) u99 99),(R u67 Z972 67)⟩,⟨Z1723,Z5253,Z1723,Z1723⟩,⟨(R u112 Z2436 112),Z5960,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3385,(R (R Z6680 u118 118) u122 122),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z310,Z3616,(R Z6907 u74 74),Z310⟩,⟨(R u32 Z1209 32),Z4715,Z7689,(R u32 Z1209 32)⟩,⟨(R Z2024 u99 99),Z5440,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6175 u74 74),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u67 Z556 67),Z3813,(R (R Z7059 u35 35) u99 99),(R u67 Z556 67)⟩,⟨Z1407,Z4929,Z7797,Z1407⟩,⟨Z2212,Z5577,Z2212,Z2212⟩,⟨(R Z3047 u121 121),Z6372,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z741,Z4015,(R Z7242 u74 74),Z741⟩,⟨(R u32 Z1573 32),Z5142,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2338,Z5765,Z2338,Z2338⟩,⟨Z3236,Z6566,Z3236,Z3236⟩⟩,⟨⟨Z1019,Z4343,Z7413,Z1019⟩,⟨(R Z1839 u35 35),Z5286,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2477 112),Z6008,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3428,Z6716,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3465,(R (R Z6809 u35 35) u99 99),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4431,(R (R Z7459 u35 35) u99 99),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1899,Z5353,Z1899,Z1899⟩,⟨(R u113 Z2605 113),Z6052,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,Z3674,(R Z6941 u118 118),Z356⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4777,(R (R (R Z7736 u35 35) u99 99) u118 118),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z5480,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2835,Z6244,Z2835,Z2835⟩⟩,⟨⟨Z618,Z3847,(R (R Z7128 u35 35) u99 99),Z618⟩,⟨(R u96 Z1456 96),Z5028,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),Z5658,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3108,Z6418,Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4123,(R Z7268 u74 74),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1628 32),Z5189,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2376 112),Z5813,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3317,(R (R Z6598 u35 35) u99 99),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3512,(R (R (R Z6851 u35 35) u99 99) u118 118),(R u1 Z201 1)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4539,(R (R Z7532 u35 35) u99 99),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1948,Z5388,Z1948,Z1948⟩,⟨Z2664,Z6110,Z2664,Z2664⟩⟩,⟨⟨Z392,Z3716,(R (R Z6983 u35 35) u99 99),Z392⟩,⟨Z1335,Z4814,(R (R Z7769 u35 35) u99 99),Z1335⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5524,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2891,Z6306,Z2891,Z2891⟩⟩,⟨⟨Z660,Z3866,(R (R Z7144 u35 35) u99 99),Z660⟩,⟨Z1505,Z5077,Z1505,Z1505⟩,⟨(R u112 Z2287 112),Z5708,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3152 u121 121),(R (R Z6500 u35 35) u99 99),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4191,Z7343,(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1651 96),Z5227,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2408 48),Z5859,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3339,Z6652,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z287,Z3555,Z6890,Z287⟩,⟨Z1192,Z4635,(R Z7592 u118 118),Z1192⟩,⟨(R Z1999 u35 35),Z5427,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2680,(R Z6150 u118 118),Z2680,Z2680⟩⟩,⟨⟨Z519,Z3764,(R Z7013 u122 122),Z519⟩,⟨Z1388,Z4878,(R (R Z7785 u35 35) u99 99),Z1388⟩,⟨(R (R Z2186 u74 74) u122 122),Z5555,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6336,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z706,Z3884,(R (R (R Z7193 u35 35) u74 74) u99 99),Z706⟩,⟨(R u32 Z1535 32),Z5116,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2326,Z5744,Z2326,Z2326⟩,⟨Z3194,(R (R Z6536 u35 35) u99 99),Z3194,Z3194⟩⟩,⟨⟨Z991,Z4279,(R (R Z7368 u35 35) u99 99),Z991⟩,⟨(R (R Z1737 u2 2) u50 50),Z5262,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2458 48),Z5972,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3394,(R Z6690 u122 122),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3620,(R Z6911 u74 74),(R Z322 u3 3)⟩,⟨(R u32 Z1218 32),Z4733,(R Z7694 u122 122),(R u32 Z1218 32)⟩,⟨(R Z2028 u99 99),Z5455,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2797,(R Z6182 u74 74),Z2797,Z2797⟩⟩,⟨⟨Z565,Z3820,Z7072,Z565⟩,⟨Z1413,Z4939,Z7804,Z1413⟩,⟨Z2219,Z5582,Z2219,Z2219⟩,⟨Z3052,(R Z6382 u118 118),Z3052,Z3052⟩⟩,⟨⟨Z748,Z4031,(R Z7250 u74 74),Z748⟩,⟨(R u32 Z1577 32),Z5146,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2342,Z5780,Z2342,Z2342⟩,⟨Z3254,(R (R Z6571 u35 35) u99 99),Z3254,Z3254⟩⟩,⟨⟨Z1027,Z4359,Z7419,Z1027⟩,⟨(R Z1843 u35 35),Z5304,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u112 Z2481 112),Z6016,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3436,Z6724,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3447,Z6740,(R u67 (R u65 Z116 65) 67)⟩,⟨Z1036,Z4383,(R (R Z7444 u35 35) u99 99),Z1036⟩,⟨Z1859,Z5312,Z1859,Z1859⟩,⟨(R u112 Z2487 112),Z6030,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u67 Z333 67),Z3641,Z6922,(R u67 Z333 67)⟩,⟨(R u96 Z1235 96),Z4751,(R (R Z7699 u35 35) u99 99),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),Z5462,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2816,(R Z6208 u74 74),Z2816,Z2816⟩⟩,⟨⟨Z574,Z3825,Z7081,Z574⟩,⟨(R u32 Z1426 32),Z4965,(R Z7823 u118 118),(R u32 Z1426 32)⟩,⟨Z2234,Z5603,Z2234,Z2234⟩,⟨Z3075,(R Z6392 u122 122),Z3075,Z3075⟩⟩,⟨⟨Z771,Z4051,(R Z7256 u74 74),Z771⟩,⟨(R u32 Z1582 32),Z5160,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2349 48),Z5788,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3261,(R (R Z6576 u35 35) u99 99),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3493,(R Z6836 u122 122),(R u67 Z174 67)⟩,⟨(R u21 Z1101 21),Z4459,Z7491,(R u21 Z1101 21)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5363,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2628,Z6070,Z2628,Z2628⟩⟩,⟨⟨Z372,Z3684,Z6948,Z372⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z4789,Z7741,(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2074 112),Z5490,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2840,Z6272,Z2840,Z2840⟩⟩,⟨⟨Z628,Z3853,Z7133,Z628⟩,⟨Z1479,Z5059,Z1479,Z1479⟩,⟨(R u48 Z2260 48),Z5671,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3127 u53 53) u57 57),Z6428,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4147,(R (R Z7280 u74 74) u122 122),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1638 32),Z5208,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2387 112),Z5832,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3322,(R Z6612 u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3522,Z6856,(R u1 Z212 1)⟩,⟨(R u21 Z1159 21),Z4567,(R (R Z7537 u35 35) u99 99),(R u21 Z1159 21)⟩,⟨Z1957,Z5405,Z1957,Z1957⟩,⟨Z2669,Z6126,Z2669,Z2669⟩⟩,⟨⟨Z405,Z3733,Z6993,Z405⟩,⟨(R (R Z1357 u74 74) u122 122),Z4822,(R (R Z7774 u35 35) u99 99),(R (R Z1357 u74 74) u122 122)⟩,⟨Z2144,Z5534,Z2144,Z2144⟩,⟨Z2965,(R (R Z6315 u35 35) u99 99),Z2965,Z2965⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3872,Z7150,(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1516 u85 85),Z5089,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2307,Z5715,Z2307,Z2307⟩,⟨Z3158,(R Z6514 u118 118),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4215,Z7356,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1656 96),Z5236,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),Z5870,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3372,(R Z6664 u122 122),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3564,(R Z6896 u118 118),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1197 u85 85),Z4667,(R (R (R Z7600 u35 35) u99 99) u118 118),(R Z1197 u85 85)⟩,⟨Z2006,Z5433,Z2006,Z2006⟩,⟨Z2748,(R Z6160 u122 122),Z2748,Z2748⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3773,(R Z7045 u74 74),(R (R Z536 u3 3) u9 9)⟩,⟨Z1399,Z4909,(R (R (R Z7790 u35 35) u99 99) u118 118),Z1399⟩,⟨Z2193,Z5561,Z2193,Z2193⟩,⟨Z3032,Z6350,Z3032,Z3032⟩⟩,⟨⟨Z724,Z3983,(R Z7217 u74 74),Z724⟩,⟨(R u96 Z1556 96),Z5125,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2331,Z5749,Z2331,Z2331⟩,⟨(R (R Z3210 u118 118) u122 122),Z6546,(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨Z1001,Z4307,(R Z7380 u122 122),Z1001⟩,⟨(R Z1759 u97 97),Z5267,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2466 48),Z5990,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3413,(R Z6704 u122 122),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3455,(R (R Z6761 u74 74) u122 122),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1040,Z4403,Z7452,Z1040⟩,⟨(R Z1869 u99 99),Z5332,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2511 113),Z6038,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u67 Z343 67),Z3658,Z6928,(R u67 Z343 67)⟩,⟨(R u96 Z1242 96),Z4762,(R (R Z7704 u35 35) u99 99),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),Z5468,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2821,(R (R Z6216 u74 74) u118 118),Z2821,Z2821⟩⟩,⟨⟨Z590,Z3829,(R Z7090 u118 118),Z590⟩,⟨(R u96 Z1440 96),Z4984,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2239 u99 99),Z5634,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3087,Z6406,Z3087,Z3087⟩⟩,⟨⟨Z775,Z4067,(R (R (R (R Z7260 u35 35) u74 74) u99 99) u118 118),Z775⟩,⟨(R u96 Z1602 96),Z5173,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2359 48),Z5800,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z6584 u35 35) u99 99) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3500,Z6844,Z185⟩,⟨Z1114,Z4499,(R (R Z7513 u35 35) u99 99),Z1114⟩,⟨Z1924,Z5372,Z1924,Z1924⟩,⟨Z2648,(R Z6084 u118 118),Z2648,Z2648⟩⟩,⟨⟨Z378,Z3699,Z6952,Z378⟩,⟨Z1315,Z4802,(R Z7751 u122 122),Z1315⟩,⟨(R Z2105 u9 9),Z5502,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2866,(R Z6282 u122 122),Z2866,Z2866⟩⟩,⟨⟨(R Z639 u9 9),Z3858,(R (R Z7137 u35 35) u99 99),(R Z639 u9 9)⟩,⟨(R u21 Z1484 21),Z5064,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2274 112),Z5692,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3134,Z6436,Z3134,Z3134⟩⟩,⟨⟨Z922,Z4163,(R (R Z7298 u35 35) u99 99),Z922⟩,⟨(R u96 Z1644 96),Z5214,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,Z5837,Z2401,Z2401⟩,⟨Z3326,Z6624,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z261,Z3528,(R Z6864 u118 118),Z261⟩,⟨(R u21 Z1164 21),Z4603,Z7551,(R u21 Z1164 21)⟩,⟨(R Z1971 u118 118),Z5416,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2673,(R (R Z6136 u35 35) u99 99),Z2673,Z2673⟩⟩,⟨⟨Z478,Z3756,(R (R Z7003 u35 35) u99 99),Z478⟩,⟨Z1373,Z4854,(R (R Z7778 u35 35) u99 99),Z1373⟩,⟨Z2158,Z5539,Z2158,Z2158⟩,⟨(R (R Z2971 u50 50) u57 57),Z6320,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z678,Z3877,(R Z7166 u118 118),Z678⟩,⟨(R u32 Z1520 32),Z5100,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2313,Z5724,Z2313,Z2313⟩,⟨Z3167,(R Z6522 u122 122),Z3167,Z3167⟩⟩,⟨⟨Z969,Z4243,Z7361,Z969⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5247,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2433 112),(R (R Z5919 u35 35) u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3380,Z6672,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z300,Z3613,(R Z6902 u74 74),Z300⟩,⟨Z1201,Z4703,(R (R Z7604 u35 35) u99 99),Z1201⟩,⟨Z2018,Z5437,Z2018,Z2018⟩,⟨(R (R Z2755 u50 50) u53 53),Z6168,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z545,Z3797,(R (R Z7050 u74 74) u122 122),Z545⟩,⟨Z1404,Z4916,(R (R (R Z7794 u35 35) u99 99) u122 122),Z1404⟩,⟨Z2205,Z5565,Z2205,Z2205⟩,⟨Z3044,(R (R Z6366 u35 35) u99 99),Z3044,Z3044⟩⟩,⟨⟨Z738,Z3999,(R Z7238 u74 74),Z738⟩,⟨(R u96 Z1560 96),Z5137,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2335,Z5759,Z2335,Z2335⟩,⟨Z3233,Z6556,Z3233,Z3233⟩⟩,⟨⟨Z1016,Z4331,Z7401,Z1016⟩,⟨(R (R Z1763 u66 66) u97 97),Z5277,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2474 112),Z6000,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3420,Z6713,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3462,(R (R Z6784 u35 35) u99 99),Z159⟩,⟨(R u21 Z1050 21),Z4419,(R (R (R Z7456 u35 35) u99 99) u118 118),(R u21 Z1050 21)⟩,⟨(R Z1894 u53 53),Z5338,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u113 Z2558 113),Z6046,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3668,Z6936,(R Z350 u69 69)⟩,⟨Z1254,Z4773,(R (R Z7733 u35 35) u99 99),Z1254⟩,⟨(R u112 Z2058 112),Z5476,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2830,(R Z6230 u74 74),Z2830,Z2830⟩⟩,⟨⟨(R Z614 u74 74),Z3842,Z7120,(R Z614 u74 74)⟩,⟨(R u96 Z1450 96),Z4994,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),Z5649,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3103,(R (R Z6414 u35 35) u99 99),Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4111,(R (R (R Z7264 u35 35) u74 74) u99 99),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),Z5184,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2363 48),Z5810,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z6592 u35 35) u99 99) u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3506,(R (R Z6848 u35 35) u99 99),(R u1 Z195 1)⟩,⟨(R Z1142 u85 85),Z4523,(R Z7528 u122 122),(R Z1142 u85 85)⟩,⟨Z1937,Z5380,Z1937,Z1937⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6102 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z383,Z3706,(R (R Z6962 u35 35) u99 99),Z383⟩,⟨Z1327,Z4808,(R Z7762 u118 118),Z1327⟩,⟨Z2110,Z5513,Z2110,Z2110⟩,⟨(R Z2887 u118 118),Z6296,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z647,Z3862,(R (R Z7141 u35 35) u99 99),Z647⟩,⟨Z1498,Z5071,Z1498,Z1498⟩,⟨(R u112 Z2281 112),Z5704,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3146,Z6446,Z3146,Z3146⟩⟩,⟨⟨(R Z931 u81 81),Z4179,Z7322,(R Z931 u81 81)⟩,⟨(R u96 Z1648 96),Z5223,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),Z5849,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3333,Z6632,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3542,Z6885,(R Z268 u2 2)⟩,⟨Z1180,Z4619,(R Z7583 u118 118),Z1180⟩,⟨Z1977,Z5423,Z1977,Z1977⟩,⟨Z2677,Z6144,Z2677,Z2677⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3761,(R (R Z7007 u35 35) u99 99),(R (R Z484 u2 2) u9 9)⟩,⟨Z1380,Z4870,(R (R (R Z7782 u35 35) u99 99) u118 118),Z1380⟩,⟨(R Z2183 u122 122),Z5547,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3009,Z6328,Z3009,Z3009⟩⟩,⟨⟨Z695,Z3881,(R Z7180 u74 74),Z695⟩,⟨(R u32 Z1532 32),Z5109,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2317,Z5738,Z2317,Z2317⟩,⟨Z3181,(R (R Z6533 u35 35) u99 99),Z3181,Z3181⟩⟩,⟨⟨(R u67 Z979 67),Z4259,(R (R (R Z7365 u35 35) u99 99) u118 118),(R u67 Z979 67)⟩,⟨(R Z1734 u2 2),Z5257,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2437 112),(R Z5963 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3386,(R Z6684 u118 118),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z315,Z3617,(R (R (R Z6908 u35 35) u74 74) u99 99),Z315⟩,⟨(R u32 Z1210 32),Z4719,Z7690,(R u32 Z1210 32)⟩,⟨(R Z2025 u99 99),Z5442,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2787,(R Z6176 u74 74),Z2787,Z2787⟩⟩,⟨⟨Z557,Z3814,Z7066,Z557⟩,⟨Z1408,Z4931,(R Z7798 u118 118),Z1408⟩,⟨(R Z2214 u35 35),Z5579,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R Z3048 u121 121),Z6376,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z743,Z4019,(R (R Z7245 u74 74) u122 122),Z743⟩,⟨(R u32 Z1574 32),Z5143,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2339,Z5767,Z2339,Z2339⟩,⟨Z3248,Z6568,Z3248,Z3248⟩⟩,⟨⟨Z1022,Z4347,(R (R Z7414 u35 35) u99 99),Z1022⟩,⟨(R Z1840 u35 35),Z5287,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u112 Z2478 112),(R Z6010 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3432,Z6720,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3467,(R Z6813 u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4435,(R (R Z7460 u35 35) u99 99),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1900,Z5357,Z1900,Z1900⟩,⟨(R u113 Z2612 113),Z6058,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,Z3675,Z6942,Z357⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4778,(R (R Z7737 u35 35) u99 99),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z5483,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2836,Z6252,Z2836,Z2836⟩⟩,⟨⟨Z620,Z3848,Z7129,Z620⟩,⟨(R u96 Z1457 96),Z5030,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),Z5659,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3109,Z6420,Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4127,(R (R Z7269 u74 74) u122 122),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1629 32),Z5195,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2377 112),Z5814,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3318,(R (R Z6600 u35 35) u99 99),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3515,(R (R Z6852 u35 35) u99 99),(R u1 Z205 1)⟩,⟨(R (R Z1146 u85 85) u118 118),Z4543,(R (R Z7533 u35 35) u99 99),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1950,Z5389,Z1950,Z1950⟩,⟨Z2665,Z6112,Z2665,Z2665⟩⟩,⟨⟨Z400,Z3719,Z6984,Z400⟩,⟨Z1338,Z4816,(R (R Z7770 u35 35) u99 99),Z1338⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5526,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R Z2892 u118 118),Z6308,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3868,Z7145,(R (R Z665 u69 69) u73 73)⟩,⟨Z1511,Z5078,Z1511,Z1511⟩,⟨Z2295,Z5709,Z2295,Z2295⟩,⟨(R Z3153 u121 121),Z6504,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z936,Z4195,(R (R Z7344 u35 35) u99 99),Z936⟩,⟨(R u96 Z1652 96),Z5230,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2409 48),Z5862,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3341,(R Z6654 u118 118),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z288,Z3557,Z6891,Z288⟩,⟨Z1193,Z4639,(R Z7594 u122 122),Z1193⟩,⟨(R Z2000 u35 35),Z5429,(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨(R u113 Z2718 113),(R Z6152 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z522,Z3765,Z7015,Z522⟩,⟨Z1390,Z4900,(R (R Z7786 u35 35) u99 99),Z1390⟩,⟨(R (R Z2187 u74 74) u122 122),Z5557,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6340 u122 122),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z719 u74 74),Z3885,(R Z7195 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1546 96),Z5120,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2327,Z5745,Z2327,Z2327⟩,⟨(R (R Z3205 u118 118) u122 122),Z6538,(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨Z992,Z4283,(R (R Z7369 u35 35) u99 99),Z992⟩,⟨Z1749,Z5263,Z1749,Z1749⟩,⟨(R u48 Z2459 48),Z5974,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3395,(R Z6692 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3632,(R Z6913 u74 74),(R Z323 u3 3)⟩,⟨(R u32 Z1219 32),Z4736,Z7695,(R u32 Z1219 32)⟩,⟨(R Z2029 u99 99),Z5456,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2807,(R Z6184 u74 74),Z2807,Z2807⟩⟩,⟨⟨Z567,Z3821,(R (R Z7073 u35 35) u99 99),Z567⟩,⟨(R u32 Z1419 32),Z4948,(R Z7805 u122 122),(R u32 Z1419 32)⟩,⟨Z2225,Z5583,Z2225,Z2225⟩,⟨Z3054,(R Z6384 u118 118),Z3054,Z3054⟩⟩,⟨⟨Z749,Z4035,(R (R Z7252 u74 74) u118 118),Z749⟩,⟨(R u32 Z1578 32),Z5147,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2343,Z5784,Z2343,Z2343⟩,⟨Z3255,(R (R Z6572 u35 35) u99 99),Z3255,Z3255⟩⟩,⟨⟨Z1028,Z4363,Z7421,Z1028⟩,⟨Z1844,Z5305,Z1844,Z1844⟩,⟨(R u112 Z2482 112),(R Z6018 u122 122),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3437,Z6727,Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41595 ok41595)
