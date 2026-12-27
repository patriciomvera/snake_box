import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s19651 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116985074618040360) (lf 90117) (lf 90117)) (node (lf 59926672416811) (lf 972870987395973132) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135158341) (lf 9002839868166017318962) (lf 64327135158341) (lf 64327135158341)) (lf 9445872513900345131196)) (node (node (lf 13624254603) (lf 105012487651336) (lf 13624254603) (lf 13624254603)) (node (lf 7852236851) (lf 1062930883168043028) (lf 7852236851) (lf 7852236851)) (lf 14832853149) (lf 3408193)) (node (node (lf 1269787) (lf 129755190755376) (lf 1269787) (lf 1269787)) (node (lf 138001394393259) (lf 882803388063301668) (lf 138001394393259) (lf 138001394393259)) (lf 16040943787) (lf 113260637044780)) (node (node (lf 319523) (lf 747672311913824264) (lf 319523) (lf 319523)) (node (lf 565257) (lf 7231970447087142141994) (lf 565257) (lf 565257)) (lf 1135043461982863572) (lf 1116992771199516688))) (node (node (node (lf 1335443) (lf 927837185984806956) (lf 1335443) (lf 1335443)) (node (lf 59927477723149) (lf 972878683977482252) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510599237781) (lf 972886383511781432) (lf 121510599237781) (lf 121510599237781)) (lf 2023615)) (node (node (lf 13892706443) (lf 1098983321835044876) (lf 13892706443) (lf 13892706443)) (node (lf 30239992635415) (lf 972880883537641492) (lf 30239992635415) (lf 30239992635415)) (lf 106994141370981130044981282) (lf 3178845)) (node (node (lf 51131384569869) (lf 891820491177246788) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094009373) (lf 891816085010481188) (lf 4094009373) (lf 4094009373)) (lf 16980517101) (lf 1080977171206242382)) (node (node (lf 127005875364007) (lf 1062924286098276360) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832672909) (lf 97863514603568) (lf 14832672909) (lf 14832672909)) (lf 2039929) (lf 756690501989793816))) (node (node (node (lf 13221601413) (lf 116554675683372) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 8707745985290935238668) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415255) (lf 8707755018878469062716) (lf 135804250415255) (lf 135804250415255)) (lf 3187075)) (node (node (lf 10403094675) (lf 105015708942372) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1098997066267262996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852597349) (lf 3539321)) (node (node (lf 121508719730837) (lf 5460866824533992112136) (lf 121508719730837) (lf 121508719730837)) (node (lf 1441222253529727008) (lf 14496366628) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 62129722695729) (lf 927827290380009488)) (node (node (lf 31339370061861) (lf 972886380290555912) (lf 31339370061861) (lf 31339370061861)) (node (lf 1071978770998050958) (lf 118759872757808) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8389615707) (lf 1080963973643681816))) (node (node (node (lf 2751602697) (lf 1080977167783559246) (lf 2751602697) (lf 2751602697)) (node (lf 63225878470707) (lf 1098959680723779604) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675162) (lf 118760544206918) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227941)) (node (node (lf 116558702747794) (lf 105014501376038) (lf 116558702747794) (lf 116558702747794)) (node (lf 136901614297257) (lf 93465468026916) (lf 136901614297257) (lf 136901614297257)) (lf 16577781959) (lf 131952334995472)) (node (node (lf 1319055) (lf 9002677715489687502856) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 972878685722312742) (lf 127008023109831) (lf 127008023109831)) (lf 16443662515) (lf 95660598984720)) (node (node (lf 12349415560) (lf 801717702841630732) (lf 12349415560) (lf 12349415560)) (node (lf 102158438020455122562727954) (lf 118760812396592) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 114852675792889672658288700) (lf 954848889352650780)))) (node (node (node (node (lf 1106053) (lf 837761896110571560) (lf 1106053) (lf 1106053)) (node (lf 33538124898317) (lf 828739301008605196) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995510293) (lf 9002893911361545863218) (lf 51132995510293) (lf 51132995510293)) (lf 9445872510601273245884)) (node (node (lf 7453250302387237781643) (lf 105012488110088) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094107685) (lf 801722104512135188) (lf 4094107685) (lf 4094107685)) (lf 139103053717661) (lf 3547567)) (node (node (lf 10537361547) (lf 891817741525762098) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 1098976173398310948) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9224444023324234301610) (lf 138549404860460)) (node (node (lf 1466531) (lf 7305676339897124077576) (lf 1466531) (lf 1466531)) (node (lf 12175328513094792527882) (lf 9002857878166480322602) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2023543) (lf 113256140750864))) (node (node (node (lf 1409359877) (lf 1116988373152940076) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 9002839847275296391180) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470204565) (lf 9002956965054864048184) (lf 134704470204565) (lf 134704470204565)) (lf 9445859000902036996286)) (node (node (lf 927837190347636870) (lf 105013292957716) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 101717107957927) (lf 882786897804951572) (lf 101717107957927) (lf 101717107957927)) (lf 1876163) (lf 3490145)) (node (node (lf 103914386186389) (lf 1062957277017636932) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107741) (lf 1098981670956531748) (lf 8389107741) (lf 8389107741)) (lf 7584210991) (lf 1135043456478969976)) (node (node (lf 8486322021408760414342) (lf 972878683709046792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120959836651660) (lf 882806686598234160) (lf 120959836651660) (lf 120959836651660)) (lf 136905775554745) (lf 819747494782369816))) (node (node (node (lf 9597689991) (lf 1117024657037197356) (lf 9597689991) (lf 9597689991)) (node (lf 26941189333009) (lf 118756651892748) (lf 26941189333009) (lf 26941189333009)) (node (lf 9076798002144061472918) (lf 1062952873401057340) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178765)) (node (node (lf 14161207443) (lf 111063492804644) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 9003074038853966594068) (lf 8120639543) (lf 8120639543)) (lf 7315693637) (lf 3416479)) (node (node (lf 8117414157133615939732) (lf 6789032397843495747592) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614467) (lf 1062970465587003428) (lf 614467) (lf 614467)) (lf 140753663541484) (lf 1080949679992307728)) (node (node (lf 57728185999397) (lf 990866691792273416) (lf 57728185999397) (lf 57728185999397)) (node (lf 925775) (lf 1098981670956531760) (lf 925775) (lf 925775)) (lf 16980599019) (lf 136347495694360))) (node (node (node (lf 9195012228) (lf 981901273442500692) (lf 9195012228) (lf 9195012228)) (node (lf 133603213598867) (lf 765693303735009300) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057755) (lf 1098999269853921372) (lf 68725987057755) (lf 68725987057755)) (lf 3162407)) (node (node (lf 1237015) (lf 882810541734133802) (lf 1237015) (lf 1237015)) (node (lf 136351858475176) (lf 103358119936036) (lf 136351858475176) (lf 136351858475176)) (lf 8121098345) (lf 10939105304)) (node (node (lf 1564815) (lf 801715503818375176) (lf 1564815) (lf 1564815)) (node (lf 1035945575865442498) (lf 801734195516145706) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 9224480056519836713138) (lf 116553870049296)) (node (node (lf 90068884532266470469812234) (lf 891789696731217932) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 118211795902611) (lf 14496366640) (lf 118211795902611) (lf 118211795902611)) (lf 139105067245757) (lf 8855419025868775440412)))) (node (node (node (node (lf 1597573) (lf 8855364989270316662824) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 118756651433996) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 972880885953560632) (lf 119311307530437) (lf 119311307530437)) (lf 2105591)) (node (node (lf 9887652997286160605194) (lf 860278797688422412) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7852204069) (lf 7305739396888977145876) (lf 7852204069) (lf 7852204069)) (lf 778327) (lf 3293509)) (node (node (lf 14698111123) (lf 882810542673657912) (lf 14698111123) (lf 14698111123)) (node (lf 499771) (lf 909828284765110308) (lf 499771) (lf 499771)) (lf 13429788193594314407980) (lf 927843788759089210)) (node (node (lf 88859811120682653817520134) (lf 828737101985349640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 8707755008982864412714) (lf 13893197963) (lf 13893197963)) (lf 16712130791) (lf 116554675683344))) (node (node (node (lf 4630618117) (lf 954865381221548076) (lf 4630618117) (lf 4630618117)) (node (lf 96218744414351) (lf 7748479264659274694668) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002017000365523092) (lf 1098997068683182136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8658034801)) (node (node (lf 2214731789) (lf 945860935041040404) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 909808495569223700) (lf 135802102669479) (lf 135802102669479)) (lf 1892515) (lf 3244397)) (node (node (lf 88521223348365) (lf 1062958376529264710) (lf 88521223348365) (lf 88521223348365)) (node (lf 16912982202) (lf 1062957271447273508) (lf 16912982202) (lf 16912982202)) (lf 16175194287) (lf 100059182202896)) (node (node (lf 31338833174565) (lf 7231970428395444469768) (lf 31338833174565) (lf 31338833174565)) (node (lf 129757137633420) (lf 990893079265738800) (lf 129757137633420) (lf 129757137633420)) (lf 136905641107641) (lf 95660598984728))) (node (node (node (lf 11208351879) (lf 954858784957300782) (lf 11208351879) (lf 11208351879)) (node (lf 3288703017) (lf 81367081975828) (lf 3288703017) (lf 3288703017)) (node (lf 136354006221012) (lf 945863680867319876) (lf 136354006221012) (lf 136354006221012)) (lf 3490065)) (node (node (lf 7748434236364146507923) (lf 12818645028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 118758396182564) (lf 66524279136281) (lf 66524279136281)) (lf 6778560549) (lf 10938941456)) (node (node (lf 270363) (lf 972854494452875272) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 1099008059235991588) (lf 1663171) (lf 1663171)) (lf 17181843692) (lf 819747494782369808)) (node (node (lf 57727649128457) (lf 666609713886167052) (lf 57727649128457) (lf 57727649128457)) (node (lf 7583948817) (lf 990899676335603760) (lf 7583948817) (lf 7583948817)) (lf 16846315707) (lf 7822176177757792567324))) (node (node (node (lf 11275411588) (lf 1080983764853325914) (lf 11275411588) (lf 11275411588)) (node (lf 1089973376418857106) (lf 846758097833033748) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 68725718605853) (lf 3408175)) (node (node (lf 14429642899) (lf 105015306240048) (lf 14429642899) (lf 14429642899)) (node (lf 32439015923739) (lf 115454224236580) (lf 32439015923739) (lf 32439015923739)) (lf 7315742795) (lf 837759151358033948)) (node (node (lf 6509830173) (lf 891787497707962376) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 891806189405732906) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 139104933028083) (lf 136347495268368)) (node (node (lf 837765199679471754) (lf 1062926485121433612) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056162730178) (lf 1062970465587003440) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 141304224719037) (lf 9298239962830412316700)))) (node (node (node (node (lf 1597575) (lf 8855419032465845207080) (lf 1597575) (lf 1597575)) (node (lf 59926672416781) (lf 1098955282677366796) (lf 59926672416781) (lf 59926672416781)) (node (lf 134704470319301) (lf 7748515317645549535288) (lf 134704470319301) (lf 134704470319301)) (lf 2056439)) (node (node (lf 10537246853) (lf 891817738975625228) (lf 10537246853) (lf 10537246853)) (node (lf 7852236821) (lf 828743702276407316) (lf 7852236821) (lf 7852236821)) (lf 12987084341976450695200) (lf 3293521)) (node (node (lf 1286173) (lf 1098983324787834936) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 101162049536036) (lf 4094124061) (lf 4094124061)) (lf 16175177963) (lf 102265520914490)) (node (node (lf 100616656707719) (lf 945830694041813000) (lf 100616656707719) (lf 100616656707719)) (node (lf 13624713357) (lf 846774590507466800) (lf 13624713357) (lf 13624713357)) (lf 16577880247) (lf 131948912312336))) (node (node (node (lf 9463472261) (lf 1135009369000722476) (lf 9463472261) (lf 9463472261)) (node (lf 855780147877691534) (lf 8707709956493916209164) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441748167) (lf 882808888037507132) (lf 119311441748167) (lf 119311441748167)) (lf 1056865)) (node (node (lf 1204243) (lf 105014500835364) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 9002956945263654748180) (lf 135801968320663) (lf 135801968320663)) (lf 1990819) (lf 3277173)) (node (node (lf 121506840682637) (lf 129756869156972) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 108858631045156) (lf 1564855) (lf 1564855)) (lf 16040911023) (lf 136347495104528)) (node (node (lf 57727649128487) (lf 7305793433487435923464) (lf 57727649128487) (lf 57727649128487)) (node (lf 113813078204559) (lf 882808885621522480) (lf 113813078204559) (lf 113813078204559)) (lf 1121531563521802424) (lf 138546786959384))) (node (node (node (lf 13356032135) (lf 8043735281518988918842) (lf 13356032135) (lf 13356032135)) (node (lf 7583703081) (lf 891794094777729044) (lf 7583703081) (lf 7583703081)) (node (lf 51133398278219) (lf 1098997069488488516) (lf 51133398278219) (lf 51133398278219)) (lf 3490077)) (node (node (lf 5704491029) (lf 860285396503117862) (lf 5704491029) (lf 5704491029)) (node (lf 8120639513) (lf 846770192460890148) (lf 8120639513) (lf 8120639513)) (lf 134156258156740) (lf 102265520603152)) (node (node (lf 188431) (lf 666607514862911496) (lf 188431) (lf 188431)) (node (lf 15369674949) (lf 118758396264486) (lf 15369674949) (lf 15369674949)) (lf 7718199347) (lf 92365419511824)) (node (node (lf 12349415590) (lf 8707529812508821061644) (lf 12349415590) (lf 12349415590)) (node (lf 7584096273) (lf 118760543928368) (lf 7584096273) (lf 7584096273)) (lf 2072701) (lf 7822257242551085383708))) (node (node (node (lf 5033517067) (lf 1135039055815114848) (lf 5033517067) (lf 5033517067)) (node (lf 3825623061) (lf 945837291111579668) (lf 3825623061) (lf 3825623061)) (lf 68725718556701) (lf 3359035)) (node (node (lf 963870385950048390) (lf 108864469516336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399648939) (lf 129749620228132) (lf 103916399648939) (lf 103916399648939)) (lf 16846266603) (lf 92369915838504)) (node (node (lf 270353) (lf 1062924286098178056) (lf 270353) (lf 270353)) (node (lf 860231) (lf 1098971775351783466) (lf 860231) (lf 860231)) (lf 139104933028053) (lf 954858784151683088)) (node (node (lf 8633913991695749628042) (lf 6789167508031340363788) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1744981) (lf 1099008059235991600) (lf 1744981) (lf 1744981)) (lf 139104664527037) (lf 954855485616783400))))) (node (node (node (node (node (lf 286725) (lf 8043564134837543878696) (lf 286725) (lf 286725)) (node (lf 33538124898341) (lf 765688909446594572) (lf 33538124898341) (lf 33538124898341)) (node (lf 46734814781461) (lf 7231970451485188653106) (lf 46734814781461) (lf 46734814781461)) (lf 9445872513900345000124)) (node (node (lf 11476787339) (lf 882810539452432392) (lf 11476787339) (lf 11476787339)) (node (lf 3422855189) (lf 1098959680723877908) (lf 3422855189) (lf 3422855189)) (lf 139103053766813) (lf 3440961)) (node (node (lf 3959660571) (lf 134153237332016) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 118759201587236) (lf 138001260109995) (lf 138001260109995)) (lf 16846250187) (lf 119857706909740)) (node (node (lf 352291) (lf 765686706665242632) (lf 352291) (lf 352291)) (node (lf 7046995977) (lf 8117414162626811232298) (lf 7046995977) (lf 7046995977)) (lf 1117027414004498644) (lf 1080966172666970128))) (node (node (node (lf 7158066364012550996100) (lf 954858784151683116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 8117396131735627300876) (lf 1433647) (lf 1433647)) (node (lf 134704738771141) (lf 891813888269008952) (lf 134704738771141) (lf 134704738771141)) (lf 1958111)) (node (node (lf 11745222791) (lf 105013292859412) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258023) (lf 846758100785922068) (lf 65424633258023) (lf 65424633258023)) (lf 1892581) (lf 3318163)) (node (node (lf 85837127663781805736280084) (lf 909834889686761540) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107757) (lf 118759872757796) (lf 8389107757) (lf 8389107757)) (lf 16980484325) (lf 119857706958938)) (node (node (lf 6715398561535624495238) (lf 1098953083654111240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906414733) (lf 1062947375842476080) (lf 15906414733) (lf 15906414733)) (lf 66528306077753) (lf 85764859985944))) (node (node (node (lf 13221666949) (lf 1080980466318344236) (lf 13221666949) (lf 13221666949)) (node (lf 3288719405) (lf 972886380558991372) (lf 3288719405) (lf 3288719405)) (node (lf 135804116164807) (lf 990910677894529084) (lf 135804116164807) (lf 135804116164807)) (lf 3195139)) (node (node (lf 12013707411) (lf 105015977410596) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 990873288862040084) (lf 1515577) (lf 1515577)) (lf 7047258181) (lf 3187075)) (node (node (lf 121508719730829) (lf 630578717038575624) (lf 121508719730829) (lf 121508719730829)) (node (lf 1441222253529661472) (lf 129756868476964) (lf 1441222253529661472) (lf 1441222253529661472)) (lf 7584194609) (lf 954848888546885648)) (node (node (lf 26940786647049) (lf 891787499989942280) (lf 26940786647049) (lf 26940786647049)) (node (lf 1071978770998018190) (lf 990895278289027120) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8389615675) (lf 1116992771199516696))) (node (node (node (lf 2751668233) (lf 1117005965339394126) (lf 2751668233) (lf 2751668233)) (node (lf 102816619585683) (lf 747678905225494548) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029609626) (lf 1062958370959196230) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260709)) (node (node (lf 116558232961156) (lf 1062954526560845862) (lf 116558232961156) (lf 116558232961156)) (node (lf 12416630952) (lf 1062942977795899428) (lf 12416630952) (lf 12416630952)) (lf 16577781927) (lf 138549404860432)) (node (node (lf 1269911) (lf 747672307484622856) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 828753597881057318) (lf 118211393151111) (lf 118211393151111)) (lf 16577880243) (lf 100059182366736)) (node (node (lf 1400875) (lf 828739301008506892) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222074355730) (lf 990907372917112880) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 114852675792889672121417788) (lf 8855392004271011168284)))) (node (node (node (node (lf 1138821) (lf 8855274917277769089064) (lf 1138821) (lf 1138821)) (node (lf 59927477723179) (lf 846753699786522636) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045589) (lf 9002902918560800620594) (lf 64327672045589) (lf 64327672045589)) (lf 1007735)) (node (node (lf 1155085) (lf 1098983321566609416) (lf 1155085) (lf 1155085)) (node (lf 4094107669) (lf 8707664924895688933396) (lf 4094107669) (lf 4094107669)) (lf 16980353181) (lf 3178821)) (node (node (lf 12550643867) (lf 945860937054306354) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 846777889042399268) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1941613) (lf 95668451147822)) (node (node (lf 88255274378863047984037892) (lf 765686710423339016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328519691862294538) (lf 7305793452179133595690) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8121147447) (lf 1080977167783411728))) (node (node (node (lf 2483101701) (lf 1135002771930857516) (lf 2483101701) (lf 2483101701)) (node (lf 11142049619144025096206) (lf 7231970430594467725324) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 9003002018649834406084) (lf 990910677626093624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8658067577)) (node (node (lf 1140973581) (lf 860285395295158292) (lf 1140973581) (lf 1140973581)) (node (lf 101717107957911) (lf 9002893894868871446548) (lf 101717107957911) (lf 101717107957911)) (lf 1876131) (lf 3514795)) (node (node (lf 121506572230805) (lf 1098986074036666436) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570745373) (lf 891820483057057828) (lf 68723570745373) (lf 68723570745373)) (lf 16175194347) (lf 85763786211344)) (node (node (lf 8486322024707295297670) (lf 8117396129536604045320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129755929673868) (lf 909828284765110320) (lf 129755929673868) (lf 129755929673868)) (lf 136905775325369) (lf 954855485616750616))) (node (node (node (lf 10134560903) (lf 8855274920576303972398) (lf 10134560903) (lf 10134560903)) (node (lf 3288719377) (lf 1062968268711362572) (lf 3288719377) (lf 3288719377)) (node (lf 9076798001593970114710) (lf 972886384317087812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244301)) (node (node (lf 12013756563) (lf 115461539381284) (lf 12013756563) (lf 12013756563)) (node (lf 3825655849) (lf 91262686642212) (lf 3825655849) (lf 3825655849)) (lf 7315693605) (lf 3359103)) (node (node (lf 8117414157133615939724) (lf 6936606350433440595976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 680003) (lf 1098999263142838308) (lf 680003) (lf 680003)) (lf 16175186156) (lf 1134992876326060048)) (node (node (lf 57727112224777) (lf 1062924286098735112) (lf 57727112224777) (lf 57727112224777)) (node (lf 647185) (lf 891820483057057840) (lf 647185) (lf 647185)) (lf 16980599003) (lf 1117024657037197336))) (node (node (node (lf 92368171745412) (lf 9298140914424935563348) (lf 92368171745412) (lf 92368171745412)) (node (lf 837769598262853778) (lf 9002776801278559600660) (lf 837769598262853778) (lf 837769598262853778)) (lf 53332555816989) (lf 3211559)) (node (node (lf 3691192343) (lf 891817740988891178) (lf 3691192343) (lf 3691192343)) (node (lf 16644513960) (lf 107756703318052) (lf 16644513960) (lf 16644513960)) (lf 1925227) (lf 13086588952)) (node (node (lf 8191210140627507527822) (lf 828737101985251336) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 963883583311200390) (lf 828755793683021866) (lf 963883583311200390) (lf 963883583311200390)) (lf 2007157) (lf 119852807585808)) (node (node (lf 102816082649227) (lf 118756651335692) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361361107) (lf 129756868476976) (lf 133605361361107) (lf 133605361361107)) (lf 139105067180253) (lf 9298140883638609985564)))) (node (node (node (node (lf 1138823) (lf 954855486422417448) (lf 1138823) (lf 1138823)) (node (lf 59926672416805) (lf 990868890009862156) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704738771155) (lf 8117414170323392626744) (lf 134704738771155) (lf 134704738771155)) (lf 2105583)) (node (node (lf 9887652997285959254020) (lf 860280996711710732) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7852204053) (lf 7748461254658811691028) (lf 7852204053) (lf 7852204053)) (lf 1827035) (lf 3342661)) (node (node (lf 12550627467) (lf 118760075100216) (lf 12550627467) (lf 12550627467)) (node (lf 4094124077) (lf 945857082320945188) (lf 4094124077) (lf 4094124077)) (lf 13429788191944845590572) (lf 954865386523361338)) (node (node (lf 100617059377319) (lf 846751500763267080) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 1062968270724628522) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16712130775) (lf 1080980466318344208))) (node (node (node (lf 2483200005) (lf 981886979388424236) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971431) (lf 972880883000770572) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834291348) (lf 990893080071340088) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8658034785)) (node (node (lf 3288473613) (lf 118760074805268) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 9002920916466635718676) (lf 135802102669463) (lf 135802102669463)) (lf 1990891) (lf 3309933)) (node (node (lf 103914654638229) (lf 118760813355082) (lf 103914654638229) (lf 103914654638229)) (node (lf 138551150198940) (lf 1098986069003108388) (lf 138551150198940) (lf 138551150198940)) (lf 16040943823) (lf 116553869885456)) (node (node (lf 22542605918217) (lf 7305757404690416893960) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 101162049536048) (lf 1695823) (lf 1695823)) (lf 141303956054201) (lf 116553870049304))) (node (node (node (lf 13355835527) (lf 8855392014166615818286) (lf 13355835527) (lf 13355835527)) (node (lf 3288702993) (lf 801722100888141844) (lf 3288702993) (lf 3288702993)) (node (lf 16644776150) (lf 990910678431400004) (lf 16644776150) (lf 16644776150)) (lf 3424537)) (node (node (lf 1220629) (lf 129755190755364) (lf 1220629) (lf 1220629)) (node (lf 466985) (lf 91266444738596) (lf 466985) (lf 466985)) (lf 16443613413) (lf 92369915805712)) (node (node (lf 270351) (lf 630578721601978376) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 6936741474914936373286) (lf 1728707) (lf 1728707)) (lf 1990771) (lf 837761893560287248)) (node (node (lf 57728185999369) (lf 6789068428839538032652) (lf 57728185999369) (lf 57728185999369)) (node (lf 925793) (lf 107759119401008) (lf 925793) (lf 925793)) (lf 16846250203) (lf 85768349777948))) (node (node (node (lf 1138699) (lf 1135026961187078234) (lf 1138699) (lf 1138699)) (node (lf 8929061901273685835922) (lf 882786895388868628) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 68725987057749) (lf 3506479)) (node (node (lf 12282159239) (lf 105015708942384) (lf 12282159239) (lf 12282159239)) (node (lf 67623924949035) (lf 14495907876) (lf 67623924949035) (lf 67623924949035)) (lf 7315742763) (lf 981874339434151964)) (node (node (lf 2214797329) (lf 118756382900232) (lf 2214797329) (lf 2214797329)) (node (lf 581701) (lf 118758664699946) (lf 581701) (lf 581701)) (lf 136905641320661) (lf 138546786959376)) (node (node (lf 1053944579064422562) (lf 1098955282677268492) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8043744303020015894674) (lf 1098999263142838320) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 141304224653533) (lf 783718697226567720)))) (node (node (node (node (lf 1204363) (lf 1080956277062631464) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 6936804511016068513804) (lf 33538124849165) (lf 33538124849165)) (node (lf 117112149942421) (lf 972885284000137272) (lf 117112149942421) (lf 117112149942421)) (lf 2056431)) (node (node (lf 85771370446980) (lf 909832137485139980) (lf 85771370446980) (lf 85771370446980)) (node (lf 7852040213) (lf 9002839851673342902292) (lf 7852040213) (lf 7852040213)) (lf 876645) (lf 3162451)) (node (node (lf 33537050976269) (lf 882810542942093372) (lf 33537050976269) (lf 33537050976269)) (node (lf 499757) (lf 1062950674377408548) (lf 499757) (lf 499757)) (lf 16980484331) (lf 1080966176089964602)) (node (node (lf 127005875314855) (lf 118756382998536) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906611403) (lf 882803388063301680) (lf 15906611403) (lf 15906611403)) (lf 16577781975) (lf 136347495694352))) (node (node (node (lf 10000343173) (lf 113256140750892) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664260774) (lf 7305793435686459179020) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748119) (lf 9002893916859104002108) (lf 119311441748119) (lf 119311441748119)) (lf 17249050873)) (node (node (lf 5570207763) (lf 105014769303588) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 990910675210174484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8929278100447367282850) (lf 3252619)) (node (node (lf 121508719763613) (lf 134154915668084) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564847) (lf 1062958370958917668) (lf 1564847) (lf 1564847)) (lf 16040714415) (lf 756690501989793808)) (node (node (lf 31338833174537) (lf 972885280778911752) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717199) (lf 891816085010481200) (lf 131405532717199) (lf 131405532717199)) (lf 1153058410315055288) (lf 1116988373152940056))) (node (node (node (lf 1122313) (lf 954876377143345230) (lf 1122313) (lf 1122313)) (node (lf 7583703057) (lf 118757188206612) (lf 7583703057) (lf 7583703057)) (node (lf 51133398278171) (lf 990899677141106756) (lf 51133398278171) (lf 51133398278171)) (lf 3359007)) (node (node (lf 117108525670547) (lf 860288695038050342) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825541145) (lf 882798990016725028) (lf 3825541145) (lf 3825541145)) (lf 7047274535) (lf 113260637044752)) (node (node (lf 10551960966120767406094) (lf 6567707497755597504520) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 14295801989) (lf 91266444820518) (lf 14295801989) (lf 14295801989)) (lf 16577896691) (lf 1080956277062172688)) (node (node (lf 11342758024) (lf 9002677717688710758412) (lf 11342758024) (lf 11342758024)) (node (lf 1513271053890732048) (lf 108858631045168) (lf 1513271053890732048) (lf 1513271053890732048)) (lf 70926889492573) (lf 927827291588378652))) (node (node (node (lf 9597722763) (lf 860268901815189512) (lf 9597722763) (lf 9597722763)) (node (lf 7852204083) (lf 118757188304916) (lf 7852204083) (lf 7852204083)) (lf 12839366271999406669852) (lf 3391803)) (node (node (lf 84626873552489231146975240) (lf 111063492804656) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916399648923) (lf 134148203610148) (lf 103916399648923) (lf 103916399648923)) (lf 15906726091) (lf 1134999476013858856)) (node (node (lf 794657) (lf 1098953083654012936) (lf 794657) (lf 794657)) (node (lf 581641) (lf 6936777505910978658346) (lf 581641) (lf 581641)) (lf 136905641205973) (lf 95663954444304)) (node (node (lf 26941055131685) (lf 6936741460621285212172) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995625029) (lf 6936804531906789441586) (lf 51132995625029) (lf 51132995625029)) (lf 139104664395965) (lf 981877083783659560))))) (node (node (node (node (node (lf 90119) (lf 8855220874082240544808) (lf 90119) (lf 90119)) (node (lf 24741897609229) (lf 8707628891700623392780) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135158293) (lf 972880885550907442) (lf 64327135158293) (lf 64327135158293)) (lf 9445872513899808129212)) (node (node (lf 11476885643) (lf 891817738707189768) (lf 11476885643) (lf 11476885643)) (node (lf 7852154917) (lf 6789203541226405904404) (lf 7852154917) (lf 7852154917)) (lf 16980353237) (lf 3506497)) (node (node (lf 6107389979) (lf 860288695843356722) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 97863514603556) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16846250155) (lf 10939531308)) (node (node (lf 1368227) (lf 6936741458422261956616) (lf 1368227) (lf 1368227)) (node (lf 860169) (lf 846770195413827626) (lf 860169) (lf 860169)) (lf 1135041812513980628) (lf 954876376337989648))) (node (node (node (lf 1089541) (lf 95663954444332) (lf 1089541) (lf 1089541)) (node (lf 26941189349415) (lf 828739304229896204) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311307415701) (lf 972888582535069752) (lf 119311307415701) (lf 119311307415701)) (lf 1958079)) (node (node (lf 13892706439) (lf 860278798225293332) (lf 13892706439) (lf 13892706439)) (node (lf 11437512781245968695318) (lf 9002857866071852417044) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 1925349) (lf 3408225)) (node (node (lf 85837127663781805736280076) (lf 945863686705791044) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 103361072824356) (lf 8389107741) (lf 8389107741)) (lf 1135039063399416036) (lf 1135026963804553306)) (node (node (lf 8486322024707362447522) (lf 9002812823478508863496) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906611341) (lf 1098976173398310960) (lf 15906611341) (lf 15906611341)) (lf 13872528070710259515448) (lf 1080949679992307736))) (node (node (node (lf 882786900221427845) (lf 1080983764853276716) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 26941189365777) (lf 891789699013197836) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798002144061571270) (lf 118759873118268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3252619)) (node (node (lf 14161191059) (lf 107764957872164) (lf 14161191059) (lf 14161191059)) (node (lf 466999) (lf 9003001981259928535060) (lf 466999) (lf 466999)) (lf 7047258149) (lf 3219847)) (node (node (lf 6936696433977169445004) (lf 6272523563778688778248) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1441222253261226016) (lf 134154915053604) (lf 1441222253261226016) (lf 1441222253261226016)) (lf 7584161841) (lf 981870486713761808)) (node (node (lf 57727649128485) (lf 8707754990291166740488) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092016033906830) (lf 103361072824368) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8255135803) (lf 1080980466318344216))) (node (node (node (lf 79790579942186610048679940) (lf 1135020364117311566) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 133603213631667) (lf 6936723450620822208532) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810525) (lf 1062968273408983122) (lf 1810525) (lf 1810525)) (lf 3309861)) (node (node (lf 954848892909928580) (lf 1098983323579875366) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136351858475176) (lf 97859890708516) (lf 136351858475176) (lf 136351858475176)) (lf 15503777959) (lf 89620666875928)) (node (node (lf 1269903) (lf 765686706262540296) (lf 1269903) (lf 1269903)) (node (lf 127007486173319) (lf 9002857875967457067046) (lf 127007486173319) (lf 127007486173319)) (lf 16846315699) (lf 102258474057744)) (node (node (lf 32438747504683) (lf 846753699786424332) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953392339) (lf 1098993765584617520) (lf 120410953392339) (lf 120410953392339)) (lf 139105067245805) (lf 9298113862040845713436)))) (node (node (node (node (lf 1204357) (lf 7822347321140702724136) (lf 1204357) (lf 1204357)) (node (lf 59926403964941) (lf 882782497342357516) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135043605) (lf 1098997068280528946) (lf 64327135043605) (lf 64327135043605)) (lf 14093889000144529899614)) (node (node (lf 9887580933094851559428) (lf 860268902083624972) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7852236857) (lf 6936804515414115024916) (lf 7852236857) (lf 7852236857)) (lf 794719) (lf 3227973)) (node (node (lf 14698127515) (lf 118760075051058) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 882806686598234148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 110016824881924623630630956) (lf 837769597188259894)) (node (node (lf 1368103) (lf 8707628889501600137224) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 882798992432857130) (lf 14698537163) (lf 14698537163)) (lf 7986667575) (lf 1117005965339246608))) (node (node (node (lf 1409392645) (lf 1080963973643681836) (lf 1409392645) (lf 1409392645)) (node (lf 11142328842871013457934) (lf 7305757406889440149516) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8117540287063797563540) (lf 118759604682808) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8658067553)) (node (node (lf 26939175837705) (lf 860288693830090772) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802102669491) (lf 7453376399873705295892) (lf 135802102669491) (lf 135802102669491)) (lf 1925351) (lf 3162467)) (node (node (lf 103914386186381) (lf 909835989198389318) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021021) (lf 118760409694244) (lf 139100906021021) (lf 139100906021021)) (lf 16175194343) (lf 92361661284368)) (node (node (lf 1384489) (lf 828737105206640648) (lf 1384489) (lf 1384489)) (node (lf 129757137682572) (lf 945857082320945200) (lf 129757137682572) (lf 129757137682572)) (lf 141303956283609) (lf 92365419511832))) (node (node (node (lf 11208302727) (lf 8855364992568851546158) (lf 11208302727) (lf 11208302727)) (node (lf 7583703087) (lf 1062926485121990668) (lf 7583703087) (lf 7583703087)) (node (lf 136903762043093) (lf 891820485338775620) (lf 136903762043093) (lf 136903762043093)) (lf 3293453)) (node (node (lf 14161240211) (lf 14497079332) (lf 14161240211) (lf 14161240211)) (node (lf 3825655833) (lf 828753594659684388) (lf 3825655833) (lf 3825655833)) (lf 7852564549) (lf 3383707)) (node (node (lf 8117414155484147122316) (lf 7231754255613330292744) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 129749620686884) (lf 1614019) (lf 1614019)) (lf 140753663541484) (lf 92361929850896)) (node (node (lf 31339370061833) (lf 1098953083654569992) (lf 31339370061833) (lf 31339370061833)) (node (lf 7584096335) (lf 945863679390810160) (lf 7584096335) (lf 7584096335)) (lf 16980598971) (lf 756690502258327580))) (node (node (node (lf 92368171745412) (lf 1080980466318442580) (lf 92368171745412) (lf 92368171745412)) (node (lf 1089973376620322978) (lf 801722100888240148) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 68725718605909) (lf 3162411)) (node (node (lf 5838921751) (lf 118760074985514) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 108856349163556) (lf 1531963) (lf 1531963)) (lf 7449976939) (lf 138549404860440)) (node (node (lf 2214830105) (lf 846751500763168776) (lf 2214830105) (lf 2214830105)) (node (lf 1035941177349128326) (lf 846770192460939306) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8389599349) (lf 6442811408)) (node (node (lf 129205167055019) (lf 990868890009763852) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410819158163) (lf 134154915053616) (lf 120410819158163) (lf 120410819158163)) (lf 139105067180221) (lf 1080949679992864796)))) (node (node (node (node (lf 1204359) (lf 8855392010868080934952) (lf 1204359) (lf 1204359)) (node (lf 33538393350157) (lf 76972793659404) (lf 33538393350157) (lf 33538393350157)) (node (lf 119311307530389) (lf 9002857885863061717048) (lf 119311307530389) (lf 119311307530389)) (lf 2105567)) (node (node (lf 9887652997286160605188) (lf 105012756086796) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4093943829) (lf 972878684514353172) (lf 4093943829) (lf 4093943829)) (lf 1827031) (lf 3162443)) (node (node (lf 14698111115) (lf 122610043519032) (lf 14698111115) (lf 14698111115)) (node (lf 8389107771) (lf 118759604289572) (lf 8389107771) (lf 8389107771)) (lf 13429788193594314358828) (lf 963872585778118714)) (node (node (lf 96218610196615) (lf 882780298319101960) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832722117) (lf 1062942977796407338) (lf 14832722117) (lf 14832722117)) (lf 16712130743) (lf 119853210615824))) (node (node (node (lf 4630683653) (lf 102261024309292) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971407) (lf 8117414146134136815628) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 9003002001051137835064) (lf 1761367) (lf 1761367)) (lf 1056889)) (node (node (lf 3288473609) (lf 105013293416468) (lf 3288473609) (lf 3288473609)) (node (lf 100617327796375) (lf 972892978165727252) (lf 100617327796375) (lf 100617327796375)) (lf 1925283) (lf 3342701)) (node (node (lf 121506840682645) (lf 990907379560972370) (lf 121506840682645) (lf 121506840682645)) (node (lf 16912982172) (lf 909835981346619428) (lf 16912982172) (lf 16912982172)) (lf 16040943791) (lf 6442647568)) (node (node (lf 57727112241189) (lf 846751503716155400) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214727) (lf 1062950674377408560) (lf 5302214727) (lf 5302214727)) (lf 1153058410315284696) (lf 6442811416))) (node (node (node (lf 11208417415) (lf 1116992771199860790) (lf 11208417415) (lf 11208417415)) (node (lf 7583703085) (lf 828743699055018004) (lf 7583703085) (lf 7583703085)) (node (lf 16644776148) (lf 118760409989188) (lf 16644776148) (lf 16644776148)) (lf 3490073)) (node (node (lf 1946361877) (lf 134153237332004) (lf 1946361877) (lf 1946361877)) (node (lf 466969) (lf 93461709930532) (lf 466969) (lf 466969)) (lf 15906676933) (lf 10939105296)) (node (node (lf 221207) (lf 8707493781512778776584) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 828753594659766310) (lf 1613893) (lf 1613893)) (lf 7852679251) (lf 927833887449874448)) (node (node (lf 101716168335497) (lf 6936642381429482881036) (lf 101716168335497) (lf 101716168335497)) (node (lf 794641) (lf 1062957271447273520) (lf 794641) (lf 794641)) (lf 16846250171) (lf 1134992876326191132))) (node (node (node (lf 2885787659) (lf 9298239996915272777818) (lf 2885787659) (lf 2885787659)) (node (lf 4094107699) (lf 891794094777827348) (lf 4094107699) (lf 4094107699)) (lf 53332555767837) (lf 3359031)) (node (node (lf 14429642887) (lf 103360468844592) (lf 14429642887) (lf 14429642887)) (node (lf 11585104750433446281242) (lf 120952453464100) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 7181262891) (lf 89620667432988)) (node (node (lf 270361) (lf 990866690986508296) (lf 270361) (lf 270361)) (node (lf 7047012421) (lf 93465468076074) (lf 7047012421) (lf 7047012421)) (lf 139104664576213) (lf 837765192095219728)) (node (node (lf 1053937981793255562) (lf 747674507178983436) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929188018558074372242) (lf 129749620686896) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141304224653501) (lf 819747494782402600)))) (node (node (node (node (lf 1335435) (lf 819750793317302316) (lf 1335435) (lf 1335435)) (node (lf 59927477723173) (lf 7231952416195958210572) (lf 59927477723173) (lf 59927477723173)) (node (lf 134704470319253) (lf 882806689014251576) (lf 134704470319253) (lf 134704470319253)) (lf 2056383)) (node (node (lf 3154255887) (lf 118760074739724) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 7231970434992514236436) (lf 1499191) (lf 1499191)) (lf 876647) (lf 3227987)) (node (node (lf 51129237020685) (lf 118760075132988) (lf 51129237020685) (lf 51129237020685)) (node (lf 499741) (lf 1098979471933243428) (lf 499741) (lf 499741)) (lf 139104396091621) (lf 1135009371618508858)) (node (node (lf 127004935774343) (lf 990866690986606600) (lf 127004935774343) (lf 127004935774343)) (node (lf 15906463885) (lf 118759201587248) (lf 15906463885) (lf 15906463885)) (lf 16577781943) (lf 138546787385360))) (node (node (node (lf 13221568645) (lf 1080977167783411756) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260750) (lf 972885281047347212) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415303) (lf 972886383780216892) (lf 135804250415303) (lf 135804250415303)) (lf 17249050865)) (node (node (lf 5570453523) (lf 12818186276) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 118757188763668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1876069) (lf 3424633)) (node (node (lf 103914386137229) (lf 1098999268176199772) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441184869865881632) (lf 111057654333476) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 8855513644349823500462) (lf 85764859985936)) (node (node (lf 57728185999399) (lf 882780300735184904) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998051014) (lf 909830483788398640) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1153058410180837560) (lf 954863182198259736))) (node (node (node (lf 22541666230281) (lf 8855392031758801862734) (lf 22541666230281) (lf 22541666230281)) (node (lf 1466419) (lf 81370840072212) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 1062957271447568452) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490079)) (node (node (lf 117108525670533) (lf 860290894061338662) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639529) (lf 891806189405683748) (lf 8120639529) (lf 8120639529)) (lf 16040911047) (lf 119857706909712)) (node (node (lf 1319067) (lf 6789068426640514777096) (lf 1319067) (lf 1319067)) (node (lf 1026937276495052932) (lf 6936777503711955402790) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16846332147) (lf 1116985074618007568)) (node (node (lf 101166412513416) (lf 765688905285795852) (lf 101166412513416) (lf 101166412513416)) (node (lf 1728595) (lf 1062958370958917680) (lf 1728595) (lf 1728595)) (lf 68727329366109) (lf 8855364982673246896156))) (node (node (node (lf 10403029131) (lf 105012487553032) (lf 10403029131) (lf 10403029131)) (node (lf 4094058533) (lf 990873288056373268) (lf 4094058533) (lf 4094058533)) (lf 14832853205) (lf 3350935)) (node (node (lf 10330428900450345598996) (lf 14497079344) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001394393267) (lf 828760191729549348) (lf 138001394393267) (lf 138001394393267)) (lf 15906726059) (lf 100066497314860)) (node (node (lf 1319068) (lf 747672308155727880) (lf 1319068) (lf 1319068)) (node (lf 7047012361) (lf 6936804527508742930474) (lf 7047012361) (lf 7047012361)) (lf 139104664461525) (lf 1080959575597105168)) (node (node (lf 33538393350187) (lf 7231889365801174908940) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327672045651) (lf 972878686527619122) (lf 64327672045651) (lf 64327672045651)) (lf 139104127525053) (lf 92365419544616))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9150404808059149271080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964965) (lf 801717702841729036) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045637) (lf 9002857882564526833714) (lf 64327672045637) (lf 64327672045637)) (lf 9335178535360133824700)) (node (node (lf 13624500363) (lf 909832137216704520) (lf 13624500363) (lf 13624500363)) (node (lf 7852154901) (lf 972875385979420692) (lf 7852154901) (lf 7852154901)) (lf 14832803997) (lf 3522881)) (node (node (lf 10537361555) (lf 882810542271004722) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 1062947375842476068) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15772246187) (lf 131952334995500)) (node (node (lf 1400995) (lf 7231889363602151653384) (lf 1400995) (lf 1400995)) (node (lf 12175256455500754599946) (lf 8707709972986590625834) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1135043461982748884) (lf 981897974504865808))) (node (node (node (lf 872488965) (lf 1080959575597105196) (lf 872488965) (lf 872488965)) (node (lf 25841409253391) (lf 8707691942095406694412) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704738771093) (lf 9002920936257845018680) (lf 134704738771093) (lf 134704738771093)) (lf 1827007)) (node (node (lf 13892968591) (lf 860280997248581652) (lf 13892968591) (lf 13892968591)) (node (lf 11437512781245968597014) (lf 972885281584218132) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 1990885) (lf 3440993)) (node (node (lf 86322065875085) (lf 107764958167108) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094009373) (lf 1062952873400696868) (lf 4094009373) (lf 4094009373)) (lf 1957999) (lf 131952334995552)) (node (node (lf 8486285992611741450374) (lf 7231952413996934955016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129757137682628) (lf 846777889042399280) (lf 129757137682628) (lf 129757137682628)) (lf 136905775554777) (lf 92361929850904))) (node (node (node (lf 2617319431) (lf 131948912312364) (lf 2617319431) (lf 2617319431)) (node (lf 3288719401) (lf 990910674673303564) (lf 3288719401) (lf 3288719401)) (node (lf 9076798002144061571222) (lf 1098997068951617596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293449)) (node (node (lf 12013723795) (lf 108864469516324) (lf 12013723795) (lf 12013723795)) (node (lf 3825655833) (lf 1098959680724336660) (lf 3825655833) (lf 3825655833)) (lf 7852630117) (lf 3391869)) (node (node (lf 8117288054694580748428) (lf 630578717843881992) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 120953259130916) (lf 565315) (lf 565315)) (lf 140753663541484) (lf 85768349646864)) (node (node (lf 31338833158153) (lf 118756383457288) (lf 31338833158153) (lf 31338833158153)) (node (lf 794703) (lf 1062952873400696880) (lf 794703) (lf 794703)) (lf 16980599027) (lf 1117009263874179096))) (node (node (node (lf 92368171745412) (lf 9298239990318203011150) (lf 92368171745412) (lf 92368171745412)) (node (lf 133602945163411) (lf 9002758786880050085908) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555817045) (lf 990907373722501202) (lf 53332555817045) (lf 53332555817045)) (lf 3326245)) (node (node (lf 116558702747780) (lf 105014769352746) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644513974) (lf 101158828245028) (lf 16644513974) (lf 16644513974)) (lf 1108016365720617126) (lf 92369915805720)) (node (node (lf 1237135) (lf 74770012209160) (lf 1237135) (lf 1237135)) (node (lf 127008023044231) (lf 118758396723238) (lf 127008023044231) (lf 127008023044231)) (lf 16309182643) (lf 113254932512784)) (node (node (lf 90068884478223274941366282) (lf 882782497342259212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605092925651) (lf 120960775323696) (lf 133605092925651) (lf 133605092925651)) (lf 139105067245789) (lf 981870487116922908)))) (node (node (node (node (lf 1335429) (lf 927833888658145320) (lf 1335429) (lf 1335429)) (node (lf 33538393350181) (lf 891789696731316236) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510599237843) (lf 1098976173398753330) (lf 121510599237843) (lf 121510599237843)) (lf 2105595)) (node (node (lf 9887652990688889487364) (lf 105012755988492) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3825508373) (lf 7231952420594004721684) (lf 3825508373) (lf 3825508373)) (lf 778331) (lf 3260741)) (node (node (lf 12550627475) (lf 105015306682418) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 891813885987192868) (lf 1548349) (lf 1548349)) (lf 13429734148749317144620) (lf 1135007172595253302)) (node (node (lf 30239724216359) (lf 801715503818473480) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772278987) (lf 891806191687614506) (lf 15772278987) (lf 15772278987)) (lf 16712130803) (lf 1135020364117164048))) (node (node (node (lf 2483134469) (lf 1116992771199516716) (lf 2483134469) (lf 2483134469)) (node (lf 11142328842871013425166) (lf 7453331359479384997900) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 9003002018649834406036) (lf 1062968271664152632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1056893)) (node (node (lf 1140957193) (lf 882810540257738772) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 9002902902068126203924) (lf 101717107859607) (lf 101717107859607)) (lf 1990887) (lf 3178861)) (node (node (lf 121508719730843) (lf 108864469794886) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685099164) (lf 107759119400996) (lf 12685099164) (lf 12685099164)) (lf 16175194319) (lf 2952986640)) (node (node (lf 26940786663461) (lf 9002839845076273135624) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970471896088716) (lf 118759604289584) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 141303956283577) (lf 1116985074618007576))) (node (node (node (lf 13355786375) (lf 8043735274921919152174) (lf 13355786375) (lf 13355786375)) (node (lf 62125695688721) (lf 9003074034455920082956) (lf 62125695688721) (lf 62125695688721)) (node (lf 14564376788) (lf 8707755023276515573828) (lf 14564376788) (lf 14564376788)) (lf 3326221)) (node (node (lf 14161436819) (lf 120959097602084) (lf 14161436819) (lf 14161436819)) (node (lf 8120639543) (lf 846767993437601828) (lf 8120639543) (lf 8120639543)) (lf 7852564517) (lf 3506559)) (node (node (lf 8117414157133615890572) (lf 7305541231908302716936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630403) (lf 134148204068900) (lf 1630403) (lf 1630403)) (lf 17181843694) (lf 783718697226534928)) (node (node (lf 57728186064937) (lf 666609713080860684) (lf 57728186064937) (lf 57728186064937)) (node (lf 6510206993) (lf 118760409694256) (lf 6510206993) (lf 6510206993)) (lf 16846315739) (lf 6862945485923151052828))) (node (node (node (lf 11275411590) (lf 1135023662652194900) (lf 11275411590) (lf 11275411590)) (node (lf 1089971177395601554) (lf 828743699055116308) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 51133398294557) (lf 3359023)) (node (node (lf 12282159251) (lf 1062954526829281322) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 111055640854564) (lf 33539064487979) (lf 33539064487979)) (lf 8255283307) (lf 89620667007004)) (node (node (lf 270365) (lf 882780298319003656) (lf 270365) (lf 270365)) (node (lf 1035945575395639430) (lf 882798990016774186) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 112434676557187077582389332) (lf 131948911886352)) (node (node (lf 129204361715851) (lf 76972793561100) (lf 129204361715851) (lf 129204361715851)) (node (lf 133604958691475) (lf 120953259130928) (lf 133604958691475) (lf 133604958691475)) (lf 141304224719085) (lf 1134992876326617116)))) (node (node (node (node (lf 1335431) (lf 9150539916047970631720) (lf 1335431) (lf 1335431)) (node (lf 59927477755949) (lf 1062926485121531916) (lf 59927477755949) (lf 59927477755949)) (node (lf 121510330785941) (lf 7305793459875714990136) (lf 121510330785941) (lf 121510330785941)) (lf 2105535)) (node (node (lf 10537246859) (lf 882810539720867852) (lf 10537246859) (lf 10537246859)) (node (lf 7852236837) (lf 8117396136133673811988) (lf 7852236837) (lf 7852236837)) (lf 1827023) (lf 3244363)) (node (node (lf 14698373275) (lf 105015709335608) (lf 14698373275) (lf 14698373275)) (node (lf 4094124077) (lf 990893079265738788) (lf 4094124077) (lf 4094124077)) (lf 139104396091627) (lf 981886984287633466)) (node (node (lf 127005338443943) (lf 891787497708060680) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906463941) (lf 828760191729549360) (lf 15906463941) (lf 15906463941)) (lf 16577880279) (lf 1135026961187029008))) (node (node (node (lf 4630814725) (lf 1080966172666970156) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 846753702739410956) (lf 131403384938639) (lf 131403384938639)) (node (lf 12617996332616565440534) (lf 972885284268572732) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 1056881)) (node (node (lf 82208726765350394861289480) (lf 1098983322371915796) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135801968418983) (lf 945837292588253204) (lf 135801968418983) (lf 135801968418983)) (lf 1990851) (lf 3285391)) (node (node (lf 103914654638221) (lf 1098993770618060882) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564859) (lf 118760543928356) (lf 1564859) (lf 1564859)) (lf 16040911055) (lf 131948911722512)) (node (node (lf 26940786663433) (lf 8707709954294892953608) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405532717255) (lf 1098979471933243440) (lf 131405532717255) (lf 131405532717255)) (lf 1153058410315284664) (lf 136347495268376))) (node (node (node (lf 13355901063) (lf 9150666024534118629430) (lf 13355901063) (lf 13355901063)) (node (lf 3288670225) (lf 846758097832935444) (lf 3288670225) (lf 3288670225)) (node (lf 1794139) (lf 1062968272469459012) (lf 1794139) (lf 1794139)) (lf 3391773)) (node (node (lf 5704458261) (lf 860280998456541222) (lf 5704458261) (lf 5704458261)) (node (lf 991289) (lf 828755793682972708) (lf 991289) (lf 991289)) (lf 16443547845) (lf 95668450738192)) (node (node (lf 221199) (lf 666607514057605128) (lf 221199) (lf 221199)) (node (lf 11953940565910645915652) (lf 846767993437683750) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7852679219) (lf 954855485616750608)) (node (node (lf 101166412513416) (lf 972858892767887372) (lf 101166412513416) (lf 101166412513416)) (node (lf 925713) (lf 1098986069003108400) (lf 925713) (lf 925713)) (lf 16846119099) (lf 8855220867485170778140))) (node (node (node (lf 5033271307) (lf 1117024657037197408) (lf 5033271307) (lf 5033271307)) (node (lf 3825623077) (lf 909808493555744788) (lf 3825623077) (lf 3825623077)) (lf 68725987057693) (lf 3424567)) (node (node (lf 14429905047) (lf 107764957872176) (lf 14429905047) (lf 14429905047)) (node (lf 11585104750433446215706) (lf 6979715108) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 16040960235) (lf 1134996726765027356)) (node (node (lf 6509830169) (lf 74773770305544) (lf 6509830169) (lf 6509830169)) (node (lf 4765294601) (lf 1062942977795948586) (lf 4765294601) (lf 4765294601)) (lf 139104933028069) (lf 927837185984806928)) (node (node (lf 1053944578863022218) (lf 765688905688498188) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206032956583854226) (lf 134148204068912) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 139104664527069) (lf 837761893560320040)))) (node (node (node (node (lf 1597579) (lf 837765192095219756) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 7305739392490930634764) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007239381) (lf 9002893914660080746552) (lf 134705007239381) (lf 134705007239381)) (lf 2023663)) (node (node (lf 11745222795) (lf 105012756545548) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 7305757411287486660628) (lf 31339772796967) (lf 31339772796967)) (lf 942187) (lf 3424599)) (node (node (lf 51131384569877) (lf 1098983325056270396) (lf 51131384569877) (lf 51131384569877)) (node (lf 1024061) (lf 882808885621522468) (lf 1024061) (lf 1024061)) (lf 16175177957) (lf 113260637192270)) (node (node (lf 100617059360903) (lf 74773770403848) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611397) (lf 990889780730806320) (lf 15906611397) (lf 15906611397)) (lf 16577650871) (lf 1117024657037197328))) (node (node (node (lf 10000375941) (lf 981901273039798316) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664227982) (lf 882782499758440460) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441649815) (lf 891816087292264508) (lf 119311441649815) (lf 119311441649815)) (lf 17249018097)) (node (node (lf 10134659219) (lf 105015306240036) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1062968269248233492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7315726437) (lf 3449251)) (node (node (lf 121506572181645) (lf 134153237332072) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441222253529727024) (lf 1098993765584617508) (lf 1441222253529727024) (lf 1441222253529727024)) (lf 7584194665) (lf 783712100156669968)) (node (node (lf 57727112241161) (lf 8707745983091911983112) (lf 57727112241161) (lf 57727112241161)) (node (lf 999912930287337614) (lf 945859281344233520) (lf 999912930287337614) (lf 999912930287337614)) (lf 2056315) (lf 100062001020952))) (node (node (node (lf 1677860873) (lf 981897974907617358) (lf 1677860873) (lf 1677860873)) (node (lf 3959873587) (lf 1062930883167944724) (lf 3959873587) (lf 3959873587)) (node (lf 8191345281055680184474) (lf 1098986069003403332) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3178789)) (node (node (lf 85771907383428) (lf 909832139229970470) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639513) (lf 118758664650788) (lf 8120639513) (lf 8120639513)) (lf 16040911015) (lf 10939531280)) (node (node (lf 1319063) (lf 6936642379230459625480) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 6936804525309719674918) (lf 1630279) (lf 1630279)) (lf 16443662547) (lf 1134999473395925008)) (node (node (lf 101166412513416) (lf 76969035464716) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438002440724053245970) (lf 1098987168514752560) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 114852675792889672658419772) (lf 8043735265026314502172))) (node (node (node (lf 11476770955) (lf 860280996443275272) (lf 11476770955) (lf 11476770955)) (node (lf 4094058517) (lf 81370840170516) (lf 4094058517) (lf 4094058517)) (lf 16980353243) (lf 3375425)) (node (node (lf 10330428900450345598984) (lf 120959097602096) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916399583387) (lf 846774590507466788) (lf 103916399583387) (lf 103916399583387)) (lf 16040943819) (lf 102265520603180)) (node (node (lf 303139) (lf 6789149491433807593480) (lf 303139) (lf 303139)) (node (lf 860229) (lf 972878685990748202) (lf 860229) (lf 860229)) (lf 1135043461982863588) (lf 1080963973643681808)) (node (node (lf 26941055131661) (lf 7305676342096147333132) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995624981) (lf 828760194950823986) (lf 51132995624981) (lf 51132995624981)) (lf 9445872513900345131228) (lf 1080956277062205480))))))
set_option maxRecDepth 524288 in
private def p19651 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32fa1aec34d06b932ce0c28cb2996b061c65a4cad866e32b217ac63905e9326e0c48c9a81cf0cec0734c858906321211dc33b0475090619d8240878b125c1e241f1830e07c20fac18703e907ce0c381f288bb124c22e439386a20e4a1dfc497077d0ef624b83bc8787125c1e142bb86720aea15fc339057d0b0619c82c087e30d4c1f8430d866e0c32183c337060d0c1619b8304835306140d441a5830a06920d5c185035507de0c381f684d70624135426f831209ba1f9c35307e5068e0c281a286df0d3c1b7444b892a112a224c4950891111e24a8446857b0ce415e4273831209ca136c18904d909c60c4827083f3061c0fc4371869e0dc21b6c34f06d90da61a7836886d70d3c1b543f786a60fda222c49508893346297858688c3124c230445f8926117a231c49308c5331e1a78cc69943061c6504c99892a32620aec18902b9328e19c8ca28ca71afc32940e5818a0392667c4af0afd333602180de8cef1afc33b4ccb80a205aa664c5170a3a12ea11bc629046e05aa663c05909ca0dc2662c0a3013e008a661c48d0c721262660ca7d1786046c50943f586a60fd265bc17b196d32fe2e6830686bb00f41ae4cbd8a5a14ac25d46bd8d7e1af265dc03b00cd32e630886190bfd0fd62b380cf07e932de2468639093212f41a14cb586a2141c25d4309866e0c22659c04d035132c627184df0c5132be10b822113bd32b62e6830899570d4c1fa46478d46191a185c337061532a619b85cd0615052e085814a9943141c04381f6993f18ac2b685e0847f0cec11f4c83847630c629c8535097530be6178c5506fa312a617c38306ee31824a4c949132202bc5044949816602d44a44c2b8c32183c2dd4c2580622dfa60dc3370aba15841834bfd8b02157c2164b7f89920d5a348c6a30d212d8626985f90afd19062728640952b18b40bd8323068524563178340922719b431d86288d63008c077826705791aa624a80f10046041c0b5466f8d9a19ba32bc6c90cad19b62e485c70975191627f853c834f06140d34641830a320a286c5cb090618121e0c497014e0f0225ec6850d561aa217ac17b068907a62e2810505e905fe2bc860282bb159c067826e829f156c25d85910b0505360a6815d029d02b6298854c803b30b400e89a9162a072c32081e9184a12f40bf84d5185e13c45b0818b0cc2191435880ad193e1432056c01d13522c540e58641097a05fc26a8c2f16c2062c33086450c9607a46128915186217746158a9500ee02b404745bd807e04f406f417f803a05fc4d445b98b7a18442dc464180562c52254c63d0bfd07a600e89a9122a30c425e81e91836135458a8c2f03960e541cc8c2b1442177410f853f0316126c176cca70cc107a600e8383135105fe1c18c1a803f1774289401d803a30bc26a86c4803b2c5428584a9122a136400e84f1003d0076285891509b212a46508c31184a0204510802f003a19b4320865f12260a145fe401d895230940438b7f09e6142c48a84d9194205fc03981e905da0072608c5410a1d2a561d08a2089532c5448a8c31095200ec14d8a9489532c546088915186212ac254802305360a1454a80c317f91a363468ca78d761ac2652c13701353046027837918412d861098bae922b135c1bf8c1a8d8b1b1460d4913985a12f425584a9094e128c48989150536062c54a81ad039606d414b8043018626a45b0827104de304402682b5034e0bec011809f02d604cc06f4ca38b3e03dc15e46c586fe30b2056c0ad175d0076253801d0036135c6188b15050a09c45fe401f89aa30bc58a8ca1185a12f42518073069214fc00f850f0d8a0e22650c207043e2dfc03f8a20803f007c00983b3076a0db46104c9f8a822eba64ec013001601a234ac6950d86197a64dc5650bae09c264cc59f01ee111a4aac42701c11456297854c81cf14c411f40e181ce003407045118a22084c10889548a23250c10c897880e301fc04d406f80e20024037449b8a2a126c28845518182037a2a5c54b0c26154264bc4f10a25030606080bf02d50f0629d83c0847b0cec11e4609892e14ec1e246078c0e183c3044c7b831231ea64ac4970781324e361869499231b0c33640038006000427981e6991f026c00d80de991b1a5c35d869c8d8b1a5436186ae8cd71b143354239867608e2645c425191119a6361866899130d341ae4c87818a105407240f181e203d401140ef81e603bc0114c858b9604342304c8380b206a22c3c493071a0f022c0c587094e1602403c2d7058a0b4c40347c385ae0b1416a87c2990328144fb821f16ed2816109821103f6281263fc9df15f2083456a4c7d96862bcc10c89ea96a32d4457d821913e520d610f8213143120ce18d8311106620d4233883098f7030c2b0826e98f3057c0b1814a98ef05840b2814a98e30dd41c189c0980f0aa4173418b82fe062a600c185095e09940d54b09961231c463b8b2904ee301a584cc01051a09d41448b0898e731cc146828915f531de13d829115fd31d65748285173131c66388c0198020a0414b8afc98032c7413e8c008eeb093412d877498e72b9c14b8bb698e32c2c5fd8285182931be63785430a7e2f12637cbc70a8a3122636c05100aa05aa4a0c03f01c9009e6368941004e00ac4e7494198da255c017894098db00a401680331285082e1058217043a2b52635c17b0681) (ReplayFast.packedGroup 6 0x22446c08379118d22ae0268d2c910f05a431283c3110a2204443854501660ed43c5487b912235f443d88f71202239c1d18205112921ee4488d7d042207ec6d08893074623ba019cd91006622b4141890480670a3c4554029806600a443d4da38abe32aa6d0c1fb1afa23a2455c2771b2222aa6cfc4fd03f136766c8890e9afb0cdc19c833b03e635f40f84d9b84961fca6ccc4b30afd365e004801501c536560ea8d609b270a144834d91866e0ce419d8d8f84da09ac25780150355363619b83391256236c4834d8b80fe07e26c4c075011d142630e83370c4a0ce419d8d89095a14240d5801303e1362619b833b0426081c0f988e69b0f0cdc19d8d858a0e021c0fc4d8389ea0e22014c02b0052228a398c2cf0e61227e31286170a9e05a41e1889f1132226c44a83b50a8a1e2a6c0c339067635fe2728059035535f625680130355358e03b8d629af710e46bac04f06dd35b603b80929acf1a441ab4d638cca19340494c11866e0ce4472c0cf0ace09ca471c64b011d238619b833b094122e619b833b19e5224644888b891bf04f419748dd897e304246dc56104d9236667f809291af01d404948a58036038a448cd63035a35b446c828304fa0a1445288dd11ca238c46d88e1098a237c09e8891005e062c46b864b8c96198246fc3371ace038246bc3370676046409e8891012601cc03a807711ae237c28381f891b735b446c82771aea236a471cd6d11b20a14472827d11ba0a0c4528337065e0cc409e85f911c535e60218d0a9aef0ce42d882e69aeb0ce417344a180fe07c2130c261094135ce2ac80bd07bd107601d841d1ae303140714d6f89ae108c1ae4cf18076109c6784d0b89ae342a6b6c337067209b46958561114a0a6c47248e391c6087c4484d6b808632226b4c5f90661359619c82e29ac722e46b188d9067209dc6b24d678af20cca6b2c2e311b5358e19b833904da34ac2b088a511ca0a6c45c4d6186720cec02681a28b87170c32146758cea19fa6afc187030a08ea6aec63f0a91158e2b285628bc7170c2f14d5b8aea15f46184d598a1615326abc61f0a9132966528344865716741604103865607940814d5597b60ddc5e94d53838e2bda6a8cd511aa62c640e18bb29aa707440e58ae69aa326444d681c512d521be238846f10dd0a9e16880eb0b160a9a63ecc7d043e086457b4c7d942a084c4f74b1b9636282410989e29637087c10c8ae6944f289c1088b1a949b2d345fa82111499275e08f812113ad292e63e8a4b043e084c5084a4b97d6084452540cd81ee112a064c0cd019205aa5a4c2191691353e0ba831f0c5e0b541a04d4d866e042c0b5443782160c2a1eec60f0a9d0d7e0b2835f077210dc1ee845e9a9714ec05383c29a7f34fc6a5879b07a61e7a6a5c3d707aa21da6a4c2051179335e08480a119ad351e5748a0b040a2db2641c1330181171617b8d45068504160f283130b8a041464182f71a8b19ec3404d4380fe350627e81f49a7f14842a54d03865a340a431c17b19051e363c6879b0796218a3c6c3d5078e1e3269ec48b0c0934ee0858cac9a7315842c14d378072026a69ac4d30afd34ce02381909a4714ec69140ff80be03fa698c50503ed34be14289a29a5b00ec0344107820e036c0a34d2b818609aa694c0f70891349e662823e9a4b0d4c1a8845e9a47029c11f4d21878232843494d1f807601a468ec01501bd1636076858d0c19346e23181651929346630886131a25345e01f809a9a2b05942314d11832608ec11c861f1a21344e0c9823f1a23059c15f4d0f89ca01641b746c787ca0dba349c0a70d8d193e32786929a1b00ec35d80229a1710a46444d098186038a32cc4a50966160a092c343024a19643424d07890e1602682c1070212008a681c10b1951340608380db029133fe32786b499fb07945b64cfb8b2e18a22b1c5630c5133e6027806899ef17541854cf5864a18bc1a141038206170c17b4cf389fa07ca678c4d7191133be3178ced8686178c675c69b0d0133a60c982bf02ce039a5bfc63d16fd339e668838d014a028422f83ed0045336e0868cda99cb026406e814699c708e411f853503ed1b361a086cd01fd33862e8810f04d20c3266fc10d08c5337628583b099b70e342314cd985da144a66bc391011133561c68cd3822e175c2314caf8c6e0d0a652c6510d09320e31c834296ff148428a46cf88462bca366c6550d091b2e01c86bb00d51b26298823c8d8f14ec11e46c3837e2bda35fc42101c11aee024804b02d518360ad860c8d73004c03346b795d6133457d46b18a6208ea356c0cf0ace09c211bc33b046d1aae19c86b08d470cec641401f898e007a344c21d195d1a1e1a38b7e83cf00e4652417f8c7605fa0c1c18303cd06460c0819087130d241c44357868e0d5a1efc34b07bd0f8e1a583e28cfb1a24343415b8d56056a32cc6ab0cb1194635586508cab1aac32a46678cfa199a327c67d0c9d1a6635186988c9b1a8c326469f8d7e1a7a34dc6c90d8d19ee364867a8c871b3432144998d9a126233cc6cd0cf119d636686748d2f1adc35c465d8d761a5a325c6bb0c95128636184a08cb71b0c34d460d8d9e1832321c6cb0c19128635684a082b719740ad44998cb6056a003c643000d10de2488436870f0d241c3438b86920e2a1f0c34b07c112362468498998705ec6614cbf866e)) (q (ReplayFast.packedGroup 6 0xb144174d29825a026a67ac03f19e9321e15781a88ceb16c41754341969a321c4bc42a7854e19d41a04cc385fe021467147f380fe08e212cc24d04b21fca627c37d0706313a25eccc3097a18e2685c25b0ee133d609e8c8e99e3006c04d4095849a096c3b040918b621152000c09500020242676c25b04b21d32675c10b06113396119853c90730c7c188883899b70b543db4cb3809e0db2643c37d16752c9e5938217042a27c2593c9e504322c9a642cb31070625e2465c08503e91aae11981f287bb186c1ee44b7896e1aaa263c4c71195293663e8a4c85db00bc176484d87fe2132437c46b10dd08362438ce4830708340c1492f81e624ba635c16f19e930962408cda868f0d1c61246398c7231aa249c4931909313610781fb1709092612482450df1304612182470df12a260c48187150f0cc452dc33502160c320e7cd510382073c4bb418380ea13cc0c149c38076038a4dec59f1a510a962c582a4937301fc03d823c90bf043423047878f0e0f541e5885e8f0f1e541e3878692d300f40344861851e0a4c4bd479980ae0daa3c5c16302be051a3c4c78b0f120f2c1eb88608f131e2c3c483c90f311e2e1ea83d3078e1e2a4adc4dd06d924c6029816a925f066415f492d839a074c6a9491992322a1c13e8a5a92330a5413f8b0292232464496891106f226f2496c92d12330e0448c492d922226e2490c921181e0a6c5444921850a0a0c5634919870a0dec626491186fe0dcc4e14881804a06cc0d788809213158c1384905830a0d3c272866c920314cc25d48fb80fe07da47cc6130c3617fa475c63b0b690b3e16782cd0f91213605d884c91bf04f403f8d16910f013403447e18ac215fa3efc7df0fc1217642e886d079e1e4a019c459110e00ca46ac5790669234e0ea8cb2919f01fc0fa4875828203823f8c8750fe1219e43c83c710cd232e2ee856e90eb21d423588789193030c06f464f86ae193c04948c7898a062a461c4fd03ed230602188bf89aa322245dc4fd0a4902f622c80bc916f1584458c0c304e122b610688d70c9e1a1a453c4d7084635aa451c41106b92286009809a913f0be41984509806e142244dc0431133109407148938a421522448c637067d185631186150a9d178667585e080db0134036488f85520b8a3f2c04f06d51f7e3f284690fbd0c2e2eb81170615170631785c119d922360c281d8911718fc2dd488991120a1414389569113256c14d8968910f127c1f0488585f20aa4135487b8c7e355c2da485983a22bea047c077011d213e22a866b0c7e18a2335c4550b26113a003c66b000d03362cf80cc8d8306bc0c546b3806e13441ab46278c6a0d0431385a48ab30cdc6b4412582de049205ec0bd0ab20f82289c4f30a2519f631a85a5068a189e33e86c0866713d43138333118222fc461828110b10cce27a88bf118a189c460888f066e0ccc46f88a28667223c199884f0d660a1c46a46b38d660cdc4708331117617642fc88d3099213cc28982011179213e01a83370d220a1c46a83310bf21a1c469433390f6232c1fc8337109e233c0a183330bf6235420688a3018a250243dc40110b323346bb88d4909f102445188cd007e04f4643484d88b20f82313c8bf111e189c451833704ea237c461462784f222fa27ac4f5111e304419b8339067609ac695826d003612cc2b081f91176213419888cb118a228c201861d066e189c30b833b065e050c64288cf086217fc1ce88c908b2216442781e5107d213646a88a30532230a27ac25d09ea13442678d8c89eb213443f84f510f6221427a887f109a21ec14d888c90f721ec14d8883127d21ee19b833904da30444588883116e100445484b310f6229c01b8025035e07ec284488591062282284c5090315220e19b833911b521fe19b83391a5521ee19b833b1b1521361bf84f48a13359c33244f584ba0cdc19c8d2b1b1a0e2614d88ae85db087c0c5403380ee11641c54025804a22446c083891b222422014c2ed0a1d0096444837909ea00cc1cc83a3005200944568889098a22446c08931125a14fc278850f0d6a199c0c581ad039635844424033805200944568889098a22446c080330a12062c1c4866111f2329c46384f309e223ac6c3892c8a1322244568891035a07140e58508806700cc4488d8112620e261bc8888806713d444488911b0218940b4861706760e5c1e1854f0066226444d889f112a15141da824b109900ce27a8397005200944568889098a22440198d61035a062c32f86651926193443d887f1b1201d44488d81016623e41c488fa90ff22244488d8106f223aa43dcd7d112100ce312861709ea153c1cb8029004a22b444484c51122360419b833b110e072c057818b0cca19346c4808f006601cc6cf4033911222446c088eb06fa21fa014c4f506aa22b4448887b005200ca43dc8911afa22b4108820511cd13d644488911b0213d41bc89208a13358444044f586fe22221c4c4f5076a0e22019c8911afa22b4449820710f500a61d183990a1221ea012c8ad005600dc0128277050a00cc01488831a16222a019c8ad1122185c19c8621067601346ca81ab122200cc48c84a3095e33c421485bb0b05222644888891b2a245c45682771b3904161218104911322244488d8106f624ba477c8f707462402463c4bf112215042878201043235f444948ad91a2) (ReplayFast.packedGroup 6 0x2d6e0e581b316b537ee4cf81c912cd37e60e581b512f92f665ec899b06fa2fa26fbcb75178a080c57b4d55819a114a5e5cbcb06fe0e144ca4bcb933e0e045e949979796267c4cb837513292f2e6aa837d07062f2a6f7c99b15e6072c5f44c399872261c1bf898a98730e146f749b1987226d41bf89b09beb08cc4c640078176001a66cc21f19b137762b38ddc99db082c6764d9b95ee2dd41038bf48c5727c43154bdb96de081c5754b7195da081c5b84b779be22f4c1b98bda8417082c5bb820315f133b65b68bc7040e2ba260bc45510ab366c22947bf86fe0de460b43f381920fca167c2cf10aa0b7c3df46238c4a188c6764df38c6e0d126f8c37906fe2f2a2d1cbaf17d2168c5f64a4586ee29126f7c381171918b665f862d1959215616788549bdb134c3f04deb80d2076a6f4cc9d03b5379e0f082af03b537963c081da90a7096c12588529bc71e4c12687789b972a345fd82831615332e31286231b96332c0d54de183c20764443c039110d377e09b817c8e7f093439f4ddd819e0fda39cc2d505ae1ce26edcb9108951e0601c80688e631e0416f87308f031ce416687809bb30f1c3c74dd787961c7a6eacd0f1381374e68781da9ba30b5c3e44dcf85ce07626e6c2bd03aa0b0200ec45500390dc626e8370960f297c1438b0695170a1454546398c36187c1f786389b9701546da49c19b960e141bc89c09b97271c1bd8c609b93301c0ed4dc789ba0da26e2c4a3094a14f26dac6250c36188c3098db480fb01f403d816a972b010404d47558eb20f1c3aa4b9180a60db24c6c50103e90d061a081fb04262e545c8837d1319370664489109b6b32c40d54a27885a10cc2af857e92a303dc1a982c08ef70e0c4a847778c56094c513862b05a21df42978777078e1dea513c2430c55276607482c08c7315d42b446338a0207ca2c5c21304222762168c5311b510a9658d8a2682ef0b440bb8633054a0c6c3418638854b03ac2c582a4875701a401e83aa9b4f0f543054da5802e0db26a9c3a30a9534f62398dc0993f208c12587689673122c29088f891970af415d80f3034d208618388cb061118b608981f481fb18b406a847701f91ec63d8872e8c572ce43b08da70c5620843b74b67990e1dca410c52f0c1518ae59c87611672369c6da852f079e20820b8c311103d03ee02d80fa824718ac0b881228d4f186c3098d3c8d4b0db406643eb87d60e3422e4657807e037a2d2c4f70a4915b6243814c891b06140c482ba82db14044674123865215b207ec16d091a1a9c35286530cae048c07e456d88ee15b42d2848c920314dc4804b4181ee2d040664abd957e150455e4b418ace0b02490c447088a03d41b6435383120d4c2b384ba8dd71ba437584ba90af248442b4b399b4a14c46a94ad196720ddc597482983862d020e7cad1038a06bc5b341cd839e07346a847678ee2092c41447618ec21db235ec0a902d5182e1e387668b4b1a9c35286bd0d3616943058c9e9b870cb43004b93810607d23e8c0d70fa12b7e5c98ade8bbf1af434d856d0bbd2e4e0fd82131725370618f84bc9b7f07140d789809b3710442254a0583a206dc0e18ad293e328144f8477b84861dea66fc10d0902118a412c48319bd208612588208f63092c3d84761849620923a7c2f903e5095e12b874f04a2091c3b0474f84ae1d34121874e84af095c1298d9a99c703dc16047f38fe6338a3f1c0d501ae1f8a6bec05b03b52c160c981d8924307440e18921160a2d3a42bc8571af92b5e563837f1555177e2ef860b0b4927e656b89e303f627e256bc21103fe2b5a6dec1ff13cd36ee02783be960b0a1c14d8b048e6f094c39b49eb841e08544f54c8788ee0c9425e4c7182c60b02490c92114b930be0ed819311130b9c0f04827985e31c204ac77d012a36d43b742599112321c12c8247104d2cae1c1837d165530e61c08385187136e622a83e508a536de21a84529b6b092c4134db381ee0afa6d8c94513fe0df45014daf884221d26d6c3d30ed936ae01e888698c7270c4e5c01500d11ad64e58c5d06ee318a333c61b0c26143e1968604800713cc28786af0d6a32443338003031536a629d87889b4f02546d2c53b079136860a188f89b3f064c17343c987ae0f243b342fb81960bea676c0c907ed222664382590ffd000601780010c97192c0c548579112258414189a48717036442141558d2a0e2a091c15502451fee0f487fa8cef19dc67687ff04ae1dba3e5c36d014608e2366c37f1439103e22a8453081e112a16ccafd050e2952164c6350d990b1e16382d905921f02163c857058e1f2a6cec75b0eaa36061e687588efb09543be4c85990a2d324f8cd8113e11b360ba86cc9b2b119425e4d2980fa34a21ddc3bb074d36465988d8d8432279a33bc2550ced362e23f85fe9b1325cc1c08b2c990f09546434d8786fa27a2643c251048620125a1c059034d06e64b181b912ed2b8e02a8c8695bf2d0c1008ade93e32b8c0ff89f08fe7027c3f94d81843208044ee4d7d911225ea153c63502ea0a9a1a0c34104022b841c2896498e3271c63889ba9987059466182389acf015c21f836e85f70bec138477d84a6090c3be467784a609443ad42a58ca619dc35e82a501fa0a1c2d24ad1968206e45684d618b6213626abc04d00960b02450c0091141354e29d883d907a0f2c3b7482f85ae))) (q (q (ReplayFast.packedGroup 6 0x1e963f180d90f492476307856892370e6c219490d9646084451944a5894a3662408c811079e206a3ebc74904961f5a483c0cf19311f0616287c08993187c30985ba897f31742648b31097e2cba47ec5710aee12ea3cfc79f04aa342a47bc0b314391f0616a87c091db164c22348e98c7e389a466c4fd1199239631e854e91c3157c1a848dd8c22187c2a748cd918607cc041823e86e314bc1b848c589fa23ea344c30f0d12083c59346898d122be410d8a16916722cc3a680630e5d22ce030805f0f4d22be2cf8ce2913b2e941418a82912f064c11f48938a5e0d8c1e1454383e2028470d418397fa15fa001c893127223340c1889d11c223b401288fd040e132c0d782250a86000a0c1c8fd112624e4466821f005e22bc0128337067606bc176865f0cca3244326818311da36146b689329127233444b891d066e35a4449893a915f225c48e833702320cba0c1c2250305225e4578897116609fc441890c915f225c45982991275225e4668337067234ac13e890c91270cdc19c829b050a22cc695890c90fb097c5fd4495892a33ea40fc63d103d09ce2b18272906f14c471143ed81ee167c65182c103260baa088c11107da117a416c0c101c520ae012887d036e22f2411c2eb057d207e2988892903b2d644de4287850e2bea1c4c1f103e6006c1c441a5834a153a357c1b1036626420dfc1bf16a915665ad8962871312b4259827111950d266ee80cc85df0ea470283b084c3130c4be4241830e0902126c5950579080665e85488053132c01482ec82e30bbc47b824d066e0cec10081f309660ce40f8801b04e6241c0b8892911c2225c10c8ca112460d2427580250302189430b89270a92136c46e84bf105a20dc13086ae85df0cec47b817112520804470889704320ce440e833703e612cc0f8801b04e6241c12f881e840305c449488f7066e0ce419d88e918ca080440f881d05de34ac2ac42ef85de246c19c833b103a0cdc40f88af0712156612f89068713187419b861706720cec4728883124a24ac198832f080a17fc244882285df0cec19b881f0c3a185c187831505de20ac48388830c0105c647b833706760e2445c88e918ca07f40b84389923623142ac892b07120cdc19c8d2b1b253196012822511d1315e06089c2957f2afc62b840318c91cd60ba81790e69245663f89d1023e282a2efc62f05ae245434185df0d0138b62bc88ea8aab02ec202855507c1052e673810b0296052401f8d089c5715ec2b984ba8a730cec29c86289c4f32f42a74115822a389a040c039010138a61c68d1a90bf15742af885e9c3b14dc1b083c286a30d442698e1c9c4f04440114d15877a0efc30f81670895174e1de83bf0c3634522e7c5cf0ba612ea712c52f1929388e31e854c99f300f467c4e21807633e270fc0411911387627d84ba8103020401146c189a21b0270dc6331b0a3252636c5710aee24025c6c3390b2a18a25c5c5311a752d6602c8b589657164c2db4ad198da06aa4c3cb8b171a0df44c34a43947a290c1ba8a4892e325c45958ad096b313941b6497192ee25bc1ba8970839f073c5ac4d31860234c270cc53101ce384e709823a9c2f158c1364e158026027c0d480e69c27027c0fb4e118aba156c3144e0f83aa01ba1f5c5cf07d538362e6830c9c1716442c784ba82e718fc664858f0ae216da07fc17301fd382631d85fe93c3273c14389e09c0f15c44754de393362fa41c18bce90a7214c6f14e0589f60e4a701c4e10c5138061d688bf0751371e687823f0a76371a6ffcd5f00463314026823e848306141204c5b801e005c0354c5198b60ffc6284dfd895e160a029c05307790fc62af83f0909337f412d825310851e7e3cf8253109137f63c982550ed136962588da49bf312bc5c846c38d862f445f9840d14f936ce2048bcc8cf7128c256852480a70dbc0298c948ce32f441c1899c8b8b2f445f1840314f90bde27c8524845b121430341578c36183c2a6415385d60aea0a8c2430626079431b852902a208b40a981570b890546338866f0cf619fc17b8151195d34ee31f854e98ff04740908a7098470d3c63f487986f22bb2438c87110f211c43f64b75942a08145ba47bf8f7e30741b98c22820b05ec0824b6393e22d8a60cc5011831132626884c881cb04fc0724b418b3e2d02355c5010d550bb626582ec904b172c4124d258b3e36ca5a1c4e51685339e1968d3a990334946734a1f944a287c1ba8a1c98ff137425d4b6398fe2d8c6408205142d25464a88c989b7f013c4ad4d83964a28dc1028b8496b32bcc5f481b516b1339665083a88d871b0c541840714e51b0e205840917ad069626f81a4837306e43614c1989be3392400c7a705be20025b1cc7f040e3202569c9a915270e146164a0597662ea41c1899092a7101c1ab494f929e0dd44a9407980f2360a4a2c203128926061048964837328146df81b892fb13345a74963951e2a6c2008a92837f071c4be41bd874217fa0ddc1bb037e25dc4b181bd12d506fe0df81c9036226020dfcc19135906ee0df81d30376071c56941bf96c62b340df8b1896c7072c0d98b62899313242618b4c98bb131426584d118b9307e26f81a6983306d44bf46b78d6e133c2688bd696b72d6c206840318512d6e60f84051831105e29f89a081cb00fc20b80e48d871b0c4cf8df912cd1b0e5ad86c31595) (ReplayFast.packedGroup 6 0xb2e008866c81df004407740f1802203c2011c01100450b2600884ba850f0a1c5a842a793c227ca151c5dd09350a86119862a853f08441098a40850f08441098a4e84c70a1c5724261875211742088e00835f06bc357425f806e1b02081c3e70205093e544801681db12e40764247821e098a122c8811055090e0528892845314c444b422789a20982112c17b0e6907962c78e06836311f41f5418f982209020bac07f1a6105be0088223048233120adc47d190103f619480fc820712bc352410185be0b22076c599096d03a626f8cca80430b3415340178482061c00b80ed02021c1436a8021079e1c02010c0e916fe0082074c0170452040c0768241031206140c386d50e0e0274294824f02f218dc6578b6d16ae23d433f82f105e61264151864301d21b4437e410381da005c12081870203049467e40ed8312061c0108cbf0db203b41eb871a81db09040c48187004232fc36c86ff048a1484676406393ee080c4ef40178312061c0108cbf06220c6c37f400f802e06140078dea804303b408181010042018c120815b0de211dc38c40ed8482018c076815b83ca061c0ad8b6d024b090c12040ed80c6090408082430042040c0ad84ab096a04942928719152a11cc36b86830e26043434f86d90e1611940c48185073a0f3c22f84630e220f9430c861b19a20ef438a816706be0b04076870c824b018c1208243030e33b2081c0630482061c12181b10482018c08081250486040c0ad80211786120438c871702f61702092c15b00c609040c381e5170605bc0928b8682df061c031815b0482079456c82130361040e080815b00c609040c381030de2090c67e41038202056c01080630482090c635867f0cf2040c65b8718824b0e9438541018312061c182810b022e008408085e1031d04060c48187060a042c031816f0116090412180210c5e040418385bf02b604940ba81b18a1633b20baccef02ea1b920c7c60d0de505be0ad870b00c5056e010832300c500860318189030e008418983210e3a2d5437b402180c60904121818700421bec0ad818f0e1e0c5467e871c82b7018c12082430bad0086031824109720624255818700421c740f28b7b15b2097c142870f17120b2c2bf402180c60904121818716da06c416180630482090c0c48187060a042c37b816f067a1a1408b8725091e0c5438781010dee05bc1208021030a003c37680df01d603540ad822714c906c60318241048606240c3822503ca1c7408b8305062a042c39281010e1e1bdc247816f058a06c4342833c844b06240c2818716a62dec5be829f0e1e0b2c39482df0dd903ee18880fa836309040c48185030e0b145fd8b5f16fa0a84113815a81f70b1443e40638312061c38480fb00c60c94182810b0ddd03ee0d887090b8603ec25c84ab0afe0cfc12340fb8586061417086fd0dd203ac18f8d4f02ea08a411286830506194c07d81da8b8722340d84225848206140c3822515d1091e1208185030e091a19fc229048206240c2818718ea0a14112cad9044a2b3a165c189030a0b845ad424797922d941128b88845309040c48185030e2dec5cc822516b906c612086f9048e0b2c25c84ab096a061425887090dfe018c3178b5711ea2ba40d8833f0d0a19fc11481750dd508a61208189030a061c5ab8b6d1732063c114822705e21bf42e1815b0b12276236bc71d08d21c5a165c2cb0df60c543878189030e0c1408586f70482063c1238185063a2d5a165c31f04821b5c165818f0df11b5e18a86fc85970614567818916ba061c182810b060e16fc08b82ca8c1b11a437a45e188ee11c439142cb8482304437c87030dde0b2c23882850bc10c560c48185030e0c1c182861918e1090636b860d062a09041e7871f0dc109061208185030e1ac4390460d8dae1c7c18a872685470bcc15082a30c191c7e0c281870d61178e2f185c113c91b462c482c0862b1b5c12086d1062a1b7a368c6d704820f641e8871e862b0f3436d4063862a1bfa030c06100c61b424f2c6dd022e1b62120c0a70a760902385c1870e1627ec4f281ff15b127ee0fd821113f51c2e0c38d468daf1c2c1ea86d68baf06145ab4117822e175a131c2630619319618483050a0a233a2d6c5a70b5a18a2439c61f0c2616d2035c03d00d5178631785e1067d11d663a8bc888df11bc23c847510e5245648a8cc098c314bc69d45d78312061c2eb830c98bb18fc2db41bf8d5e06fa622c61b0c052e3e1c18b8e987b165415f4bfd8c32180a5cfc489086127e64fc8b9e974b2dac573820717692e7e5b58ae7040a2822500caf3173e28041088b72973f07ec1028a1096b7165415d4b5582160c1259bcc3d06ea3112596c37306fe3182284c4d10a112c9e5968373166d0d3e30c8600869b0ac40d440198c3e08ea008c019069a00441a78069122125164a5894512852c0e5cf8bf3050a2bd250ec16302be052250bcc6708062b0a4dec52f07791826053860892fb0a5c58149639a8a07a24a8c4a3095e080249dc6411a4524e612987589267343c69187e487ef172c71683f69257121421849298be617ac314475d89a61d722f1c3150bc5249e27085931ae9249626985b4924713dc27c86288e77321c39d46bd80fa1af248dc59f12a1238624383a88b0b157c2c2475d986212ec27e823c885b246c470839b085909463ae82510ee1)) (q (ReplayFast.packedGroup 6 0xdde1ba837713150dee1bd871713690dee38b837b187d1c5e1bc838513651c4e19f85b68e2329243bd8a3c8e1b139c165470b861235743e1434d89c60d32384c63d0dfb1ddc2a445e18e361492184c2550f81083e12a873683fb0634012816b01de1a8a033c20f03fa1bf40338d230f121c740734217802a0faa033c5e103fa083c0338309042e2c941bf83790e110c265a6837f06f22cc41848b3a8e132c7c1848b208dfb178403386fd042e1c4459246fd92f20e145a645e1841e07f42f0871f041e0e8c033864a829305940b081488bc317840268781041d192e325896f070a2cba325c37f070225da2f0c20f074607f4294c39d07822d644884215867614a2107c067041e08544f7837f06f20e144f389e919f2250a294c4d30a521c3c292420f80ce2c94385871080cf083c0338213042228e46248379070a310437e89b686130e642f0402180421dfa033c1fd0e2e14c42a7860f0e12192c462806701ce0594184816100fe0e8c10783a51362005c01c8d370e1a12da087cc1505362a32033c71703fa14c42a7860f0e12192c107851f074626c403f88c509fa005c01c804d0046043c18482690592065c033464b841e084451b820f04221c4c0fe8d230e1213f438b8e190a3e0dfc515839f072e28d46698a2f070a1e1c4a5864b08b20d742088a308e2f083c0fe871707461c644d8871f8e3a1ddc11f471d81461e0238dc33f05bd1c6638b88870746083c4d8471783fa1c4c38acd230f111c4e108820f146e084410781fd0e2628ac1cb83c116b20de4516471383fa1c4c0cb81930422083c1c1894b1156234c4ea828f14351c4e108820f070601bc4a5470f8bde1a92386c0c302911c2610781fb13f60e8c5c0837f189907f60fe854b012907f6384870d1a860e8c387837f164a07f4570470f963e07f456d470d8e121c3c3868711042a0e144a14711870a25b2387cb25042a27ba386c7090e1a07f410a870313b91c36384870b86fe0de458f8cf916411c2638481fb041e02542a58d4307462e141bf8b808e13083c1088a37041e27ec1098211147235041c28c9d12951c1e1548d7e8e0b109c2c04703993a3502380c29316511bfe64e8d368dfb013c3c046fb911616e4269833e8df3350437bcc9d03c1192e4f5890c84c7192c13146f5809236ea2c2c4d70832161206bc6f501ae036439546f58e6603543a146f3851e0a4c57d460b95f620d45fc43cb8796182a378c9ed16922bd2377cbed15e60a145ce43cb9b4e0f2c41d460b8c161db2325c29b113913ae5b88bdc88af0a9458d8bb4811f08440474393893e13ac1f084570725023e059802f0c9600bc04746ed94a20a44541415589e20552375c56304dd1ba62818392831f063c1ea8dd88dcf2bcc53d828317391b9614a829715051b8e144827717311b86089810f00451b7e3aa83cb07aa203a36ecb771b7e2f2a183ca5b060d15462a881c3038a273236dc05500a205aa36cc12702d51b5e2978c9507822e4a36ac08502d5154657d8bf70396268a080c16b06be154202bc10100ad1b2e08086ca89bb040426e46438202190a2d6c1010b591b4e0808e168d7b040435e46d18202248a360c10112511aee080882c84e704041394539820214e2357c10118ad0fce08083f28d530404484407d820201f2352c1011c211a8e0808ad08d3f04045c6466d8202213a2b1c1010ac518a60808c828c2b04046a640c982020322189c1010625170608086ba846f040411b457f820232c216fc10105bd1546080855081830404060454d820218a20b5c10102d5130e161892d039a37ea25cc101030a17942f7851b19620b2224bc3d9101d0d5e00d81f68687002468e42e58842270a019cc930cb600ca127c2070a25040630a810084931d2c3a284690e8d00d6261803506ad0186030885a831f21941e5879c8203125c3c440eb804203ac0c68d7d0201056e086815b06b617020a9cb0705362a2a092c5190a3e0b2208bc51b0a460cfa030c3cf07a221b2007c3430afe14bc2a78061001e12e40c481850c22063c0a982e480c3003c62d84b9022e018433682490dbd018603086d300be1b9a08bc57f0c7e0d0c297854d0afe14841ea857f049e005c3718331022e1b7c36e817b0249093e307863d049d04961a1857f0a5e11a4092469b85362a12341c5cb1b151a0645782e68c5f277c503828514310b9617288070c5d19b60c483c68c5f06242f1cbb715ce0a145cb44b9868612e42bfc57f0dc20f54393457f87ae0f4c36f44b98a5e34ec00b84b909562d84711857e878f259c697898e86870f1c1ea8dd7078d049631786d5024a005c18783430d021a6c6ac85e2878f1b6c1e386de8ca72a0c536828514a10926124824080af015c49846438626051a31bc35f028d141e043850703e918ae05280228c1b2d0c2f0c3c116b1175e1e88d808b9f187c30985b68b87010c062841b01c5137626e8e028b83121c086815b071a02641d44011802223a2294c0110eb9134600888fc897700444a844b78022349a25ac0111c5502060088080893300442e742018022080208ac0110229123e0088e2687d700446ff435f802234120b9c01102e50cfe0088e0a86530044636432580222402190c0111ab50c560088c3086270044686430580223322179c01119790bc600886a285bf004448942cd80221aa20a7c011029d) (q (ReplayFast.packedGroup 6 0x843448ae91416087c5e346cb80422f6a35cc02117491ad61cb86dc891f18f428e848e8bab00844738d49112917460108a008b6713ec64a459780721ae40f385968b5f0be413684b311f507b60f682f90ac7054c16043098b3e0b9a182c30d0ba20c2215dc7f108ee11a43f442a5920e328a10cc8f905bd07362e8830c80430734010806705761ddc2a78617007234a464e821884270cfc2da41fb8c7a0c142a640218576152c0e680210e0607342b181fb06fe013c4b4821283f7158c1bc81fa83ff14140ff421181de0b9a0fdc2a503f608444ff4597807234a4365458f89a61294292458b8a46146c0a945598d4a34d20e6c2bb0a9600840e682568a23004c391430589ba0dbc2cb83048603328c68742138a2207ec10889fc83ff0c040f941cd8576148410984d500ce0cd4198810b004207840ed82bb0a320e5c1ee81cd1bce0b8415482b1061a350436b800b16b2322442a89c0839b00840f081db039a0aec6bf81ff1a82004c6da8d3b05cd084e0ed81cd0426066c03383310042003c15d851f0a32049427c89110ab20bfa2b1c72103f60844501455996b2125628386d686fb0e4464a41cd857614840ed81e10042350c15d8067066a0cc409683a3039a1c1c1ee830c86ef1f8c3d287c48683015c1b741a38db6068a15dc0210ef9084e01081db1afe25c410882ba839b00844b8821303f6350c1bb41778afe1a8a010c02100de07340bb86b106821a4c5ac8743074607fe24a821103fe1c84152837d12c90d060bb83408a8b14c4111824106760fce28b863d0a3a17b41f6c1530a990bfe1988265060d06a619d823b047a01440d442178026085a16cc2d916390aee2a2894f070629120bbc1cd02ee152a129c63b0d3d07ae0218c8a82ef05dc29081cd804219da0bbc06706620c0427e80210cee147c12881cd00ce0cc418082ff03d60be40bb42518a62088c120833b0c7e0cfc2a641cd85d601bc0e641778042019c19a86770a6224e411182410676153c308863f05d605dc1f682bd0576057c0b380ef0342026410681250b0211442b483f319a212046638463072e1c420bbc2530e5a09440bb8750835315fc0d44545947628fc1be894c8a2336f456d42a593d207fc56e40218042019c1528511015a18f41984511854a00840338521066112566d881fb0e42361c4a142a58042152c01082a50d62064c0cb849511a61b24028878113f22e2c3e14495892a0a9401086b10326065c36481650a62088c120833b03c20b9c31f8511061a158c09245118c32249427c449580420a9435881970d920594298822304820cec0f0849509f20c3438b8c0689f313e42e882c8892b147c01042a58042207c15242178012085a226c4950b360b22152c06706620be422680210a620a9407381d902ce14442a742a580ce0cc418081ed089a0084298819703260654469878100d200f41528545004214c415282230482147c09285590ae60cfc62e45598f861b32152c70b054915163c085310446090419d866d0df61f0c392452988aa2cac22745118c2218fc6e682e68a070c04198444d8042207c22644d981320112226c33b00ce0cc40ed8193004214c40f083010e32065c111824105ce357431f82150b6a163c09243098baa0b22166c785079a1e42153c0c919550a86206840b18a5083e26e836c82a716742cc82c88043083c0a980210a21041e0b08106853f18ec11182410b5214e426842558a06153210cc1e70b821e02010c20f02a629343bb802103aa08fc0518069007a0dfc14f415380421ddc4dc803913960faa010c20f0676019c0ed81e1032609544f882a10042113452585b30b621c5c14383011a621b4c005801b11320c240a9829b04320a9a010c02103b509560ed81950326065c0f0820f0446090419d80670a5230bc12a812d068208c4119807f02ea05ac38c82cd008203c46ea42cd8426088c120833b012e02641b782cd04622b7a12ac22304820cec0338335065e173426c83410e8a095226cc32f066a173431d804107421364694809b0bfe383400d857104dd14a66ef80668a2307640c982a5149a15143e0429f853e364221dc43b0ad113660ba84d906690d063498b590681136631d833b046608540de444d949a14441c1829f1b1a3212109c97104261ad2184c58b139e086452f425583da085426c871a842b16a42d7854c841f095429481d9032a25a4107852903b206540c9819704aa08543c08732842b088c120877709fa08c444382150b7201a4184803b0e2a24cc21c844d0ab11c5638a8211143d1c565868b1906ea2c3a366c71504221b345124715961a0dfc58c420f8a520764010c193031a1e7c010820e8e23290c1088b268a5309540ea871484ab076c0ca819703c230bc29484d504aa1c9a294c33b00ce1d1429487370e86019c38883308e871a4c5ac87428e231d1419d806706021c5c38882111b111cde2f685f50e6d1d16119853b12b61d0e4b881fb06ed1cde38b854d0b26343c41347358a460952399c30913f11cae466823a8e5313f416447278d261e22392cb1504222882391c01b01f11c8657081ff13dd1c7e2fe833484ab088c120833b09fa08cc2f0402180ce0c3c129825500410bfe17f808511851c762f685f50a991c6617387178b5616cc2a645598ab2212235ac6b5189e26fc1ba89c486ef261c1bb8b8f1311) (ReplayFast.packedGroup 6 0x5940b08144803300641334973831a0092351c1db05c21a8a133c2f10472059c133816e92e30f541e9875a8a7b14f42a6462b814218aa09ac3250269252e3098c448e8318445fe43cd879a1d0209ac3610b3504ae09a812b02d5229600588a48a7b15fc29e4565963e300c1428c3a886f159421b47ef81de0b023f3c227099e131462f41b78c2206da3edc7ef08da1f9a0dbc6190c3e06da185cddd06161ab23a3c7470fb60a044be47db981a09f45a24747988e30141428b2286af175c3a383d10fb50c0e30c861f0c4206da0e9c4dd0591071e0e381d3168d09ce282830306ae09ca05ac141197102ce05980b5129525be50580af13251b5604186d4900f003467845bb80fa345a2dbc0c30d51077e010844c835f077c0d7863f0eee153a0efc1af03be2d6c31f85950b6e1584692800f002218fc2ca85b70ac216ec00782010af6113a0efc1df0f5228123afc5e90b591d3664a8473014a0dba102c967130608144a341d7942a0e0c4a341af83ae06bc39684531a4a201a0d7c1df035e1d340108a048e771d6439d875e8e9b1ff41ea874c92cb0b546e8495b81b6049c02b802292a315d42be82c892732d6c3d448ed935e0a6c4ae480f82ce23b23d4c2d30f511fd62bf880e8e171c2c5d3436996b20da207dc7f501f61fda3cccc7310ee24e45e443699a4a0da43cc84e1057d0e061c089c706fe26ea1c0c385070231524a7c9a112ce087c4a3494d8a360b224a1c47d1c511ea616a87a88f2b11c43ca472d8e5a2b4a3d6c59311151cb626182d50f5a0f54396493b84f62b92087c10f161524e61488ae88f4f0b4c3d3475180421d4243bcc73174d18d6061842e88e70c941de43459be60d1431a887688cf11bc239846692672a9c55a83fb15751d26259874890cf12141d848658a62003c28c812502a60684273478f90ce1e3c3ce83d110c91e3e1e683d90f1d1c3647c870c926324c414b827d181124c65998281160124b62f785e507d9182e0b1860a827704ec097816a8f8b16543e24929826e04b40b549258946333a45cc8b914a11e8e06387a29247049448cc52d09cd1ea616287a892272a6458c828317fd243626986d10bca1492484ca7307f629e2483cbcf14f610245f3490185c61bca473ca7511ce2f7a47ec29b15e523a614a88e8907720ec5b548f596c60be436648e985062e623f5c63b0b6d1bce37687ea89ff2b9c5378283172d095627f825484cf099c16046ed8de61bb2473c29b15d9234e577829b14ed22e614c8afa8f4f0b543d347eb95ce1fac5db48af903a0dfc44ac89515ed22b65738a6f052a2e9a44ec53915c608da3a2c2d305aa1d1244cc5050a020852421c8430ed1225653f829b17ed194e19c85950da1070e0e18652912718ec389488d8c76180a1f6c33907d9221e49d8d4a9103291c08d8aba90fb1a4c650860890ab00dc42a408582160212421c84107b2210a408c3e705911fb62838b628fbb13541ae4403975229bc2018bac8bab175438e80628e93129c292435186a20ea22ebc7dd0e920f3c3f644979b3a20446ce85d7092d216e18a823e90ab00c44ef484f94fe2bdc1418ba08c17057c0a24287850e182a275c02109d512e629184b887ef171c1fb48498042366a16ec31b05b9093e265824e896f357c25b483b806222b2105c021041516360108cec85e3003c1784125801e049212fc02104bd15fe0c6857e892312442c643f78c320fda0a5c32d02951e961fc87a48053087c014406780ce37da41aca5114d208144e8482d852a0a5c54d472380421c8c5e0482b815205aa414caeb17aa087c506480180422944540821f13a104e625085070c2a04e41d342db85b62002413cc5318b2102c553481f94e62bac1418b9a903b2f5c575829b14e506fe2b081be891b0af424680ee8fc720a44e347c78342039a3dcc2f30d3d040e229810308a91ed616b82d50f8d1e8e065816a84c7098c53745df97660dfc5d445cf92321f8a25dc0f1088d0f961f2845e83f318f425d85490a5613444394085810a07e2226c2d719b505ce31e854f0a9614b42e781730bf2005a0dbc44d0a9905ee0bd81b68387034c13141c18f6a1ee464387a2836f0c7c2ef41af835e2b9c4b581b7159906fe2af80d0835f06fc0d781c3038225fa407c6db034d07460e881c512e51fc617e86a88fd70a6c53747d5873e1b723dbc61b0c090b7618f831d0fa90b6e16e82db0f6d15fe012857e868313741a04115822a117a3f4c20513091f8e5508c0505062c8a325c9b10c96080c61c47c5867203bc011816b01960b023e0c9ab1866072c58b40118c7e237400884d30b6d130e2618d508f5f2cb4625837918a91e461f282ee8b37166c273478594322bec1028b788eff2bac5eb828517351df60108a0d15d608145b7446788ce1faa3bdc77b070a0e0460e477b934e0dfc4d6475d8b6e35bc2dd475588461602365c0210d951d465d38ae7043a2ed23a5c81d115d1d1616b87ae8e870e0c4d04737978a264c1c18bb88d971b2c5ea473388a62f02393c375141d1c961d18bca8e472fac10e8af28e430e8c36e471b978a0de45dd4719978a0dfc5dc470b80422b9c1018b6a80c7008438580630436082456a40638042018a38acae917920a6c538471197d20dfc5e745d591721752385c0211a8d1c0e0108ba71412086c57345178a2e147416583ec8d9b))))) (q (q (q (ReplayFast.packedGroup 6 0x20b42dd41bd804a025c18940e5827e181a012c003004a36bc01280e504b206f40b8808b0666091401084f511e6097c1aa88b904fa247a1aac4010a11097e0de808b066613d44798937050a242a12cc08b037a0ccc4798903011606f450d4025811606f427a88f30666009450c8902804b23cc012893d011606f4010824502e200fc4e883f9080224d2012c1bd02e20914045833311e6009412f86650d22008401f89d10d660fe42038d71126d09160d6806f048906f650f833b0b6a0964479839912060d5430e862502d2185c0de83a111de325447f85dd0f1d16d62da800312e7109422a45b591e6185c31085b5007e10946cb806912e5287e31286170a9d286e27a8a19850a23c2479ca191aca0ce43d4833b04ae23ca50cc025031a000c6bb81d8926b35c449a46f180421bc4509821f17e1280621280e08c9f130444d40318062193a4ffc781009a279a4f2c08313c9236603b88d891c71f2c6a54235877a08d41df41dd83ba1cb23e8c02f043e238c176451181aa1f42222c5110da906de0db844493fb135c2118e1e93f7108c04849f18086109468449ed8bf2163a4d2c4d305ee169410a858e9173303c45c8385134922e6607837906fe302c67c8c088e2b18f433b46e58e2a1b9445c49eb820607424f4c54d0b5a19640a747bb85ae0b543dd46018c02388a1a7c611069d143e2e6850e931302540e1453d831a00942f486590a7916760378a04839326242ce81c890772ed4504883b1751279e0ec806e831700bc6b1818a805700bc015894693cb34c411a854c93c306b403784c291af16c469c451391ae33fc28949dd812a378a4b9c97303b5276601d8c6293af0784396434b829a0d2c39e49d58c0e34c470440ef812e03ba3e9c7771aba025239ec7d307aa1cf220ac4151ae124e649c874493a71b041d445e18eee17824e8c1710a120cca4e3cba90a122b9a3dbc6130f6d2516037872c8d670fec35947638a9a0ab4369418b805e062a397c48b0299166e21c859a81d71d8c3b880eb0e5d072e5d0898f03962b923f4ce1511850b3e4a282cf04361fa24e1c6db069924762458606910302fc22747438c222472282c74317a907c60fa81f10a0a33aa1a5c34b13ae22021a5caa11466047462140078696001a0dec3a3037916be2d782f08e1b271c53946e98bfe32e438646838d061ba42ff46018c26186c30047cd8996336417647c189ba0dba1a4c34919450c5e18b89c30f99071e0e387c0939b128c6fe49cb802e0b2c44649c98606112a4e3ca7f070625624e2c579045924362cc88ba8fc71864307890c83a337bc0e887e2937f0cd419784850b9a38220acc159016d26de5ba8af687d3006c1f484ba8ecf00843b349af8b32018a1b8c63f06e1260604b882c92f709f453648978eee225c04a494d8326348a498c959136e268a2b2c9310ac923a63bb809506761532414ca7111d22ba23e7c00f004620a404d46eb92f61baa193c021193d074e36881d283cb079447585910a460c9a2cec40707f62f921b8c3710a9d14e62ce8538864f003c4a64317864e0c5c3e7497583360b9a4b6c4d1067e14e242ec03f01c5216e2bf81aa907331dc4df483582f2329405b40bf81c635c405f41c997c610045f941c7838e27240e4897482430484030482986be03423f8c02110691f7e01088288a2f0ce428b46098c1226ba3edc00f10b5123e307848e82b7003c0ad4729863620e2280c09719ad08d628082348baf061c39441399a8604e228bc63d0a2d0046008854a83db061c0f641fd830a07f2247c61b0fe111e6247854a88cf1f7c23387da859b32541e4406190ba018416643c9879220f21fac41507e90f360678d1486af252c2d24121824211e43c741218bae0d5c1ec83cc823f1c04090811f13a50f362eb83cd06ad1cc611f872b02ca32b2030c3d900c10b3e4c0896c858f0b3c39883d9058d270e18c87f6937f0224416c0dd01b6008a380ca8d1826047450d40bf817e112a316c7770e5602522ccc4fd0c5a33ca065c26f04da032c6544235846a2e4a14cc4fd17250a061408ae4851b12bc2cc88ca821f043c4df828d0e02295a146c28d05162982087c10f105a2c7414c8a548607184418149bf851e0a241488aa48f471e8c13549bb82d2189464a410984c2044464d4089821202224dbc29b12cd033e2b380cf136501ae026806a936b29ec5f6840b17cd25e61e08b4312f126ce3158325192926be1de83bf00a236d24d6ca6305362b2a202cbe314fa10145f94999934626741fe899893572f644d3cb59078225f24c9cb37186d1f9e20a8d5489f304cc09485c0898300344e542278fce089c59984c1165d0cde19b84f90e2d0bf615682fd0a99262e1bf881c92f70cdc135437d804618ac1be48fd91fa29ea0ebc1d7141925be0ed82ea80cb00ac03242f19afe1a4c17847cb9b8e028c053836a8ce319c45f742f185e22d6425187ca92b704c44ad40b3816625ba42ccbbd178611645df485783720aa442b45518aa22d3c42c897a90af215c0e1416f82de08e24c4cbcd17ae0ff45e849878b8a0ffc6d9498583b60b846bf49838552363a4bfc27f11d22b924becd0f193235fa158c2b105cd25e61df83bd014a307a1fac43907e920ae36d82af105525de21c8cc685e31a4c5ac82f11bf208e2340c68108a100660c980188ac712942b182e684cf) (ReplayFast.packedGroup 6 0x2eba202c0210de50ffe55e8a7a82ab2bcc5f58a1117ce05545f043fd880a0ffc53c83fd00511ace3bb823d01291abe1f686ea8907065c24146a9801e076c67c86e88d4b2c445898459162d1a8e0f0869b9b56076216cc2d90d3600a414188b88d370a1434d42bf92de0afa34cccf903b5102e34a8d3087ff10141ff840b17c90f46406881507a21d5a1f8c3f11339068e06a80aa8007000c0d146178006185a222c003088913e600184f88d2b000c36a4669800627a20dbc003036d165e00185968bc3000c2f0465f80061d8a32ac0030f81086600182188c9b000c3d142fd80060bf20e9c00303a50fce00183f28257000c095437180060dc22dbc0030b6d190e001875e8403000c100462980061fd209dc0030275188600187e28c3b000c44c42a780060a9a2edc0031251095600182548bab000c38e434180060d022acc0030ab1083e001820e82ef000c0bb4215800608522e0c0030e2d16b6001870e8ac7000c36d41018006040202bc00300ad137600184dc8a9b000c32144f3800616b2278c0030da513be00186bc89db000c36844c580061b0225cc0030d7512b600186ae8957000c354407d800601f224ec0030d49126e00186288193000c06444778006170216fc00305bd030600180c088df000c2a6416b800605aa076c0ed0591119e233886f08de21ac23b886888e310242384491852200a218cc3190155123e0b38dda891325c43ac83d71035120e70987da88cb000c25c40a98006365c05486ba843b008457b821d17e9118e60c81d886671b3448a833287e311944d189990816101c4cd8959132a010c20a418589a606142b08ded059217942f7857e81a3034423183f088fb06b403781b888bf0bcc6ae42359a96141c11a40ab9546117c0558a9d06f233e454f4471880e00a2236c53f0ffd117e1c2895e84eb36b43b741598086232207fc28904ea0a2c529405f80be1954328815901fd116e01784cb0a2510f60378bca886b000c4d2433b92ce0e1457b417181b21e82001c33b0006287c04a4003886a22f443f88f1000635e414289028007000c1bf8170886b22a421a888312060a6c45e443591e20a0c45e4003886a21fc487843d11a2000c1898277122d10f6468893f086a21fc142890e886b234445a8435127e220c141890e886b234414d88b487d318ac1df43e38b621d52150c8270542102463441a3855e068a1f0cba70f322ba4371828f116e29c21efc9790f110f6e24484831bb90556265815482d305a44f243cd8c42270a1d5c00d07d108063078200813718742474025807e026c09880250db1042623e810887271f842b143718d46078219cc33910550d16192874c85eb0bd41a2436583120f321a5c98503c109ce28f886484cf17545b140cf8312033a104c30f12fd080630d827283f7134c49641cf82c20834315417f8b9a1224196817e838b055c007863d0bfe15d410041b5872e2dda0c8c0210695062e0108710830f10f43e54145918a339208fcc010592066c137411b823e1c04511811b152d048e4f78ae10412360a08ac0210bbd02e65ac81d8811f021c04780b197d20e144cd40878a6e0ef41b28969010d02ae1bf8aa2810f021c05884a3095a14dc4dd83bd09c2325405080ab1a6e274c2924087810e14dc1de836106ca0dc2055c537077a0d940588087192a0d8427089bb06e205840b284ad09461e04055871d0a4902c629b83bd06ca1e041d54087811e14dc1de836106ca13941e083b3010e114c0588de500dd02c60e785d114222fa45f08af316e600bc03c8695118d02ae6968144811f0f0404a83c10a6e0ef464a816102ca0d841b289bb09620dc42a583dd03f6023a049c149074a099a047c0210ec21d9c12b84e503b6076471085bb011e0b0c0108781028a048c39e408f89ca095c0ed81d900421d84161830f19f21e046ca83a8810f14dc256850717263252036cd2309ca352a014cad715822b1c36e89610052276c1d18ac90a7e01b404983a1158a2acc01e808f06ba128c2558379155e35ec55c811508b2021a049c04f06f22aba047c41100da2acc01489db07422b1455c84590dba258401e8ac706f22abc027808f08be045422e81651b4a186c2c3408f958e00a44ed83a3159214fc043c6b315060084422406d80520e644ed40298dba2584530803d158e00a40d681b500da299a014c02915662b1c53084c5011e2a0a014c397159200a41ca8ac480532b1c53081c5158e14fc36e896114c2087c017803d05da0de4014865f0cca1984557849f09e613bc27686690cb6193434c8ca7009e29ac24d8187010e176c56080230172024c1ae84a31aea35ec21a8ab907c611b41ef4093893e12741fc841115720e4c1ef83e1076610d4238846908b60f6c6878093015602c45338005092206420aac07705da0554278821f031611c43e646dd870a2b1a359c6dd0f1e1acc4ed8aab15062b1c53084c50a96023c1cb8ab28f1f1acc6a98aaa8dbb2b1c0e28a608d670dfc56341c5838a2a0a336c1ad00dd189613b88b88c2f14bc33645bb87aa1dca2dac4c103b513d64398d3a8843153c29786dc85cb1304172440180420f2a1aac16502c2051a199c14d0e790c4e2138090857700fc6478425084200940988127001e025c01f895b027a3404189891084bf0aec438425988ee1e52122c00f004a05840b3807b014a)) (q (ReplayFast.packedGroup 6 0x122c04487411296017406e8521004e003c60382e7185e16641578199020220b4098850104ce0f22060c48b0112252c02e85230a42015c0138007047e025406082e703b638843f3871081831d044a589cb03b63884273408980ba036c291851b004e001c1968133025217d42f6816b011211dc02a81da8113003c696808880bb148c28d8027000e003c02e832d026604a42fa85ed093612b40b58d970113076c157857f1a560b9c07c82c9067e10ec109405d804e0174041c03f026212e202ec48b00ae0ea429080271b2e34b402e86b317950176245894b028a141c2e68ce7047e223460340579182009c1cb8521073e015c4a58c950f11015e20d8027084a0e7c29083a3072e015c28d84d5000e003c1968133025217d42f688c319e605ac0098d21041e06dc22281930556162c2b487da80af010c007808900ba04cc094849b00461e2402b83e880bb252c03182cc804f009c290804302ca003c45f80db039e1e22013c521004e00be0108095014e0f22013c5210f1202946968bca800f00bc03786eb0e4a00bc02e80830dd601bc013848b18ee0cb400382e301e622cc15486ad12ce26544cc81b90a11001e017805d091631dc2f685f50a42001c041816702c20594013800f0086041406d80c0820b003c31583c881830b8c684858b020a0b02041c0270f4e00bc375816880bb001c02e813100de030404186d50e59020e003805d024e04c40b5806f005e009c17186eb02f1017601786eb00ba009c017800705c60bac2ca8181010617540ba418185c601bc0958179855603ca0bac2eb00de22342e385cd116203ce45983c6810703cc4a5405d804e1e9c02e808302d3009c037809b91662642041c6770d92095a02ec02f000e003c27e805d0b9a339c19680c30f3219dc3bb87150a3a1aba02ec02f004e001c08c88c300de01cc00d872d11361e9c45283f90dd61adc50480311751009e017800700ba009c04d832d027a04cc09485f50bda17542db808300de05ac396844102d2230c46682b9088905a64fc823d0c5224e2041c09b065a009c003802f0bea16dc09e805d02ce020c36889f88107020c461409b80ba01d60108798804f01d4017861f00ba001c196813d013605a401389f882d301bc27b861f07121aac70c8d230376125a04dc0211a561ea42f1405d8042001c02e861f0c26186c04d8133025203cc0b3810502ce187c03782e305d60b04061861f004223ac44d8bca820b08dc31440f3800e04a4099861b0c26187c03780c102d60b8c17580f711d6226c1a089968137017403ac48b129501760178007001e0b8c17585950c76094c2ea84c50b9a16dc02e85170db231dc3e389ae80bb0bac31d800705c6094c2e685b7005e16542ea805d02be04c41608063135e068439a405d805e148c175863b000e0b8c12985cd0b6e00bc2ca84c50baa003c4e5805d0e620b044d7816701e600fc04b87c480bb165448281a111d626bc15d803f1101011e007858a805f001c072802f123a04cc0a088f9008e2d8c17182eb04a618ec20582af0351011e003891d028223e4017806f008e036c17182eb04a618ec169809b116619dc1e34047800e24740a088f9008e19dc38a8548808f2474187806f008e1fe4420876910c619fc33c870f078e01743d94047800e01bc48e814111660fc2017c91d000e03942ec8119065a011c03a863b0e2a0b6c5738bb7176a282401784cf08b62dac6508bab11b2325a03ac0470f4e001c072832d028232e42ff80750266046447c806f0e5a04140b484250a5105a62ce8257075e1a4c04f8682820b01bc39680c1047a226c12b883b176e2ec42038ba880eb05040998ca102d234c4060801319761cb444d83ae808f001c0a08cb901ca115c013c7eb0e89001e0bc80210de6001c31d82ea800f0cf40bc80210e020cb40ba8007004e33cc2a280470a76125a023c8c30036004c2f685d504a62334255834d0e8a098a013c48b000e0cf40bc80210e0223e42ff81510351001e0ba8105067a05e401089b700de1c040bc87f108e20a74010832d004e070c0a8829b135a1ab44ef8ad512ce060426d8af100ea011c0038d3282eb0cf40bc802102a211f2082c17900420cf4380832d028604140a8c1c305521bca082c021061e11f41f988f90bfe15242df85cb02ea08ec0e186ed04ba054440c881b1016041440241518042224433f867902a220241ec875282a305440f4880287e711f401081c30d5a0ff41d184310eae0f54409433d82f2008448041ff84d6070a0d4c61903fe05a411f41798e020cb400781790cee095c3bb87150dfa17b41f985d50e5606a427187e885a7055c34f417983861c04187832d04ba1ab4249871702f20b4c33f86790e161bcc171866d10ad0b4e19e886305a61ff238bc76d0eca1dac4b188628e1f0cb4418830f04ba1ab40f48493107d1c2e3fd87f68e03247437286eb8a4219da374c0210e151b8e29087888b8b261c48485c481cb04f4072447180421e12150c827054211c455d46dd88a62512307c60f0c7a2a1a0adc15b07951b6e001856309dd1b661d184208dab0aec42e44218c7e34ec3bb842086030c0417846d389a617bc28d84dd05911a8669681e088f71a8423d46d18f5209343a24481890e12041a4844e8d831de41ea8850858b0b5416287bc8d7b122c47c431b863a0c6c39e46bb88aa) (ReplayFast.packedGroup 6 0x25405a82e109e2011a05ac00f0aee0b2c0ec81e1033a1e02006c48b0c76143c003857700ae003c23782150d3e053c2c8859303b20784278804d03561e04063848b00ae001c00780b5001a0d7c31b8161047a32840f780d107d5003624580070016003401e8da31aea124c43e82ee8193031c2458057000e0324074807f029a17c42f4846f193a01f2074c09716c5032602b800701922d8c2c6812d026e17c42f4846f00ba01f2064c0c900ae001c0fb85c90cb2187427981e113fe292a064c48b00ae001c6738d03065a143c0a588f500fe18ec32c81f501f234643e18750818f031c6cb800700ae003c6bc83131a5a03a42bb85a9042a076c16f8905032e0322074cc2f13b903965f388331781032604a8bd8818f365c35040c1889a1aea03ec1e103b608541584057800e030402b848b1af20ec202bc0c1000e015c3bb807d018e03242fd80468193001c007855f064a135c1d840c787b6199c356407d801e001c02b832900fa032460381e1018e036e64e8df48193015c03e80c10a6614ec0ed80c70e9e1cba063c0070ac2340c260827080fb001c060800f00ae14dc2998951065214ec08c8ce70c66031c03e40b58c1617ec3c5407d8eee2d8c226807d0169031e351807d8eee01f2060c057000e039425384d7018e0304064813d01b5032606380c1026e050c00780070a6e14cc4a883290776176c31180c9054e209407b80f501022222063c53b02da340c13880c709161edc1dd85da81b7003c00385370a66254419487770182050c2e280da81cb003c00385370a6625441948777064a157c2b080c1028604f40728e1f0b8903962b0877701b71ed403e84fe81831ddc3db813f008d015e06080571bc1030602b87770c36184c003800f0bb204640ec81e10afe013424586670d562d8c4b484bf018211342b881730aee0c5432283ae81832d8c5d48bb516d6282442a8512816b100c41d40578916199c02b83ad0a9632845b183c880fb024437340578916186c00387b7025a04dc02b8535053e017461740578f6e04dc096807d03b6015c074407d8f6e04dc096805d88ee1e0202bc1db1bce01f419c4047905208244bd8a50800f122c00340279a0622946a0400780ba1484003802700ae011a02ec00700ae009c47c8e23008f02543794007800e011c072805701820eb43f683c8800f011c303813302520394003802703c2003c02e84c10a99017628080310d29011e02b8027000e003c02e80b519e6036c2fa8129026617b40ec81e102ee158c2bf803b008e13b4291850101d9036e02b80c1012a009c3cc40b580ae009c00386f91a050176060878880af0b44245805d00ae02d40ab84a8816b0174290805680bb122c01380071a26064c65c8741065a1caa02bc057065a34843c4405789161d0401387eb0f8621dc017c02101b9009e06d805d016a00bc02b8027000e122c47c80f301f305846cf823e81e7051c6cf8cc281bb09d41ea83d7108d036e05a805705ce030404a805d065a00bc01381c302a21ab415682ab01b6122c4da842f1496210a06dc057004e001c22a8b9f0d32305a02ec0b5065a009c2fa85ed00ba187c32f81c3016a03041968057000e18b46cf809480bb030405a85ed0bea23a42ea8027005e17f43c5832d00ae001c291805d01b610c435681c281b7003c3c483251a42070c2b38983085e076c2298cf90895017601780b50182148c2f685f511d2175401385fd065a001c06d805d06ba05440ed40db8d860ea403083b716ed03062908b391c4502d601780270e5d00be06080dd005e036c19680f30d5a037405a814311f20304013800701f22e7c35683fd00c2210c40e80a709420e9c1dc837309d503e61cc878907820ef44c1869881e7009c0e180dd018200ba06ec0db0182015c01380070bb60b9c15588970385036e48e80b58182015c0138007091602d42fa81490dca225c17340b58182009c05a81490c06173446286b30dc902d602b800f0bda02d423780cb8b160b9a05ac3a30eee009c05a88948183148431e86011b421522039c0970421015e02b852100ae001c03982e1001e02543bb863b0a36148c08b85e10baa11bc25781970e6208040654073804e070c013800705c2015c29080730b561b9444a832d0baa09ac00a80b512d2076c6d48d8e816b009c4c5407383ca015a02ec8bf001a07fa02bc00700ae16ac03980b500ba122c31d800f01821aa202ec00705c218ec02e84a704da02d441b80270386008469083c8816b1af4003863b00ba0b840138d5d09e22622039c0570b5618ec02e8007001e358403987d30eee170416f85c70b92120a039c0571ac216ac003800f016a122c03980c1832e086205ac63b00ba001c17080b504d6260c2da40b5804e070a039c8f9047608fc04f89d480bb17346e1405791d6122c65c4027804e015c03988eb00b902262b181da80bb009c2458073123a23e4003805d05ce388c0ed8c2f012a0aa4377407380e625cc013848b01ca0ec2039c027123a017400380270916247431d8129026603941d8889b084a006c24d80730d060eb2039c0a706e2128c6b5405d89f234b202bc0b5069d00c60258d2c804f015c003800f0232122c290851b0a4601741fc808912961d040608227004e18ec0bf89cb042616dc0ce819705761664416809504ce01cc2b280310c5d009e00380c103aa))) (q (q (ReplayFast.packedGroup 6 0x1b2c4248631013a0e0c41a409b803a17ec0038073100e0be4041869300fa128c2b0826f1142062415481a703c202041d3408380fa15dc00e800700e6201c01389410ac209bc17c85fb0be217a404182a9056e14f468888e900de1cb426183d10b8a25dc4cb40838aee201c4a0856104de0be42fd85f108fa020c063823b05fa167c04a81d9195617141e84083900e187c6e2816f047200e40b382be80fb009c2b08007100e09bc2f885e90312160c066869e803b0074013c561000e201c0c4857d004e0e6402089b30f11009e2be8561000e01cc403826f114217ec2f885e903120e9c040807d0cee009c1f68c2316ed009e1c7802680fb0624040857d0ac209bc2f881db056e064c12a811e80f70764155805e80e7001c2b0880704e1017e0be84ee804f083c4884019801e0bca006c22304820c52003c00d00de009c39682eb000e00642e6807304290066006806f004e1cb4175863b0032017c2868007001e07e433b85790b5201cc23785e701c901ce02f80190d4d017e006806f004e1cb417580070032003c0fc85a9019a031a013c019001a001c013832d0cea01cc2a5806f098601ec3a2805f092e1ae4690854280f7003c3218329092d009e0068019004e01ce3848676804f001c006867500de006401387450ea2026a02fcbb509862ecc2a5846c804f006431d80270916143a013c00d000e19d400c863b0a1a15e41f0883309162bd41448bb0803b135c70f4019800e17e42f285ef0bee00340078019029a31e400e82e305d6094c3298579053e13446cb8027183e22dc195401d800e17e42fb801918f20534006806f09a617942f7800f0e5a109c33488a509ee00742b8896d08ca27846a08027187a018c45b80fa803b001c2fb85f900320534006806f0e5a109c269874508a234e44f087031946339c07d4019801a01bc00c801d0e8a0e8c3bd401d801a01bc00c872d000e134c2f285ef001e15e42b885a703a602646e04019801a01bc00382eb0dd60e8c2d88de2801b001c006800f003201f402f8d0300e601ec0988127007e22dc0b584b90af2007417382af056637a43f7407b80e601f402f8019000e00342fc807b0106113429086b31159020e2b8846503b101ee039807d00be340c003800d0bf201ec2b085ad0eee011a03dc52109a617e42f285ef001e1acc023865f064a1c82039c07300fa017c6818019000e00342fc85f702c2052403d803f0a42146c1ce8095104a020c12283c88107134c2fc85e50bde17dc00780a9029e11bc19480d080e701f402f8d03000e003426985f90bca17bc2fb800f073a2094041809f0146052441680730a42146c0a788e901a1020e03e805f1a06001c00685f90bee003c11e80b50642020a03ec007001a17e42fb8c7700fa030430f823d000e00342fb85f9029a31dc060807d0032032a026c1d903c2013442d40cb8ab6187c26985e50bde032c00e85831b2e076434f885a803b06b41fc85210af210a4359801c8197003c2d480ca8183001c00685f90bee01f468185e50bde11bc3bb80c10ae215d442f80d188aa0392060c007001a17942f7846f0eee13b42fc85f7029a01f468188b718f2134c00782c909be07640ed832b05ce16c420e85790926039203ec007001a17e42fb814d09a617942f7800f00f90066003800d09a617e42f285ef0bee003c00c814d00c601f627e807d0ac231ec2eb81fb09be14e46f4898c80fb003427e80070bf217942f7800f19ce16640fb807d08de0c84452407d89fa134c30f855b0906175a00cc007001a17942f7801900fa04c409380c102ee14840ec85e5001e0b9c10a80cd86521e22060c00700fa003401f839d104a017c68188b7004217e42fb800f0a36162c04b848d0fde066c189895101c901f6060807d000e00342fc802109a6003c28d81fb0f120c94064c561008d0306003800d0bf2017c681802111b6011a03ec5210019006602f8d03000e00342fc85f7016a017c003800d09a600fc00c807c816b134c0078a1d029208f43f98315032a025c04c855f0ac21f3a03ec0070bf201cc17387c30dd101ce26985e50bde003c28d896c80bf001c00684d30bca17bc0078d43118a13f44b68ce70ac2175c0cb85391b9d015e5d18af905062a02006c05f018202d403e8007001a15e42458057044a15ac00780c9019a34fc3c4867d01321624063858d0e461d4415d842305ce01cc0a4894d027103260038579019203361ea87388193001c2bc80c880bf001c006857900fa259406080570192017c3c440c994961b3422b84530612031a02fc007001a15e403e80b5044a259417a86850182015c2b5808b00be19f42c480c70b1a1c8c3a8807f0826114c17380cd129a0d8c0f887811b91017e3cd805f0f91031e2f885e908dd030603e80dc816b00bc03ec0571c45007622689c6801b015c711848b00ae001c2b580c701920034068801d061e0cb42f8846f00fa162405a80c10cbe075434086e6816b113411286270f3d0076064800d089a001c32c80c7091605340a480b5112e1acc17388fb19ce158400e8582816b003406480c70916015c0608047029205340038659180e34e411f84d7119e0c2c05a40d1800e19644e6800f0bd21734165814d0292135c47d86b3008e1ab405ac5c510850036063848b00ae001c007863b0aee15c4287800d0bd21724165814d0906) (ReplayFast.packedGroup 6 0x684077816a811304f4098813f01c6340400b8127037a04c4093813d01c6005c044898081e318fc36c887b0a8e15cc2bd801881c700fc07184c101e2025c6bc838081e3025c01f813d1a121d1a04bc2bb089e0aec09e803f1a12049c04b8c65000e0c4c22a80bf012a1ca423a40bf8db2152a04bc025007e342409e8017024e04c43358455012e03c40b580a7082a02fc2478b5903520cac17141a985c2076c1a5823105e1069e30a864c8343003c31587888047008c0ca84b68313268c14d895882c70f340c4407580ea31d20a3c5ef028d030629780c08007058c0014135896204d20c8c8d5137d063600b8838831322743144185804226da0c1c2c312710606010876082ff1f946e94135894604d2080c06f02020526007803b1c1e34b4009804b009e01240128415068613e40a480e70a32147c6a089c900c6114c0bf8d3a82931e246918d41029105fe29783ca82f310943ee417784f60a4c5294175805222e413c82d8815302a41eb825e82e71d2433d835082df05bc5618aa907f62ada0b7cc510812285a088c00f0f120e342e9811109460d641d4816f0c36309422e88a10d8d05be1c6858700a605941f24111871a04440d883251366250c1ad84990cf60e9a0a5c325011e052a0b6c97908f901fe03f8b9480bf017c198416989ae235a0adc4fd104207ca082c5e3020a24ec57d415785ba0cd40a1406d80da322207ec3d505aa03f439e83d3063e34f425e876908d21dac0ad876e821f34b408741239b06048c101821b1405050e0a181570a961e220afc69b00dd050e0a181570a96055c36680dc82af05a43c48169073e0e8c0ab815f08220e5c01e83dd04c20f2c3c3802110b105a60af8d6f073e13540b4852f06ad05a61cb8cf90779057e1cf8397074605a40b6815e82d305a43c4416d8dea34b20b4c16907460e7c0af41698a32055c1cb84d5002e35e420d8e21137a06dc1e5802109ea1cca0afc1911781055e01e8cf90982057c0ab80ab117e31bc2a5871b004205a41cc814d07161cf20b4c0210982005c1f4883c82bf22fc00b8395074231bc2a583e90d9a20f20abc03d18c5053e0558dcb051e09e457f4031809e00c20a5cc95101e0d12068c523001e352c04a80d1036a11ca068cd4b012a08d42fc85f70ae215d460d814b0ba603420a5c0950369051e24e846481f3179407c411787be11f205bc5230a3617f400b80b70736121423f85f7022e224c36e83490c1a349208bc5230a3617ac2fe80170be602dc1f683a5090a11fc2908117028e0d246518c2304ca07cc0a441478bfa14841d280b7002e148c28d85eb0be60fb42c5892f0caa051c0a4c06301b9051e11a8462822f25343c440b78a42148c28d80b70bfa005c2fb8893058d02de09c80b70bfa005c2fb81170fd5051622a813982721b120a1c39902831bd44b44139985a2a4c4d4837919f23082096c335021d04a60228332823f09ac21b826e82330aa42d741058522189207dc0210f6102b6016811d015903e62f7846e81e72a64079837f151d03ce079895d15320de467c8a9081e70e1454c40b7890a1152036c4b50425011633b854b04ae01140368400808b19dc12b800f0eee00842a783cb00de352c4438d211a460f044718059072e0e7407b812507021e9c13284390ef61d0c189804506fa1b840df409d82821c7a045c5a9018e15c42bb831480eb0a5c140404d809a027c476404d92d621844ab4011800e0044026808b0586113419880748117022c07c82c30a960f740ec819b031a004422680210e72237467487bb013a042c28c8965024a0994410830d061e078c115866f0cfe218a045c0110f85013616180110f86013407c800703b22c1407d854b0ab218444928581094a061415e848702c6057c0b3878b041a025c0fe404d802203e4161800f000e187c3e18581125e013437b882c809b14c416180110f761f0c39c804d0a5603e43bb85270c3e02740ec81e1031a016c11786730ca2152c0c28225057a02dc045878a809b00440038d06802303e4161800f0c7e152c36c80fb002212bc25984a70df61c4c2b0855d009a03cc126404d971618fc161804c8023003c161801081f70b0c07d80f8820322ac0ec40fb83b222ac0f040f98a960b0c3a2863f0f5216543298c5d09a6165462e800f07ba00441288561051903d6061888481e71e2c6b3848081db14443d080d90f5503a615d843081cb031c0c140cd8132025c27083670756008a018c0490789009664e80311a5a012401240cb801e248425d83911242111c0b38e248183003c1be40b5803a1f82056c0330c9235b2054c24904b21e5c235879c814700ec69684f901bd027e1478490813700844a7405d8072327469481e700b9020e266895280fb01fc69b407b84b61cfa039cc0712dd009e346824e803b17e4013801d0bf60ec2013c02700bf001c1974027804e158426b818905e6388a013c2f9003a2d8c06e401d8ac2001c403826f0be217a40c4801d004e15dc3dc4027800e201c00e80730be214542b0826f11420bec01380ad056a017a039c5fb0afa0712013c01d00e60be435885f1000e14542b0880704de228417d85e90b061bf426b807b041e165c4cb401d800e01cc40388a105f2022c2fd80271282007403e857701061a4c66a80951bba1714360809b1bca11f440b82d708fa1fe440b88150eae)) (q (ReplayFast.packedGroup 6 0x2a1c08c826903b6021c092404980460154012800311ba01ac28f8519001e0b9c024806300da0e94004836b026101b61d4817f017d018e3a580f7089232641a98ddd019a2382024c05505ce008c012806b0a3e001c001845308aa121c0248125003234d40cd859b01d10126173845301ee1154007810307ce06641c980e8804701ac011800700920e741cb800b004a0e6c02a83dd00a201ac00383cb00da0bbc0318c9d00f301cc543406d804a01ac1cb805507360f7408684611b721c4202ac0251a7631843bb806d0d6a0152036c0251a761ddc63087d480ab015401286d900060ea40ed800912d10156012800307ba1b640048084809301240c04051804a008c6a0800300a214b469d89751bd101460118d41000600941ee80130a32141c36b812506da01444b48de9010a06ac08189c080a3009428c80230a0e1b5c6a0801306da04f2024c02101f603f42dd4023804a000c5c580231b3e1ac2011c02500062e2c29880231b3e2332011c02500d6008c00480031716147c1738c2f0452064c696816703da024a011c02500062e2c298806b001e26e404c8023098230ba00dc3970d2613f436b400b804a14bc69d800300162534173400b804a00240058d2d002a14bc69d800307ba01ac00382e700361154229856d008e0bfc092401b804a002c0048d2d12d2000c2978d3b05ce147c28c81d511ba01ac003801b0736053451380e505420c9c388401b811e06d44de401589fa1252005c025000614bc2a78d3b00d6001c285801b0016350417381db07ba0aa430783070029006e012800303b614bc2a78d3b07ba002403580070a16030400d8d4105ce0aa4123860f002b1ca403180b30ee61dc40bd876c8013004c00180490012076c0ca8d41033a066402c805500a2005409e8025000604940ed806b0a3e003c644839f00da158408f81a704d60574099842f180e0cdc3bb81b080db00941ee806b000e2a1c183872906f50126024806d004a1084173406d804a000c0ea851900d6147c024804f001e001c17081531aae248c1328b4100be1ca4229899280930124012800303aa039c027804b00260024035800709aa32241ee88dd0a32248c6a089190aa601e40368d5705fe0994394814280f3009400181d511ba24641cb8141073e13540a48423182e34ec3bb83cb11ce01e423883b511a501b601284d50a32003c173863f00d902165c5863f05c2216a035c0250a4201ac19a82dd0e320b7419a82c3004204f439e89b11c42068c0e0406b8746055c035873d05860b7419a80b316ce1db2035c00302ae076c1cb802100d616141f189aa80d7008426a81b103d60564377402580d60e5c0128091000610d404281da812301ac1cb81410f1101ae012800f0c4200bc0358789086a17e406886d31c420322042c789004a119406885750abe02444d34025810a03743c48025073a0274691850702150276042802f000607545e54025810a1e24012802f0782027408980df038605443838608813b13f46a1874f075202744c44113810a0374012800303b60174085c77d06fe061206fccf5013a0ea2042c00f0f1213541cb808501be0594052802500be042c001814103b5042e1e0810b08e613943838304821730040e640df8f12003c26a8397192a0c942a985a5000e14dc27b8085004a0e7c1d183b301ba00bc02f8ce1199a01e623881c30fe2234c1a9829b15aa2bc457a8079191a2132042c789072e0f0426a8025005e13f445d8d410e9e001c005801b01be070a012c02509aa0e8c1cb878901ba0f041cf835700c60a6464a40258f1200bc00180dd00d6075469186e51a5a009464e803100c501ae0178bca80cf0e0c5064047895e066c09a4003837205b40de86df08fa1834001851f0a320f74128847d00de0ba4139819f13d5000e0de86df08fa05b428c804700ce2e4c0f98d41022605f4001816a80cf011c0de83cb02da148403383a5066a018a033c1bd0dbe11f430683cb00d60e8c0bb4047837a1b7c23e83cb02da0f74023806700de0694154815b0245019e033847d010a01ac6a0801305d6307c69d4085826e1b6a035c47d008a0ea40c2806b070a0812033c47d0c1a146402280850216017c0318067074637c2023c3cb02da14641d28047010a04bc0314047890e1b7c23e816d07ba01140b081a505520abc095813b008d058623e816102c618fc0db41bd82da3184175416d8f1212240b681b9872e011421e41b780de11540e841238c960e8c09141b592360dba0d2c1a50c7e0ba20d8c895070a24c2091c2cf070a048a0d4c04512b2263c14189668343206c1ea875a82e3105c4cf413d82ee352c0b8852f027a24440d081d516ee34ec0ef87be834305dc6a58171122214bc69d813113cd05de2008b7682e302545bb413182622dda05fc0bf1222327401c8b770eee13041f58094817f24445bb80bf026227fa03dc07b0fad04fe3ba884b04961e0a09ec06f122104c601781311a96003c48887af00de383c3bb88dd1232039c2608c9d004611542298167091e00e42078790826324443d78e0f012a152c46e845305ce2d04491412781761164019847a81e335bc0f040a38982028a018c507131a00c2077c51102e103a607483a881c7114c09c4097800e0c6a044c2d902ea0a440bb4017812e038c04482eb01e20b8c09e8131027e340400b8127007e) (q (ReplayFast.packedGroup 6 0x15c42bb800900b100c631d84dd1966249c0184059812e17ec0128579000e038402c80aa8093001c2bc80e0804b009431d80490af21a7c16280250092085403640498af215c42bb801900920182028c5710aee0022012c0070af217342f480510bca186c472802480a30c4418e87d8801f008c3c440098012003a018c57700a1004e009803080b31e9402ac3d701ad013e2158159085d00f6004802f00b2002401e806f09a6169431084f31176013c1d285d101b9013e02a807b009e002401e806f004e1e04031406f8006016403c85b880b300f402c806f00ee01e601380030bbe2f2c08086ec80ef0024017405980ee002401e867b00aa2e44053809500b101de0048077005e016203bc009005e0154001807703b22d6401e808109a601e2040c0090a4a16942d9406f8012163a02cc0270e210156013813c807b00240178027027a146c291800300ee07646878055000e02dc04080090f1200f42ea80030f3100f600181d909ca00f402c8d0f00120d5c0378ca304ca0cba040c5230012000c2fc8465028e15843c4853b01a22434180407980f2078203dc027179501e608086f280ef00240b6406f8a7636d2036c4f30271017e061805e801f003c22f4023801e008a028c00f00a1018e007817280b7003c0454055801e0c0a029c00f010101260078324808f003c165403d801e0b2201bc07b10a604fc06c8318803700dc2ee8407003500b600881a080530a445fb4027801200f2012cc6f0015006e0138686802b108c0b440118a9600260088009137a0e5c09e40118a3e0f2c010801500062374445878d0b461b8c0088bc1016a0024036813c802b002409e8009072e26f4012800303c2130c36f4011802a063a004c01100de00240018b5903761b7a008c009000602e2004c011000614bc00d804f00de34b401484e51a1e009469d83dd024a185c4ff83f90012158420f8ca30f8600b418781150f8606b407589c712260dfc47b402d829a046c381873c8013000c008801b0052148429783dd13fe130464e86171a1e00940278d2d001204b2012c05b004900a6014801b80c614bc29080110006006c5a181af08fa13541d1839f03d60e5c69d88dd1c4a059c1aa88230f86252439d401b8022000c0c387cb1a4610fc1b08641057a348413281248023000c0088944802b0c8c1e540118022343c01640118006006c1b4894d002a004400780471932328c152856700920b2427d8e2502ca33dc13840498006237449784d3021e078200dc003005a139402c8d0f16b235fc3d680a7003638941c0800f000634b421687c302890046008800312890046001802d1a1e00443d68c99134e0e5c09c818b105d00465ac852f08861754001801106690026243800f04860024060882d0786387426c84331af610c201ec39709aa000c01e835d03c2045c244403d807a1b8c1cb851b00a6000c00784d50846224c0248cf9007a1b8c1cb8063000612244bc81ba8093104426a800f00920efa029c03d06b60e5c1cf86e3001e1354029847301a20ef41f4863907de18d2029ccf909aa003c01e851b0dc60e5c1e0805300060772029c4e512fa2044687403d872e003c26a85a50e920e7c1d1803d00a60d6c3c489b3020e3252029c39709aa0e7c01e83a30b4a1e2464a88c106a900f626a8397073e01b433d85a5000600f41ad878900aa014c1b2836312d201da01ec39f09aa0bdc2d28397007a119c68d8120807b22fc1cf8003007a01de0e381e1091101b6001806d09aa01dc1ae808480ef01dc00180890846003c0018077011201b403c814f0bf216141cb84d513da1d240a5878880ef35e426a81eb00062c240518076810b0784261848880ef000c4eb406d800601b403b8d79161101de03685c311ba0f7400780031af204142b4804508f2078419a81010023004409c406d800601e40a7808900da01da03cc0ff01e60a5413f8afc80ef000c04488dd0bf2160431f8d3b09921d743bb80f103520e14427406d91ba000c21184191116173c2fc892506b6032c19a801101c500966b7802480d71ea430f88cb09be060a026c191138900ce34b84c6805b000c0ec40298006279a012c003009a05e4016806d009a00b414d817900d601e40168179005213544518003004a0a3c614402582f200a41cf8003004a0a3c61a402582f200a426a835d07f2000c0128021013e2eda016c06b02f21354451835d072e01e401e839f0746000c0168b4b167e11640ba810902821e1a016c179005a297467c837914b100b61cf8003005a0a4c58b402d805a01dc26a835d07f2228c1cf8397000604741498b130d4a049c05d855500661a74324865d011a0f3c1c340798746000c03c89e3139e0a4c4f940798746000c03c809f145101e6001829b00db027c079406b82f20e5c0018cf900d601b414d8aad06f22ac2036c09f184d01ae59a837916790136001804d09aa07aa031c00303c1017e00b865680ab0444054405186520b7a024c1671392114a012c0bb0159008e19480c680171e4c1ea886c801302941aa80a11059000e00183a3004a01ac003839f004601541ee80510a3e00244b4800b1ad601e40c6400b804a01ac0018007073e0e8c004896900aa0f7402880790299000e035802507ba008c66f80490046000c01283dd00a201ac003800f0a5e002c1de8e25002e0264049862b00be) (ReplayFast.packedGroup 6 0x6401e800300021634005803900d2006c009853b042d0006001802100ba0002001c0210006005400881c28007001400180090e0a200401080070fbe215400780150b0200341fc84130d0e1a2c32d828315e236dc6b940118d9a001c008401596c61b34001889e8023008400780051b5e3372004c011001200142d886cd16c6115c281889f09e600540f080db03b100560c1823300d500460018005050e2d8c36685a10042003c44f800d000e00442ab87df038618bc6d783470de200cc347400d80420032008c50b0fbe005400883f90a16101c00f8017003a0b9404d401f8a161bc200ec50b0706293200bc0211422088443a8bc0802b00442858801081a1f7a008c50b050d0036572821f140d001e003800b80420002003c021001e33e45268007043e21e2003c379141d001601e8a4a8007002c0038003000a01540084003800e005400180270b1a01fc36640038042002c00a800d000e005c5738ae915d6000c10e820b0d1201f41c18966802f00840058015001a001c14a8ba700061634366807d0e6d0056010800b01a6001c00e85f900ae213c00a821f040e0a0c5b48a0700fa01fc4c78383103d005601080170d9e001c00a88071142008400f80530001007e00e80210016034c427801707f2207c01a868b0cb62b942fd8af515de02f457884130016034c01086e6802f001c010801d0016034c42785f9002e015a00ac00b003a0084069800d09fe213c2fc8057000e005400bc53f002100562fc85e90be217ec004857d0aea00541d78423149500565b187ed196a14e4173400d84f20a2c1478ae9003a2b92005c00700160054006802a802b002c01080f3002a294413b828914da00740554015880a002e001800b1002002c0108003001e001c528820714d201f403f870c8017001c00b800a801b001c4aa800b800a0382000cbcb004e02c40058001001a0cec00a89fb031100365e58027000205c40064001979602c40058027001e0e1450a80af0676007c26580150986000453f401f870a02c45e5802700160cec00a8a7f053627ec5fb400b93fa002a008c01106ed006600880dc802f007c6bc83130e21002e00580230032009457b8017112900960058023070a259c00b893080330e640a0801a8017004401180030016006406e400b801601041cc83a1191210bc00d80cf0385002e00883a1136a0d6400580251129008e0af8023005a00a45d9402d8022130c0f081a1004b009c29f800e80472bdc013800f0a7e057c0064005807a001c026802d004a008c1ad8485007a32e400f8005038601cc0348cf911fa012c60b402d804a008c37986a3008900ae4a28d1f03c100960088023084a106c2428007005e013c3774023807a008c495848508560aec1d84023804600ac06285bd004900ae008802f115d009601e8866804700f4116401f802200ba002cbf7003e0dfc5eb4001843e0bb43e880010cca001406a864700c9007e5fb838506f2268c67c88e6803700443c440178626006c336864f002e3884001800f003e087c3ef872718f9007e189801b0cda193c00f8bd7052e028c5dc401f8a120fe44ec40178076000c00b801901c2232400f401b8006003c1898015007e005c00c8a0101c2232400d801f87f214243bf401b802e1afc02f83130efe2c0c00f88df00460a1400d8b6880470c4c2a8401f80ea11d413e88b8802b003c00a80230ad60a4414b801f128e18bc5048a0b13e236bc5068a13080e006c28489f7036603d44fa401f80460a142b5801f13e22e841c283c6803f008c1428291140a007c0d6847d111e072a00fc015004600ac00782ed0cc2329c33186970cca1a4414b856b0996265c39b8daf0ce217741518083003e2f4c3bf849f09d20fd40e4856e8047008c4d1838517ed008e6bc8bca802b003c10f8015050e229c0eb40158ad6003c63e809b043e18bc4f88066801f2fd400a89a1001e2fac7108bdd0c9e0dd45ea4019802e00fc67a80710b190056007801517aa35e45fc804315f22fac21282851a122e8a00ac38317e9003e5fa8015001e141200acbeb15f20064540829b00ae00545fc4019976a2a041478af8801f2fac0078af9150235bc14d8bf8801f2f541bf8bf4801b0784261802c801300f400c800f0b6207842618049001215c42bb8579000e18ec011860509e6007400680ed00d603ca011c019001e16c40f084c3009200942bc80070bd2173418b80ef0155003e0248009004a15dc2bc803d001e17a401180450252387c48340238aee003c02385cd0bd2006401e804900a200240128579000e076c0cb803700c6387c199400f803200f402880090aee15e431d860500b2016c00781ad03c2076c04a85a9042a15fc70f80230c8a0552007c009007a18ec3028051006216a40074031808a006401e804900a215e400384c3006203b41ff405b8012006401e863b0c0a016c4eb40598092014400c8009004a241c02281e100b6018a018c37714f5006600c80070062169c07c8d6f00121bfc1d840318c3600646b780310279006600480590ae215dc00c800d004a15e400380e100c2018e04a890680c315dc2bc835c80b315dc2bc835d0022001c2bc805901c20094004821509820fdc499816f007a2afc1bb8541120d01662bb8579185600c41ae813c8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19651 : (runProg 6 (evenMask 217) (s19651,get4 s19651 0) p19651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h26 h32 h36 h40 h44 h72 h76 h82 h86 h88 h90 h96 h100 h102 h104 h112 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s19651 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5206 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1080,(R Z6941 u44 44),Z1080,Z1080⟩,⟨Z2144,Z7577,Z2144,Z2144⟩,Z3225⟩,⟨⟨(R u65 Z227 65),(R Z5974 u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1295 26),(R Z7093 u88 88),(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u102 Z2383 102),Z3615⟩,⟨⟨Z618,(R Z6394 u88 88),Z618,Z618⟩,⟨Z1482,(R Z7217 u82 82),Z1482,Z1482⟩,(R u113 Z2739 113),(R Z4282 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6776 u116 116),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z7434,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,(R Z3014 u90 90),(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5319 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1096,(R Z6977 u44 44),Z1096,Z1096⟩,⟨Z2175,(R Z7655 u44 44),Z2175,Z2175⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z341 79),Z6098,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1355,(R Z7123 u44 44),Z1355,Z1355⟩,(R u49 Z2524 49),Z3742⟩,⟨⟨Z691,Z6534,Z691,Z691⟩,⟨(R u32 Z1514 32),(R Z7239 u82 82),(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u102 Z2793 102),Z4638⟩,⟨⟨Z961,(R Z6804 u88 88),Z961,Z961⟩,⟨(R u102 Z1968 102),(R (R Z7498 u88 88) u116 116),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3071,(R Z4904 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5399 u86 86) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1181,Z6999,Z1181,Z1181⟩,⟨Z2225,Z7703,Z2225,Z2225⟩,Z3318⟩,⟨⟨(R u65 Z437 65),(R Z6186 u82 82),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,(R Z7166 u44 44),Z1393,Z1393⟩,(R u49 Z2543 49),Z3864⟩,⟨⟨Z716,Z6713,Z716,Z716⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,Z2872,(R Z4760 u72 72)⟩,⟨⟨Z981,(R Z6851 u44 44),Z981,Z981⟩,⟨(R Z2027 u104 104),(R (R Z7517 u44 44) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3127 63),(R Z4988 u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5832 u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1248,(R Z7052 u82 82),Z1248,Z1248⟩,⟨Z2344,(R (R Z7788 u44 44) u116 116),Z2344,Z2344⟩,Z3491⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z6282 u116 116),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1429,(R (R Z7199 u82 82) u116 116),Z1429,Z1429⟩,(R u113 Z2634 113),(R Z4038 u72 72)⟩,⟨⟨(R u79 Z744 79),Z6747,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,(R Z7338 u44 44),Z1808,Z1808⟩,(R u113 Z2947 113),(R (R Z4784 u72 72) u86 86)⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z6904 u82 82),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2108,(R (R Z7541 u44 44) u88 88),Z2108,Z2108⟩,Z3200,(R Z5174 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5254 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1084,(R Z6947 u88 88),Z1084,Z1084⟩,⟨Z2154,Z7596,Z2154,Z2154⟩,Z3229⟩,⟨⟨Z244,(R Z6018 u116 116),Z244,Z244⟩,⟨(R u26 Z1299 26),(R Z7104 u116 116),(R u26 Z1299 26),(R u26 Z1299 26)⟩,Z2393,Z3620⟩,⟨⟨(R u79 Z646 79),Z6414,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,(R Z7226 u82 82),Z1496,Z1496⟩,Z2750,(R Z4310 u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6784,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1894 u38 38),Z7443,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3018,(R (R Z4879 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5325 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,Z6981,Z1142,Z1142⟩,⟨Z2182,Z7677,Z2182,Z2182⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z349 u72 72),(R Z6114 u88 88),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1369,(R Z7134 u116 116),Z1369,Z1369⟩,(R u113 Z2528 113),Z3762⟩,⟨⟨Z703,Z6562,Z703,Z703⟩,⟨(R u26 Z1519 26),(R Z7247 u82 82),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u63 Z2815 63),Z4730⟩,⟨⟨Z967,(R Z6824 u44 44),Z967,Z967⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z7502 u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,Z3101,(R Z4924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5415 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1188,(R (R Z7028 u44 44) u116 116),Z1188,Z1188⟩,⟨Z2240,(R Z7730 u116 116),Z2240,Z2240⟩,Z3372⟩,⟨⟨(R u65 Z447 65),(R Z6202 u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1398 26),Z7172,(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R u49 Z2547 49),Z3875⟩,⟨⟨Z720,Z6719,Z720,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7288 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2907 u88 88) u116 116),(R Z4765 u72 72)⟩,⟨⟨Z985,(R Z6878 u116 116),Z985,Z985⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z7521 u88 88),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,(R u127 Z3152 127),(R (R Z5052 u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z5843 u112 112),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1280,(R Z7068 u88 88),Z1280,Z1280⟩,⟨Z2351,(R Z7845 u44 44),Z2351,Z2351⟩,Z3498⟩,⟨⟨Z512,Z6310,Z512,Z512⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z7204 u82 82) u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u36 Z2664 36),(R (R Z4058 u76 76) u86 86)⟩,⟨⟨(R u79 Z754 79),(R Z6751 u82 82),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1812 u100 100),(R Z7398 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2961,(R (R Z4792 u72 72) u86 86)⟩,⟨⟨Z1048,(R Z6908 u82 82),Z1048,Z1048⟩,⟨Z2113,(R (R (R Z7558 u44 44) u88 88) u116 116),Z2113,Z2113⟩,Z3210,Z5184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5289,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R (R Z6954 u44 44) u88 88),Z1088,Z1088⟩,⟨Z2164,(R Z7638 u44 44),Z2164,Z2164⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z271 u38 38),Z6038,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u26 Z1303 26),Z7109,(R u26 Z1303 26),(R u26 Z1303 26)⟩,(R u63 (R u15 Z2420 15) 63),Z3639⟩,⟨⟨(R u79 Z657 79),Z6454,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z7230 u82 82),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,(R Z2777 u38 38),Z4482⟩,⟨⟨Z941,(R Z6794 u88 88),Z941,Z941⟩,⟨(R u102 Z1901 102),Z7459,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z3049 127),(R (R Z4885 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5356 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,Z6986,Z1167,Z1167⟩,⟨Z2187,(R Z7681 u44 44),Z2187,Z2187⟩,(R u63 Z3269 63)⟩,⟨⟨(R u40 Z368 40),Z6146,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1376,(R Z7149 u116 116),Z1376,Z1376⟩,(R u113 Z2533 113),Z3813⟩,⟨⟨Z708,Z6594,Z708,Z708⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z7255 u82 82),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,(R u127 Z2841 127),(R (R Z4738 u72 72) u76 76)⟩,⟨⟨Z972,Z6829,Z972,Z972⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z7508 u88 88),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,Z3113,(R (R Z4937 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5490 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1193 32),(R (R Z7039 u82 82) u88 88),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7756 u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3397⟩,⟨⟨Z455,(R (R Z6222 u82 82) u116 116),Z455,Z455⟩,⟨Z1404,(R (R Z7183 u44 44) u82 82),Z1404,Z1404⟩,(R u49 Z2551 49),(R (R Z3974 u72 72) u76 76)⟩,⟨⟨(R u15 Z726 15),(R Z6726 u44 44),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7292 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z4771 u72 72)⟩,⟨⟨Z989,(R Z6887 u88 88),Z989,Z989⟩,⟨(R u40 Z2040 40),(R Z7527 u88 88),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u127 Z3163 127),Z5066⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z5863 u112 112),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R Z1286 u90 90),(R Z7084 u88 88),(R Z1286 u90 90),(R Z1286 u90 90)⟩,Z2358,Z3538⟩,⟨⟨(R u79 Z551 79),(R Z6350 u88 88),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1464,(R (R Z7209 u82 82) u88 88),Z1464,Z1464⟩,(R u49 Z2706 49),Z4142⟩,⟨⟨(R u15 Z762 15),(R Z6755 u82 82),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1817,(R Z7402 u88 88),Z1817,Z1817⟩,Z2992,(R (R Z4797 u72 72) u86 86)⟩,⟨⟨(R Z1070 u86 86),(R Z6915 u82 82),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2130,(R Z7562 u88 88),Z2130,Z2130⟩,Z3216,Z5191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5304,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1092,(R Z6958 u88 88),Z1092,Z1092⟩,⟨Z2170,Z7646,Z2170,Z2170⟩,(R u127 Z3253 127)⟩,⟨⟨(R u102 Z291 102),Z6066,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1307 26),(R Z7115 u116 116),(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R Z2477 u44 44),Z3694⟩,⟨⟨Z671,Z6490,Z671,Z671⟩,⟨(R u26 Z1506 26),(R (R Z7235 u82 82) u116 116),(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u102 Z2782 102),(R Z4498 u112 112)⟩,⟨⟨Z951,(R Z6800 u88 88),Z951,Z951⟩,⟨(R u102 Z1957 102),(R Z7490 u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z3057 127),(R (R Z4898 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5362 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1176 u88 88),Z6990,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2217,(R Z7694 u116 116),Z2217,Z2217⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z406,(R Z6170 u82 82),Z406,Z406⟩,⟨Z1387,Z7162,Z1387,Z1387⟩,(R u113 Z2538 113),Z3847⟩,⟨⟨Z712,(R Z6682 u44 44),Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7262 u82 82) u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2850 127),(R (R Z4749 u72 72) u76 76)⟩,⟨⟨Z977,Z6839,Z977,Z977⟩,⟨Z2016,(R Z7512 u88 88),Z2016,Z2016⟩,(R Z3121 u116 116),(R (R Z4951 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5688,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1200 32),(R Z7044 u82 82),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2300,(R Z7762 u44 44),Z2300,Z2300⟩,Z3456⟩,⟨⟨(R u26 Z478 26),Z6242,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1410 26),(R Z7191 u82 82),(R u26 Z1410 26),(R u26 Z1410 26)⟩,(R (R Z2593 u82 82) u116 116),(R Z4002 u72 72)⟩,⟨⟨(R u15 Z735 15),(R Z6734 u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1755 102),(R (R Z7315 u44 44) u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u49 Z2932 49),(R (R Z4780 u72 72) u112 112)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z6899,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u40 Z2050 40),(R (R Z7534 u44 44) u88 88),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z3177,Z5131⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5870 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1291 26),(R Z7089 u88 88),(R u26 Z1291 26),(R u26 Z1291 26)⟩,Z2367,Z3589⟩,⟨⟨(R Z562 u76 76),(R Z6366 u88 88),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1478,(R (R Z7213 u82 82) u88 88),Z1478,Z1478⟩,(R u113 Z2731 113),(R Z4190 u86 86)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z6762 u82 82),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z7410 u88 88),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,Z3003,(R Z4806 u72 72)⟩,⟨⟨Z1075,Z6934,Z1075,Z1075⟩,⟨Z2136,(R Z7566 u88 88),Z2136,Z2136⟩,Z3221,(R Z5201 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5217,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1081,(R Z6943 u116 116),Z1081,Z1081⟩,⟨Z2145,Z7578,Z2145,Z2145⟩,Z3226⟩,⟨⟨(R u65 Z232 65),Z5990,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1296 26),(R Z7094 u88 88),(R u26 Z1296 26),(R u26 Z1296 26)⟩,Z2384,Z3616⟩,⟨⟨(R u15 Z621 15),(R Z6398 u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,(R (R Z7222 u44 44) u82 82),Z1491,Z1491⟩,(R u113 Z2743 113),(R Z4294 u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6779 u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1834 36),Z7440,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R Z3015 u90 90),(R Z4846 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5320 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,Z6978,Z1129,Z1129⟩,⟨Z2176,(R Z7657 u116 116),Z2176,Z2176⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z343 79),(R Z6102 u82 82),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1356,(R Z7125 u116 116),Z1356,Z1356⟩,(R u113 Z2525 113),Z3756⟩,⟨⟨Z694,Z6538,Z694,Z694⟩,⟨(R u32 Z1515 32),(R (R Z7243 u44 44) u82 82),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u102 Z2796 102),(R Z4694 u112 112)⟩,⟨⟨Z964,(R Z6805 u88 88),Z964,Z964⟩,⟨(R u102 Z1969 102),(R Z7499 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3086,(R (R Z4905 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5400 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 Z1184 32),(R Z7004 u44 44),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2229,(R Z7723 u44 44),Z2229,Z2229⟩,Z3319⟩,⟨⟨(R u65 Z440 65),(R Z6190 u82 82),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R Z7167 u116 116),Z1394,Z1394⟩,(R u49 Z2544 49),Z3866⟩,⟨⟨Z717,(R Z6714 u82 82),Z717,Z717⟩,⟨(R u32 (R Z1630 u31 31) 32),(R (R Z7285 u44 44) u82 82),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,(R u40 Z2875 40),(R Z4761 u72 72)⟩,⟨⟨Z982,(R Z6853 u116 116),Z982,Z982⟩,⟨(R Z2028 u104 104),(R Z7518 u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3128 63),(R Z4989 u76 76)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z5833 u112 112),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1273,(R Z7054 u88 88),Z1273,Z1273⟩,⟨Z2345,(R Z7794 u116 116),Z2345,Z2345⟩,Z3493⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6286,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z7200 u82 82),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u113 Z2635 113),(R Z4046 u72 72)⟩,⟨⟨(R u79 Z747 79),(R Z6748 u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R Z7340 u116 116),Z1809,Z1809⟩,(R u113 Z2953 113),(R (R Z4786 u72 72) u86 86)⟩,⟨⟨Z1023,(R Z6905 u82 82),Z1023,Z1023⟩,⟨Z2109,(R Z7553 u88 88),Z2109,Z2109⟩,Z3201,Z5175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5255,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1085,(R Z6948 u88 88),Z1085,Z1085⟩,⟨Z2155,Z7604,Z2155,Z2155⟩,(R u63 Z3237 63)⟩,⟨⟨Z247,Z6026,Z247,Z247⟩,⟨(R u26 Z1300 26),Z7105,(R u26 Z1300 26),(R u26 Z1300 26)⟩,(R u102 Z2394 102),Z3632⟩,⟨⟨(R u79 Z647 79),Z6426,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,(R Z7227 u82 82),Z1497,Z1497⟩,Z2753,(R Z4354 u112 112)⟩,⟨⟨Z887,(R Z6790 u116 116),Z887,Z887⟩,⟨(R Z1896 u38 38),Z7444,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3025 63),(R Z4880 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5326 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1150 u31 31),Z6982,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2183,(R Z7678 u44 44),Z2183,Z2183⟩,(R u63 Z3265 63)⟩,⟨⟨(R u40 Z357 40),Z6118,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1370,Z7136,Z1370,Z1370⟩,(R u113 Z2529 113),Z3763⟩,⟨⟨Z704,Z6566,Z704,Z704⟩,⟨Z1520,(R Z7248 u82 82),Z1520,Z1520⟩,(R u127 Z2834 127),(R (R Z4733 u72 72) u76 76)⟩,⟨⟨Z969,Z6825,Z969,Z969⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z7504 u88 88),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,Z3107,(R Z4930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5451,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u32 Z1190 32),(R Z7029 u44 44),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2241,(R Z7736 u44 44),Z2241,Z2241⟩,Z3375⟩,⟨⟨(R u65 Z449 65),(R Z6210 u82 82),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1399 32),(R (R Z7174 u82 82) u88 88),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R u49 Z2548 49),Z3880⟩,⟨⟨Z721,Z6720,Z721,Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7289 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z4767 u72 72)⟩,⟨⟨Z986,(R Z6881 u116 116),Z986,Z986⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z7522 u88 88),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,(R u127 Z3153 127),(R Z5054 u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z5846,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1282 u90 90),Z7081,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2352,Z3500⟩,⟨⟨(R u15 Z518 15),Z6314,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z7205 u82 82) u88 88),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,Z2700,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨(R u79 Z757 79),(R Z6752 u82 82),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1813 u100 100),(R Z7399 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2965,(R (R Z4794 u72 72) u86 86)⟩,⟨⟨Z1063,(R (R Z6912 u44 44) u82 82),Z1063,Z1063⟩,⟨Z2115,(R (R Z7559 u44 44) u88 88),Z2115,Z2115⟩,Z3211,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5294 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1089,(R Z6955 u88 88),Z1089,Z1089⟩,⟨Z2165,Z7639,Z2165,Z2165⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z272 u38 38),Z6042,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1304 26),Z7112,(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R u127 (R u79 Z2443 79) 127),Z3641⟩,⟨⟨(R u79 Z658 79),(R Z6474 u44 44),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1502 32),(R Z7232 u82 82),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R Z2778 u38 38),Z4486⟩,⟨⟨Z948,(R Z6795 u88 88),Z948,Z948⟩,⟨Z1923,(R Z7481 u44 44),Z1923,Z1923⟩,(R u127 Z3050 127),(R Z4886 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5358 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1168,(R Z6987 u44 44),Z1168,Z1168⟩,⟨Z2188,(R Z7682 u116 116),Z2188,Z2188⟩,(R u63 Z3270 63)⟩,⟨⟨(R u40 Z369 40),(R Z6150 u44 44),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1377,Z7151,Z1377,Z1377⟩,(R u113 Z2534 113),Z3816⟩,⟨⟨Z709,(R Z6610 u44 44),Z709,Z709⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z7256 u82 82),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u127 Z2846 127),(R (R Z4744 u72 72) u76 76)⟩,⟨⟨Z973,Z6830,Z973,Z973⟩,⟨Z1977,(R (R Z7509 u88 88) u116 116),Z1977,Z1977⟩,Z3116,(R (R Z4945 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5491,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1196 32),(R Z7040 u82 82),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z7759 u44 44),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3434⟩,⟨⟨Z459,(R Z6226 u82 82),Z459,Z459⟩,⟨(R u32 (R u26 Z1405 26) 32),(R (R Z7185 u82 82) u116 116),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,(R u113 Z2572 113),(R Z3982 u72 72)⟩,⟨⟨(R u15 Z728 15),(R Z6728 u116 116),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7296,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2912,(R Z4772 u72 72)⟩,⟨⟨Z990,Z6889,Z990,Z990⟩,⟨(R u40 (R u36 Z2047 36) 40),(R (R Z7528 u88 88) u116 116),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,(R u127 Z3164 127),(R (R Z5084 u86 86) u112 112)⟩⟩,⟨⟨⟨Z194,(R Z5865 u112 112),Z194,Z194⟩,⟨Z1287,(R Z7085 u88 88),Z1287,Z1287⟩,Z2360,Z3542⟩,⟨⟨(R u79 Z555 79),(R Z6354 u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1465,(R (R (R Z7210 u44 44) u82 82) u88 88),Z1465,Z1465⟩,(R u49 Z2707 49),Z4170⟩,⟨⟨(R u15 Z763 15),(R (R Z6759 u44 44) u82 82),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R (R Z7406 u44 44) u88 88),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,Z2994,(R (R Z4798 u72 72) u86 86)⟩,⟨⟨(R Z1071 u86 86),(R Z6916 u82 82),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2131,(R Z7563 u88 88),Z2131,Z2131⟩,Z3217,(R Z5193 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5307 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1093,Z6971,Z1093,Z1093⟩,⟨Z2171,(R Z7647 u44 44),Z2171,Z2171⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z6070,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u26 Z1308 26),Z7117,(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u49 Z2510 49),Z3697⟩,⟨⟨Z688,Z6494,Z688,Z688⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z7236 u82 82),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,(R u102 Z2787 102),Z4502⟩,⟨⟨Z952,(R (R Z6801 u44 44) u88 88),Z952,Z952⟩,⟨(R u102 Z1958 102),(R Z7491 u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u127 Z3061 127),(R (R Z4899 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5393 u86 86) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1177 u88 88),Z6992,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2219,Z7696,Z2219,Z2219⟩,(R u127 Z3291 127)⟩,⟨⟨(R u1 Z415 1),(R Z6174 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,(R Z7163 u44 44),Z1389,Z1389⟩,(R u113 Z2540 113),Z3854⟩,⟨⟨Z713,(R Z6686 u44 44),Z713,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7263 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2852 127),(R Z4751 u72 72)⟩,⟨⟨Z978,(R Z6843 u44 44),Z978,Z978⟩,⟨Z2019,(R Z7513 u88 88),Z2019,Z2019⟩,(R Z3122 u116 116),(R Z4964 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5819 u112 112),Z141,Z141⟩,⟨(R u32 Z1202 32),(R (R Z7048 u44 44) u82 82),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2302,(R Z7763 u116 116),Z2302,Z2302⟩,Z3460⟩,⟨⟨Z492,Z6246,Z492,Z492⟩,⟨(R u32 Z1411 32),(R Z7192 u82 82),(R u32 Z1411 32),(R u32 Z1411 32)⟩,(R u49 Z2598 49),(R Z4018 u72 72)⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z6735,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u102 Z1756 102),(R (R Z7317 u88 88) u116 116),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u113 Z2940 113),(R Z4781 u72 72)⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z6900,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u40 (R Z2054 u38 38) 40),(R (R Z7536 u88 88) u116 116),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,Z3191,(R Z5168 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5958,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1292 26),(R (R Z7090 u44 44) u88 88),(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R Z2370 u38 38),Z3591⟩,⟨⟨Z586,(R Z6370 u88 88),Z586,Z586⟩,⟨Z1479,(R (R Z7214 u82 82) u88 88),Z1479,Z1479⟩,(R u113 Z2732 113),Z4250⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z6763 u82 82),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z7412,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,Z3005,(R (R Z4809 u72 72) u112 112)⟩,⟨⟨Z1077,Z6935,Z1077,Z1077⟩,⟨Z2141,Z7567,Z2141,Z2141⟩,Z3222,(R Z5203 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5219,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1082,Z6944,Z1082,Z1082⟩,⟨Z2146,(R Z7583 u44 44),Z2146,Z2146⟩,Z3227⟩,⟨⟨(R u65 Z237 65),Z5994,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1297 26),Z7095,(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u102 Z2391 102),Z3618⟩,⟨⟨(R u15 Z634 15),Z6402,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,(R (R Z7224 u82 82) u116 116),Z1494,Z1494⟩,(R u113 Z2744 113),(R (R Z4298 u86 86) u112 112)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6782,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z7441 u116 116),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,(R Z3016 u90 90),(R Z4876 u72 72)⟩⟩,⟨⟨⟨Z35,(R (R Z5323 u86 86) u112 112),Z35,Z35⟩,⟨Z1130,(R Z6979 u116 116),Z1130,Z1130⟩,⟨Z2177,(R Z7662 u44 44),Z2177,Z2177⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z344 79),Z6106,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1364 u31 31),Z7127,(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u113 Z2526 113),Z3759⟩,⟨⟨Z695,Z6546,Z695,Z695⟩,⟨(R u32 Z1516 32),(R (R Z7245 u82 82) u116 116),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R Z2801 u86 86),Z4706⟩,⟨⟨Z965,Z6817,Z965,Z965⟩,⟨(R u102 Z1970 102),(R Z7500 u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R Z3094 u44 44),(R Z4918 u76 76)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z5409 u86 86),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1185,(R Z7006 u116 116),Z1185,Z1185⟩,⟨Z2236,(R (R Z7724 u44 44) u116 116),Z2236,Z2236⟩,Z3322⟩,⟨⟨(R u65 Z441 65),(R Z6194 u82 82),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z7169,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,(R u49 Z2545 49),Z3868⟩,⟨⟨Z718,Z6716,Z718,Z718⟩,⟨(R u32 (R Z1631 u31 31) 32),(R (R Z7286 u44 44) u82 82),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,(R u40 Z2878 40),(R Z4763 u72 72)⟩,⟨⟨Z983,Z6854,Z983,Z983⟩,⟨Z2029,(R (R Z7519 u88 88) u116 116),Z2029,Z2029⟩,(R u63 Z3140 63),(R Z5039 u76 76)⟩⟩,⟨⟨⟨Z162,(R Z5834 u112 112),Z162,Z162⟩,⟨Z1274,Z7057,Z1274,Z1274⟩,⟨Z2348,(R Z7835 u44 44),Z2348,Z2348⟩,Z3495⟩,⟨⟨(R Z510 u90 90),Z6290,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z7202 u82 82) u88 88),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u113 Z2636 113),(R Z4050 u76 76)⟩,⟨⟨(R u79 Z748 79),(R Z6749 u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1810,Z7352,Z1810,Z1810⟩,(R u113 Z2956 113),(R (R Z4787 u72 72) u86 86)⟩,⟨⟨Z1025,(R Z6906 u82 82),Z1025,Z1025⟩,⟨Z2110,(R Z7556 u88 88),Z2110,Z2110⟩,Z3208,Z5177⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5285,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1086,(R Z6949 u88 88),Z1086,Z1086⟩,⟨Z2156,(R Z7626 u44 44),Z2156,Z2156⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R Z269 u38 38),Z6030,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1301 26),Z7107,(R u26 Z1301 26),(R u26 Z1301 26)⟩,(R u63 (R u15 Z2411 15) 63),Z3635⟩,⟨⟨(R u79 Z648 79),(R Z6430 u44 44),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,(R Z7228 u82 82),Z1499,Z1499⟩,Z2775,Z4422⟩,⟨⟨Z917,Z6791,Z917,Z917⟩,⟨(R u102 Z1899 102),(R Z7450 u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z3037 63),(R Z4881 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5349 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1153 u31 31),Z6983,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2184,(R (R Z7679 u44 44) u116 116),Z2184,Z2184⟩,(R u63 Z3267 63)⟩,⟨⟨Z365,Z6122,Z365,Z365⟩,⟨Z1371,Z7137,Z1371,Z1371⟩,(R u113 Z2530 113),Z3765⟩,⟨⟨Z705,Z6570,Z705,Z705⟩,⟨Z1536,(R (R Z7252 u44 44) u82 82),Z1536,Z1536⟩,(R u127 Z2837 127),(R (R Z4734 u72 72) u76 76)⟩,⟨⟨Z970,(R Z6826 u116 116),Z970,Z970⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z7506 u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,Z3109,(R (R Z4933 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5485,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1191 32),(R Z7034 u116 116),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2271,(R Z7738 u116 116),Z2271,Z2271⟩,Z3378⟩,⟨⟨(R u65 Z450 65),(R (R Z6214 u44 44) u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1400 32),(R Z7176 u82 82),(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u49 Z2549 49),Z3881⟩,⟨⟨Z722,Z6721,Z722,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7290 u82 82) u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2909 u88 88) u104 104),(R (R Z4768 u72 72) u86 86)⟩,⟨⟨Z987,(R Z6882 u116 116),Z987,Z987⟩,⟨(R u40 Z2038 40),(R Z7525 u88 88),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u127 Z3154 127),(R Z5057 u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5847 u112 112),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1283 u90 90),(R Z7082 u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,Z2354,Z3517⟩,⟨⟨(R u15 Z531 15),(R Z6330 u44 44),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,(R (R Z7206 u82 82) u88 88),Z1447,Z1447⟩,(R u49 Z2701 49),(R Z4118 u76 76)⟩,⟨⟨(R u15 Z759 15),(R Z6753 u82 82),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1814 u100 100),(R Z7400 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u26 Z2978 26),(R (R (R Z4795 u72 72) u86 86) u112 112)⟩,⟨⟨Z1064,(R Z6913 u82 82),Z1064,Z1064⟩,⟨Z2116,(R (R Z7560 u44 44) u88 88),Z2116,Z2116⟩,Z3212,(R Z5187 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5295,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1090,(R (R Z6956 u88 88) u116 116),Z1090,Z1090⟩,⟨Z2166,Z7642,Z2166,Z2166⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z273 u38 38),(R Z6046 u88 88),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 Z1305 26),(R Z7113 u44 44),(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R u127 (R u79 Z2446 79) 127),Z3661⟩,⟨⟨(R u79 Z659 79),(R Z6476 u44 44),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1504 32),(R (R Z7233 u44 44) u82 82),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R Z2779 u38 38),Z4490⟩,⟨⟨Z949,(R Z6796 u88 88),Z949,Z949⟩,⟨(R u102 Z1955 102),(R Z7486 u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u127 Z3051 127),(R (R Z4894 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5359 u86 86) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1171,Z6988,Z1171,Z1171⟩,⟨Z2189,Z7684,Z2189,Z2189⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u40 Z372 40),(R Z6158 u116 116),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1381,(R Z7158 u44 44),Z1381,Z1381⟩,(R u113 Z2536 113),Z3817⟩,⟨⟨Z710,Z6658,Z710,Z710⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z7257 u82 82),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,(R u127 Z2847 127),(R (R (R Z4747 u72 72) u76 76) u112 112)⟩,⟨⟨Z974,(R Z6836 u116 116),Z974,Z974⟩,⟨(R u40 Z1978 40),(R Z7510 u88 88),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R Z3118 u116 116),(R (R (R Z4948 u76 76) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5648 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1197 32),(R Z7041 u82 82),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z7760 u44 44) u116 116),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3437⟩,⟨⟨(R u26 Z471 26),(R Z6230 u82 82),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R (R Z7188 u82 82) u88 88),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,(R u113 Z2573 113),(R (R Z3986 u72 72) u86 86)⟩,⟨⟨(R u15 Z731 15),Z6729,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,(R Z7308 u88 88),Z1712,Z1712⟩,(R u49 Z2920 49),(R Z4776 u72 72)⟩,⟨⟨Z1004,Z6890,Z1004,Z1004⟩,⟨(R u40 (R u36 Z2048 36) 40),(R Z7529 u88 88),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,(R u127 Z3165 127),(R Z5087 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5867,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1289 26),(R Z7086 u88 88),(R u26 Z1289 26),(R u26 Z1289 26)⟩,Z2361,Z3572⟩,⟨⟨(R u79 Z556 79),(R Z6359 u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1470 u31 31),(R (R Z7211 u82 82) u88 88),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u49 Z2719 49),(R Z4174 u112 112)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z6760 u82 82),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u36 Z1821 36),(R (R Z7408 u88 88) u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2997,(R Z4801 u72 72)⟩,⟨⟨(R Z1072 u86 86),(R Z6918 u88 88),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2133,(R (R Z7564 u88 88) u116 116),Z2133,Z2133⟩,Z3218,(R Z5195 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5314 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1094,Z6972,Z1094,Z1094⟩,⟨Z2172,(R Z7649 u116 116),Z2172,Z2172⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z308 15),(R Z6082 u44 44),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,Z7118,Z1341,Z1341⟩,(R u49 Z2514 49),Z3701⟩,⟨⟨Z689,(R Z6514 u44 44),Z689,Z689⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z7237 u82 82),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,Z2790,Z4510⟩,⟨⟨Z953,(R Z6802 u88 88),Z953,Z953⟩,⟨(R u102 Z1960 102),(R (R Z7496 u44 44) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 Z3062 127),(R (R Z4900 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5394 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1179 u88 88),(R Z6996 u44 44),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2223,(R Z7700 u44 44),Z2223,Z2223⟩,(R u127 Z3292 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z6178 u82 82) u88 88),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,(R (R Z7164 u44 44) u116 116),Z1390,Z1390⟩,Z2541,Z3860⟩,⟨⟨Z714,Z6698,Z714,Z714⟩,⟨(R u32 (R Z1627 u31 31) 32),(R (R Z7269 u82 82) u116 116),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,Z2855,(R (R Z4752 u72 72) u86 86)⟩,⟨⟨Z979,(R Z6845 u116 116),Z979,Z979⟩,⟨(R Z2024 u104 104),(R Z7514 u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R Z3123 u116 116),(R Z4984 u76 76)⟩⟩,⟨⟨⟨Z158,Z5820,Z158,Z158⟩,⟨Z1235,(R (R Z7050 u82 82) u116 116),Z1235,Z1235⟩,⟨Z2342,(R Z7766 u116 116),Z2342,Z2342⟩,Z3465⟩,⟨⟨Z503,Z6250,Z503,Z503⟩,⟨(R u32 Z1412 32),(R Z7193 u82 82),(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R u113 Z2632 113),(R Z4030 u72 72)⟩,⟨⟨(R u79 Z742 79),Z6736,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1762 u100 100),Z7321,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u113 Z2943 113),(R Z4782 u72 72)⟩,⟨⟨(R (R Z1020 u82 82) u116 116),(R Z6902 u82 82),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2083,(R Z7537 u88 88),Z2083,Z2083⟩,Z3194,Z5169⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5962 u82 82),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1293 26),(R Z7091 u88 88),(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R u102 Z2379 102),Z3613⟩,⟨⟨(R Z588 u44 44),(R (R Z6382 u44 44) u88 88),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1480,(R Z7215 u82 82),Z1480,Z1480⟩,(R u113 Z2733 113),(R Z4262 u86 86)⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R Z6765 u88 88),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R u36 Z1828 36),Z7423,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z3008,(R Z4810 u72 72)⟩,⟨⟨Z1078,Z6936,Z1078,Z1078⟩,⟨Z2142,(R Z7573 u44 44),Z2142,Z2142⟩,Z3223,(R (R Z5204 u86 86) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5245,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1083,(R Z6946 u88 88),Z1083,Z1083⟩,⟨Z2153,Z7587,Z2153,Z2153⟩,Z3228⟩,⟨⟨(R u65 Z239 65),Z5998,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1298 26),(R Z7102 u44 44),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u102 Z2392 102),Z3619⟩,⟨⟨(R u79 Z645 79),Z6410,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,(R Z7225 u82 82),Z1495,Z1495⟩,(R u113 Z2745 113),(R Z4302 u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6783,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1893 u38 38),Z7442,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z3017 u90 90),(R Z4878 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5324 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1141,Z6980,Z1141,Z1141⟩,⟨Z2178,Z7666,Z2178,Z2178⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z346 79),Z6110,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1366 u31 31),(R Z7132 u44 44),(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u113 Z2527 113),Z3760⟩,⟨⟨Z702,(R Z6558 u116 116),Z702,Z702⟩,⟨(R u26 Z1517 26),(R Z7246 u82 82),(R u26 Z1517 26),(R u26 Z1517 26)⟩,Z2806,(R Z4710 u112 112)⟩,⟨⟨Z966,Z6819,Z966,Z966⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z7501 u88 88),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,Z3100,(R (R Z4921 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5412 u86 86) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1187 32),(R Z7027 u44 44),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2238,(R Z7726 u44 44),Z2238,Z2238⟩,Z3357⟩,⟨⟨(R u65 Z446 65),(R Z6198 u82 82),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1397 26),(R Z7171 u116 116),(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R u49 Z2546 49),Z3874⟩,⟨⟨Z719,(R Z6717 u88 88),Z719,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7287 u82 82) u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2906 u104 104) u116 116),(R (R Z4764 u72 72) u112 112)⟩,⟨⟨Z984,(R (R Z6875 u44 44) u116 116),Z984,Z984⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z7520 u88 88),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,(R u127 Z3151 127),(R Z5040 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z5836,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1277,Z7067,Z1277,Z1277⟩,⟨Z2349,(R Z7837 u116 116),Z2349,Z2349⟩,Z3496⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z6294 u88 88),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z7203 u82 82) u88 88),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R Z2645 u116 116),(R Z4054 u76 76)⟩,⟨⟨(R u79 Z751 79),(R (R Z6750 u82 82) u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1811,(R (R Z7389 u44 44) u116 116),Z1811,Z1811⟩,(R u113 Z2958 113),(R (R Z4791 u72 72) u86 86)⟩,⟨⟨Z1046,(R Z6907 u82 82),Z1046,Z1046⟩,⟨Z2112,(R (R Z7557 u44 44) u88 88),Z2112,Z2112⟩,Z3209,(R Z5183 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5288 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1087,(R Z6950 u88 88),Z1087,Z1087⟩,⟨Z2163,(R Z7631 u116 116),Z2163,Z2163⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z270 u38 38),(R Z6034 u82 82),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u26 Z1302 26),Z7108,(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R u63 (R u15 Z2417 15) 63),Z3637⟩,⟨⟨(R u79 Z656 79),(R Z6438 u116 116),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,(R Z7229 u82 82),Z1500,Z1500⟩,(R Z2776 u38 38),Z4466⟩,⟨⟨Z922,(R Z6793 u88 88),Z922,Z922⟩,⟨(R u102 Z1900 102),(R Z7458 u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3045 127),(R Z4882 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5350 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1154 u31 31),Z6984,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2185,(R Z7680 u44 44),Z2185,Z2185⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u40 Z366 40),Z6130,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1375,Z7144,Z1375,Z1375⟩,(R u113 Z2531 113),Z3810⟩,⟨⟨Z707,(R Z6590 u116 116),Z707,Z707⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z7254 u82 82) u116 116),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,(R u127 Z2840 127),(R (R (R Z4735 u72 72) u76 76) u86 86)⟩,⟨⟨Z971,Z6828,Z971,Z971⟩,⟨(R u102 Z1975 102),(R (R Z7507 u44 44) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3110,(R Z4935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5489,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1192,Z7036,Z1192,Z1192⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z7739,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3380⟩,⟨⟨(R u65 Z452 65),(R Z6218 u82 82),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1401 32),(R Z7177 u82 82),(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R u49 Z2550 49),Z3885⟩,⟨⟨Z723,Z6722,Z723,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7291 u82 82) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z4769 u72 72)⟩,⟨⟨Z988,(R Z6884 u82 82),Z988,Z988⟩,⟨(R u40 Z2039 40),(R (R Z7526 u44 44) u88 88),(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u127 Z3162 127),Z5061⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z5849 u112 112),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R Z1285 u90 90),(R Z7083 u88 88),(R Z1285 u90 90),(R Z1285 u90 90)⟩,Z2355,Z3536⟩,⟨⟨(R u79 Z550 79),Z6342,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1452,(R (R Z7207 u82 82) u88 88),Z1452,Z1452⟩,(R u49 Z2705 49),(R Z4126 u86 86)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z6754 u82 82),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1815 u100 100),(R Z7401 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2986,(R (R Z4796 u72 72) u86 86)⟩,⟨⟨Z1065,(R (R Z6914 u82 82) u116 116),Z1065,Z1065⟩,⟨Z2119,(R (R Z7561 u88 88) u116 116),Z2119,Z2119⟩,Z3214,(R Z5189 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5296,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,(R Z6957 u88 88),Z1091,Z1091⟩,⟨Z2169,Z7643,Z2169,Z2169⟩,(R u127 Z3252 127)⟩,⟨⟨(R u102 Z282 102),Z6062,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1306 26),Z7114,(R u26 Z1306 26),(R u26 Z1306 26)⟩,(R u127 (R u79 Z2447 79) 127),Z3665⟩,⟨⟨(R u79 Z660 79),(R Z6482 u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1505 26),(R Z7234 u82 82),(R u26 Z1505 26),(R u26 Z1505 26)⟩,Z2781,Z4494⟩,⟨⟨Z950,(R Z6797 u88 88),Z950,Z950⟩,⟨(R u102 Z1956 102),(R Z7489 u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z3056 127),(R Z4897 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5360 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1174,(R Z6989 u116 116),Z1174,Z1174⟩,⟨(R Z2211 u44 44),(R Z7692 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z374,Z6166,Z374,Z374⟩,⟨Z1382,(R Z7160 u116 116),Z1382,Z1382⟩,(R u113 Z2537 113),Z3823⟩,⟨⟨Z711,Z6670,Z711,Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7260 u44 44) u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2849 127),(R (R Z4748 u72 72) u76 76)⟩,⟨⟨Z976,Z6837,Z976,Z976⟩,⟨Z2015,(R Z7511 u88 88),Z2015,Z2015⟩,(R Z3119 u116 116),(R (R Z4950 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5650,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1199 32),(R Z7042 u82 82),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2295,(R Z7761 u44 44),Z2295,Z2295⟩,Z3452⟩,⟨⟨(R u26 Z475 26),Z6234,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z7190 u82 82),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,(R u113 Z2575 113),(R Z3990 u72 72)⟩,⟨⟨(R u15 Z732 15),(R Z6731 u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1737 u38 38),(R Z7309 u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u49 Z2921 49),(R Z4777 u72 72)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z6896 u44 44),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z7530 u88 88),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,(R u127 Z3166 127),Z5099⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5869 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1290 26),(R Z7087 u88 88),(R u26 Z1290 26),(R u26 Z1290 26)⟩,Z2364,Z3575⟩,⟨⟨(R u79 Z557 79),(R Z6362 u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1471 u31 31),(R (R (R Z7212 u82 82) u88 88) u116 116),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u113 Z2727 113),Z4186⟩,⟨⟨(R u15 Z765 15),(R (R Z6761 u82 82) u116 116),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1822 36),(R Z7409 u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z3002,(R Z4805 u72 72)⟩,⟨⟨(R Z1074 u86 86),(R Z6932 u88 88),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2134,(R (R Z7565 u88 88) u116 116),Z2134,Z2134⟩,Z3220,(R Z5196 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5315 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1095,Z6973,Z1095,Z1095⟩,⟨Z2174,Z7651,Z2174,Z2174⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z340 79),(R Z6090 u116 116),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,Z7119,Z1343,Z1343⟩,(R u49 Z2518 49),Z3719⟩,⟨⟨Z690,Z6530,Z690,Z690⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z7238 u82 82),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,(R u102 Z2791 102),(R Z4634 u112 112)⟩,⟨⟨Z960,(R (R Z6803 u88 88) u116 116),Z960,Z960⟩,⟨(R u102 Z1967 102),(R Z7497 u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u127 Z3063 127),(R Z4901 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5398 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1180 u88 88),(R Z6998 u116 116),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2224,(R Z7702 u116 116),Z2224,Z2224⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z434 65),(R Z6182 u82 82),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R Z7165 u44 44),Z1392,Z1392⟩,(R u49 Z2542 49),Z3861⟩,⟨⟨Z715,(R Z6706 u116 116),Z715,Z715⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z7282 u82 82),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,(R u40 Z2871 40),(R Z4753 u72 72)⟩,⟨⟨Z980,Z6846,Z980,Z980⟩,⟨(R Z2025 u104 104),(R Z7516 u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3124,(R (R Z4987 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5828 u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u26 Z1236 26),(R Z7051 u82 82),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2343,(R Z7767 u116 116),Z2343,Z2343⟩,Z3488⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6262,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 Z1413 32),(R (R Z7197 u44 44) u82 82),(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u113 Z2633 113),(R (R Z4034 u72 72) u112 112)⟩,⟨⟨(R u79 Z743 79),Z6737,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z7332,Z1765,Z1765⟩,(R u113 Z2946 113),(R Z4783 u72 72)⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R (R Z6903 u82 82) u88 88),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2107,(R Z7538 u88 88),Z2107,Z2107⟩,Z3199,Z5173⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5970,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1294 26),(R (R Z7092 u88 88) u116 116),(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R u102 Z2382 102),Z3614⟩,⟨⟨(R Z590 u44 44),(R Z6386 u88 88),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1481,(R Z7216 u82 82),Z1481,Z1481⟩,(R u113 Z2738 113),(R Z4266 u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6767,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z7429 u44 44),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,(R Z3013 u90 90),(R Z4835 u72 72)⟩,⟨⟨Z1079,Z6937,Z1079,Z1079⟩,⟨Z2143,(R Z7575 u116 116),Z2143,Z2143⟩,Z3224,(R Z5205 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19651 ok19651)
