import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s23014 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105562780467216) (lf 57349) (lf 57349)) (node (lf 303139) (lf 122604942622732) (lf 303139) (lf 303139)) (node (lf 128657491869899) (lf 8117504218126684389388) (lf 128657491869899) (lf 128657491869899)) (node (lf 14020102025499227553852) (lf 8117504244514963456060) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 2885787659) (lf 95667980976156) (lf 2885787659) (lf 2885787659)) (node (lf 129205167055019) (lf 111063492804656) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916693) (lf 8117504222524730900500) (lf 14295916693) (lf 14295916693)) (lf 3375377)) (node (node (lf 720655664502898824) (lf 9150449847353957941294) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669491) (lf 122610311331932) (lf 135802102669491) (lf 135802102669491)) (node (lf 876647) (lf 120953259130916) (lf 876647) (lf 876647)) (lf 3162439)) (node (node (lf 12550627467) (lf 138552693194836) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 828737105475076104) (lf 68723570860061) (lf 68723570860061)) (node (lf 111225898279995991998988336) (lf 990900775847247920) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 1080953530431176720))) (node (node (node (lf 1335443) (lf 756690501989793816) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 936830092729516052) (lf 127005875314855) (lf 127005875314855)) (node (lf 1495245659191197708) (lf 81371108507668) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 909407) (lf 990902975944425546) (lf 909407) (lf 909407))) (node (node (lf 1140957195) (lf 9298113862040845713436) (lf 1140957195) (lf 1140957195)) (node (lf 1071961176664260750) (lf 936853738202202168) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120885273) (lf 990885382684229668) (lf 8120885273) (lf 8120885273)) (lf 3490077)) (node (node (lf 12013723795) (lf 105565330604086) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 7305577260705321746440) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892455) (lf 7674737338654227218470) (lf 1892455) (lf 1892455)) (lf 3342675)) (node (node (lf 121506572230797) (lf 1004379691844468744) (lf 121506572230797) (lf 121506572230797)) (node (lf 532543) (lf 6124985642184786214924) (lf 532543) (lf 532543)) (node (lf 1990835) (lf 7248609328) (lf 1990835) (lf 1990835)) (lf 12885450816))) (node (node (node (lf 1543577607) (lf 1080959575597105176) (lf 1543577607) (lf 1543577607)) (node (lf 26940786663433) (lf 105015708942372) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965263) (lf 936830091722620948) (lf 7583965263) (lf 7583965263)) (lf 1827007)) (node (node (lf 5301739535) (lf 100066832859176) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 1004423676470984774) (lf 1466419) (lf 1466419)) (node (lf 8191345281055680184474) (lf 909824986230177828) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3195179)) (node (node (lf 116558232961156) (lf 113262180548666) (lf 116558232961156) (lf 116558232961156)) (node (lf 136902151184553) (lf 990866690986508296) (lf 136902151184553) (lf 136902151184553)) (node (lf 13282196226605860028456) (lf 7453286339975785627690) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3309929)) (node (node (lf 778273) (lf 936823495659749384) (lf 778273) (lf 778273)) (node (lf 869299194305118368) (lf 909804095509135372) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16712130803) (lf 909824988512075826) (lf 16712130803) (lf 16712130803)) (lf 1116971880478343184))) (node (node (node (lf 13745036271621) (lf 963886874261880856) (lf 13745036271621) (lf 13745036271621)) (node (lf 101166412513416) (lf 1004400584578973734) (lf 101166412513416) (lf 101166412513416)) (node (lf 118211795902611) (lf 828743702276407316) (lf 118211795902611) (lf 118211795902611)) (lf 3187075)) (node (node (lf 18143082815497) (lf 8855401018067335692328) (lf 18143082815497) (lf 18143082815497)) (node (lf 4094058533) (lf 1004423677142073424) (lf 4094058533) (lf 4094058533)) (node (lf 121510733455517) (lf 103361341259812) (lf 121510733455517) (lf 121510733455517)) (lf 3473719)) (node (node (lf 1677893641) (lf 136352327729216) (lf 1677893641) (lf 1677893641)) (node (lf 103916399583387) (lf 74773770403848) (lf 103916399583387) (lf 103916399583387)) (node (lf 16175194343) (lf 97863514603568) (lf 16175194343) (lf 16175194343)) (lf 3219847)) (node (node (lf 1237135) (lf 76972189581324) (lf 1237135) (lf 1237135)) (node (lf 15503843527) (lf 76973062094860) (lf 15503843527) (lf 15503843527)) (node (lf 8389615707) (lf 7674737348549831868472) (lf 8389615707) (lf 8389615707)) (lf 7895963147455695224848)))) (node (node (node (node (lf 90119) (lf 7822347307946563190800) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 747678908379611156) (lf 1368227) (lf 1368227)) (node (lf 1053962173398212746) (lf 76973062553612) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16980599005) (lf 990895279094595644) (lf 16980599005) (lf 16980599005))) (node (node (lf 9597722763) (lf 100066027552796) (lf 9597722763) (lf 9597722763)) (node (lf 1540266) (lf 122610311200816) (lf 1540266) (lf 1540266)) (node (lf 14832803989) (lf 990873288862040084) (lf 14832803989) (lf 14832803989)) (lf 3391763)) (node (node (lf 936836693155233928) (lf 8855392014166615818286) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7010591510958326464662) (lf 630578717843881992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942115) (lf 828753594659766310) (lf 942115) (lf 942115)) (lf 3342663)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 846751503716155400) (lf 8389107741) (lf 8389107741)) (node (lf 16175186128) (lf 945866977925742640) (lf 16175186128) (lf 16175186128)) (lf 10940022812))) (node (node (node (lf 1409359877) (lf 783718697226534936) (lf 1409359877) (lf 1409359877)) (node (lf 127005338427527) (lf 1004423673115541524) (lf 127005338427527) (lf 127005338427527)) (node (lf 100949364644900102929432590) (lf 747678909252026388) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2105583) (lf 114356457898064) (lf 2105583) (lf 2105583))) (node (node (lf 86321394720907) (lf 131951865233436) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189333009) (lf 1004411581171810364) (lf 26941189333009) (lf 26941189333009)) (node (lf 1549304248285167640) (lf 101158828245028) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 3440927)) (node (node (lf 14161436819) (lf 113261912113206) (lf 14161436819) (lf 14161436819)) (node (lf 4362543129) (lf 8117233999950018412552) (lf 4362543129) (lf 4362543129)) (node (lf 6912794663) (lf 909818391173873702) (lf 6912794663) (lf 6912794663)) (lf 3293529)) (node (node (lf 103914386137229) (lf 74773166325768) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581247) (lf 6936642381429482881036) (lf 1581247) (lf 1581247)) (node (lf 16980582643) (lf 828760195219259442) (lf 16980582643) (lf 16980582643)) (lf 14362632278))) (node (node (node (lf 79187223900077411688054791) (lf 12214255640) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 57727112241161) (lf 111063492804644) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948559) (lf 81371108605972) (lf 16174948559) (lf 16174948559)) (lf 8658067521)) (node (node (lf 11745239183) (lf 9297996775047603634216) (lf 11745239183) (lf 11745239183)) (node (lf 102816619585683) (lf 122608834936902) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810525) (lf 97863514603556) (lf 1810525) (lf 1810525)) (lf 3506479)) (node (node (lf 3691192343) (lf 119859250413626) (lf 3691192343) (lf 3691192343)) (node (lf 1116998273120780456) (lf 6789149491433807593480) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16040943819) (lf 7674755355251759988778) (lf 16040943819) (lf 16040943819)) (lf 3342701)) (node (node (lf 188431) (lf 990896930509520904) (lf 188431) (lf 188431)) (node (lf 581699) (lf 76972793561100) (lf 581699) (lf 581699)) (node (lf 16577880279) (lf 936846586276347954) (lf 16577880279) (lf 16577880279)) (lf 6715317483540607893520))) (node (node (node (lf 9740061028098481635332) (lf 14362001432) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101166412513416) (lf 1004413778718703654) (lf 101166412513416) (lf 101166412513416)) (node (lf 1089990970954121427) (lf 8117414150532183326740) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 3293443)) (node (node (lf 44533509398537) (lf 131952670539816) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094107669) (lf 122609506025552) (lf 4094107669) (lf 4094107669)) (node (lf 1135028616763703452) (lf 990900775847247908) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3391803)) (node (node (lf 1269787) (lf 116562057658446) (lf 1269787) (lf 1269787)) (node (lf 138001260044443) (lf 7453286321284087955464) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040943791) (lf 909828284765110320) (lf 16040943791) (lf 16040943791)) (lf 3473789)) (node (node (lf 8191210140627507527822) (lf 891789698409218060) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 7453313345080875483148) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980599019) (lf 8117477220718175928376) (lf 16980599019) (lf 16980599019)) (lf 7084333429808762830864)))) (node (node (node (node (lf 1138821) (lf 8855391997673941401616) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 860285395295158292) (lf 1368103) (lf 1368103)) (node (lf 7315628107) (lf 828743699055018004) (lf 7315628107) (lf 7315628107)) (node (lf 16980353213) (lf 909835983628353606) (lf 16980353213) (lf 16980353213))) (node (node (lf 11476787339) (lf 7822284264148849655836) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 1004411580500721714) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804116164807) (lf 828753594659684388) (lf 135804116164807) (lf 135804116164807)) (lf 3326229)) (node (node (lf 3422724115) (lf 131953073193006) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 8117197971152999383048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892515) (lf 990883183661023270) (lf 1892515) (lf 1892515)) (lf 3359055)) (node (node (lf 85835946946058649289785356) (lf 136355548954736) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107357) (lf 909801898499457032) (lf 12685107357) (lf 12685107357)) (node (lf 1990771) (lf 945870276460675120) (lf 1990771) (lf 1990771)) (lf 11275624488))) (node (node (node (lf 2483200005) (lf 954855485616750616) (lf 2483200005) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 81371108990996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532717199) (lf 7453250299084138692628) (lf 131405532717199) (lf 131405532717199)) (node (lf 2056431) (lf 120953527664732) (lf 2056431) (lf 2056431))) (node (node (lf 9731940485) (lf 6862972514117985091624) (lf 9731940485) (lf 9731940485)) (node (lf 62125695688721) (lf 909835989198389318) (lf 62125695688721) (lf 62125695688721)) (node (lf 104576584825608357357895706) (lf 114354578391076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227941)) (node (node (lf 46731190542357) (lf 119858981978166) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 74770012209160) (lf 8120639513) (lf 8120639513)) (node (lf 15503777959) (lf 990883184466690086) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 8117288054694580748428) (lf 860285394489851912) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581121) (lf 7748299120674179547148) (lf 1581121) (lf 1581121)) (node (lf 138555110080724) (lf 7453376416366379712562) (lf 138555110080724) (lf 138555110080724)) (lf 702640708586242064))) (node (node (node (lf 13355786375) (lf 963872580610506776) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 115455096930340) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 7748434233061047418900) (lf 1728595) (lf 1728595)) (lf 17249050873)) (node (node (lf 11745222791) (lf 8855301938875533361192) (lf 11745222791) (lf 11745222791)) (node (lf 837769598262853778) (lf 1004418179181199434) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241869853) (lf 990893079265738788) (lf 6241869853) (lf 6241869853)) (lf 3162419)) (node (node (lf 5838921751) (lf 113262583201856) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949035) (lf 6789167505832317108232) (lf 67623924949035) (lf 67623924949035)) (node (lf 15772246187) (lf 93465736970282) (lf 15772246187) (lf 15772246187)) (lf 3506545)) (node (node (lf 1319063) (lf 74773770788872) (lf 1319063) (lf 1319063)) (node (lf 1736836) (lf 801717702841729036) (lf 1736836) (lf 1736836)) (node (lf 16577650871) (lf 990889781804892210) (lf 16577650871) (lf 16577650871)) (lf 85771570872336))) (node (node (node (lf 9731907719) (lf 16912449560) (lf 9731907719) (lf 9731907719)) (node (lf 10994736874783047434250) (lf 860288695306485802) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089990970954113170) (lf 7674737328758622568468) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 3457287)) (node (node (lf 82209907429036952849072140) (lf 100067235512366) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1387141674337452052) (lf 115455701016658) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 778331) (lf 111057654333476) (lf 778331) (lf 778331)) (lf 3350935)) (node (node (lf 3959644171) (lf 136353267253326) (lf 3959644171) (lf 3959644171)) (node (lf 9224227824150619963546) (lf 801715507442368520) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8855513644349823500462) (lf 101162317971504) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3383707)) (node (node (lf 4362346525) (lf 1004417075508805644) (lf 4362346525) (lf 4362346525)) (node (lf 14027382921) (lf 828739304498331660) (lf 14027382921) (lf 14027382921)) (node (lf 16846315707) (lf 936849884811231288) (lf 16846315707) (lf 16846315707)) (lf 8855220860888101011472)))) (node (node (node (node (lf 1204359) (lf 131951059927056) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 891817739512496148) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241787917) (lf 936830091722522644) (lf 6241787917) (lf 6241787917)) (node (lf 1007735) (lf 990900776921169990) (lf 1007735) (lf 1007735))) (node (node (lf 13624500363) (lf 8855364982673246896156) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 105015306682418) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553853078) (lf 91266444738596) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3375389)) (node (node (lf 10134659219) (lf 9298239972726016966702) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 666607514862911496) (lf 3825655833) (lf 3825655833)) (node (lf 133056612319394) (lf 828753597881057318) (lf 133056612319394) (lf 133056612319394)) (lf 3162451)) (node (node (lf 85837127663780156267462668) (lf 105015977697340) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 990866691792273416) (lf 16980123837) (lf 16980123837)) (node (lf 13651140118578511626290) (lf 115455700910128) (lf 13651140118578511626290) (lf 13651140118578511626290)) (lf 11677491246))) (node (node (node (lf 10000375941) (lf 1134999473395925016) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174565) (lf 122606686879780) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125297806) (lf 828743699055116308) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2023647)) (node (node (lf 1171471) (lf 95668786282536) (lf 1171471) (lf 1171471)) (node (lf 62126769446929) (lf 945864786217418822) (lf 62126769446929) (lf 62126769446929)) (node (lf 138003407855819) (lf 7248150564) (lf 138003407855819) (lf 138003407855819)) (lf 3211559)) (node (node (lf 117108525670547) (lf 9150666024534118629430) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279021593) (lf 891787497707962376) (lf 66524279021593) (lf 66524279021593)) (node (lf 108807751488355205487820840) (lf 909820588183650346) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3342691)) (node (node (lf 8117414157133615890572) (lf 891787499385962504) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96718788228421268288176160) (lf 747674506507878412) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16913465556) (lf 891810590002561074) (lf 16913465556) (lf 16913465556)) (lf 837748699420622864))) (node (node (node (lf 13356032135) (lf 1116998268757737496) (lf 13356032135) (lf 13356032135)) (node (lf 57728186064937) (lf 6980100132) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438020455122562727954) (lf 6936804515414115024916) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 17249018049)) (node (node (lf 1187857) (lf 116559507521576) (lf 1187857) (lf 1187857)) (node (lf 8929061901273685835922) (lf 122609103372362) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718556701) (lf 936852081955274788) (lf 68725718556701) (lf 68725718556701)) (lf 3506485)) (node (node (lf 14429642887) (lf 117660629778496) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 909801896485978120) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7584211023) (lf 909824986230177840) (lf 7584211023) (lf 7584211023)) (lf 3375481)) (node (node (lf 1269911) (lf 860268902083624972) (lf 1269911) (lf 1269911)) (node (lf 12027736546106338197510) (lf 936825693676109836) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712130745) (lf 8117414170323392626744) (lf 16712130745) (lf 16712130745)) (lf 6420223621556246741008))) (node (node (node (lf 11342520453) (lf 7822176177757792567324) (lf 11342520453) (lf 11342520453)) (node (lf 15772016811) (lf 105015306240048) (lf 15772016811) (lf 15772016811)) (node (lf 6241820693) (lf 7674755343157132083220) (lf 6241820693) (lf 6241820693)) (lf 3260681)) (node (node (lf 114908697059469) (lf 7822284274044454305838) (lf 114908697059469) (lf 114908697059469)) (node (lf 93694038668630720082395158) (lf 120959097700444) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827031) (lf 114356189265956) (lf 1827031) (lf 1827031)) (lf 3473729)) (node (node (lf 12550643867) (lf 9298122900026426048596) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 7674674271766769500168) (lf 35738222026781) (lf 35738222026781)) (node (lf 62129722695761) (lf 103361341259824) (lf 62129722695761) (lf 62129722695761)) (lf 3539327)) (node (node (lf 10805813393) (lf 1004423672578670604) (lf 10805813393) (lf 10805813393)) (node (lf 6107553867) (lf 8117459182130410602508) (lf 6107553867) (lf 6107553867)) (node (lf 9298289549712696230074) (lf 101162318364728) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 7896044212248988041232))))) (node (node (node (node (node (lf 90117) (lf 8855301925681393827856) (lf 90117) (lf 90117)) (node (lf 319523) (lf 105013292859412) (lf 319523) (lf 319523)) (node (lf 119860593516682) (lf 936825695286984716) (lf 119860593516682) (lf 119860593516682)) (node (lf 14020102025499227422780) (lf 936852083566051388) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5033271307) (lf 9150368772665060474908) (lf 5033271307) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 122609103093808) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916693) (lf 936830093333495828) (lf 14295916693) (lf 14295916693)) (lf 3457297)) (node (node (lf 7674566190327676371080) (lf 9298023799943902789678) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101717107859607) (lf 14966161512) (lf 101717107859607) (lf 101717107859607)) (node (lf 942183) (lf 120953527566372) (lf 942183) (lf 942183)) (lf 3211591)) (node (node (lf 14698111115) (lf 119861129461846) (lf 14698111115) (lf 14698111115)) (node (lf 4362575901) (lf 7305757404690416893960) (lf 4362575901) (lf 4362575901)) (node (lf 111225898279995991730552880) (lf 108858631045168) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 1335320))) (node (node (node (lf 729663413244969092) (lf 10469212184) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 127004935774343) (lf 945860935041040404) (lf 127004935774343) (lf 127004935774343)) (node (lf 1695823) (lf 747678905225494548) (lf 1695823) (lf 1695823)) (node (lf 115457138689183988937637950) (lf 111057923014730) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1140957189) (lf 117658213859356) (lf 1140957189) (lf 1140957189)) (node (lf 1071961176664227982) (lf 945860937456959544) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120868889) (lf 93465468026916) (lf 8120868889) (lf 8120868889)) (lf 3522845)) (node (node (lf 14161207443) (lf 8855301946572114755638) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 7453151213295266594824) (lf 66524279136297) (lf 66524279136297)) (node (lf 7449944167) (lf 8117459196424061763622) (lf 7449944167) (lf 7449944167)) (lf 3178841)) (node (node (lf 88521223348365) (lf 860268901815189512) (lf 88521223348365) (lf 88521223348365)) (node (lf 516155) (lf 666609713886167052) (lf 516155) (lf 516155)) (node (lf 16577880243) (lf 6936804531906789441586) (lf 16577880243) (lf 16577880243)) (lf 1080969474624847936))) (node (node (node (lf 2617319431) (lf 1116988373152940056) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128487) (lf 108864469516324) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465169) (lf 945837291111579668) (lf 5436465169) (lf 5436465169)) (lf 9445859000902036996286)) (node (node (lf 5301985295) (lf 9150404808059149271080) (lf 5301985295) (lf 5301985295)) (node (lf 3959873587) (lf 108864469794886) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675162) (lf 936846584397053988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309867)) (node (node (lf 954848892909928580) (lf 116560715481146) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565532897448) (lf 74773770305544) (lf 105565532897448) (lf 105565532897448)) (node (lf 7315742795) (lf 7674647268860702900266) (lf 7315742795) (lf 7315742795)) (lf 3342697)) (node (node (lf 221207) (lf 945860934235734024) (lf 221207) (lf 221207)) (node (lf 1153027620231151800) (lf 936825693676011532) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16712130791) (lf 7748569357542543196210) (lf 16712130791) (lf 16712130791)) (lf 1134986279256260624))) (node (node (node (lf 22541666230281) (lf 14227767320) (lf 22541666230281) (lf 22541666230281)) (node (lf 12349415590) (lf 1004403883113906214) (lf 12349415590) (lf 12349415590)) (node (lf 133605361361107) (lf 828743702544842772) (lf 133605361361107) (lf 133605361361107)) (lf 3195139)) (node (node (lf 26939175837705) (lf 9298122875837170237480) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094058517) (lf 114356189388880) (lf 4094058517) (lf 4094058517)) (node (lf 139103053766813) (lf 909835981346619428) (lf 139103053766813) (lf 139103053766813)) (lf 3506487)) (node (node (lf 3825410069) (lf 138551351017536) (lf 3825410069) (lf 3825410069)) (node (lf 138001394393259) (lf 74774038839304) (lf 138001394393259) (lf 138001394393259)) (node (lf 16175194319) (lf 97863783039024) (lf 16175194319) (lf 16175194319)) (lf 3375485)) (node (node (lf 1564823) (lf 1004393985764278284) (lf 1564823) (lf 1564823)) (node (lf 13893165191) (lf 7453286323483111211020) (lf 13893165191) (lf 13893165191)) (node (lf 8389615675) (lf 8117459206319666413624) (lf 8389615675) (lf 8389615675)) (lf 92368640737296)))) (node (node (node (node (lf 155655) (lf 113259361976336) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 860280997248581652) (lf 1400995) (lf 1400995)) (node (lf 6241787979) (lf 765693303332306964) (lf 6241787979) (lf 6241787979)) (node (lf 16980598973) (lf 103361341620284) (lf 16980598973) (lf 16980598973))) (node (node (lf 10403029131) (lf 7822257242551085383708) (lf 10403029131) (lf 10403029131)) (node (lf 1392780) (lf 6980100144) (lf 1392780) (lf 1392780)) (node (lf 1745045) (lf 990873289130475540) (lf 1745045) (lf 1745045)) (lf 3178773)) (node (node (lf 936836693155217544) (lf 117659421818926) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653869361651925158) (lf 6567671468958578475016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106994141370981130044981282) (lf 846767993437683750) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293515)) (node (node (lf 15944730714125) (lf 131956025983066) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559227) (lf 846751503984590856) (lf 12953559227) (lf 12953559227)) (node (lf 140753663541456) (lf 990902974870536240) (lf 140753663541456) (lf 140753663541456)) (lf 10469531676))) (node (node (node (lf 2483101701) (lf 819747494782369816) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 105013293416468) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912858300559) (lf 765693303735009300) (lf 114912858300559) (lf 114912858300559)) (node (lf 2105567) (lf 990907373722501202) (lf 2105567) (lf 2105567))) (node (node (lf 9731940491) (lf 136349911810076) (lf 9731940491) (lf 9731940491)) (node (lf 62125695688745) (lf 990895278490615868) (lf 62125695688745) (lf 62125695688745)) (node (lf 189124053745688) (lf 103358119936036) (lf 189124053745688) (lf 189124053745688)) (lf 3490079)) (node (node (lf 7748434236364146507923) (lf 8855364996966898057270) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 666607518621007880) (lf 8120705081) (lf 8120705081)) (node (lf 16040911047) (lf 909818391442309158) (lf 16040911047) (lf 16040911047)) (lf 3359067)) (node (node (lf 121508719730837) (lf 1004393985495842824) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564859) (lf 7305577262904345001996) (lf 1564859) (lf 1564859)) (node (lf 16712098005) (lf 7674692309255023198258) (lf 16712098005) (lf 16712098005)) (lf 16107462768))) (node (node (node (lf 9597689991) (lf 1080963973643681816) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061861) (lf 122609103093796) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027448465) (lf 7305712375291212873748) (lf 14027448465) (lf 14027448465)) (lf 8658034801)) (node (node (lf 13892722831) (lf 7822284270745919422504) (lf 13892722831) (lf 13892722831)) (node (lf 133603213631667) (lf 936859779543466058) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241869909) (lf 97863783039012) (lf 6241869909) (lf 6241869909)) (lf 3522863)) (node (node (lf 5838675991) (lf 131953878499386) (lf 5838675991) (lf 5838675991)) (node (lf 136352328261800) (lf 8117315064743311228936) (lf 136352328261800) (lf 136352328261800)) (node (lf 16040943787) (lf 909820590465564714) (lf 16040943787) (lf 16040943787)) (lf 3285391)) (node (node (lf 778263) (lf 990866691188293640) (lf 778263) (lf 778263)) (node (lf 614467) (lf 76973061996556) (lf 614467) (lf 614467)) (node (lf 16577880247) (lf 8117513246216660074546) (lf 16577880247) (lf 16577880247)) (lf 6862891436130552741904))) (node (node (node (lf 9740061028098951421958) (lf 14630469656) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12349415560) (lf 1004418176765280294) (lf 12349415560) (lf 12349415560)) (node (lf 981902380739747986) (lf 846758100785922068) (lf 981902380739747986) (lf 981902380739747986)) (lf 3318163)) (node (node (lf 82208726765350394861289480) (lf 136350717116456) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825508373) (lf 990907373118521426) (lf 3825508373) (lf 3825508373)) (node (lf 138553297944732) (lf 108858631045156) (lf 138553297944732) (lf 138553297944732)) (lf 3440955)) (node (node (lf 3959660571) (lf 117661569302606) (lf 3959660571) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 7674647250169005228040) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040911055) (lf 936849882931986480) (lf 16040911055) (lf 16040911055)) (lf 3506557)) (node (node (lf 1318945) (lf 1004411577950584844) (lf 1318945) (lf 1318945)) (node (lf 1035945575865442438) (lf 7674674273965792755724) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16980599003) (lf 909828287046959160) (lf 16980599003) (lf 16980599003)) (lf 7822203192758487072784)))) (node (node (node (node (lf 1204357) (lf 117657408552976) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 801722103908155412) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241738765) (lf 846758097832935444) (lf 6241738765) (lf 6241738765)) (node (lf 1153060609606779068) (lf 936857581124190278) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 13624270987) (lf 105563585773596) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 909832140035276850) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108007568553951430) (lf 909818389160312868) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3375385)) (node (node (lf 5570207763) (lf 136351119769646) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 630578721601978376) (lf 1515577) (lf 1515577)) (node (lf 1990891) (lf 91266444820518) (lf 1990891) (lf 1990891)) (lf 3408207)) (node (node (lf 85837127537679366701088780) (lf 138554572243056) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091067) (lf 8117504215927661133832) (lf 16980091067) (lf 16980091067)) (node (lf 7986896979) (lf 990906273405468720) (lf 7986896979) (lf 7986896979)) (lf 1080956280485314600))) (node (node (node (lf 9463472261) (lf 981877083783626776) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 122605479493652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532684431) (lf 7674611227969055965204) (lf 131405532684431) (lf 131405532684431)) (lf 2056415)) (node (node (lf 10537279629) (lf 7084333443002902364200) (lf 10537279629) (lf 10537279629)) (node (lf 35737416572945) (lf 1004413780866187334) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510733439179) (lf 115454224236580) (lf 121510733439179) (lf 121510733439179)) (lf 3309861)) (node (node (lf 5704458261) (lf 131953610063926) (lf 5704458261) (lf 5704458261)) (node (lf 35737953443865) (lf 801715503818375176) (lf 35737953443865) (lf 35737953443865)) (node (lf 1108016365720617126) (lf 990883184735125542) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3514795)) (node (node (lf 8117414157133615939732) (lf 860288693024784392) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96716463925156082222497824) (lf 8117234002149041668108) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16913465586) (lf 7748524321546269409330) (lf 16913465586) (lf 16913465586)) (lf 756683904919994384))) (node (node (node (lf 11208351879) (lf 12482723864) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999397) (lf 120952655151140) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020456222141603906) (lf 8117369114535909539860) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 17249050865)) (node (node (lf 13892706439) (lf 9150449844055423057960) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376620322978) (lf 1004423676739420234) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718605853) (lf 101162049536036) (lf 68725718605853) (lf 68725718605853)) (lf 3375413)) (node (node (lf 12282159251) (lf 116561118134336) (lf 12282159251) (lf 12282159251)) (node (lf 67623924883483) (lf 801715503818473480) (lf 67623924883483) (lf 67623924883483)) (node (lf 8389533805) (lf 828760191729549360) (lf 8389533805) (lf 8389533805)) (lf 3539313)) (node (node (lf 1319055) (lf 122604674154504) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 828739301008605196) (lf 1630279) (lf 1630279)) (node (lf 2039929) (lf 97863783481394) (lf 2039929) (lf 2039929)) (lf 8855139796094808195088))) (node (node (node (lf 11342520455) (lf 1117024657037197336) (lf 11342520455) (lf 11342520455)) (node (lf 10994736881380117200906) (lf 891817740988891178) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1744981) (lf 8117459186528457113620) (lf 1744981) (lf 1744981)) (lf 3178761)) (node (node (lf 82209907429036952849072136) (lf 9150404811357684154414) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 122609640210514) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 111057922768932) (lf 778327) (lf 778327)) (lf 3375425)) (node (node (lf 6107389979) (lf 138552290541646) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 801715507710803976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1974385) (lf 891816085010481200) (lf 1974385) (lf 1974385)) (lf 3408255)) (node (node (lf 2214797329) (lf 945860934504169484) (lf 2214797329) (lf 2214797329)) (node (lf 1712265) (lf 7674692288364302270476) (lf 1712265) (lf 1712265)) (node (lf 16846250203) (lf 945857084065988664) (lf 16846250203) (lf 16846250203)) (lf 9150368766067990708240)))) (node (node (node (node (lf 1335431) (lf 136349106503696) (lf 1335431) (lf 1335431)) (node (lf 96218610196615) (lf 891794096455729172) (lf 96218610196615) (lf 96218610196615)) (node (lf 7315529741) (lf 945837291111481364) (lf 7315529741) (lf 7315529741)) (node (lf 1007727) (lf 108858899759174) (lf 1007727) (lf 1007727))) (node (node (lf 7453250302387237781643) (lf 116558702215196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 122607492726834) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 91266713174052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391773)) (node (node (lf 10403094675) (lf 9298276001523035996206) (lf 10403094675) (lf 10403094675)) (node (lf 8120639543) (lf 6567707497755597504520) (lf 8120639543) (lf 8120639543)) (node (lf 7315726437) (lf 828753598149492774) (lf 7315726437) (lf 7315726437)) (lf 3195219)) (node (node (lf 85837127663781805736230924) (lf 12818677855) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139101174472861) (lf 990866692060708872) (lf 139101174472861) (lf 139101174472861)) (node (lf 2023667) (lf 115455969345584) (lf 2023667) (lf 2023667)) (lf 12215148598))) (node (node (node (lf 1155205) (lf 864786790262095896) (lf 1155205) (lf 1155205)) (node (lf 22542605918217) (lf 105014769303588) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125265038) (lf 846758097833033748) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2023615)) (node (node (lf 1140973579) (lf 8855220874082240544808) (lf 1140973579) (lf 1140973579)) (node (lf 11216124835161333678120) (lf 945864779774967878) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 120410684874907) (lf 828760191729549348) (lf 120410684874907) (lf 120410684874907)) (lf 3309863)) (node (node (lf 117108525670533) (lf 7822284280641524072506) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719529) (lf 909801896485879816) (lf 106115288719529) (lf 106115288719529)) (node (lf 13282160193960349040680) (lf 936842186350526506) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3178857)) (node (node (lf 270363) (lf 1004411577682149384) (lf 270363) (lf 270363)) (node (lf 96718788228421268019740704) (lf 76969035464716) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121147479) (lf 7674755359649806499890) (lf 8121147479) (lf 8121147479)) (lf 864770297587499024))) (node (node (node (lf 7305658333200028598407) (lf 1135012667535654936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 14966128676) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438020456222074355730) (lf 7305739396888977145876) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 17248952513)) (node (node (lf 9346855575561) (lf 8855392010868080934952) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094107699) (lf 945870277333106768) (lf 4094107699) (lf 4094107699)) (node (lf 8389369885) (lf 945859281344233508) (lf 8389369885) (lf 8389369885)) (lf 3359031)) (node (node (lf 14429905047) (lf 8855401031261475225664) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648939) (lf 936823494652854280) (lf 103916399648939) (lf 103916399648939)) (node (lf 7584210991) (lf 936846584397054000) (lf 7584210991) (lf 7584210991)) (lf 3424633)) (node (node (lf 1269903) (lf 666609717040283660) (lf 1269903) (lf 1269903)) (node (lf 12027736550504384708614) (lf 945832893065068556) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 17249018041) (lf 846777891995222072) (lf 17249018041) (lf 17249018041)) (lf 6862945479326081286160))) (node (node (node (lf 11342585993) (lf 92369446043676) (lf 11342585993) (lf 11342585993)) (node (lf 12550758539) (lf 105015708942384) (lf 12550758539) (lf 12550758539)) (node (lf 14832804051) (lf 909808495569223700) (lf 14832804051) (lf 14832804051)) (lf 3293449)) (node (node (lf 88520417976457) (lf 7896071250339426730030) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 120953259155548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 114356457701412) (lf 1827023) (lf 1827023)) (lf 3506497)) (node (node (lf 14698127515) (lf 119860995244116) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 7748461248061741924360) (lf 68723839311931) (lf 68723839311931)) (node (lf 62129722695729) (lf 909835981346619440) (lf 62129722695729) (lf 62129722695729)) (lf 756694357259911184)) (node (node (lf 12953329821) (lf 76972794044428) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385788735498) (lf 891789699013197836) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2072701) (lf 7674737350748855124028) (lf 2072701) (lf 2072701)) (lf 102264245534736))))) (node (node (node (node (node (lf 286725) (lf 9150449830861283524624) (lf 286725) (lf 286725)) (node (lf 352291) (lf 81370236092436) (lf 352291) (lf 352291)) (node (lf 128656686538890) (lf 936825695555420172) (lf 128656686538890) (lf 128656686538890)) (node (lf 114852675792889672121417788) (lf 936852083834486844) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2885902347) (lf 9297942725255005323292) (lf 2885902347) (lf 2885902347)) (node (lf 12684976269) (lf 114355585286192) (lf 12684976269) (lf 12684976269)) (node (lf 1810645) (lf 936830093601931284) (lf 1810645) (lf 1810645)) (lf 3490065)) (node (node (lf 936828446616682632) (lf 113261375242286) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802102669479) (lf 5460866824533992112136) (lf 135802102669479) (lf 135802102669479)) (node (lf 843843) (lf 7248609316) (lf 843843) (lf 843843)) (lf 3260743)) (node (node (lf 14698373275) (lf 131955757547606) (lf 14698373275) (lf 14698373275)) (node (lf 8389140541) (lf 7674692286165279014920) (lf 8389140541) (lf 8389140541)) (node (lf 140753663541456) (lf 108858899480624) (lf 140753663541456) (lf 140753663541456)) (lf 756694358065217564))) (node (node (node (lf 1089541) (lf 1080949679992307736) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 945837291984273428) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523139655) (lf 7453232284685629177876) (lf 44535523139655) (lf 44535523139655)) (node (lf 2105595) (lf 990906274210873424) (lf 2105595) (lf 2105595))) (node (node (lf 1946296333) (lf 8855401011470265925660) (lf 1946296333) (lf 1946296333)) (node (lf 8781505959233624260750) (lf 990896933730746424) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 189124053745748) (lf 93465736462372) (lf 189124053745748) (lf 189124053745748)) (lf 3359007)) (node (node (lf 12013756563) (lf 9150449851752004452406) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 7674512142180183867400) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047274567) (lf 891803992932794406) (lf 7047274567) (lf 7047274567)) (lf 3211609)) (node (node (lf 103914654638221) (lf 666607518017028104) (lf 103914654638221) (lf 103914654638221)) (node (lf 516151) (lf 6567707499954620760076) (lf 516151) (lf 516151)) (node (lf 16846315699) (lf 7674674294856513683506) (lf 16846315699) (lf 16846315699)) (lf 13825761358))) (node (node (node (lf 4764803079) (lf 864791188308672536) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174537) (lf 108858027065380) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434513) (lf 990873288056373268) (lf 62127843434513) (lf 62127843434513)) (lf 8658067577)) (node (node (lf 9731956875) (lf 7084387486198430908456) (lf 9731956875) (lf 9731956875)) (node (lf 3691405331) (lf 108858631249990) (lf 3691405331) (lf 3691405331)) (node (lf 9224371956933029609626) (lf 945853783786012708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326251)) (node (node (lf 116558702747780) (lf 9298113878533520130106) (lf 116558702747780) (lf 116558702747780)) (node (lf 136352328261814) (lf 74774038741000) (lf 136352328261814) (lf 136352328261814)) (node (lf 7315742763) (lf 801734199408476202) (lf 7315742763) (lf 7315742763)) (lf 3178861)) (node (node (lf 221199) (lf 945830694914506760) (lf 221199) (lf 221199)) (node (lf 1153027620231151776) (lf 945832893064970252) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712130775) (lf 8117504239017405317170) (lf 16712130775) (lf 16712130775)) (lf 6198808649475800924176))) (node (node (node (lf 9739988966106397196292) (lf 1117009263874179096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11342758024) (lf 1004406082137194534) (lf 11342758024) (lf 11342758024)) (node (lf 120410819158163) (lf 7305757411287486660628) (lf 120410819158163) (lf 120410819158163)) (lf 3219847)) (node (node (lf 44531361882121) (lf 119858042454056) (lf 44531361882121) (lf 44531361882121)) (node (lf 3422855189) (lf 122609505992784) (lf 3422855189) (lf 3422855189)) (node (lf 138553297944788) (lf 936857579513495588) (lf 138553297944788) (lf 138553297944788)) (lf 3522871)) (node (node (lf 3825410057) (lf 9150666030031676768320) (lf 3825410057) (lf 3825410057)) (node (lf 102816351084699) (lf 6936777487219280986120) (lf 102816351084699) (lf 102816351084699)) (node (lf 16175194287) (lf 846777889042399280) (lf 16175194287) (lf 16175194287)) (lf 3391869)) (node (node (lf 1564815) (lf 860285394758287372) (lf 1564815) (lf 1564815)) (node (lf 15503909063) (lf 7674647252368028483596) (lf 15503909063) (lf 15503909063)) (node (lf 8255135803) (lf 891813888537444408) (lf 8255135803) (lf 8255135803)) (lf 8855193839290336739344)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7896161305839299887120) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 105013292957716) (lf 1466531) (lf 1466531)) (node (lf 7315529803) (lf 81367081975828) (lf 7315529803) (lf 7315529803)) (node (lf 17249050845) (lf 7674755370644922777670) (lf 17249050845) (lf 17249050845))) (node (node (lf 11476770955) (lf 102265050841116) (lf 11476770955) (lf 11476770955)) (node (lf 1540236) (lf 860288695843356722) (lf 1540236) (lf 1540236)) (node (lf 1761367) (lf 81371109064724) (lf 1761367) (lf 1761367)) (lf 3195157)) (node (node (lf 1204243) (lf 8855401021365870575662) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 6789032397843495747592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 909818389160394790) (lf 1925351) (lf 1925351)) (lf 3375437)) (node (node (lf 33537050976269) (lf 136354072559706) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187741) (lf 8117459179931387346952) (lf 106115557187741) (lf 106115557187741)) (node (lf 140753663541456) (lf 111057654333488) (lf 140753663541456) (lf 140753663541456)) (lf 783718705078321192))) (node (node (node (lf 1409392645) (lf 864783491727163416) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 81370840555540) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405532717255) (lf 6567806583544469602324) (lf 131405532717255) (lf 131405532717255)) (node (lf 2105535) (lf 990907373990936658) (lf 2105535) (lf 2105535))) (node (node (lf 10537246859) (lf 138548935098396) (lf 10537246859) (lf 10537246859)) (node (lf 35737416622097) (lf 122608163815484) (lf 35737416622097) (lf 35737416622097)) (node (lf 1794139) (lf 108856349163556) (lf 1794139) (lf 1794139)) (lf 3178789)) (node (node (lf 1220629) (lf 116560447045686) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 666607518889443336) (lf 3825541145) (lf 3825541145)) (node (lf 16040911015) (lf 936839988938145830) (lf 16040911015) (lf 16040911015)) (lf 3490139)) (node (node (lf 121508719730829) (lf 860280996443275272) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564855) (lf 7453151215494289850380) (lf 1564855) (lf 1564855)) (node (lf 16980533461) (lf 846774593460338738) (lf 16980533461) (lf 16980533461)) (lf 16644333688))) (node (node (node (lf 10134560903) (lf 1116992771199516696) (lf 10134560903) (lf 10134560903)) (node (lf 26940786647049) (lf 114355585286180) (lf 26940786647049) (lf 26940786647049)) (node (lf 16174948497) (lf 7453286327881157722132) (lf 16174948497) (lf 16174948497)) (lf 8658034753)) (node (node (lf 11745222795) (lf 7896071247040891846696) (lf 11745222795) (lf 11745222795)) (node (lf 133602945163411) (lf 1004417079669555274) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725718605909) (lf 846777889042399268) (lf 68725718605909) (lf 68725718605909)) (lf 3211569)) (node (node (lf 3691175955) (lf 136351925076026) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 747672311913824264) (lf 1531963) (lf 1531963)) (node (lf 16846250187) (lf 936842188229836842) (lf 16846250187) (lf 16846250187)) (lf 3457393)) (node (node (lf 86441664369572614215221262) (lf 1004423672310235144) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 7674593209172499939340) (lf 680003) (lf 680003)) (node (lf 16577781975) (lf 945853785262669874) (lf 16577781975) (lf 16577781975)) (lf 7084252365015470014480))) (node (node (node (lf 9740061028098951421956) (lf 16107044888) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1400875) (lf 1004423674323501094) (lf 1400875) (lf 1400875)) (node (lf 1089988771796639890) (lf 846758101054357524) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3326211)) (node (node (lf 82209907356971112272592904) (lf 138549740404776) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4093943829) (lf 1004423677276291154) (lf 4093943829) (lf 4093943829)) (node (lf 138553297895580) (lf 108858899480612) (lf 138553297895580) (lf 138553297895580)) (lf 3506491)) (node (node (lf 6107144219) (lf 119860592590926) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 7748434226463977652232) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911023) (lf 990893079265738800) (lf 16040911023) (lf 16040911023)) (lf 3539325)) (node (node (lf 2214830105) (lf 1004413776973873164) (lf 2214830105) (lf 2214830105)) (node (lf 1712327) (lf 8117396131735627300876) (lf 1712327) (lf 1712327)) (node (lf 16980598971) (lf 8117504242315940200504) (lf 16980598971) (lf 16980598971)) (lf 7895990169053459496976)))) (node (node (node (node (lf 1335429) (lf 8855401004873196158992) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 860288693830090772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315480589) (lf 891794094777729044) (lf 7315480589) (lf 7315480589)) (node (lf 1056879) (lf 936857581392625734) (lf 1056879) (lf 1056879))) (node (node (lf 11476885643) (lf 8855301932278463594524) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 945860937054306354) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 999917328870719638) (lf 936839987327189028) (lf 999917328870719638) (lf 999917328870719638)) (lf 3424537)) (node (node (lf 5570453523) (lf 138550143057966) (lf 5570453523) (lf 5570453523)) (node (lf 4362543159) (lf 666607514057605128) (lf 4362543159) (lf 4362543159)) (node (lf 1925283) (lf 91266713255974) (lf 1925283) (lf 1925283)) (lf 3440975)) (node (node (lf 85837127663781805736280084) (lf 138555109113976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021021) (lf 936823496263729160) (lf 139100906021021) (lf 139100906021021)) (node (lf 8255332435) (lf 114356189265968) (lf 8255332435) (lf 8255332435)) (lf 1134999476013858856))) (node (node (node (lf 10000343173) (lf 11274616856) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 105014500835364) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297862) (lf 765693307761541140) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2056383)) (node (node (lf 10537246853) (lf 7822203205952626606120) (lf 10537246853) (lf 10537246853)) (node (lf 62126769446953) (lf 936857580520210502) (lf 62126769446953) (lf 62126769446953)) (node (lf 138003542139091) (lf 120952453464100) (lf 138003542139091) (lf 138003542139091)) (lf 3326245)) (node (node (lf 5704491029) (lf 136351656640566) (lf 5704491029) (lf 5704491029)) (node (lf 66524816023593) (lf 828737101985251336) (lf 66524816023593) (lf 66524816023593)) (node (lf 66528037642281) (lf 91266713714726) (lf 66528037642281) (lf 66528037642281)) (lf 3162467)) (node (node (lf 8117414157133615939724) (lf 846751503112175624) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288241712) (lf 666609717644263436) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16644980948) (lf 8117459203021131530290) (lf 16644980948) (lf 16644980948)) (lf 783705503086870544))) (node (node (node (lf 11208417415) (lf 12885426200) (lf 11208417415) (lf 11208417415)) (node (lf 57727112224777) (lf 122610311200804) (lf 57727112224777) (lf 57727112224777)) (node (lf 102157552558725185994768402) (lf 801722104512135188) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 17249050817)) (node (node (lf 13892968591) (lf 9298023796645367906344) (lf 13892968591) (lf 13892968591)) (node (lf 1089971177395601554) (lf 111063493050442) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8389369941) (lf 101162317971492) (lf 8389369941) (lf 8389369941)) (lf 3391797)) (node (node (lf 14429642899) (lf 8855392024062220468288) (lf 14429642899) (lf 14429642899)) (node (lf 94902964506261946789871642) (lf 828737101985349640) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 13429788193594314408036) (lf 846774590507466800) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539315)) (node (node (lf 1564833) (lf 74774039224328) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854511682) (lf 891789696731316236) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8121032761) (lf 7453331383668640809016) (lf 8121032761) (lf 8121032761)) (lf 9150287701274697891856))) (node (node (node (lf 92918464454789) (lf 6420223628153316507676) (lf 92918464454789) (lf 92918464454789)) (node (lf 12550791339) (lf 1004411579963850794) (lf 12550791339) (lf 12550791339)) (node (lf 5704933397) (lf 891794097059708948) (lf 5704933397) (lf 5704933397)) (lf 3211529)) (node (node (lf 82209907429036952849055752) (lf 102266258800686) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 30239992635415) (lf 115455969452114) (lf 30239992635415) (lf 30239992635415)) (node (lf 778319) (lf 945870276460675108) (lf 778319) (lf 778319)) (lf 3408193)) (node (node (lf 10537361555) (lf 9150666037728258162766) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 6936804508817045258248) (lf 1548349) (lf 1548349)) (node (lf 62129856946281) (lf 936852081955274800) (lf 62129856946281) (lf 62129856946281)) (lf 3441023)) (node (node (lf 4362346521) (lf 1004418175020449804) (lf 4362346521) (lf 4362346521)) (node (lf 13960265864) (lf 846753702739410956) (lf 13960265864) (lf 13960265864)) (node (lf 16846250171) (lf 990893080071340088) (lf 16846250171) (lf 16846250171)) (lf 100065222246416)))) (node (node (node (node (lf 1204363) (lf 138548129792016) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 909832138022010900) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315628045) (lf 990873288056274964) (lf 7315628045) (lf 7315628045)) (node (lf 1007711) (lf 936859780147445834) (lf 1007711) (lf 1007711))) (node (node (lf 1155085) (lf 8855392004271011168284) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 891817741928415288) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8120885333) (lf 93461709930532) (lf 8120885333) (lf 8120885333)) (lf 3440925)) (node (node (lf 12013707411) (lf 102266795671606) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 6789068426640514777096) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047258149) (lf 846767996390572070) (lf 7047258149) (lf 7047258149)) (lf 3277139)) (node (node (lf 86322065875085) (lf 860264503768612872) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091037) (lf 74774039298056) (lf 16980091037) (lf 16980091037)) (node (lf 2056435) (lf 120953259130928) (lf 2056435) (lf 2056435)) (lf 12483584058))) (node (node (node (lf 1220741) (lf 963865983540641816) (lf 1220741) (lf 1220741)) (node (lf 57727112241189) (lf 12818186276) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092016033906830) (lf 891794094777827348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1958111)) (node (node (lf 1140973575) (lf 9297942731852075089960) (lf 1140973575) (lf 1140973575)) (node (lf 11216124826914795094032) (lf 1004418178912763974) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 138003407790235) (lf 846774590507466788) (lf 138003407790235) (lf 138003407790235)) (lf 3326247)) (node (node (lf 85771907383428) (lf 105565599039546) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184567) (lf 936823494652755976) (lf 136902151184567) (lf 136902151184567)) (node (lf 13282196222757368004648) (lf 93465468076074) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3211625)) (node (node (lf 270359) (lf 909832137216704520) (lf 270359) (lf 270359)) (node (lf 106115557171361) (lf 828739301008506892) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121147447) (lf 7748542335944778924082) (lf 8121147447) (lf 8121147447)) (lf 9663873040))) (node (node (node (lf 1122313) (lf 963883575726948376) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 1004396186532397094) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410953392339) (lf 7674674278363839266836) (lf 120410953392339) (lf 120410953392339)) (lf 1157563659344281792)) (node (node (lf 26939175854093) (lf 9150539916047970631720) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825623077) (lf 1004418179583852624) (lf 3825623077) (lf 3825623077)) (node (lf 12839492372788973043740) (lf 990895278289027108) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3408183)) (node (node (lf 963870385950048390) (lf 119859653066816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399648923) (lf 945830694041813000) (lf 103916399648923) (lf 103916399648923)) (node (lf 7449731119) (lf 945853783786012720) (lf 7449731119) (lf 7449731119)) (lf 3449251)) (node (node (lf 1564827) (lf 1004384090159480844) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 990868890009862156) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140754200477880) (lf 846777892263657528) (lf 140754200477880) (lf 140754200477880)) (lf 7084306408210998558736))) (node (node (node (lf 756683911430455428) (lf 9297915703657241051164) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15772115115) (lf 108858027065392) (lf 15772115115) (lf 15772115115)) (node (lf 14832804051) (lf 909808495837659156) (lf 14832804051) (lf 14832804051)) (lf 3326217)) (node (node (lf 114908697043081) (lf 105564793733166) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407757334) (lf 122610311299164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 115455700910116) (lf 843877) (lf 843877)) (lf 3522881)) (node (node (lf 12550627475) (lf 131955623329876) (lf 12550627475) (lf 12550627475)) (node (lf 4094124061) (lf 8117396129536604045320) (lf 4094124061) (lf 4094124061)) (node (lf 62129722499121) (lf 936857579513495600) (lf 62129722499121) (lf 62129722499121)) (lf 864780748316999696)) (node (node (lf 12953329809) (lf 122604942589964) (lf 12953329809) (lf 12953329809)) (node (lf 129207314800843) (lf 8117477196528920117260) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792364093) (lf 8117459208518689669180) (lf 68726792364093) (lf 68726792364093)) (lf 7822284257551779889168))))) (node (node (node (node (node (lf 548869) (lf 9298023783451228373008) (lf 548869) (lf 548869)) (node (lf 417827) (lf 860278798225293332) (lf 417827) (lf 417827)) (node (lf 128657491845258) (lf 990868890815528972) (lf 128657491845258) (lf 128657491845258)) (node (lf 14020102025498287898684) (lf 945859282820808764) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 5033517067) (lf 7822239228152575868956) (lf 5033517067) (lf 5033517067)) (node (lf 12617859212) (lf 120959097602096) (lf 12617859212) (lf 12617859212)) (node (lf 14832803989) (lf 945837292856688660) (lf 14832803989) (lf 14832803989)) (lf 3522833)) (node (node (lf 936836693155233932) (lf 116559910174766) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 135801968418983) (lf 630578717038575624) (lf 135801968418983) (lf 135801968418983)) (node (lf 843811) (lf 801731996492890150) (lf 843811) (lf 843811)) (lf 3293511)) (node (node (lf 8043618171440365453450) (lf 136353804124246) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 8117414143935113560072) (lf 68723839311901) (lf 68723839311901)) (node (lf 17181843694) (lf 936859778536783920) (lf 17181843694) (lf 17181843694)) (lf 819744752848519196))) (node (node (node (lf 872488965) (lf 1116978477548142616) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 990873288258060308) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929465358) (lf 7674593213570546450452) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2105591) (lf 990906274479308880) (lf 2105591) (lf 2105591))) (node (node (lf 9887580933094851559428) (lf 119857237147676) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737416622121) (lf 891816086688284732) (lf 35737416622121) (lf 35737416622121)) (node (lf 189121772027928) (lf 97859890708516) (lf 189121772027928) (lf 189121772027928)) (lf 3408159)) (node (node (lf 14161240211) (lf 9298023804341949300790) (lf 14161240211) (lf 14161240211)) (node (lf 4362543145) (lf 7748299118475156291592) (lf 4362543145) (lf 4362543145)) (node (lf 7047274535) (lf 7674755353052736733222) (lf 7047274535) (lf 7047274535)) (lf 3277145)) (node (node (lf 121506840682637) (lf 105012487553032) (lf 121506840682637) (lf 121506840682637)) (node (lf 516143) (lf 6789068428839538032652) (lf 516143) (lf 516143)) (node (lf 16309182643) (lf 828760194950823986) (lf 16309182643) (lf 16309182643)) (lf 14228414548))) (node (node (node (lf 4765048839) (lf 954863182198259736) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999399) (lf 122608834625572) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965201) (lf 81370840170516) (lf 7583965201) (lf 7583965201)) (lf 8658067569)) (node (node (lf 9731956871) (lf 102265856147496) (lf 9731956871) (lf 9731956871)) (node (lf 92487031319406406267060242) (lf 122608834904134) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9224371956382669815962) (lf 990889780730806308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3359023)) (node (node (lf 1237015) (lf 117660227125306) (lf 1237015) (lf 1237015)) (node (lf 136351858475176) (lf 747672308155727880) (lf 136351858475176) (lf 136351858475176)) (node (lf 7181262891) (lf 7453376411968333201450) (lf 7181262891) (lf 7181262891)) (lf 3244397)) (node (node (lf 778267) (lf 1004418174752014344) (lf 778267) (lf 778267)) (node (lf 1153027620231119008) (lf 990868890009763852) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16712130743) (lf 936846586007912498) (lf 16712130743) (lf 16712130743)) (lf 6420169578360718196752))) (node (node (node (lf 9740061023700435124228) (lf 981902372551442456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101166412513416) (lf 1004411579695415334) (lf 101166412513416) (lf 101166412513416)) (node (lf 133604958691475) (lf 7674692292762348781588) (lf 133604958691475) (lf 133604958691475)) (lf 3285391)) (node (node (lf 44533509398541) (lf 8855419032465845207080) (lf 44533509398541) (lf 44533509398541)) (node (lf 4094107685) (lf 114356457824336) (lf 4094107685) (lf 4094107685)) (node (lf 121510666338460) (lf 945864778902454308) (lf 121510666338460) (lf 121510666338460)) (lf 3359035)) (node (node (lf 84626873552489231146975240) (lf 9298239982621621616704) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 7305712368694143107080) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040943823) (lf 891813885987192880) (lf 16040943823) (lf 16040943823)) (lf 3416479)) (node (node (lf 1826959) (lf 891817738975625228) (lf 1826959) (lf 1826959)) (node (lf 14430036103) (lf 801717706465624076) (lf 14430036103) (lf 14430036103)) (node (lf 16980599027) (lf 7674755362948341383224) (lf 16980599027) (lf 16980599027)) (lf 9297915697060171284496)))) (node (node (node (node (lf 1106053) (lf 116557896908816) (lf 1106053) (lf 1106053)) (node (lf 10773348921001831055364) (lf 801722101760671764) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436432397) (lf 801722100888141844) (lf 5436432397) (lf 5436432397)) (node (lf 17249050813) (lf 909835983359918150) (lf 17249050813) (lf 17249050813))) (node (node (lf 13624254603) (lf 8855274910680699322396) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 891817741525762098) (lf 1433647) (lf 1433647)) (node (lf 5839151175) (lf 91262686642212) (lf 5839151175) (lf 5839151175)) (lf 3293461)) (node (node (lf 1543675923) (lf 119858445107246) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 6936606350433440595976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 936839987327270950) (lf 1990887) (lf 1990887)) (lf 3457357)) (node (node (lf 51129237020685) (lf 138553095848026) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472891) (lf 891787499989942280) (lf 139101174472891) (lf 139101174472891)) (node (lf 17181843664) (lf 111057922768944) (lf 17181843664) (lf 17181843664)) (lf 864783498371137576))) (node (node (node (lf 2483134469) (lf 927833887449874456) (lf 2483134469) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 122605479460884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113813078204559) (lf 7305676346494193844244) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056439) (lf 115455969525842) (lf 2056439) (lf 2056439))) (node (node (lf 86321394720901) (lf 9298239962830412316700) (lf 86321394720901) (lf 86321394720901)) (node (lf 62126769446959) (lf 103361341546556) (lf 62126769446959) (lf 62126769446959)) (node (lf 51133398278219) (lf 111055640854564) (lf 51133398278219) (lf 51133398278219)) (lf 3195173)) (node (node (lf 1946361877) (lf 117659958689846) (lf 1946361877) (lf 1946361877)) (node (lf 8120639529) (lf 747672307484622856) (lf 8120639529) (lf 8120639529)) (node (lf 16577781927) (lf 936839989206581286) (lf 16577781927) (lf 16577781927)) (lf 3277149)) (node (node (lf 6936696433977169445004) (lf 74773166424072) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564847) (lf 7674512144379207122956) (lf 1564847) (lf 1564847)) (node (lf 16980582613) (lf 846774593728774194) (lf 16980582613) (lf 16980582613)) (lf 16912769148))) (node (node (node (lf 11208302727) (lf 1135007169977434136) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128485) (lf 115461539381284) (lf 57727649128485) (lf 57727649128485)) (node (lf 131955422773392) (lf 7674647256766074994708) (lf 131955422773392) (lf 131955422773392)) (lf 8657969217)) (node (node (lf 13892706443) (lf 105564391079976) (lf 13892706443) (lf 13892706443)) (node (lf 133603213598867) (lf 945866985240674378) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389369947) (lf 936849882931986468) (lf 8389369947) (lf 8389369947)) (lf 3244337)) (node (node (lf 5838659603) (lf 138550948364346) (lf 5838659603) (lf 5838659603)) (node (lf 32439015923739) (lf 765686706665242632) (lf 32439015923739) (lf 32439015923739)) (node (lf 16846250155) (lf 990885383758381098) (lf 16846250155) (lf 16846250155)) (lf 3482023)) (node (node (lf 1319067) (lf 105012488110088) (lf 1319067) (lf 1319067)) (node (lf 1745029) (lf 747674510937079820) (lf 1745029) (lf 1745029)) (node (lf 16577781943) (lf 990889781536456754) (lf 16577781943) (lf 16577781943)) (lf 7895909104260166680592))) (node (node (node (lf 92918464454791) (lf 16643981336) (lf 92918464454791) (lf 92918464454791)) (node (lf 32438747488267) (lf 91266445205542) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089990970819895442) (lf 7453376399873705295892) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 3350935)) (node (node (lf 82209907429028706310520840) (lf 9150666016837537234984) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1387141674337452068) (lf 115461539561554) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 1826911) (lf 936859778536783908) (lf 1826911) (lf 1826911)) (lf 3522875)) (node (node (lf 3959644179) (lf 131955220676686) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150620029082) (lf 8117369107938839773192) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040714415) (lf 101162049536048) (lf 16040714415) (lf 16040714415)) (lf 3359103)) (node (node (lf 2214830097) (lf 936825694683004940) (lf 2214830097) (lf 2214830097)) (node (lf 1630345) (lf 828739304229896204) (lf 1630345) (lf 1630345)) (node (lf 16846315739) (lf 936849884542795832) (lf 16846315739) (lf 16846315739)) (lf 95667175669776)))) (node (node (node (node (lf 1138823) (lf 119856431841296) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 828743701672427540) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315628113) (lf 909808493555646484) (lf 7315628113) (lf 7315628113)) (node (lf 1056863) (lf 990900776652734534) (lf 1056863) (lf 1056863))) (node (node (lf 13624369291) (lf 113260167282716) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 990889780932476978) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1108007568553951382) (lf 990883183660941348) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3473689)) (node (node (lf 82814444134824463330082835) (lf 9150666020136072118318) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3825655849) (lf 6272559592575707807752) (lf 3825655849) (lf 3825655849)) (node (lf 1990819) (lf 7305712385186817523750) (lf 1990819) (lf 1990819)) (lf 3490127)) (node (node (lf 85837127663781805736280076) (lf 105013293342740) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559197) (lf 936823496532164616) (lf 12953559197) (lf 12953559197)) (node (lf 7718199347) (lf 114356457701424) (lf 7718199347) (lf 7718199347)) (lf 11678277678))) (node (node (node (lf 1122437) (lf 1080956277062172696) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 91265840758820) (lf 26940786663461) (lf 26940786663461)) (node (lf 8191291231262545068174) (lf 801722100888240148) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023663)) (node (node (lf 702640716170477700) (lf 7895990182247599030312) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695639569) (lf 1004417079401119814) (lf 62125695639569) (lf 62125695639569)) (node (lf 138003542139083) (lf 6979715108) (lf 138003542139083) (lf 138003542139083)) (lf 3162407)) (node (node (lf 83418980732527781374738436) (lf 138550679928886) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524816023577) (lf 846751500763168776) (lf 66524816023577) (lf 66524816023577)) (node (lf 13282196226605860044900) (lf 891806189405732906) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195235)) (node (node (lf 8117414155484147122316) (lf 891817738707189768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288241696) (lf 666609717912698892) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16913416404) (lf 891810589734125618) (lf 16913416404) (lf 16913416404)) (lf 819734300642705424))) (node (node (node (lf 13355901063) (lf 1080969471201902616) (lf 13355901063) (lf 13355901063)) (node (lf 31339370061833) (lf 12818645028) (lf 31339370061833) (lf 31339370061833)) (node (lf 102158438002440724053245970) (lf 801722104780570644) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 17249018097)) (node (node (lf 7600842263877932630150) (lf 113260972589096) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089973376418857106) (lf 122609103339594) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6241820701) (lf 891816085010481188) (lf 6241820701) (lf 6241820701)) (lf 3424565)) (node (node (lf 12282159239) (lf 9298113881832055013440) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665770) (lf 846751500763267080) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1957999) (lf 891810587452260400) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 1826977) (lf 122604674187272) (lf 1826977) (lf 1826977)) (node (lf 12027664488512300269574) (lf 909804095509233676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13872528070710259417144) (lf 7674692312553558081592) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 9297861653864642740240))) (node (node (node (lf 9731907717) (lf 7084306414808068325404) (lf 9731907717) (lf 9731907717)) (node (lf 11745452171) (lf 945860936517435434) (lf 11745452171) (lf 11745452171)) (node (lf 51132995624981) (lf 891794097328144404) (lf 51132995624981) (lf 51132995624981)) (lf 3227913)) (node (node (lf 79724190736521) (lf 9150422825756193669166) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258023) (lf 122609640243282) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827035) (lf 990906273405468708) (lf 1827035) (lf 1827035)) (lf 3440961)) (node (node (lf 10537361547) (lf 117661971955796) (lf 10537361547) (lf 10537361547)) (node (lf 4362575931) (lf 7305739390291907379208) (lf 4362575931) (lf 4362575931)) (node (lf 70926084186217) (lf 103361072824368) (lf 70926084186217) (lf 70926084186217)) (lf 3506559)) (node (node (lf 4362346513) (lf 990868890211549196) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 7674737324360576057356) (lf 1663051) (lf 1663051)) (node (lf 16846119099) (lf 990893080339775544) (lf 16846119099) (lf 16846119099)) (lf 9150404794865009737744)))) (node (node (node (node (lf 1335435) (lf 9150666003643397701648) (lf 1335435) (lf 1335435)) (node (lf 100616656707719) (lf 1004413777510744084) (lf 100616656707719) (lf 100616656707719)) (node (lf 1495254456089575498) (lf 81370840072212) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 974943) (lf 990902975675990090) (lf 974943) (lf 974943))) (node (node (lf 15944059559947) (lf 9150539909450900865052) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176664260774) (lf 1004411580903374904) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167513) (lf 909820588183601188) (lf 5839167513) (lf 5839167513)) (lf 3473693)) (node (node (lf 14161191059) (lf 7822284278442500816950) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 6936642379230459625480) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315693605) (lf 7453376409769309945894) (lf 7315693605) (lf 7315693605)) (lf 3293523)) (node (node (lf 103914386186381) (lf 630578720997998600) (lf 103914386186381) (lf 103914386186381)) (node (lf 1135012671898730652) (lf 666609713080860684) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990867) (lf 120953527566384) (lf 1990867) (lf 1990867)) (lf 12886237248))) (node (node (node (lf 1105927) (lf 11677319192) (lf 1105927) (lf 1105927)) (node (lf 31339370061863) (lf 105015306240036) (lf 31339370061863) (lf 31339370061863)) (node (lf 1712209) (lf 909808493555744788) (lf 1712209) (lf 1712209)) (lf 1958079)) (node (node (lf 3154255887) (lf 7084369471799921393704) (lf 3154255887) (lf 3154255887)) (node (lf 11216124835161333628944) (lf 990900776048754758) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9224371956933029675210) (lf 891810587452260388) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162411)) (node (node (lf 116558702747794) (lf 8855301948771138011194) (lf 116558702747794) (lf 116558702747794)) (node (lf 136901614297257) (lf 945830694041714696) (lf 136901614297257) (lf 136901614297257)) (node (lf 13282196226605860044840) (lf 93465736511530) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3260777)) (node (node (lf 270351) (lf 1004413776705437704) (lf 270351) (lf 270351)) (node (lf 141300197728441) (lf 891789696731217932) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986667575) (lf 909824988243640370) (lf 7986667575) (lf 7986667575)) (lf 1080943082922508304))) (node (node (node (lf 13745036271623) (lf 13825064984) (lf 13745036271623) (lf 13745036271623)) (node (lf 101716168335497) (lf 860285396503117862) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605092925651) (lf 8117396136133673811988) (lf 133605092925651) (lf 133605092925651)) (lf 3162371)) (node (node (lf 26939175854089) (lf 117659019165736) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825623061) (lf 990906273606893648) (lf 3825623061) (lf 3825623061)) (node (lf 139103053766869) (lf 103361072824356) (lf 139103053766869) (lf 139103053766869)) (lf 3424567)) (node (node (lf 1677910025) (lf 131954281152576) (lf 1677910025) (lf 1677910025)) (node (lf 138001394393267) (lf 990866690986606600) (lf 138001394393267) (lf 138001394393267)) (node (lf 16175194347) (lf 990889780730806320) (lf 16175194347) (lf 16175194347)) (lf 3187075)) (node (node (lf 1826971) (lf 105012755988492) (lf 1826971) (lf 1826971)) (node (lf 14430101703) (lf 76972793659404) (lf 14430101703) (lf 14430101703)) (node (lf 2056315) (lf 7453376419664914595896) (lf 2056315) (lf 2056315)) (lf 7822176171160722800656))) (node (node (node (lf 1138699) (lf 7084333436405832597532) (lf 1138699) (lf 1138699)) (node (lf 15771984011) (lf 122608834625584) (lf 15771984011) (lf 15771984011)) (node (lf 1745107) (lf 7748569341049868779540) (lf 1745107) (lf 1745107)) (lf 3244301)) (node (node (lf 114909770817677) (lf 8855301942174068244526) (lf 114909770817677) (lf 114909770817677)) (node (lf 101717107957927) (lf 120953527591004) (lf 101717107957927) (lf 101717107957927)) (node (lf 942181) (lf 115455969345572) (lf 942181) (lf 942181)) (lf 3547567)) (node (node (lf 14698111123) (lf 136353669906516) (lf 14698111123) (lf 14698111123)) (node (lf 8389107771) (lf 828737105206640648) (lf 8389107771) (lf 8389107771)) (node (lf 62129454063665) (lf 945864778902454320) (lf 62129454063665) (lf 62129454063665)) (lf 10939924496)) (node (node (lf 105563922071696) (lf 76973062479884) (lf 105563922071696) (lf 105563922071696)) (node (lf 129207314768011) (lf 909804097522712588) (lf 129207314768011) (lf 129207314768011)) (node (lf 14020102025499227553884) (lf 891816087292264508) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 7896071233846752313360))))))
set_option maxRecDepth 524288 in
private def p23014 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x114a22dc3cd08b511561e68454896313c4258442789ea109a37ec6ff0df91bbe37f86ee8dcb1bfc37246cb8dfe1b2a343c6ff0d0d073639981cc8d431ccc35047178e661c5a378c7330e591a163998684801b1bc400646b58de21ad233ec6f10cf919a639886688e531cc4394471f8e621c7a024c74f00911d2e3a7874c8daf1d7436b41178ece045a39cc7670ec91ba63b386e88dab1d9c36a46a98ee21aa2336c7710cd91cae3b8872a8e231dc438846e78ee21b9a36dc7710db51cbe3a5872e8e4f1d2c39346cf8eae1b3a33fc7570cfd1c963b087248d9b1d8436646a58ebe1a9232fc75f0cbd1c663af87188c471de431147378ee6188a39ac7770c451aae3ba86228d531dbc31145998eaa1662285c7370a151a9639a850a8d131ce428541cd8d560732338c6a9039919b635281cc822f1a2408b40498ce20122006c66d001919a6334800c8cc7198c006465f8cbe00321aac3a306a90d661d18358885313d42144459879a11620a2c4f702893b3e3188ece9d3314c474c4eaf8a8e3aba753c1fd1d4d3a6e2d38e9a9cc708347314173874605ca73ac3c91ce939fe27b8e7e9c97138c725429f875e0a7a152c3af054910f627d843c897f13dc25f443789f610da21ac4fb086910ee27d843a86170eb4185430f875a0c3a188c3ad06210dce1d5837286d70eac1b54231841208c2116c209045908ce104823285a3083416842d5841a0b52115c2090455126e27c849a893313e424c449789f2125a184c3ad06110c361d6830c85b3083416c42d3841a0b4a16bc20d05ad0a0e1058282892713e4249449589f212521e1c3a907850f061d483c0898f13dc26344c389ee130a260c4f70981131627b84c4873707ec1cd4e6189f2398273cc20d1cf139961d68e648e1700f438546958eba1a52774c1c503210a8611582310a5a0a82773c29d01a2032403e46a78d4e0732772c50f0b651b7e3ae86de9dc715942c34ee182f206ba76fc1fb07893b7602c853107d5033606880cd00453b6e0f883791db305ac0ca46a38dfe1a8a24ec4a3093a21a276bc5610abe14623adc75d0eb53b56027803500f93b4e27c85cd07ca1262766c4f911863b342e6849886df0eac1b746c58de21b12768c01900f93b3e31486129d9b013c118446989ee13e4234452f8a5e14b4321436d84ea0db2765c2b1120139ee3298e7a9d931494022853d00d23b1e3a0867b8e6219ea762c0bf052d0dc61d583709d870eac2f683709d8319143014ebf83f202cc08342a3875e0a8a75ec3a903f60f0275dc29f1d7315b42b485188953123c2544eb7987205845aa4eb58c5e18942ee4eb38c8e180a758c3ab0b3a16841b94eaf840a021c139468f8e621a3a348c6f10d213ab6286850f0bf1230e29888c29d5719543094ea98ab60e9c15880bf05293a9e064810687370e6c752c65507893a8e32483b69d4307f41e2419d816602b40ce805300453a7e00286ac9d3b13ec27c83ea8da3021c138410b8ebe1b42082c10b03a604123f4c2ab056a1fa274dc12908e10bee1d282fa9d330bfc4614e978046393c166830c9d2b023c2014e9382f605dc20146c78ee21b1a34dc7670d35179e2f485e70a313a460fe80c902113a3e6588d0f04762d6a746c5490ae108be104822e9d17023c20248c38412230a1e3c3a90cb20cf41e34e8987520f1a743c1c501e13a160fe810a9d0705b4258443989f6035421c4e81811e101a73fc5ef08c6130a73ec0c9020917960fe810882e717940b983589cf7157c3214e798b4e04a416a4e77819206e60fe8100836f06dc0e781b89ceb14a402383da9ce70254288850d050605f40114e71841e39be03386af0ceb1d8433a4e6d807204f2735c0fd016d39a612a820e9ccf093c10747478eae1d1a732c5d102b60c32731c5a50bee0b5a730c5d102b6125a72fc5630b1539760e981d1054618dc18741458bd6130a09fc145002604fa2c7c11b027916262c486290b1d396e2a8809908091c76280853a8237046c08c81e88d6f1c7435b44398ade10e271cc3af0541068e27d856f087906760ce81a3015a07a408c8209016e008c0ce81a31c71391e1068e46985f0fb461746bd89f610e2337c66f0d791c1e35d87018e621c1a330c6610e013966380871d8ebe1cea387c74f0e1d1afe2a28543193d00163af86be80070014001854504e1199e333871c800f001c000873d8a4a0f62332c6650e791c0e33287029a6f34ec1f68d369caf0fb45ea46b98ec21ae2385c48b07a10a761d7829c8cd719ac3854e558d721d843604e538ebe1ada341c74f0d0539460aa81590045393e0ab81530045393627b80cb018e008c23284c30982153420243c587520f12725c5eb02f6130a492c0bf055a03ca461c05904610ee61d083b890b301bc03a8022865f0cbc1958315064e230a197c32f124a0c5c469432f86360cbc45f484d909a2164198831b10892166426892506322162426c32b062a0ca44264e498afe15f46fc4e47823a168416a4e4583a207640da4e4382ee05ec203420f8402083a165c2090a1e0b2c1194e418c5a18940bc836e9c7f38fc2be85791aed38fe6bc857f1c1538f671e8d630afe374a71ec57d0af2358271dc0531c7301540f447f3855e0ae43f94e3780760f4271ac03902852e7e7198e35004e00ac5cf4e359c662c540178b049c6700a40168031160d) (q (ReplayFast.packedGroup 6 0x282c508851d0402151c24c820f08da1ab45118a3b8b2e1a9250ec04507560eb416c8a1d147628fc10281110cbe05843398068943b01141d583ad05b2080450e86610cbe0d5c0898111091a11b454a4a1d8d5a083c172851d15310f8e57c83ab0c7e07941d683af087e10ec1f183d1001e0044009803d007608cc286850f080a0b644ef840f13cb287452482e51525277e4ec89e505ca277a334c6690d650f8e21f83e315023f3c31ac63503ba11fc24284c295031214543840b15f22ac456a843f03c618fc316863b093211fc567858d1502123c2bf898495f30eb41d78aa58a6201641194a87887e0eb454388c31f6a0fd2543c43f03ca07547968af90c5a10fc1f1863b150e272412f85dd154a17547c04a8795f218b421f863f0b1a2a1c074857f10313f3e1d683af0802100c286801704650f8e31f81e5075a0ebc21d83e107c608ca7e6c017016d3f2e29283d49f93167c2d84a5f890a38da51ac7470aa91b2e36586228a7314e451a4a07803a050229ccfb914be0b943858a068a03140429c4fc78a4a01141ab4fc58c5a18ec2ee4fc38b2e3f0608a84569f7f120c08f81409f7b00dc1e84fbb875a0ea41a14fb987560eb47dbc5a105a53ed61d683af1f67013c1154f6b8ab63daa2dfc3a30bc61aa20a8c37b02a216fc161831505f61cf47d8c6db0de53bee32781f705723bea7d7c20b04120a7a7d6c6570b0d168e2d285a29e93008c0668f489f5716b475c4fa99c720a8c13c821d0a313c8e0618f229dd71af421d83fd1dd53e9e31386370b0d3e9622485889f4706142fb84c29f43031406380229f3f39741dd4f9d82d6178c1ac4f9b872e0f127ccc1fd1f230d047c84f978dbe1baa3b6c4db0ed93e566d08b9d049a34127c9c251196d3e4632c8e888edb0e043b64f8f9f1e09641258d049f1f32e41298da09f1b3e347c78cd3049a35ba7c7c25b04aa32a27c6cb5516fe093c59a4f8b9ca212627c4c32502920bf62de82fc9f0f11f426346f1929a265445583810de13e1625084a312ed049e0ad849a8247049c09181e89d67117424946f192e226444ca898d0de222aa266c5e1099a3aca7c1c1f5070a192419483b69f03206c22189709eff15bc06a843a9eb705447ad4f7d87de09aa796c07b02110e561ca8f2c9ef716842da4f1783de191c0528f169d0f07bc34286a11d0d3de60a885bf039a1b8c17d4f7781a20894151466d88ba125a06ec16b074607bc336819101ba038c3388f758d2a059a336c69d0d321a5433680df02cd3dce02182169ebb15bc7ae4f71853a07841884f6f8386059a7b6c12f03da0652302c5e10c093dae15885809e9b3d340ca4f6989b622aa184c15306113d960a88f649ecf056c24c4f6589e60e8c2df82c305f63d8e37286229ec30a8c10d8225068d3d7e06682a29ebb03541514f5b8b7e0bea7acc01902793d5e0bf81e89eab18943148f53898a3d460ed86bc9e9f0cec74486270c523d0a0cbc6a3032d3d3635086ec8edb05ac2f1876d032d3d2e35186029e9309dc71c4f4787461b9c3368359028e0b041864f4583b613127a0c219053e0a7431b8f409e8708641518f4183c20c3a79fc45d1cc13c361c58f0c9e7b09d43bbc0d50eed3cee31a86128ee31dc403e4f3983b6042279bc11d02813cd628985b482ef09ec0bb4f33832e3cc635086fa9e1f03040784f0d9e1e09d41e281cf03a63c3242cc6311de905de164802282eb05d40bb88589e5f05d40bb80229d4b07f47524f2d82f23b0a795c6270c5e184a143c275050d3ca632985869e4f17243214f2587f23c8e2ae84268b47168c3214f2183f63c7e32d83c49e3b14f478dc6650d5d3c662a782829e2f154c3b7c0bf0ab61dba78ac59b0b693c4e3298ee29e2302fc15680f09e1f09d4312862906e2076c77a4f0d9dea18c41b84f0b8c920ee43028f098e721bd203ac07501620412783ce4f061d3c1606184289e0702c405580229e03131c262845d09d93bfe2ac89249dfb0ab405f8efb877239740784ef98be205f416783729def032477ac2751c713bce37e85808de3154c32384db02da17841fc86050de212c23b6c6050d471a8c3b64ef180f60412777c43f0b113bb6141828a9d7f032475f4eeb87c21462766c04f045d3a1e74381969d8b05ec2624ebb83b6040a378c6f10ed50a5636382949d470f7c21b4e9782620652741c1f11cf7193c1dc4e678c0a186c2c04e5d8d0a1bea726c0c91c71249606084268ea7012c03e45838e96160a37ec6fd0ea51fa6052819a8ef3159471c47778ade38e23bac55d052d1a1e07986870b051dce1248cb68ee3012c02681e88e6b073439a476f81e21604343c6870ea51d9e00b807c8ecb0f7c24c444d889a16223b0c565053d169e09485a705ad067601c819c8ebf0314726475d875a3a5a150c20905411d5e1d78eba8eab082476645e98bd239ea3a7c3a71d890db61d7836c8e9b0adc3f4473d87423a8a368c5470da11cce2788e828e63075472e472d87921cf237fc51d1ccd0eee1d083ba852b0e9c14a4273840a09ca138c20504e10fee1e583fa87b707dc49243d587920f521abc3c907b50bf61d282fc842f080c10b42158406085214bc3a7052d0be61d282f8858f0e8c1ab4207840e0b1a1dbc3a1076d0ed61d083b487670e841d94457879a115a1ebc3c907ad0f661e483d887bb0f241ee4453879a) (ReplayFast.packedGroup 6 0xb9c5488e3515513f8e5338abd84be013c51146758cea1a3254fcaa91dba2992530ca911dba2982535c4f909f629ac76e8abc93773a7401f8068935713e427d89bb1dba26aa531c4f909f62a7c76e8a6293c713e427d89e295cb13e427d8ae49c6b04740d48e349fc319f43844fdf8e16287a76ac0fd1da9287e50f8a329fbb0bfc16949cf8a3a093c4e74fdb89ee13ec0478408943f28bc4ee8a5f143e28a27ecc73b0a6d3f5e3308e7484df081428d826e9fab2b642578af6943f13dc27d8e950822287a7e9c01d02793f4617886d70dd53f3e16c820e945f28bc56b809d05153f0601786fe9e3b3c741074e69884a0f6257ec5270086092410a4af38a3a39a2577c51d041d13a60d584f7091213a2572c5270a4a28e651c8edd148d28be5178ab989ee12147e08ab8958f18442db4a6989f213ec293852514d23b745594aad8e2e109a536ca6d1dba2b02517c70b1452104c50f49fd8b42047416b49d385fe391a319c4f709f63a5223bc6610e32115c22a850307f20f52234c46908fe2bcc319848b145e05844e983ef158e123c2428afd07e62b94577841913f911a638583d1007627f423b8aad08d22bcc0eb81df145e06bc0c6847511352ae652f81d703be13dc3858ab888ef3f3c57e84770e1628ba23bc46915e618cc27c847702c2274c1f78ac7091e25da7e7c4f71f83184427243d9808e14a41ec4ebb80a23a72581c47f08d111ae240846a88e313e427b84fb0806100400e851308e12be62fd85b295af13dc27d80990aa21022274c61109d12a6e2d082d693cb13dc4f28a9a8c6718cc57c8ebb15ca2b5c23d8af3091e0fb45634ad78c662c0c7848ad7082a297c4fe4f0989ee13ec201801107a13aee31e862b087e161454d844110d92a6e27d885e8c6718cc54d88708b070ae42c14a9b95fa13dc267886a94b73c24300463394b618cc5178af905ca2a6c74d8af31f823aea74dc4f909ee3a6a7e0cb0315fa0fb420b8ae48c6718cc7b9c48b027d18ce1ce86330c56184a796c82310d6134c4384ebb891e2b1a577c4f909ee260c27d8aef12d5160e327855903ee11141dd85830df12be627c886895df3a541fc8ad695ab3c243014acf804e038c4cec99d00d92b0e148821488d713e427b846a88d3167c2344ab9835e139a235c11f08d5278e4f58edd13c52ac62fb818506e12a8e10482629543195c2ee4a9d84b614e254cc1cf1d752a5617f82cb05a92a4e4ec881a951f011c10a4a8d8e6e2a1e3748358950318dc2c24a77909a114a539c5eb097d29c62878230949f14341174a498aa2101a521c51b13e628fe78d820e8a0314042aa4a3b9cc20b52515c525008a0f62511c2ff046128762938f728d73149429e46638d72198a50cc2ff05a9049e2e88126942b144c2d84a119ca60852505c013003a02da501c237047229ea4f9c5250af214ea4efc525139f15fc29d49c98a4a14ea4e1c2b1057220ea4dec59f08d926de2458140936719ec4d146718dbe19c24d8c2b9056223e24d1c04500d1214628985b28907167c08f848308d920f624783568e3f003c00c81408cf30b4c168850f003208ca334c08d05050f8e292804500560f8a31ac55101320a0a29cc57b0a750f8e10786ad0d661abc330867b0cca0d5c03484a10a790b6678d853a84df151435241118a722be40f183ab0c5a0eb431d83af075219a41f184990c6a08ac1168fbb007e005c00c850d0a1e14842ee828305b20cbc5388a8d153a26cc23f8aa313be165c1e4847306ae1c243828667022228542408fc11545044610283ab075e00a40888161001a2144137883c8c6b14e433483e30c762be40f1849908e61c2c38f8679139e11fc24286351386268c089848f139214947dc89b10b2e115c38d870307aa108c7e789bd0e5b12bc4c146798cd21c2c33c823508e611fc31a89b7005201140b080690ce6198438c872d15de123c08989e786ae140c22b472d8a4a1cb41ab8423091e3f3c56789e587f221aa4dbc63b15f2078c24c83ad075228ac511848f130e17541a28a148cf3011411a847307560eb42e985ab08fe0b4c33c8a2b14462844292848f022a165c1ab8457109b199c3824679805201140b080690cf21c9c2548a9505ca293a38fc53915f22b0c4db8a19109a16ac38f8a42909b2be40b083ad075221bc2ea834515390f8e1f1862d075a18ec1d48fb507e6097c4268aa093bf2a742478aa293b31284409484d8bba21324d6c7030cc5269e034899d8cea2186357820e901b0584034471f87560eb417282d3151d19a657c81e3075618fc0f283ad0c760ebc1e8800f0022004c012803d006e00ec1158233046a143428785210506277c20284070876112c256849908da19a44ec89f313ce26740b0848f08ea2182334c63b03c6126423683ab075a0b6438f83c9101a28ac4d18a0314162844511851d008a080404081150cd2083a406c3c907560eb416c880d010228744d882e5134d20361e4846d135a29dc50e848f08ea0284406471f958628645218a8f15721474088859708ea083c22c871f0d65277e1d583ad05b2078c31d89df13ca0f2c0418a3f147628745618a7314862a3c28e82050a8e083c24c86ad08da1a942cb8ab894770f2c1d583ad05b2078c31d89a7135a273c4d882010a8e147424c820f08da1ab451d89c2947f0f2c1d583ad05b2078c31d8a2b1406))) (q (ReplayFast.packedGroup 6 0x12648018492a03f131c0ec849a90f304cc43c501d8bc205b430186a30329406e532895ca0330fdc26350178dbe0bea696c24f046e2d3264acc9519f208dc6964c95849e090c64a424184b609041268c98a02b138c762501388862412808c8f1058623d217cc6db05f1403e00e801901ad0be637382f905220b1a806c15b0621402e1268c1e913b04bc099889c9ec73d8c534500983e61f8a803c051086d40160978826a007055423750018e2210a41e98a749ffb3ff412d824f16793ffe0a48a689ffb33e41268b949ff7099410c834504d53c4678889c89ff3046c0ae499d805626727fbc28f04653fd609281e89fe709947f8c21906893fbe5ce8b91082a2c4a7f6cf25041d3fa60158ad7008a39ba51ac15b061d284650886ac8e9328d435840038e8a1d2400286b50006083a792cf250d592a3e2948a8e86bb04941ae48618d9a21827f3c1f1070e1cf234ecb2d05ca2dca30ccdd305ca3232303cfe91655066630381990376066a303c6470d3a1a843ad876b1d82181c30c8fe69fd700c41074fe985ca2dc27f3c57b0bad3f9612c823f19311fde3fb833106361eda3fbc7f706321f027f1cfe306620c6c4254fe392720c644394e499c9237c42bd8dee9fbf0ce442b48ef8b4e0c42470c83711de12844704fdb9f3626427d8c18506e53ea602c822e9f3b2cbc1218b428dab1b5436e46b78a4e2bf435b853a9eaf19340fa8f569f3721b4251897c86bb0d7416b4f658bc63d927c9cf930afe15f46464f93990a15ec6414f7b8c5218dc2ee4e559caa08527bcc6bb0e0239d27b0cf790afa3d827bccd050afe33ea7b3c415084d3d862bd8cf89eaf3e247d883b69e93149c29d4f25800a081278bc1e102013c4676380669dfb07f47444ed58ade113a75dc0c905393a7e0e781db02013a6e0fc8100833b08240ce475f83b61d7a735cfaf1e91392e75c8fa89c8f13cc7bc40d181a23d823b7c2b10edd2b3e1268ace953b146c54e4e35888e3c5a690c1f71df9271e24e89c6960300bc10749f38a3627ca579c0c31e492b960fb8f1095bb196c7444ad780562bca50ec24914391b461c08f9c840b08143684ad389ee392a568c1cf03b6041a55ec5250a4e348255bc443018207dc39e8e5d01d92aa600a8ed6953f3e34125825916852a462a2827094ff12cc2034a758ba23d9a535c1fb1f3529962708a6494d316f417d4a67811a022471c4a6588ba298e0bd84c294c307640e881b0881315242044a5d9f1a291e12b825d1f2528e629382149407280c0884a2f8b460b5a4fcc4fb019607a24f2c1f103ee07d43d8489f89e6261a413c8270266227a4f1c1f31035274e48980bf1035271e437849f130d26de16182f093570e6475248e78ace1462396c6310d7918ce06084450ab210a2282c4f71ead079e581850503ce2ae457641e78a0a079c319848f15721c2c4fc8a1f09f22c0420d8ae107e621744e6450583ce18cc27c81d703be13dc2648505091e1c2c0d886ff09a2260a37fc4f91145141626486331606075c0ef89f5145e04b40d8818f0dfe14144e346ff87e6106456e46339606079c3198a5f0e161bfc3968ad111ce0fcc2058adc91cf079c581870b143e1cb44e381610c662794568472d9606297c38586ff143e18cc247872d07e6239c566841115d1239e31e862b09f213ec4b584410b1a2612396c4f90e5a26fc42ec16110d11cb627c84f70e591bfe50f863309f213dc27d8aed15a6123c37f83f3139a058443383f910b91bfe27c84fb15c210944b54641891e3f0a31cc5a11431141e2d085b28a0b058441144e98882235a110c7010d65079e0f384f909f628e20f3cfdf03ce26ac12a82eb14c613e427d816105ca298417685a104423b741328834844308840f389ab0056095428e8a6714fe29a417f8acf0a1a0b4c4f18fdb069a0d6c5598a750dfe3a7c757422189f213ec54f41e787de079c1f98ab683cf0fbc0f38aa914ce291c11082ed143d088617082e714c2274c53141e787de29fc2bf862b087e18f42c68a670a0a143427b8a47049e079c5178a1f13c611ac2748fdb14d62b0455984af11ce088412f8e4714c60b7453041e787de299c523804f0a0a143c32081e705ca0bac5308a6305fe097c169835b0541141675d8a470a0e29844db8ebb14ce141450f862b0c72122c2ee8f7a937700cc0468e6a8a0f3aec2838a6305ba291a283cebb14ce097c7668a4705ca299c12f863d03ce28bc50f89e31daa38e455b8ad71592103455940878a42149c292808713563aec2838a2f143e278c57289bb14c20b8455481a91ee526ee29085270a4a021c4d58ebb0a0e287c4db8a6309162a424dbcebb1fc5141e2938525010e26ac2908a6715ca141617282eb14c22af45314087810e095457240878a4e14940438a6115ca0b947ef40878a4a149c3158639010e298c2ee81650baa21ba043c9b70b42021c1768ae4810f149c2928e9b14d626dc089816100521414283852109f213ec5348edd1d3a26ec0438a65007e006433989e30cbe0b5c040835b14b929a631e81e714ce2aa417f82d505a600641ad8e390465021e29385251d3629ac089816100521414283852109f213ec76e8e9d1376299401f80190ce6197c16b835b14ba021c3198a68936f14942938a2f143e278c08e8039136d298627c84fb14c12a462928527145e287c4f18ae505ba) (q (ReplayFast.packedGroup 6 0x2764156883f13b20ab40fb81990abe158c745809d0c62210c440864d065604bc7469067099213440b484c5121d3a36097906e92b7256c42a895b1126256c74684db12c53a360cc856313b2210c4ad81f30abe3a2c04e863112c60e24097907b0336128435089590ed63c0476081850bc624f24adc9d900ea02740fb82ad215a20fc440895b1229276603a81990f82158c04e8fcd1d1a20043de87d103fe193409790bd20ce05a4811815b13b141b6135830304c9408e31f863d20ba408a746c075103539b61358289011a4222134c34504d1256e7c1812f09b641b20ccc0750c524084746895b0c5242e403a90b50c6e282c73690af03320e641e281d1094242fc4c28765212b110c4b7495b80ea42d485d90b900ea256a746c0750c523a34810ca6b103d3a3603a8629216a066485c8399078a0744746895a9f370ac44834e8da15e18dc5058e6d217e22a484a8f9b025e19b43b28ed320a6113c4b78e8d204142fe31b82b1214e220409790be92b718a41cc83c503a242bc31b88190fa204bc5058e6d12b642fe24c83df089e3e4a85ec345216526c64d890bf12a914ae0fa81ed0f9906660cc8075215d066603a90b5217a0cc404e81f30c6218dc0cc88a91f36264c84a812f071206544c5866d1d66076429583df1d1a3c020ccc2b11102245409781989233240c1568918a17f0ab448450bd80ea42d485dc09d215e20643e8881d025e0cc40ccc4db033142de85b87fca17301d440f41998712066285bc811055e1faa85acecb1035368e0bd84e109892aa62af86310c520a243098669030a139c2d68aa898b331646d182e51999420e05690b502f2067c8418288a16b099418180ad0c7e18f484481e9034a0a22859c26b04c6013c82c49bba0b209944dd828891e70ac447950b19cc2256a4b3ca0b1cd924361ef8a74900b128448647c18f82201419887ba8f830ca419587c0912b0e7c144487f912a0ac443f490392ce0ac448150ab87323aaa854c38507061f5a3bec781055e1df2765c91313870ac44c8495b952642ba486c90d13861fb240fc81f1d95243648682b1055a256a40fc81f057242c2486c8fb05722432765d0ab1031270e3ff82af1029245e42a8873855a20fa421c913055a258240fc95f055a24423f9c81f0fe6259415689168fe71fcc765481fa152207a420c87310860ac43e047b59082270c3dd82af0f6942c615888fc9083215c3df82ad108142be41f886d05621ef2856d0ad055a2212856c3830fa142ae3f782af100142a63f98804a05f18dc81788e6a14f128448550a594163f3405b815d20b9428e00a801f016d428674481d1061d3f360078fcca13f282c16b5053902e262c158890ea03f18c431b901e8b7f208c424885f10e2214c2de84f50c8a16fa498c889126e414c498509d8c8a258a17cc12f0bc60be203ac07b00e9426e6448d0105ca373a829c1ed20a542666ee857b1bb5421e04a9082a06318dc186905904c53da632683b68ae3224c49e838112c514567b4899480eb18a4843807520621794063900480eb421c082903f00ea113431b90931da6126424b83df07ce15c428a8f0308c20f4284bc991212a21b2843c44d089641248439093135616ca2dfc4db0b7d42562508984a10f112c824863f0c6218f4314863704ca082429785190a960a2c05880ab1f1639448435093a07241f4250905ea12314ac1f54e059c0a15ec7015089a112423e17f8264a1170abc48a4b9da116131a5cbcb9d0afe15ec5cb4b9d972a15f45ce50658b420b5249fc0cb086d2196832893f06fa2252413c865104d42362208896a117131423284ec80b7031c02d50898c620a141b79082a10f0164104852b0c7e18f431b844b0ae23b742a58497051603e407f81231e0542162928a9c9ce300ac73850838a960a0a834d069112542060fc80b302013c5e0e88f16a0ff006c00b800f043e393c02d5005a0b20992432d005026a219283ec86d10aa0abc41f507b92c6224c42a905312b940fe0e8903ea0f30ddc4a78389111941de145828d07220a0a83ac85503da224a839c20b051541c628f899ca0bf417c485506f8706412c836cf31033541ae4af844112a141a645482af1101419e0f8838320963cc40c8506587060ddc4475063a0c60abc442c383070a2212831c383070a22ba82cc63f0c6218f43149058a0c31524202503993222584157891284d309a481c505f930a0abc4ac505d8c7e18f482dc08b011207a282cc52f046509a62968268a0af04d44114f39839e3ce282ac11f0279414e0978194a07b074481e41958bc2134c0b681949ec705247b150518946254a443c12f0266221a827c2e51ba5413625088de9e9f13847a74f71841608241068f70a09707c41c183b685f305244db82c305f21b4a824c50f0a2615c2823c4c71cb60dca0cac1950d471a8c7605045832a064420c84131e45410e26d8edaa0830c341858157045d40fe0f08108a07b0784083503b86fa037222fc45f092d40e61198268a06f0f7c24950358412083418550338b4e39822dfc5bf0bc60e043b186029e9b1b441c0816b1e9939be0158e6f15ad40c619d8efca05f0f7c81348e78ad6239a7a7c46314c51cc619d8f4f04321cc2816c20b04123aea815c59f0b6940a630885b8a04f117c2494a9f953e095c7c65025801e08ca811c0d703d140861fc8c78a007) (ReplayFast.packedGroup 6 0x169c17886d90da61c5c37384290da20f4c0938946832b07ac02b82f90e2a057c2b185bf04d21aac09784a1071213d431b86ed07160654498892f123a40ec0a3849708ba128c496419583e604bc1c48195094218c431b84a30fee1fd44a189471292076422e84c30daa1324389869b0fd11bb60f5805705f21c540af85630b7e09a4355812f09420e2431486310c6e0f140e781d10dda0dbc3fa8931125e19b42dc47f583e604bc1c481950942128c3fb8943128e19b44a446ed8aae18dc1608e7905e21b6436987170db610a47ff83d3093624ba355c1f30c5218c40978389094206544b5896d0dda24a419d83c31d1239941c581cf0582169c35589408ddb07cc0978389032a25b4250896b0c5218dc25187f712d22504336838b13c509a60f98563115625c4376844304d11bb609786310c5218dc189831907863a2449a838b039e07444a6830d0582169c7a684c909a6130c4c642698ac625c427a8629071204bc0f9863704d20cec1e18e89071607444a6830d02d6178c81d82c10b4e0d640a58f4d0dda261c26987170daa2632134c56312e213d40978935029240ec134894c8e2b158c4ca88ad12e60cc427a8715025e0cc431886290c6e24dc0a4903b129e0e2c1e281cf03a20dbc73c84a1092e262238ac97309ea22b4314812f0c6e0cec1e18e89071607444a7830d2076169c0a58e6113110be602b81eb0ac601d4318881b103a1f44198812f071207b40ca84a1102e204c38a87f505f20e2c0c28ab11cb63c0238ac1ed025e18a4318833b07863a24732838b039e0b042d387fb0d573d3426484c284d30e2c14640e78b4e049a02bc1eb0ac601d431886ab122e18c403a81eb0ac61aac30f88430d26039c4a8844300ea07ac2b186310d56210c349861f01ce07cc1988893025e12844ac838920f625442df863720a23acc22e8f3f0cda015c36a814704d21c5402e8f7481cf0cc40f985bf055a42b44ec8f831102241437b86fb094604bc34a8717120e0654487845d0daa039c0748f6f20cd1b562ab8429084e0f4c1fb901e842f011c10b46ab8f82200440d87bd103a1f444f290a91ed2128409784a30dee1bec4098195101e1b5c350881705e2117416090430ff60614823461f92c60ab448a41eb80ea18a481080750c6218a431b861f21720cec1e18e8906ea0e2c1cc81eb039e074418682c10b4e42c485786ab11020ac445446ab9d961aac097894b13263d340ca84c90986414a355c2b1066204bc48a88f51fa21b4234bc4d91d2d187e03a819906ea42e41c583990d2e187c85786ab12660ac447846ab8aae0e9419285bd0daa2104457888f0c8a0b0c2f18fff0dba1b7c37486ab038e0d62420c94b0fef04bc0a483250fed1b561588881056204bc19288f5202226dc36a8ffe8fef0b0c0b5903b1ffe18743e1ca870db9187e420861f11e624e230fc9c302920c6447b888312360b0c09786d120761bac30f90168d2f155c3fb881b0d2e1efc3db87b10f721f0c32583a50b7a0b0c2f186d10dd61ba436f8737039629a234bc7f50fee0be640e87fb0fa20be43f74199851a057e314815f14d601d40cc83f190aa21cc3de419980ea18a40af8a6b124202b405a81990ac618c434b8e4f07e20e744e98613034e0684039902287e3057c03a862914d61a5c0cc855f0ac63a2c318858913a610fc1f88a7512b52486490877e92b7066c4dd89d912b5274e0af86971b460e744e94da38332162421f815f016a02b403a862914d61a5c0cd855f0ac63a2c31889bb1242393c6d1819f034a099410f90229b47057c4e9869693b30ab485349d384d6420c0ed8e6c937720043f7880b103a3e0c25186fb101e1c5c5798da3102d24863cf82ad0f2d1a5e0af862914d642f2349c64d213916fe06080bf1209145649082ad11e1066e421881a82bf066c0af81990ac6027403a86290c6e1ef441f885f104607bc05f84f50a2a0cec1e1826b06ea0e2c1cc805d0b12214c438843f02d6178c0768f470d0114560cd886f0c52057c0cc856300ea18c42ab8fcd137641642df838b078a073c1b8808d04ca0a4e01980b6833706642af85631d1601d47e6815f013a18c44dd851503361f44440889703e602fc22189d300ba00cc07680b70d02022c3888af3114e3c0425088a28337057c28a8075033218a45058fcd13b2066c19d83c31d120e2c0e88a9b2061066e019805d0ac6157c74589bb025e18c404e819b03da26ec2af85631d16162421f80b701160234198809d0c6242cc144837507160ef4852905d1e02051c49881670b7a1a4c34b86db0d060bec7c480ed052640424ecc15f04d60cec03a89d895530e240ca49e383a20f124e9d06d2009066e0f6881d025e19141c484db032a12840cd881710261a84780876b030a180c2f187fa8a2b01d40cc89bb1156278c097851493773f3431483990b120f0c19d89ba8a2b01d40cc85631f0222ac4e9881b013a265428a838903361a7c34180ed00ba2aa4836c33b04d52aa603a89d3013a06642b18f811036145445589950712066c34f868301da01744eccfcd2009057e837885520de06642c489d9108642f40af83f114ea256e250895882bf41bc0cc895b112604bc4ec88430662158c4a880c109ea01d42c490bd03fe07cc21f8fcd013a41b482e9023016e05a455483750726064449e869f20761a0c0af80eca0df)))) (q (q (ReplayFast.packedGroup 6 0x204a64cc435086e18c47a24b9d897e13043188f508bdf17bc2f98518969b032c21d43d7909a0f5a5a5c637085a126a5a4c6530b1527de20b841b07a200ec4fb4b478076023c05b4b2f89ea13cc4b549ff883227fa39fc7270e7d2c063308fd895e7023c0114ad589e6058423a84a7146a1c643914aad909a28d2546c089011e1af2543c4f509e63f2a524c727094d28d627884f3022611524f2c04507ad0216002808504e605bc32f49e38caa0f0a4ecc6ad15ad274e38489c38d6a2b5a4ddc5a911cd26c61d685c70c85261e04c8a4892bb38ec119495b8b9a12622d1c5a305a5253e6cf8d8b082a2f72430c861057525362ce859b0c85252e74085f50aa20dc23bac0c30ee925262ae82130e9d17062e185c10a310bee0fb82fa82b717440ad493987be1d940f0843a91a307dc03182b305f73e7c07942c5858a0bea45dc2b90a5522ce32c8efc911f11fc1e8406d8b8a1262035c06d000201aa3ecc7d911761f9415688d08fbb26c485b41eb83d6223c1298247191d0ed62ac83b48fb31f7415c82af0fb11f7645982b10fb924de7d78023019a013c151424b846e092c68c42a584120a92499c1f70df924c61bf838512751b2e0fb83b8852f13d41d3855d0d960a5a444cf9f01e103b60fb80ed1cba0eda0f5cd6f111232a20dec3850c922b547c141bb837a06ec0f5415f8dee1bcc36f86e702be0bea494cb5f08222d62477d0331cc9056e0ad8a751cc222ac47749219c7e35d248ec6310c4a161a0f3c1e708d10ed63278ef30769246e32b858c8d3701142bd851b04b63c422b8d0790ae11a4e4c5899309a622a212cc69b0d2508fe11f82591a3924661588e3488bf172422f4325864a3ffa48bc5c9204d24262ae8f049207147c58048f78bde3d3a479c5eb202922be2e88a34915714c47d4488f9a2608e465b4889847a3422439c8730c25220e3d6878309421ea243fc23d1a2921ce52f828c8fef03f41464365992a1fda0c3c09506ca04940c3486b91d6237c25088349087013c37648418c6218dc24d882383b2130a40bc4d112f513a627488e8900f0a9c15a89088fef32c46ca823d1a1d1fd619a886e8ee7032408047378ee61cdc12a823b1a611c4e296822c8d371a6c15382b51221145628a89608d571c4c35546938d26233a24ec49d0a551fa624f88de8f872d8c12a8cb88f8311044b846fd9cf6127637e849c8ee72d2c5a0823d17311cde6808249192d1c5610582888e2709046968f9c8ddf22d446582af11b51ba652f8612848b09143748b43165e091c59a46e98dd2094c11c8b4c8dd31ba45bf42458dde0974122825119311bbe3778c910492334a377c25504763462376c52d045d1ba611e8b488d571b8c5b086ab16611b8e3718773191d1b8e12a823b1a251b665b0825316611b560b08c448d57095411e8b468d37257c15588fc8d2723a415788b88c47233c43d8379118d187e2b38e81127d0e8e1d190748b7f258482888548b0307d43c1452b8c9e0eea28ac9590942215224ec64f0b010fc67c2849d10c5040e0e881e102050e8e0fa81f110450be633684ea84d305fc5ce407580ea418c1c4887e83d71f0c53440918c7e18f42a58283210e02440f4419b874616f418d82c30c461b94377819994d2057e0e1835880eb246415c890280af015c0af8075032b0e74146407580ae18a4535807507e207ac77780570332066c3148a6b0c3e1a4c0f581950ac618c42ab8269127a23f41bf85e30942256417c87130e72180c26a84cf2036254a17cc5630c5229ac4a8863115e62574532905084d316fc1568f83070a23d448286fb0dea178c38b87391d8218042088426833718a402b8a6b00ea066a0ccc0570c5229ac0f5856300ea066c77788010c62155c40e87ef101626ec7c180c307ee2ab437d419580ae057c1c8828c80af015c0ca83990331065603a83f103d6162421f80750ac609a40ca819b05f2224c156888085f30cc40f98557025e0be449e85bf12a205ac1be87f709ea029406e85150322052c34c900112b10be60978331055a193447a816b014a419a134c1eb0ac601d43e0852b033606543e88801025e19341c1904b0df61fbc40587fb0d421c5c0b59044832b015c0af83930519049e1c4880680af07ac2b180750c52015c093886f0f7a208c42f8871107e16fc0f784f5074e09a41c583c31dde0c4c0ca426990e2208c1c486310c52155c31b885302d6178c134884906763a247a381cf03a21d8c1868ec10b4e13242618f2c84d3178c32285bd05861cdc37486d0832b0e9c27a83890c8a18c4314855707860f1419d81cf03a221242de819510d209a473c836f10a605ac2f182c3151909a631b8496832b21243188557032a0dbc7b28852832b21243188557058239e47ad8e470dc605b438b886b2032109a093c1eb0ac60be409381950886225a0cac1eb024e0be402b871502be158c2df826908861aaa093c15f03d6015c17c85630b7e1c5413486290c6e049c44083a7032a222419d83c31d120e2c0e8830d0b4e128473088a2832b18a41988563112e13d432285610abe155c31b85bd0946128444d88a3032a07441e2838b111a178c1618f62832b1e2422f8518824f057c0f5805705f2158c2df871504d20cc40f5805705f21c540af85630b7e09a431485570c6e1aac09783890942065419d83c31d120e2c0e8830d0582) (q (ReplayFast.packedGroup 6 0x148c2778255047a142c09b868b0d1a1c9425386c50d4a197c2cc848f0091142e25086c50b361c1438186670b62142a362c78b0f4207ec344c3970365166e2cd87210d1216c622a85988b371b140068271009215741ea44ef80623f3a0e5c5e30c8a0b0c18d81990ec618042de87590bae057c0dd873d0dbe0c9453481cb0336155c2ba885510da136632d858683770c6c16181ba83331b6c37381988923171424943fd8b5614620e0c3af0ada190a0dac1f9016606d20d5c59f08fe16c2098c1ab09ea13c44b687a509e625ac24883e50bde0ff444b859b0b8a04c422e866d03b2217c09784c3091226ea098c4f50356166c1fe88970c3a071c0e0861712d204c42d489730e5a217a098c4f5035625a4279896b0b36171424883e507fa225c3d284f112da187427781c70382185c28c885f026204fc4cb8a2d09b225cc2f4896f0af228c226cc4d906ea0e044a0827d1561166e27984f5035625ac420889f03b216d42cf859b092d227e0d584f509e225b43d284f312d612441f285ef1146131c44f801110823cd420248a3908240aa44fc3d1108306ac27a84f112da1e94279896b09220f942f783e708ba12141e786bd898612ee0c18e6c893700cc5794491835610fc27a84f112da13cc4b587a5093625a442f8491122d126e1e783fe892313d4279896b09e225b42e28eb31d9510ce2e286590bb910c61cb8f1e885b144c2db43fd835613d4278896d07fa13841e880370e16297c42f89bb085a106c71d442d82c227521fec4f503561e94279896b09e225b41fe803b07a229941ff83e50bdd0ff638584f5035613c44b687a509e625ac5308ed30bde299444f43e98cc20f520cbc1970c0506ae0d5893909e61ea421683e9035618a421f83fd08622614223881301963baa218c6570ca616c21fec4f30f5210b41f481ab087e12147aa83fd0a322abc4c28653035613cc24283e90f5210b421f8f5507fa146455789850cae16ca217c1fd078110b621684f109e6260a216c93903550fa621684f1087e06ac31386290b3e13cc1f48982885b167c0d586250c4e13cc2168fa30986298c0ec842f092e25dc45184d715d611d43858a26885f16b42d0862709e6117c4c488a3128e136c1c48a9715560b0c1cf892f077e0c32216c48503561834216842f0cae16e2217c4f3130a26244bb859f0aa62bd43858475146110b60d5859f0c52189c21f83e987be346421d41ab887e10b40d5859f07d20f7c68e43e9887e10bc1f48433085906ae21f842d085e06ac27784310f4e1174779443191ce3a5c72385ef0a320ff435e81e50922190a217c3e9085a06ac278843f131a25ea1f4c42d07be10fc27883e9085a06ac4bd847f1b450fa6216843f07d20f7c64c43e9885a06ac27783e903b60794218842f129a126c31784c308ba1e9c71a43e9885a10fc1f486311d810fa621f842d07d206ac277899907be10ec420845d09761e9c4ff49998b3e130c0ec81dd16962532216c1ab09e213cc21f89830f5225dc4cc842d131216b42f588e71ea60ff428c899b07c210ea4cdc4f3035625dc216898909e2260c4cc85eb03b611fc261442d89e626640d5897709e2260c21f842d08fe2e72216c1ab09e625dc4cc89f715fe26142a98aaf0f5213c44c184ef07fa10b44cd894d0a312bfe2798985088e204c065855309e2260c21f843b0c622bfc23f84db14c6228a557c4f3087e15ac223881307c22d324ffc5ef0a320ff426249f7887e397a4ccc4f3035612144bb498d88fa3bca219c4b31de506ae21981ab0ba611cc2dc443389e610cc278898308e626344cc84e3114604d409f89bb9462106c52f89da933313c427989830bd6184a4c6c6111c6e227e4fb89ff15fd16761cf84ed1f45120e0c285f706dd06ae21984f310d210cc44f84f109e6260c4c688a3026606ac4c48ad30906265c4dd41ab89e610cc44f898d114606ac1ba838512b207ec78f8ea11a2626120d5c5fb09e610cc44f8133131a228c278898308e616dc2ce859f1332298c2b189850aa628c40d58aae933313bc2ce859f129a298c4cb81ab13312636279898d12b20ea4098818908e618740e381c10c2e04fc4dd872d131126ee27987a909e2260c27785eb137626c4321892f0bb20c6450b498d8262062427987a909e2260c239861d09de071c0e086170e5a26242f589bb027e0ca44cb8a170bb2190a3b2c3291d191cb61c484d888671cb40f084331dde13c44c685c50ec93bbe39681e108e6174c78a87649d973ef41fa44338e5a10cc24d85c503ca13bc4a684730b6938d621f8e46892318bc2488e34893707940f084ef087e190c1ef849b097210d2219c72d03c218dc21984988d2f1f8c22388e889b313647a5869687d315ac1f4843a8e5b10fc3968ecb1dde167c779c3df1b453bbe31b847307be400a765c43f1d811cb621f872d1d830f7c21d472d887e1cb42cf85670ad63b0428c472d8c6e368c24b842d0e593b06239801507a120262238808927310fc314862712713a5e287851107d2391a736c17f004525c60088fd2922f128c4b843ff88ba245c75984950c5e17340ec8e510a320ffc2634e4791ce10d421d83fd03c2256c28c472d83b2078439684c69c7705844cf4e3583b610bc2634da3892a124c0f08637087534c679883b69a5b0f842b5843a9a3b10d421b86371a33078424d4d13888e) (ReplayFast.packedGroup 6 0x27de32c8ea093b3398c25f49b38cb20f0a235c5c708d5085e294821683d7092c0f5438d871a26ca4eac7f314d619641a346878c9603042228559056e14d434349d38c6e0a7a4e6c65b1dc526ee32b8ee2936f07640e881b2834703540d149b39c823b7a4ceca9b0b4e04940a2499b8a1e0bba4ccc8c31eb9265e15c88ce85f30be4276496f87223b82348c96f11d1092e1258fe50d2126361218ca28eb3263411b8758931b2f3c1278bb88f1b1e4c3c682af0f1d25ce1948319117d25be3f182b11171245e48b82b7056a1eea4b6c59f0b6d1ff615a87fc906f0acc4af4825913a04d441247bf8f7e20da4aac6510bb9251e41a88eb094623621e6c43907992506402839e92730a6c145492f9c7a371a405c4470882202a491cf5d20c2248a094c47d02523982491ce5b053d23e61978e4911c1212e425831911f11efe3df82b310ad245e3d9882d057220da47fc1550a1111be2cf846e8133026414548058b5214623f9c3971d79166e32c859a8f6b1fcc40287b48fbb1fcc3da84a30fb923e618a885691b7230c15148119022236c159895491470adc15c88ca913f38fc702484b90960ca44914897939e3c6c7e048438522151451c800904e121064208243049e326a420cd05046e34d241ec5c70621201e40388f9055625523f5c7eb05520a9c3fe47eb91f20acc3f547f184d213aa3c5cc1f05c633223b7c76f049e08dc694476f99e2090c64943d78a260f5a3acc24317911d363a6875905520a9c40147598fe20acc47f47218886235a353d09510311a461258c910486334a125c24f04951a3e2b280568ce30a3404682888ba3189c540450b81920a8a284c5c5092d12ce2238f6a88fb174480643d784f21d5a1e6c50b1db9070e53b8fc6801b11d4006414f9cb60a2a08bc47d0ce1036e20380db149d038601381c281b7261c3bb8402813f292438240859fc2268a040c09f08360f3404f841501021c2c626408187e60f5c04f870b18aa2c6c0408c510376274c607408187ae0114013809f083a314c5098a0f079211442598987181e30b410080810a8a1bac4ec89d30cbe038406d80851f8e053c08b86a687af027c1eb83ed0e16312a1ebc41b013e0f363858c4e813f0f5c24283d7083610746e2847f0d1e027c6e5400d82c2044c1e6802d0019027e0b08113079a11cc01683ed0eb20036022848f0e42142428183570e121a4433e800d026e027c0324759890a36d2390c161022600b4022848f08ae20f4390468f9b8a0fcc5b743d787ae116600983d087af11643ac841b07ae330c0b0868f1b8d0f5e22c876f0f160f5c3ac83ed108233241768ac71b59210601681610d1e32fc6628045091e3f1c0898709107b1a4433e81370f430294032476f8f160f5c3ac841b082a11b40c5848d0edd1e2e1eb8759083610743d08dcb08da12343c547a19b8a1e2c24783ed1b6911661eb8759005a106c20a841d02c211d422c846d091a1e2c0c5876f9b7633041f68dbf0ede36c23c5cdc5198e0fb46e78db50edf274c7e34459883633146e183ed1b9a36cc56b825513661aca1ebc7590836105420e851307a200441eb847508b20fb43c584070ede373c2598dcc8f17167c6de476f8a261014211859f198a36cc3b1c9d3145511666e28dbb14fe370a1ebc3d10022144c2c887590836105420e87631b8e0fb46e78dbf1b6e29fc2028407008a373421184ad0226123c1eb84588ec71d640b083d10022144c2c8841b082a10743478cc71982330c20383ed095a32fc3b18a7f19891d8e0898459109a06ea347c51b005a2b5c12a86b3133a1a3c33d80a500d2002c09b47598836105420e87590ec62ccc5b78b6b16d20fb45b88b670a4a03d400880130ce22db4089848f0ede16442898457080a1c6c211870307a91dbe20e8b6f05da2b1c5b24763883610743b147598eb21d8e1f9803701ea37123accb6f16d203d4009847516da19c62cf818b896611ba075c18b01d505260a4867106491cb60f780a50edd1c961bc8e8281cf039c73246eb84aa3fa2373c48520511b960d98a5f035d1b861488afc8db70e641e2446589f23c9a218c2b9088a1bf21aac16b06a906fe0fd843082ff05fc23284c081eb12141e840ef81de06fc07a46d392b2127c42a46d190da110442f46c5817e03c2352c5ed1d551a361cc89e28cc7013c15046018cb229aa2d8c50f0b6d01261bf80488b370cf42e385dc8b3318dc421830e8aeb3fe40f44335866a3f7a291ce29081e388a152c20b0549142e73088c289df29d445588ae88d7195c19f85dc86b30eb40a98ff50637171c18642ef9dae161a10ac66304290b6608d80350281071e0fa81f70f7906660cc8a548387038c34d419988d214740cc82d903862b842bf8a888387066423481c709f60fcc22789cd01b2070c73741c7838e15cc0cc846905b3021c29d873b0e86198435a820f15ae000401889cd14520fbc2358ac1107a2bb2163c2d915ad072e27d80fd089d071e28e8468838713e427d8043008a29b20ddc48f1f8d0666234824f151105ce01d80b682e33954138416f800a09c20afc51d04aa2b5c78d86b8825b2844107404986360b0c2de85e30c8a057c0cc81bb0da61d643b1873d136e0bbc2eb86030c0204b4018820108f2146c26481cb0dd61b440b98359058e07140e181c702d205bc0b8854514d2066c37086e50aea))) (q (ReplayFast.packedGroup 6 0xd42c74541880a100c2a684c2810f021c2a045a3810e168a2bac0870ae9070604381c085b3021c16c4359810e0d6236cc087145d19d6043905a8c87021c4a6463d810e2572315c0871361048e04381228bd3021c2f4419d810e06722c7c0870b1d046e043811a8b6b021c32141e9810e07a22bfc313148e2a7c36c419782d6178c0cb44fb83e20de46988eda89f30a9c15487fe89ef20d43f488d889631abc243c665139111c628785b488d30e5c1a541998056010c11d8068810f021c55c8198858f003c7ac428185020dc20a1c4870285077e24781cb109a3f0a0ebc0690cea04da0e5c48f1ce9021e0eb8087082212c40ef847103960fb456489d709f213dc3858b03143e2bdc7ea8161091e219a0ebc4f709f6075c200408788d212c427d8087058e113c1f683f3156626fc06c86eb14950b1e566857f1505021e04389bf07e611c2043c469010e292c28e8255058d12c631e862b0b0d0f6e02283da88e311c420b8411159911c656c840b15d1077e0ef8a0108262b620efc41d082227b20ebc50d09ee13ec2388e950806005c7848e9d0992075c0ef848b036212c45198af714022b24247818f0dfd12c627c8417083a27ac4f889dd13ea0fcc247885d134110860b683f908421c34388872b084e186c258477184a609447f74767940620f21dac44107691c8e00887668a8300cc3b844b3855a0acc45c44a7915629d21edc48f02c2044c25387230cc21c644f343538a82055424a434f8c8e154c259424182da0d3a0cdc7150172145c120819b06a61dec15882a907b61e4a3bdc3530e2a02e428b878105561dec1edc3990b660d04551419b8efe066c2b183da8483066c120856307b61dfe0cd86bb8ac6112448d458d889216321edc44907b5090635d877f0f0a04f43c9877b04821e3a3c2ca6d0efe1aec09e877b01721e4c2ad87950e2a0dd43ec891912661e141cb878e8eff1aec28b87890b66082413183410f561dfc120879e8f1329dc54447759b8a33dc1728c808d7710fc0cd86bb0f56111c3bf46bb8ac6246c1edc517169216ca0cdc77f0336110c3d242f788ba1252120c0b9017e1c541ba8a811df5066e5448715072e066c3bf871504820e743d742418f121c541ba80b904121e7c3d286491a421b2c37d86f30d0a1c5c36383db12121dd40138241041208343cd847d0f521e4410b82f70d761eb433d87a78942268a3c4c71506ea02e43cf87a50c921b2c37d86f30d0a1b1c1ed894900ba1e441048264833702e40cd877f055a1e7a3c3c3f1138e25fa3c1c0a51d0d14be203854d0c25079e10881e70a5d1ca606980228c0b02d40568e508b9311143f14541892629d42e482d48a6f149429b87410e52129229fc6470aa6181227ec39d036d11b601e8fbe88cf3de410b43b38b3e11fc236423d8a8213f429f423780522032109c707151d059e23385a10255026e568809a827b08240f58209046a083409e834708fa220a09ec0150e2a006c30880210b5e050409e8167042632d423c87a68427083411e814785ca358209ec20d0412341c64782e51845006e28b82090b6616dc09e801b028e122c61141478412323c10682e51a0d006e11a82090d56005400d807d01720aac22687aa827b02e4105813d046e0a444c6413d802a1c540108147027a06a4839419b872e1c520a3c0b904261c543c18147077a0f1c0b3812f072e1e1a0b3cc0d047a311a0a3c23504121aac00a801b00fa0904189871506ea0d0c0cd83510f3e051c1d986f70d2a059c83980b3025e1e2241ec11114ae091c520478d83ba28421a8c20d041220f2162c3510f1905360a682c492930aa44a449ef80ba2972325c5170c9522ee0fb88ba938304c451049b382622a1240bc13113811e8e0988ae28f3b04c456f4797826229323bec13113dd1d960988ae68ec304c4565475d82622b6a39ac1311569033614780b90199134e269901c8c3f187c5a646e383ea1d92001c51f0005192e2e5875c8b03135c40b424184821b8a18fc31f1ead0e965cd816119150d4e05c8353055a0ac43d143538efa02e21a8c0b9054e0aac3d1434f89a63db217bc20d04120cfc50742f58a2e16ca0cdc5810f3d05261a089b281731e5c104820b1d7602e206acc2105be332a05cc0b90f2e03543b0844e81731e5c06a87a5155e1e443b087ab0ab213d41068209041640b47d7829d0efe2aac31b86290c6202e40ed81d31ee20dcc3cd879d074a0bd43cf83c51f220dd43c187ad03e6192c0cd82c31a860d4c0a442f5874a0834104820b0572193c0fb8d5b1a76343c1a7835105ea0bdc39a47618412082c3b04aaf8f2e082410587610f2e40b411a8209041600543d5877f056e2aac7738e8e85f7030417d4aab8efe1e5c06a84450f492a5e6618ccf05be3062468cd1b1bf208f466a443183ee10c2152c33311a1035606a856f05492a268519072950302748394a77873a1c52536c3990e29245e0f9806302cd228e293851d047a14f23ecc7930aa61e522e1c5c30a651d363a687d89023131c26085eb09d91ff640888a30ffa1f7a3dfc9170f7d29a62d58e4a94c70d043464a55871e278a527ce590d71292632a8efc8ee707e4059877294730e0476c46db8caa1b6a218c559086128ae146828b07160a0a396c4470e5928a605281928dbb1ce436e4a1183be190a507c5c70615116e27984f108b5) (q (ReplayFast.packedGroup 6 0x32543b7840f0eb1026e49f903d058a213c2f9895b02aa117c011827f0135143640583ef05aa24fc81e83ef0eaa2d242f98ea7020e3b34062850d14551d5653a87548be70d2c43590970fea0ad48358aed199d0b5601b807d0f5e202c385803703362d2403e804f10be012c5a580f507a216ac2d782a3173a166c32c82d514d617cc64a88ed14821dd22f9c5f309d1217e5a48867006e01f4027885e90cf00dc03e804d07de126431b8866812310dc21a8f7f03a607840484aff8cb2171c57f454b8a9e152c48d4bfd86b62a6a5ebc32d10c5134e09784d296eb106c2068bfc90172dd45eb880b17c12f5e20d840d17ad2dd65ec8d87082a365a405c40f1b1d1a9e40586a696e325b4223909690cf00dc03e886716e21a424f6c61b1e15213e7ed85bf056a251a190c3ad13d90c767c7855306420ccc18e884e919718dc49b45f396ea232c40c4403a0c2101420185f3123526664cc8f7e96cb09e45b248079baa10346ee46d38da6201a5f4c6d120d60ccc2744bb99efe396a369c4730da613dc15a886d90da127c4c24891856e2242403c97d12a60ad427b46ef900e1bba5d6c179158121fe43f8cb888c7118c3cd42c592d60b125cec74d1d7224de3918b4b126e1d32448c2b510010dee44588a106f622420efcd0f1afa356c0ef8d9096e32dc45bac2ab056e1fba5b8c81916df0aa448845c991d2172446b4b6b91ce10ea151ceb905452da67bb8e6a85433ed40278fb301920a825b2c2270a312d2e0098ed096930fcc2c44b3396660bb41708c54966736b41728c6a828f311c0a38cb690c31474127886096073e9c53b4aff867a4282574c1d1035d29a64b58a6894071584501453f899e14fa56ecfaf1ebd1d5e4b58e4a8b4b25ac3ab435f8b4a0d7a222c4451dfd25ae816819a842b01e4039807b0336008a0f3c21103cd080e101821492670ae449946b784921ada0bbc20d02ed021e0d381a1010d217e435896d06ca110c7c0885f094225aa480cadd1135232e1549012866f1fd419b48b581ae07a2167c17d059d1fae15982a912011f7e3f588cb0fbe0ab445a4aab8b422aaa500c1ed1401224e574838511252bf657e8855065a233a57ec329064e20d2186c30d206a393a57bc7f515e52bd626384c508f613b2480c83b214e240246ecd7519b2093c701409b80463e8404d483185160a0c1adc28b06b60a3219bc8dd11960cdc4184af3919e23ac19b883495db093c6f748938712224a574c8ad0706258a573c4a1131129de81a8f0684ff09fc28c485390de214c53b887095c709ec1b942cf8e2a0b3c1b84ae1824a07a2469c525112d22fe46988bf118a012446a4adf893221aa49ec4151bd108fe11f8d0b048e35da42dcfa70bb90c86190885a911b22341c1837d12792236449837711192b7626b84db13012b6e46088ed11d601244634ad982fa3c0a566c341073d24c6498898094b7192452d873c959724544788913009223d22ebc6450bad0b3e13e82cf06dd2ae655c8b8695932a941324ac79ca2125a560c09505052ae67048cdd02be37f255ac24d1a01266e2e28954923324647d3899b0bd22012232c4650b692ace32b899a955f194c3094aab8b3e04aa1afc35f05a502be04b8402815302a4057802295470f844ff43b994b60ee2253cddb199a09545ba41e78222079a23ec4a708f9249e25d84c0852f0eb4727802303d2049418840c381860a5a190c8d50642249a54cca9913e12a4e4b98834951f2394268887a8aff15fc7c64a4189b621ea3fac32d0fe905560aa8a408a67173429946e985d635aa1d5c3ab03d1161632985850c621ba2544c40d17fd0f9e1f38022950b058460c47f58fea2152541c411195d2a066558d7704aa2d5a53bc04910911b5636a8b5e94db2f440408d6294bb058c0b28b1894af07cc3e84a4d8b960c4249ac3191269292e0fd8adc948f21ac4a38a4188c21252519c83f214e244a2fac3730be217d2517c907144320fc2518912943f0a6c1304a118be20dca507c5f71f61280e2af83fc82bb005c0ae4a01825e2aa24fac055045527c60fc81b081ff03fc07c81e893db172c2da49eb875e0a7c71c805313ad279e0298230913b230c44e4867802e219a4a4ccd51292318a4eec6510c55275e0f38230938f07bc3f143539cf20d4a210c4d1084126fe095802290cf003c433446588ca173428c49b185ca2eb2299c3e50a65268672686291df917d62fa8518931b2fc45f4841117d9172e2e785cb0a3125b654987bc92bb0a3c05c856d0ad20ff24a6c54d0b6925261728da8923717642ed85b482bb00740ae489d889e0fd2412c89d104a218a48cc62d0c7e161a484cf7b1f5923ee0b08b80916f0cdc83544e79022139a433c019126d21760ed81d303650b3e1678518909b093c1268b88907b10f4227480d8c861462083c1fd020d1ffe17f8aa48fd3079c11947d980f609aa08ec11d00451ebe02590068f5b11fc4b647ab9b1235ec68681df1ab11ea63d48bcb0a362f223d4c51d0a3e30223d2c2eb19611e7e0ea81e5020d1e6e2f784be8f2b364c6c384111b2d1e4e3f782a710011e3e7d186348f13394424a4785855a22da3c0ccfb19ee17f466c436986d20a0a3bfc2a9056623ea3bdc77b05d60b74627477b98ba0b946d2415382a604aa02ac05500a607a2386c1db1d26390c2b3843a8dff12640368f148b1f) (ReplayFast.packedGroup 6 0x16ac23f82d3027a2dac011840302fe05e454784e91b2505e61b2879f0f56103443f40a98496014403b80f701f601c422680db006602a416280ab02f20d0c7bd82a282f3171c14b40a984960144038807701fa113406d83ef02f23dec7e28b4d03d613a46b580a908bd05f62e2849112aa1eb20bcc24b00a201dc07b80fb00e2036c01983430b8e02ac09e8296815303dc07d80a8810f17bc261407d8af23122028c077006601f4028824b0cb229ac7e640518496021c7e28f7b00ee00cc03e8051009a012c39180db016e046c1f9858908763b2c49b823f0b5e07ac04c408787e60d0c03b803300fa092c02680db075a171c188858900ee00cc03e804b009a0144391824b016e021c08d8179126e0c9c3a6417980ee00cc03e80511d96092c03b8723006602dc2c4807d00a201340368b4b01b616bc54d83b302f23e8c4a587af0d4e0d9404c8d74823706940cf81e881b7092c03b8033009e01f407d80db0cb20f1c19783c481b701dc019804f00fa03ec07b8fb504123c0c059824b01fa113406d8f7b1d6a0d642078fb30542230c3288f7f04ea0a1472d82690fe2046c18e8e4910ca1a4c6ec411b80ee03f417a879481b70d0c0278077006601f41048f0304963ed407d80f70246172408d80ab016603f418181530a0a05f406d8309044e013c7668e731d9616bc44a4227844e3b2a193c95d1d950c261e688aa85eb01dc07e844d12de35b42058d68849701dc01985d101f6092c19382f507823a24524862701560e2c53b884485eb0d1c19383f304960ea403b85d101ee03ec03883ef006629d4059858f11060bd453a83a91e06172424642f5935602ac0598a750752113417a8f03052e393c2e4863703d2141421d817d06110c9e2e8824b00ee0c9c01983ef041202ac1d480fb01ee01c478181230f120fcc1d485c902361236226886b1056425a193c24b075201dc2e880fb064e0f04325832f850a0a82193c5d100ee08240388f03049626ac05580b301ee03ec1f983ef00660d1c10483a902461e242e4811b089a0c0c0a9850502fa187c184c86b212e051c29a86f0849701dc2e88071089a0fcc19382c5091a3c0c1a5824b089a0ebc12c424b80ee03ec07b8309065e113405582c507de00cc0918e490f12092c4704309875a1724184448d8ba21134193807700e20fcc1f780b3069612341978fb30542266413a82851cb6392443288071bad123603b80fb01ee3ed422682c51e0602ac0198a751c9e141430f85f2864f174422683f307de0d2c193884f065e35bc6b58d671a1235c40f5848c909f29d40f5886a891b15e44f988e10e7612347eb432786960c9c03b85d101ee03ec03882091e06046c2e4864b065e1d52325c0770ba203ec07b820900e23c0c2e480ab0066192c18686370b9e3b345b28e4c8f3f36842068d8c8ba301dc019807d1f9a0fcc2e8858900ee00cc03e804f0e46066c1f78a6b0c4e3e2c42745d180ee00cc03e804f0e46066c1f983ef10ce17447c5858906961e7c12588f890cf01dc019807d009e0fcc1a58af703d635ac2c48696909f21ac5b88364908b07ac56d482b9f263d84172824f125d1b6616b90490db102a608d858f03521c5405445c982422b8211fcd751aca08fc2e4479f80ee00cc03e804f009a1c8c1878b031195174603b80330c6e174449b46638236050203bc3f300ed0a8e2858258844f16ac1d682a31d72089c3ba8e38863b198c425831d10560c5441644d3906a23a4476887b11ca191c0f684d28eeb152c1fe475398c2334c1728da68cc70cb44b9464190da25f2289c51d1e390556145815505190eae1cc828c827b04f43c8418b94fe144c0c54125a0ca1684092812107560b4a193caf714f5041e1768106862f32b46598641194d041e1728d5481370cb41938317108902664768385119d01de04d809900ee041c04d8ea70ea501de5a4809b00ee1dd41f7879f0809041e04d8b4900ee1c8c01b828b0aa201f4027810712461d4a03bc0771b2e2f6401b841d01ea364a083c72310ce101203bc09b169201dc01b810713f2213c5a483ef020e198c3cfcf7f04b1198e5a4809b00ee0fbc01b810713f21e7c72d84e920d6096412582b50192393433186370c5229d42ee909693f301f4027824b0d2d041e03b8b4913f228ac4b7810709d20cb4368496f87de25bc5f44a2b97a6106c6b849f9806e01dc5a4807d009e07ac34b496f969a3dec57b484f9d4e10bc427828a929b16842db485f85d60b7c65347758aa20a2a3aacca918720b946a947538516154451540778136217c03b83a90eea1d4a03bc85f01360d0c4a6903d00ee0d441f78755019610ec3d283d0929b217c3a9c09b029e1d4c7de486787de3dfc3a647538336026c1f780370f4a1d4a42fc09b06960ea43ba834716920fbc53a8b70909f0e2c31a47f5a092190a2a4c54912991d4e3a9843a8f4b15242b5c56b07f91dd681e8ad103fa27e40a741078196041a166c2cd06211d6601b80f48eab053c04d46d383f225ba2ccc8a30a1b147451f445f8f4a310216aceb90b31026e04d82d50f3e117c753828b1166041c062854b1455117e40582d5207a026c1f7806d1692117c2d786d288bf202c5a482d505160a3413f8258881f18ac4eb427f9d7e055613a839e8137143401b880b07de0b5481e8b4900e2026c08380c502aa291c839802282ab))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c4db8f2b092e16bc2d68ecf0166102c1fa858508763a541ce839b00361d5c520440b832a28fc23f8ad3073a1c2c52f89b71e56125c2d7878b1d9e02d4059809d087e2024740852f130e17a432a88450f6a24ec195909712da28cc28a840b0a5520260ca839d0e16297c42e8ecf01663ca44044a41886a1a9c3da889487cf01ec84040f1927603c21ddcf8b126e0f9a0e3c1c7077528fe05a83d08477010c11d89a6865f147c1974a2f868a41fc1a54a2b84c6006a070cbc519fe339c67e80e1167d219611a8864888b1a043888444945325bc2c7449d893a1bec34287171ece03c2511ca4f1f8d01be037801a940f3bc44fcc01b0209042600d810893e73e642dc49d3889a1b44199906a84e715141394529851619c413d839e82e314a40b849bf889a1f8a2d1c5b50602168a4d3c02b134d25160ed8944932b2eec584825517bd264e0f78a288fd316d418287e88da73a6c3b980c50da52646717800d191925be31882851c9924862bd8b98913f11344af46878d0e258a406c723129d05c6148804702e11f06585808116e504a609487868da71b4c776478d913e24822a7c5db0a96203221ec7c113210da64c38052812f10f404b896f0f19025604a878d0a9e0da24c7c9550af6426a4b9c20900b2008a202c097080925be25e840692b74234454478b8c5a3cea3bdc77b152d17267c78d711bf2093c66a407196661e2c03841dd83ba076c2e4906491f31c4c47c458f87523a7c73b89f4827b04f4661858f19b1255e7008c8105da33da4aacd0319160b946e8493b838e24ec0f98800929723a42a988ec928b078409580ce879b07b41e6427d84fa0a220d4c1a912cd24ee0e38854926f00742308ac686a729d41a9492f85c230da083cc3b020e32aa2e7c541098107062e781c092470ab451948f9956a2e62470c7d11197136c40e48b5a04a0f42456c26b04c601cc453c1e7046522566588d7505da3102167c01d059e0a0a43fc3f304d517fe32285fe90df3cbc4df47ed870a24523b4ca4111d91c8e39188ad099e229a27cc4f90fd91c3e126825b01c62f220cec70f0ed104e609c819c9087038c5d742a1849e096c58a4251854209445ca82531679094612e825119f10f861f08b6a8127024c5b543db88ea0f6a121c24310851e167e687848b9b105c5ba43e58b9a0f92369c0b30da514462888ab287af25ac1eb411d841a0472297c08f0a5d21b60b181651649219e75c8e38833b0844088819c89a7134c4804865803615fa427cbf9180e2f1c0af8b1090931724168472389b61c8a1f2c3e5092521165338e3910ba02da0d1c33f04ca0a6c82c40539186068c02940d3887222ac0694221844239a241ec83d108300b40188bc2907b30640178bae905b0fb453a482990523672415c21b1cd520a65af8cb502be3602404c3ed1079047e08f8788900f28642878a228fe3033c21d47af825e226a3d5c4bb09191c8603c821504ef09dc39042d9946625b41589096835f0b640d7479f91ce113a3c2c19b1416126a03dc07b00351dbe12f801a8e930efc32e45a58b4a3be439040f781ee25f2394c39703691c8e268898e812318d4048413d827a0bb41708c4e8e43033414e4127824e3112389c25b049e2d02383c33b15910ade15b8b6e8de3095458c82e516a5049e59480e3176501d603a81268ddb1ddc4c381a28d6f16bc1a5436584ca0cfc552413b82760d92349c0ad016a008a33cc2ff0cf1132e1718107194d02a626580a88d0f422c4c940d3886e10d406986ec8607015418188b48c9720fc03188b88c7b0864132463784660cfc117462f90a229341a242cd93a60b322dfc265067e18f2157c5bf1fb60abc517461f84ca0d2a2fcc95d053d17ce7fe8cb11b2a09545ad45ef92ba033471c45d1996a367412a8b5e859b169414e81e1059a03322c7c2e31831014e455822b0e26014c21e4581903a111c4c940cf819e1ca2282c011140d04b6293812c89a7135c26a887c86ef254c2698377072a250a232c62708c907ae0f5895289df39843c344cb8996135c45344d392a60e0c44d44658c5e18dc23242178e0e085a263c54d1d1512362f784c681af006406b85c8877319241dc40e597460394620440f85221ada109c21307b1049e85481270f99102e72e8ae48657102c195885488170cc4194896086570cac43743cd83de1ef21c0c5ad0a310de61bc87b286f71e144664379905a0ab44144365827239aa1b1c56515b9026e04d8a9286b31c843f1432f8e92083a193cb7902c23172191ca5d1d6d0c761b1854f0bf10c4630884ec8613018c0f9868685eb0c8c42442c595ce2652151c1f50a550a866f78b7904aa333a134c6110f590566277822b115608b40ac895a84973e8c73c8482847f239c21a42279136254c1bc894283d70e144c040fb81f60dec4ab8381127507a66e382e519f105e65da82e517cd04f66d582e518cd03ee1bd838706f2251207bc441101102be13c85ca8153160444d4077897602ba038cb3319bd01460ec8ae8803701dc12580db00a203f403880fb01ee02a41d4865911660f141ba813d07de26ac7658a5f00361e442d580ab016611347818b6b080605fc269401b8b5602ac00d8b6b08060d94420840d0edd04f6028824b015222cc03b80fb0cb20f1403883a901b62bfc07b80fd00660fbc05980ab07163b2c226847314be) (q (ReplayFast.packedGroup 6 0x4041d88375050e042407d874d00f63fea084c0c903f21dcc0598175035d040648383e70202241c01c83b10e9a055405883d0820300e448381090432084408041098072241c1d88109068a01ec31e4109920e0324285876705390406431892d063e25fa01cc90712a607f4431844d0172032401c81231f3219641e3801b078a040478689ab0c020a144248ebb0c0a006408488250f4e221c09788a11116154c1618d6316e6093466544ef8c8e1db2084c01b120213b46228c8b1652307428f824d0b0900e6084803500720402091c953019207f405c807b0202048c4d08285085d048e0fe80c9020226ac4f983470c763c0c09184ee8cc72c1c0c78b4084a70bfc1af4247825e0b9a11cc2470472094c69a42479a0a091c64d41098212198a232c10908c9168e08485a28fd304243f4454f8212153a3bac1090ee921260848848835f04240d743ad82120eb22a5c1090a95046e084811a8a9304242a447f582121fd2201c109080503fe08480fe926b04244eb491b8212246a415c10913e9015608480548aeb04242ba4675821219d2321c1090c85048e08481228b6b04242da48238cda117441146d985ba0bac62a40d782121b6400e80d68fef303461e8c47163207941f1449d83ee0ae42ac80c1093a22ea3c5c44d0f151aae008801d0d5509de0088276825b1474096476780f6287a3a6c5a913fd0a1e064896b050d0f9e06483e684ef007413b46ab90562b7231fcfb70ef518ee0fe80d1044a18a475d82850789124e2e2866c89030cec34644278932124c23d8481084d18c600982c9061918b68058b2a880f101c3398da0880f32dc1f68da107e62d8431686310ba21074203803b16c2360c1e8847f07b63662318c3ed1b06062c6cc800d14be101a316c70b188d17c61b585708b4b162435343719e5e1b92174c23500361aaa173cc6b05d20b9c63342e998da0ba420b8c6885d331b41738c6714be106c5d442e798da0ba41738b1f18260fb424b8c6485cf0fcc17342e98af630ea173cc6718da106c20b82e71751090e0028e5304850b3e38a8519050617c416740fd98d6036463680fd1752106c63383ed18ca304c3fb86eb163d03f606c82e907da03f46328b1f0dd6304a174cc6d18ce105c173ca5f18d10b6e17382db05d2303a143c2751c720a7410d8631050e2b641b8458b84ea16921b6cc21181a15ec60f436b84ea0dac0ed836c875f04dc68243a98ce20a4c14641e58a3e14746d041e39972103465741d58aca3b52088c7a710c604d44104109822208440ea810907e609947dd4109926a0444108863f0c5a0ebc1d481090b16099403d881e83ab044410881e304c6042649a863f03ca18b40ea83af075204242c5874c83c71d9c088821103c618b431d826307da177456f49358e16283451e8fb905ca29e226cc68f09b1219e2d088448fcb11fc81541d7805205840eb4737937e1f92035c25b01d201aa101c527040513ee0b584fb083a419a388c01b16311c1e0068e068d4b1a2c20d870b0d4a1c1c70983f3171e0584675851f159e360a383c68b08361c2c352841d07da389407a8037172a33e40b0851f159e3652352cc8307da31d2345c68b1791062e23d83d10022004c0c5468b8e162ed42038c03082e301c28f80f5002600dc589816105d62fbc11d8bcf05ca18e45f346738e0e105409b86a50e22101e28f84070e162ed2203c3f307da2c4c5fd8161008a101c4d3413794be04da23bc671016d04de385870708221054603803b07a21c443838411191200c420a8c07081a3894239847f07e60fb47158b991c2e044c2478161008a11dc84d82eb0ce61a2c2d08df5046e019409b873701b206245058a188e231c1c2088d010e221c1a399c8ff14751c4620a8a5f17911c1e385871117fe1c1c70e8cf10a3e31ec67883f3172205845678d8c8e57183427647118e2231ec2458e368e2333c43838e1d0e220fcc5c847118e0e387428f83ed1c1e05840228711134d1c1e21f87070d491c461268d8c8e0f103420b8a5f1c3d1a96352841b15111a9649a8c028d33004c49b44638a1e118a317c33f00350e3e1c786a48303060457141dd839e0772302c2310a1e0824433822a8b7f141c31743ad8b7e09aa0d1c1a304d50c0e1d6830286ef1c1c13541eb86ee07aa1b2c36504d5132e1ba84ca884f18145304217842e0f620bac1751d3d0fe6060816d07f2264c34c87110e56109c30d87328b5b16b41774407962626541268bc88127101c049840090fb0d1431e834a87370e6c46a838310f929061058fa30c6a249a4ffc0c90ead274e73f89fe939f1cec33080068bd301142f443e384aa0f8a49dc235003524d620a8e1c8f57004404787aa90a7214c1988934915f3e6c4be487991463b1c0cc485985ca2f42422c4850b6d202626788ec8f4f04bc43c478b93a613a232ac89110310db642c836c88cb119424945e9849a39c22c2c0d91e0600fc738452f8d721e9c7e3452b851e2182286c50d139d12c60748e70892f147412a84b115ad102e28e84b11fd50e7628e8255008a269a1cdc389070a21da073c8af1156039a10ac6710429033e0678ea2832b0e740ca840b07da16143858a5f10ba28fc23f89b71e56125c2d785ad0166027484b896d088e0e6c195851511760ae437d8d6b0d0a0d2c57287571465102e1ce870b032a297c42e8a3f08fe) (ReplayFast.packedGroup 6 0xc56304860d0b690c4673f8aa307e903ae03181ed0dee1bec34a8685026203ac48b430d8e9e084457f42b5856a1e4c3f1430796a635741ed8d568603266411541a39272015a026c1a30511012e7e6804d00950bbe749854085af3eb4226819b0abe15841fe8e3685ab27341a242c98cae11340cd8a030b0d059e0b385b2850f05844d34283818210820b1c16311f5099e72d828881cb0394074884284c32f1c0718cb48097012c08d421784ea0a220ffc12f07060b9a0e1c0d71d4a070c7db83450bda194443941c381ae3a9417f81c31c6e01ec2d7861e8387035c14641b7803a0b2414140d781ae0e4c7db40d78732070c0ce85af01ae06dc1c985a71cc215fc43541b78d6e067206bc1c3211e168406b89ff07260b5c09081c313fa06dc43f8104836f184406b844d038606742d785a106ba03fc13081ff1efa06dc083893f00ae0c8c368879483ff0c041838260838701ec06b419d8b420e4c22c82d681af16841c982d3033a183c305862b0b4e39840e18b710b420e4c169819d020e0c1c307860b0b4618ac06b82d30b4e3984133824510d5035e06b85a107260b4c0ce8107060e183c305862b0b4e39840e181ff1eba0e6484941ff8b420e4c169819d020e035c211830705e60ba41f983ef1a1e085c6be40d78b420e4c169819d020e0c1c307860b041a0c840e1819507ae035c1cc81fe833b16841c982d700260f44308819d0b420e4c16b81c3041a239c4ce801d08123ae430780d705a6169c7308019212204840ca85af050e0fd417782d500ae202a177c3bd03fd0a1e2d081c3041a1e7a124cc8b1c5a003470c41cd83962ec20e1c5a10c1e0834177419d872606720dbc60f0c1608340f383070a920e020cec5a1032a427a0ccc44d03363b5a0c6c3d1002626f209ac28f01723ae206ecd6319720b94624400b80160372098c00b0399043600586a8820f183c30585b4813f10fc2d24085820e132c4978c0c80d3047418640659bda37dc2bc8df480a30d0413540158cae11340cd891880170144005801500ca1cd401d83f307a226e423f818c80cb014400a803b07da0fbc40b8ad500c90146005870b06662702005c0150076002c02883f300cb223c3ae4051801600543858e3708e611fc512809f1389002e005847300a1002e005871b0e0601941f983b480cb002c38d8703150e1e8a005c4f509e213cc51a833708aa114c005810d0a0616441ee87090e0a19bc39384f3094a014424589c1142628b41f985d5134a285c8328a1905e6287450440519c6e005618a870b00ca00541f684c914c2014424a806d0fc9014626481b706ea0214098862109e213cc4c18b2f02f61074224844b0362261440981fb1266256200ac70b062a01942798069090a03d41f68015026a06641fb819504d22cbc4c480510892070c5184051862a1c2c30e861709e601444c483750c060674124426988ca124450a4249826213cc597841f0892070e2a9898480a313cc028849510d204cc4bb419989e213cc0cc861111e6014424a8982833313940bd85b1091904d607a8013090a11bc27187ac80d3019451384fd0f5a2bac1f98ad5139501961f983ed026a0194239848508fe01a44d289b9138a2ab41da406980d2027c0c6cad5157501a627884f3143628b45138a25050e070c38285910e4e1cbc25284dd0ba62be2032c3ed07e62e7c1f383ed010a06340cc806900ca0bb45534065850e1c2433e804502c208dc032870f04aa2a2a034c3d10026003c1f68a59148a027c1ed8287008a058423c8a510e12294c23783b30cfa1cac25a882d00d208d41248935146d06661f684f30332291404f83db050e058423c8a510e0a294c39386110956174c7e4419987da06643848287158a058428e8acf14f906661e88013001e0fb433e89c3158a027c1ed804502c211e4578823703322bec23783b3096a08d4537872b105a24d20c6c3ed07e627444d489b9150e1c2435a8fc1135d04d604283ed07e604d42428b9f07ce06341348311136909a60c68ad507fe2aec1348aa687ff058414380450e1219f43d0413587da0fcc04283e7031e272c55f8135013d0f9e4d28a1b145a281428e83e2862b1c2c18a43c787fe0f4218ac9c1010a0c543ce8759102e2b543ae818b0ec210543b24315810a0f1c40b87a30f2e0f9c356831487cf198454383ef0e690f1e4e0847902c22b543ae847f10c50ed6543828713a10216042870b13b50cde2cb811508b502163be83f307da267c71989fb13c227a412a8a8702c20212199c3ed1435027e2798161013e0a1a18acfc113650ad625988cf055223f214ec51b05d214e2143c4f509e62792128c24d041d05d65c08b7908362c320accccf177a106c66a4123808a12c207ec1f7111100e637787fd051e00e207dc3f511560ba2064c15905d100e60ba80fb024600e41d880fd0192112c3bb856f003610e44cc898704a217ac4ee834a819303242b78ef50eee006c840843f13f210e44cc8285130e17ac4ee83370696089c25340fd81f6006c01c812302ea032484080fd10c50706328862b038215a440240fd866604fc226897d113625a432782b5025e0e0c1da80fd09f60e4c4a141758072032407d801b210204fc09184ed120205d415a8c45035f1ebc4314175889a25f2091c0fb11b104261948315108d04065cd892116bd03ee48380390172))) (q (ReplayFast.packedGroup 6 0x20d40f685af11d62bdc2548183094a05120c1c8d7089a13a447488cf0c9e20d40c281830c460edc37d8717094a29cc1fb8e5b20c23c8c72688b8895301ec2d788eb106a17ac22584a51e72130a252c45d20990e1e26d8fe7070e3cca24ec7c304b6093c5a2448d8f1e261a244c1950b71047e00e811e88831754475443792fa25a42c1895286d3082c21b424187120902188c441093906362218368803f007c188406f88fe0632025c06f00950946015825088df035c2834467803a18c2010c0210d31118e28b846287f31fd428c43e181661b4a1b4c4d107f108e611c88d08623005c3d5429d8416153a14ac50f07c10a463bf84f882470934091424384161dd2118c68b181108863bb83691eb9077e3d980a5104106a60b5906682e327b437e413780f6112c188412d8d02185414a40b78aa613ba000c001012701ec3c240018036000403d829307de023403f8235016e097c04940b7826e37e2049c093026e386c7118d51046234d2049c1371b41000603d80b7025a0fcc20683ef0526023428e801b046a05c412f830701262af40d4829d0e761d0c72986b5041e3fac0008c331586309a0b8c3ef052625c4233822a825b0fbc03d80b70a3a006c11a812d1bca14941f98d711be2050e28689df084a273a096c293011a01fc28e801b046a097c18381a907e604b46248d971a2a36141108fea825b050c70a8d2518ee149c09641438a4a050c1188d4d025a30d20a1cd2f185204b6018850c816f006c11a80b707de01ec149808d1c2237ac6a5825f060e363c69581a9008e0a4463e8031025902de1f780330286023403d80b6828701ec00d829300fe050c1f982351bce3524706825f0a8a024c0b88d2682870a4c03f851d003608d42bc814304be0a240d481df1fd6102c3568d1f1af6090c6a341df986231bc61281df187d050e2bc8a0b003608d40198ddf0816105c11581431bd1119e233824f1c9210342058de088cf10346b5446584560bb46ee44618fa222a41a7888088bf174c289445b832a16bc09f445989b20d1222bc97d0572254a130c95905722612017c261168100b62b3856a804b2e7c00085d3004a0fcc1f7883d005a115c0178bb1176a2eac5db87a9091e118222bc00108b2116c22f8457091e146c230c5790a4a2c041ab402d804a2e7c1f783f3107a174c018802d08b2116c22f84570f52123c23a85790a6d0096012888e88bf2f2c0168c2088b7306c0168bc488b3307c0168bc888af2efc0168c1488ab230c5b488aa887711cc1e844378a962012215c5e30d4628e2204c16118910d7e03d8fbd09160b9c1af83f307de1e3404f8cd91c0637ec46e840a86bf00dc38a8fbd07e60fbc204842b03a60d7c03d801b00e60dc41d4442b886e1e9421d440987e6162438a80371f7a0fcc1f784091efe01ec16c8b71033910266d1902f08c21fc21afc48b1f790a0611f84370b3e16844a241df8a8a05c20eec2e718b20bac16f8cbc82ff05fc4ec419d812610ac0ce870b112a035c28385d303ba11fc6c884731b2a32c428e81df05022d6c1f78d7d09521cfc35c4281833a1c2c44a80d70a0e174c22f8d6b1b2a32c428e8c410062077c0498ec91afa3a6443c8d0e83bf024c3858c4102c210220eec1dd033b32c4385819d1881077638581351129024e38588951962024c3858c41026a06761728d5a826b16840ce85b6812704d40498264826b024c1fa870b1882082429881dd19620b946ad88950b421ffc17f835d06be146409a891b0501077613580938e16310411a807b07de066c0498cb104be1ba2049c47f1b2235f4247870b1882044c2428d9308e6365468781df0396119c2d087050cc20bcc333873b08ae115427f84ad095e1ae46c385d3130e024c0ee88511f6e035c7614453846a10ae00d85f2864f21b419341039e06040a140c5071f6e179c06b8280884304d471c441f826e3232204c01b16b50ffe2e38f7b1e850f9e20d868a82a70bfc0a943dd901223921ebc6731c610ed62c0855312f90e0647684d511b10cde24484ec860f00ec23b4301860e30da048cf7f012108b6275891d15e908ae6318c110a3e08b462e83f3163a08ac116c43f045908c62a38170845b318c62e84170836317c52f8ba6845731741f68c5b07c63182070c5d9020e16a475c40979f6e0212029c2350036014c19e8a9e80a70ba4115823500361964029809703ce08b41cc838b1d5a12f443283bd00aa20ac5148301045608d417480530856025c1c0822d073219640f3838b1d5a12f425c84b706be230c535801b10ca0ef402a8605050a12442ba82a1066e1f041728b45167203843318b430af6123c452422d84560ba411a80530cb229ac7508b470519025e11a82e90462196453580971d423f3414640978cb208d400d822b05d208b43bb857f04f215bc11889e711860ef402a85d9012d0e0611585630cb2163219bc24d04b61c3c4708d00845719641c081fd078a0cdc19e823500360ba42c7822b002e100c52f83b507ae093c5a2871308222cea1ebc1371f290ed6126825b075d0e0632c8337067a0e0411a85111dc60ece11682e887030cdc19e8235003622741744337846a006c54f42a1854218b2115c93512de08aa190c31306420cce43f858886430c4c525844d03360c8432b8fa70a223b8c2c3809b2082168476b4011802241da190c1bf15ed) (q (ReplayFast.packedGroup 6 0x14a200fc3ed0e1601b403783cf090a11fc017805b00f603e424a83e5009a007c78b40f980de121423f83ed0e1601b41e7802f00b6112c03d8883090a1d7c23f870b01f202ac11485ce80b7036403d81250fee02a4225805b01f23a5407f41259b3a2d7c6c086eb196903fe03d872303860c0406e82e5150503e6146828b1cb611bc4a783cd01b902a60fc90810166076c0d8405b8ba616bc3918828809b398402d402f80de11fc24283cf00da1c2c1f6844b00f600bc0ec8f17015615042e7804d1cc2124402dc789041209941a3404d80f63c5c05581e12102016c391804d07ae02a44fb838b049102a60f081d1089a220c84b8e4f0af604944aa405b838616bc054404d80f607848408f17013a0764226872307ae0134142839f1d6216cc2108387054a41a40b683a50af6262a026c07b1e2e02ac0f090810e2a393c1a2807b0ba6224c55c402f80de11fc24283cf00da1c2c1f6844b00f61254017809d01f202ac05980ff02d205942d785ab0bb2176c201838704160a142a5824313ee01347d184bb00b62b02026c5d3030e1c8c1128ab9073617c41328223009a02521c3c31300f61134144842104920e2c7d183a30e460f5c15290690d0e0e941c3857b113d092603d844d159a0e7c0298769106a23b447485530749059622583ed0e1601b403783cf090a11fc24a802f01fe02cc05580f900f6220c0b2828908de02a4114c4bb145e26ac42885b31d16118a0b2c88300f6396c0b284bf1f46249c3cd8f1900b708a402d4165830e02a6226909700f6263c39189ab015100be03d844d1d3e41cc1458b9f13e2396c260802f02ca02a643e9092805f174c2d782430e46148411283d70a2600bc681406f80da1c2c1f6844b00f6113471b8e9f1e2e0a2c72d86ff00de1e1c32083f10a960f842738811015220a408083d7109e15ec1244165935606e40b38fa080db0fb403d887f10ca059471b8f1709ee01b44a3416590fe219409b848510ca01ec22688e902020f740b2883487bb37d46b6857b1bed0f3620e841117c626c45e043b9893a3e521dbc40916c50e9e28d871d065d0e863c688e8872b06742bd8500809f013c02c83f482df1ab42a2816e87271abc33286b907de37821a7c51b19f50c9e19387be861b110c78740758ae2162c03a42fb882e35c217bc2f7083610646fb42f797e2105c5f642a5889a41f206ac0d519a90a0e17582dd18ad09065dc848c844f22dc21e41f18266415a0f5c1f703e21f4a0efc94516d5071e43b82a90f990716097822a83230914274416b92de39f207bc0d903be20844198283105d03ae075819501ed03ae0988953101e115c0758943130224c44be85e303ee154c1dc40f792fa203c09880eb1286226c1138457014a254c39286fb0d4205ac40781f7032204bc43140eb826225f440789530c9e115c4318329038e1bcc36381c5120e3aa413681eb017e1bec35083a1054a226c09f812f04560b9c1c98981048225ec50782f701ee0cfc0a580eb11b10bde44d897d0262254c327880f08ae0ca40e386fb0d422604120897b027e04bc1738e790b390a964be880f0262254c327845710c60ca40e386f30d8e07144838ea904da1be43a58395069e26020e2c97d0262254c407886306523cf4188896881ef218c4bb890d12fa04c44a9864f101e115c0e386fb0e2e174c07b843712d210c406082fb0c66146c1528a228263180443181c5101e0edc09f886312fa226c09782f704562f5c18c88d9125a1cc448388af0ab60c3409f889b10c604bc17b822b17ae236418c892d0e62241c05f83a70b8e25dc0a586c9026205ac0b6894312f6119c4de8fa314aa13b21dbc601027e203c431889b025e0bdc1158bd70702236217bc12f0682236417b80630e210e061a0843286b302941c342f780a600e2165c439048e08fc29887ff0be9091e1658a10844b23e42e841d58712091a0e2c3cd14ad00be5a08ce91a0232d4017869a824f2f940408dc88223049c0da8110824f23a40da801b09a6113416b84ed024e1f8a0dac1bf11d106160c282f70bee2ac478083df1cb5005e25188ea801f003c00b822514ed02be7a180af1e8106ce26d8782816f07bc05280b682f7075402b41078d1e3ca205cc28f01723eac0834137828a06541c08145021a13241ee817b03f61c2c344410d8992051409b88ed07ba06cc4678649013204342ef861b1d8a29941fb886b036a1aec1ac41b5919e1f8c1db86cb0df61c5c35d892511ad04364768099026e06cc46787e303ee129408683b7077219240e2410d91da04dc1ee81b50132233c32483a10fc607dc4758af30e7a1bcc08685bd0b76230479f88de894b026446781370fc607dc1ac84170d762bcc52d41b591da051409b83dd036606d448e8a6510d5071620e8d2103890ede4dd82b4836b06d40e2c9bb117106d62ae86bb11ad06ce46787e303ee1a5c4a588e9057202640d4c6fd0c360ee20c1c1fb02f61c2c0d9413787ba0e040a284c902f61ca403d844d11d220d44a5879102f6233c0c181f5026e13a446b85590dfa1dcc12c418386ea06d20a2c769099221ec26b8a8f11b20edc4678383106a233c0a287e3014a271c0d488e90d2e3bec15c8e83038a1bec3508182835320d446785eb0b5e2abc4758af707261934463812f03510ede2648a8f0bd642aa0a2c9ab0289060e0978190828b) (ReplayFast.packedGroup 6 0xf86027886e87bf007c40e43cd803e11da0e3c01f038d01d600f8074864f007c1934173803e05ca075c01f01d504c600f8130823f013c08f417b803e05ea1e3c04f07f102be02780ae8777007c2304281809e0a02016c04f00590ed600f900e860f007c18343a9803e0ed21d2c01f1195038602780e08383013c0e043a3809e1a4a1d0c01f16e10ad600f82b48737013c1e34269809e09a204fc01f013d0e5600f83a8870f013c2134371809e0dc21bcc01f0e6d0dce02789d286d7007c32a40f1803e03c2067c04f019d0d4602786bc8523007c14842d9803e0b62149c01f05250d3e00f86908663013c2df4303803e0c0a18cc01f12cd0c5600f8378847f013c11f4077809e01da187c01f0d4d0c2e00f8890860b013c5634301803e1a5a17dc01f0fbd0a5e027829685ef007c4b642e3809e172a16dc01f10310b2e0278804858b007c3df42bf809e0ff2152c04f09350a5600f8b468507013c2e0427f803e3f32124c01f103d09160278f8a8453007c80441fd803e282a0f4c04f0bcd076e0278e4e8047013c01141c5803e1f820cdc01f0f89064600f87fa8307007c3fc416b803e1f6a0b1c01f0f71055e00f87c6824f007c3f74123803e206a090c01f1025041600f88148207007c40140ff803e1f8a07dc01f0f6503e600f87bc81a7007c3db40cb803e1f9a063c01f0f9502ce00f87b08163007c3e440ab803e1f5203dc01f0f7501be00f880080d3007c3e74059803e1f5a027c01f033501362708182803f007c03d8105016601a40268059009e03fa034ce3701fd0166026806f069602ac026806f068601a403d801f05d20bfc058836b111a04940918058816301a409082e8815701a403d801f01f601340378343003e01ec07f903f06a20a1479c816b1c9a3aec2b4856d05fe0dcc4a0406f803e01ec74880fb00d304dc055844d09d2032c03d801f0bca03fc474809d119e20d443d864f0dc501962bc83e6809b0194055807b003e113421781fd11663a442f28399072e3a1479c8e89009a032c06380b10c4e1b444ad812f00de01a41158331087901be055807b089a09ac415819080cb01943ec8afc80cb03fc032807b04d602cc03d801f089a034c081877700de09fc2b880f8820702ac226886509d1034e03d8121048a20d405480ab00f6122c52f822b02c2058c20b8b7c80cb0194195807b04d61944055801f01361e2c2e390350206032c14a80d30a922012032c195015216bc0ca80ab003e11347b9848508fe0714779909700ca076c17d4121915607a2081d03500f6007c185830f02ae0484081405b931a107449e402f80b61b9c017805b08de1c2c09381af0452320417280d88453107467d82e51909016e01785070e1604f2017c5b9090a0a3417b85890b66145c3a48643005e281c8178b70805f16cc28b848503561c2c353802f0da201ec54c85cd00b60e9206ac94905060352105cf87098904965c5808d16ae15ec59b824f04160fb438581251705089e00f844e809f1c2c23f804e8417082c5c5420d85ca0b9a105cb85082e106c5c38a5f161d06d62b98209036a04fc088420983e20eaa0fcd04f083d07c601d8653089a066c2d683d083d301ec00f83f4838b02ac22681e912b6071436841e98156113411386d0821304244318319123d076e00f8e4881d33384146803b01d20fb466b83d10e160d7c59b82e708fe0f6c66d412384b62a02074ca5f19b2105c66e408d8e16382c339808d05ce0d7c5c480e900b20fb46ff818b0e0d0236074808d1c1503a65fa80590e160b9c1af8b8907da37fc01d83d108fe0f6c703408d883a382202cc35f1c16016413281e880b32e240f4823503e20a240468cdf0a3e00ac10786b10d9e00ec2c48e0303b61c546bb826b0f1a048c07482bf1bfe0af41d880590a620a3c1198637060a1ed41dd87dc83d316240f483a083e3380c20d8bf483d3337c4268d7683b7076c705803b003e380c20b80f51c1107760b082e683b7007c70183e71c15070e54d817e821f0104087865e83730c4c2ea8aa111d506c628e834e835f300c5e1870b175e06c40d785fb180a16840dc8bf30bfa211460041b98b4208345e1870b175e2104229813508de11fc2e9873306ba144c2cc82eb0a4214945e68beb07fa090c5fb80591fba3b742ed85d90a920b2a0d8cc051786300c28e870b175e114c14682e517ca11bc2e98feb0d621abc3a386650a3a114c1ca41af85ca2f920c3c6dd0bfd05fe0ee82db04560bb41718cba82d317642ed8485062a190c21685b10a3105960f48c82824b102c17340d9978633ec20e8cf68157007c03d80ab167a036407f80b1111d036600f819d00f63ff403d80ab003e03fc059870b14be2c945c9814505d6013c5bc40ab81fe02c403d80d90e160f4423f826b009f007c03d8f39207e02ac05883f504ca25cc02785311556054c4ff823281b3007c22980ff089a23a40ce8137024a1c2c00f80d914be389a06cc01f08a6036483881611f25049600f84530e162a1441a40ff80f6007c08240f99aca129c4748623213102a609f822b010f07c40d7406f8ade3bda036c2c510e1016e2d984630e4500be4288ee508021014043401f80f61c2c0378485015211fc03683ed08960364017812500b63e8c00f85af009a100c0bf808501ba051c5668411028a0316657825516b1013605580c50372)))) (q (q (ReplayFast.packedGroup 6 0x26e00786591d12074c7bd859b11b5003e75a801b01823dec1fa817d10ca23a404d85c7001e27743d684f7090a0f3c11383510dd9026e432810d0cb2026c27b8485026e0f72086cf7b0bba27ac13c828281db0b44169801914e103364cb80fe8183195c2c3855f13760b5c28882bf0182141483b813e8183030428886570b0e157c16582bf137603342b981110629030616b89bb0cae161c2af80c1106200745fe40c18cae216c28886570b0e157c16582bf019a03044dd857302220d0c17d847d093e233203dc07b055220ea06fc51113760eca066c05313760ad2060c9bb07620ad205ac25515ae3c6c1d3407d80fa067202ac2990ead00ce000839480072ca41f18c728003000c02a80ed0002067c0d28033009702b406f403380aa0b5c05a8089000605ec2248fa701da0004019804b04be0d140d280ad074603341da82968007000c02a40b58b1201560768089000206540cf870b00aa096414280b5018208b43d6834302a60b32080c36b061620da066c2851fe20a7a02ac0ed01120a14066808900aa03b4124405581820a1402a85f91c6d015600081a5050a1ddc0ca819f04be015410e83a307ea0fac3d688fe819b089c3bb8248818300040ca85b9015a02d40768089033e1c2c060811b0492059c06640ed872e0002060c397016a076c1a2408980021c2c01d843b032a02241f983ef033a162418780c101da0ea414088510b6623dc74040ed88de0372060ce3701120fcc2c480010ede06b40ce83ef061e067c01684350b860dcc740854d12350226000870b007610ec0cf81a5011208d41328055072e0a141c883a31c6e11fc0a983451f6e174c09580c103c21fdc53483ad0a4203740a3851b0a7a1cec3a187190d6a03b418b40df84ca162416b844910fa0c0c1a240cf808a079414340c187da2a940ce8777013d022600080031c6e0224180819d07da06540d6839708d2174c0868828811300040cf870b034a0ba402a839707460d0c174847f02a5000e16b84690003000c0808319050a07f413f829502e601fc060800104ca022406e827f03fa0a1418c810100060a540b9807f018200041328089046a033c06f80ed195e297c2088cb481db07947f540df852a08d414280ed03ca05745a78d39021e103406f40ed8d6619ec5988caf046e103402280ec82bb05cc03f86ad000a09cc1a68545052a08d40f2803102ba06741fa8377073e17ec19785790ce505761f6810f14be24a2087c0310d6619ec0b0810f1346360a087c0310d5e1994359867b0d5a198429782e51aad033e14a8313181a30fc62380cf1632079420686ad0d661abc015819d0cc219ec33283ed0a5e30f2000c295062600041f981e30339033e6068c4700022b5c58c40c1846a0a3c00f80c1019e303458c8c2b188e05bc56b40cf819e327465b8b31195e2a4428d80290d861b04380867b0cca14bc20680ed995a037e1f6819c819f0794018820f0d5a1acc35780050cc219ec3328a91169e34e469e840d0a5e34da060cd3f189232e46c781e500623fb2044ca950cf101ae2e9823c803f097c390400382020c6414281fd04fe0dd414a8173007606040ef83bd077e0e641c5833b068219d40ae806b0006015c00f826507e6033c2998851078d007e55282330fd20e6c756400386820cec0b9807f00760a5411a81fd013a0a3c3bb86ab04ee155c108825f003e000a035c10103be0cec1c5817301120ef44248295063219cc0fc83ae803f007c035851d1fd61ab400280c1040a0b948328dc081830b948328d4480d72d146528cf302c200a410286c30cf601ac4d18cfb07da33b200fc31301be1afc0768411003e09c407a8ca0803f103428d857b0d861b04002866b0cca1b343a282bb057a155400f873d0df61c5c08780c1156e4214214410f803e22641fd816d06b103b659d8c9f02c200a413886c30cf6268c0358ce307da33ba06fc51b0af60c4c0188feb10c21ab4358801f000a1b3c15e80df15220b948328d4081bf146c7f586ad006215ec1e5840d0a860cbc39e86490dee1bec36f871701be2adc07689751256072417e40df8062080424b810f01be10a44ba82fd1255000e14a809d0626107c117857b0a3608ec0018c31162e103424b8c2f1865000e2a2800304e2155436186c1000a19ac36686ad05760af412881f716462adc4ba889915520fea11dc51b0af61afc6058c1704e210343608c190cca0fb44e48c14845f2cb46108c7d186a3c9456b41df83fa04040b981df050a08b47f88276845b00ec2f78e3683bf09240c0c10105ae13640f881730116040448e8589050a02243bc81fd04fe0fcc132839f0302091c50c414587ea11240a2410194be04020a2c17301160a5411682268203006c0808145052a077c0f582550ce60ee20f5c92916c5077e65c8a83196905160a283190202006c0fe827f188a32d46cf8b5f0a3e0b940b08d5f100e08ec688410183be0a1418c801b044a09fc14a817307ae02240f5822f02022ca4474840b0b120fb45c6422f8a3a094435686af000a394c332822f1c42353c64582e5040a3abc3708dd1051e0d3433c8d32845f15ec54e908511d23d2429085890ef20fb41178d2283d7340c6508b410a3615ec20788e9192e0b5c0f887791dca08ba0efc01b028a0ee420882950ce6096c1278b3a809f013c0ef4169809e05a200fc01f03d5) (q (ReplayFast.packedGroup 6 0x242c48fa7000226dc24c8f21062600ec16b81f1013a10fc13280ad051209b428a82f7006e28cc0d5850704360f82025c009000201fc79081a70342012a03fc589001207c41f6814480131624004887e80ef13ac17c81d915e9009e58384151675002600489bb169218f416a4009801215cc5a4802700ee2d8c0418d85092e32e203bc077004e1624004807f0a4a395c0048525010610546bd408387da162203fc2350012146c2b9853b0e8219ec39d86610b120fb40138b4900fe2c245ea81bb008a2f6c11b846d174501fe11a80090a3615cc29d87430d6a01dc0138903082a32ba03bcfa5029d014e6b88bd3082a35a2013c58907da009c26c805314ea011a033c4c900b626342098dea80a72d241358459004f11ac01340478a2a248c17b4037817e2b9409680fc80130ccc004833f004f144416489bb0b120fcc45a826480133e94004814f008e0024118858907da041c11a80c70ce600dc7118e1b004e038c022808300ce19dc33f80a7031213b419b847b132100262c483ed00120cca023cfa5008e36840a78672808f36847d283330002099c33940378ce6014c291823080130004046803b05ae07c47d38671060e3c841228515070a01b2002c005008e002403b80050036011c004807f046a00dc2bc857d1add00de002803707de105c07a870b1bc637d4205822a80ff105c0ac8a5f19a101de6f7851b199e114c385822b1fd601dc1c98dee80ef08ac66785d30ef60bb4237835e808f00141f98005006e011c06d823901ea04dc6fb4047846a00146f88df9018637ac66a83ef00e6379429280471ae21624724889708162fc41158093054a04e404d8640808f00141f78de51bf2030c6f58cd5006e346c385804708460f64330873b1146119406a85d308dd011e66a822b0062379468d8047079208041e8848508fe01dc6f985410396044c03f89ac818737e40048df1018608d466a851d1ae23df46f285250285030e00280090b9237c41f78de5084a036c68d8213051e002c6b8400987e600165c08b350afe2dfc28f80cd16f203245a880cb161a00ec38583d104560fb423f8feb16ee2dec20586ad0792149424785770af60014330826f06ae39d41ea85950b2600240618a908197032c5bf40c981a6049407080c9007a0bb411540c981922c32070c03b04d604dc07a8b7c81a7032c1428b0c8197032c064c0f50191032e065803d045603345bc83ed08162dda066cb81087e105c0ba8a5f16f9032e2bd8b54819310745be40418082010c17e40c78ce608c41eb84131c4503061c8848281530cfc1ff4097818e02a406080a9018e0e3c2cd845b0682003c04b83990151030675a90aa815302a430580c0815303242d78651015209ac13281e71c6e0da414540a98196031c06486510c26035c22d80a90b5e003c066834308fa13dc11282e9115611e43fb40cd819216bc4cd857f09ed032e06380c90ca2184c0e080e104d60432064c5af1f79031e30880c18b5e38dc14640a98182194406485af018e18ac08485af018203240ca891b015103262d785a9033203aa060c60b0b5e031c0ca80c0818f082409840c192a6226c09f81ff10c502ce325812681630c2c06640ab8e1a0a5204dc013023d015e02b800a80fb0074167407b84c20482034c28b210e161a02cc56f20b101267c9807d188d002e15a800b051a01240df8306809301241a782ab05520b6a024c049024d014e1f98fee8093012400582b5041206fc00d864b122a22041c48124809322e415b81268017014c00581bf0569002e024805900160aa40078a330716056c1a380c880b3002c024800f0696032400787ea8093049c029804907be082415a4049801e048c00582a700b20dd402480f9025e07b425082910716060c26d842a8093002c034807b0716058c024815b01a501a6034838b056901a602c85fb03da04bc1ba8191074a10aa02cc0530016055c15381c70716055c15381c70412016400780ab018e012405880b30942056c034405380160adc09382ab05b5002e005805304b223a41cb810080a7002c04d80c1032a0e4402940c190ea21dc156819a80a7003c04d83150696032c06085e3001e23ac09b81bd117e039c25080528137002c0df887a8017003c475834f0016026c104838b106a2b6c25080e711bd026e00788eb069e002c0c4831515ee04bc250822b00a600f404d89711f4e0c12005c00f00160d2a065c8d5117a0ab406540c1918a22c4156816a80a70dec0e2400b801e0d3c1a3831306ea08241c580531072032c464812f0016052c0ad88e280a70e2c463800f11d619140298375018204bc07d8137014a065a060c00f11d6014c1ba81370855014e0f681ef01f5003e060800f04b2014c1a7410190ea0ac40cd409b807a415201cc001060d003e0078039067a026c06080cd11d1026e0078039067a030408040398072030402988e91e1a180404d800f1ee6043c7ae856f01da04dc0b4898e821f006c1fa80c1044d026e06083ef11860ba447480390c020fb45cb809b1ee63e4a04dc161106900e61a1800f8182003c01c848b0136230c7ae85f9044e0c3c13a863e8137219401c848b001e006c060859b07da0c041934039801e030404d82c5007204cc087822b007a3efc79b813f0e3e05040ca81190b620c6c4618f5d0a120faa087c0c101360b141968329119d) (ReplayFast.packedGroup 6 0x2ec03a806f011306543f64075808a20fc489890d214d01be022883f0f32244c3ad86df065200cc47881950b7a053418f89150406175a031c83f0652004c15186fb0d0a1a840fa83b1070604bc0938447014a3ba40784045812e24540228013024e0ae40fb83851cf61bd439c853f121d011601988b900c6049c0fb806f012e004c02284e1107e24540498329070a154c4858ddd067e23c4125815111e901160098127057207dc04b88851cf61be43a58915008a02b2031c83f120e004c093806f012e00cc45c83290266127c45d86f70dea1b5c39c891512160e1417382f1099a04fc160890f018223d403182c311e101be04b837500260ec448a8069024e154c0fb84470351018e19f88ee80a720fc029891500a6018c47a80331172244c240839911e2065414482c3110209b4192837d1f2e0d52031c0331172298c48a40538bf600cc45c805303f61fcc7c8806280a7014c4404063806622e419d8aca80a723d400980b7024d00ce0198097122a08d40058075002500ce48982350166174c11a80531466243401983470009014e009883f024e0c24482404b92720992022c647088e154c26d80c48023004404b8963018e0112008c011119e2584025806f10aa0c244a8404b92c2233c0378af710aa018c250800512b224341a440118096014c46780890022018c1a58004818f003c03a40c583661d443b58e6681870e642dc40bf8292003a055c5eb09be42aa049c5c50cda117441180931c8a40dc263409388ba124c0ec84c0811f003c006406d801a0e641c5806d11de28ac10c809280db214c020c05d000900ce19c82f480531c2c67c80410baa333c2e9800100660fbc52f8e370f0226dc23f8495005201b2020ca5f19f6010467b841119dd01060d8845314be023c71b83ef08fe33940558cf50a82149435c848f08460fa439d4039808200e203ac553004d00260048074817b0024474407b801201ea056c0090775029e0048824813b0024157409b8012252a049c00905b10236004830081170024425408980120cd2041c0090c8101fe004905e80ef002483e406980120922033c009207101960048fe280b7002432e405980120412029c0090205012e0048964808b00244af401380122442008c00910ad003601380530eb21c2c52f8059001a30345d18b190836105456b819d187e1ab41f6818b0cc230f40dd8c42801b014c24280f500261d6452f80590a36003402d83d31d96012c20a80650022062c5ae804502c209544d34011882a00445ac8045050d01966598117195d016e02980f50026297c02d8bd517b60fb408b880a80b7014c07a8013083610540ce83ed1afe045c6bd400d8012014c242875914be016423a897d00ca154c0ce83ed001a32b41768d7305ca04d4536400d88ea1144247804b001a2cc417681250c2209a44bc404b9612012c5dd405980a61a945ef8673031636643858759188e00345b040538012016401d83d10e1611fc029819d082e10346228d8b052a0c3c65a8ef305d635b4000828910ba15441d08d2d057d014e38583ed07e6014c5b08c47196e101c0678d8280a701641f6870b00a632b461e82eb05da359c0008d7280a7016401d83f307a211fc3858053166230341ed8cb280a7016401d83f30e160f4423f805b03d6027402986eb073a125c3b1841103e61114186405b811e0a5417784230ec62c64175800500020bb4092405980b22eec1188bdd082e06741f68bd50e162e8c1f9804b1611016620d841d033a32d46ce83ed1b02014e38583f316be1b541ce404b82c20e7201fc35b007d010e0ca8172807f0bfc076403780520e6400d8097069615fc0048029073223a405880290732025c57b834b0c2204dc6b64029807606541e640278e1600dc624802716c600a465c8da103ca0ee402582ed01ba35e42d080d708de16dc3d685d308e6366c3998ec90226361402981d7007e010c68a82ff04a63b7402c891a80a732e462482ed1af2037406b88671b3e00dc0c7808917c1012e01383b6806f31246b882eb1971009e06e83ef1892006c11a8da11b0a0d4c65c80310a4a0fcc0ce845f002b0e84004cb4900110046203841501890026013803700122474145828d0096003c4dd8053059200541e8854b0022019a025c037004e00241468589123a012c02d8347105a0d2c32d8209071627340348af509d61c8c004822510d5019e0258037073e0d8457a84eb1019016e01b828d001211a2029c009067a0b2406f81b4804f012c013805b0b1200dc5a480091f4e2474029800b001e273478983ed00ce01fc1c38a9f128d019e007807700fd016e01b806700b637da013c9090012009c041825d0881020e013804b006e00242b986730462368412b80e306f1009e7d3803700962d240418771006e009c5a24083806e012c5a48fef001206e2025cfa51cb600dc1454039817a03ca01bcb4905ae002401b834b007200dc0008f20807300e401bc2d7006e002401d804b001615944e68a671f4e01fc010824508aa0d8a03fc51505ee0acc435404b80960c840048865026e297c6b6404b8afe00dc2c4843f123a05cc0458295001215cc1bc820b0e160c8c7d280f6806f07c42dc40098e162d24135804b0b12002401d826b00020f341f680371f4e26dc24c800905ae13647fd8046806f162443f800900020c1c025858907da))) (q (ReplayFast.packedGroup 6 0x79c02c831c802b05fc0bb80670385001e1958005002a0d2c1a2800d00d201840038129003d005638580150ce20a341a58345079e0c1c02181db0062141c198821f07c100561a58345001a00040188e61002a06542d9802f00b600660bd8642802b0a2c023806b003a0b8c0374005800a010400a8019004e27bc13580328027012c0094003800600a2005c28f0015007e00f801280f702a40094077800603a203ac00301b101be05c801280d705540094069851e0272033c28f036d018e14788ac80c33fec009405f80060db202ec28f00f901661478a4080af0a3c5d64055851e0252023c28f008d014e14788b480a324e4009404d94d2004a024cf5d002501161478068807f0a3c334403d8e62004a01bc0031ec100d606880128057000c66440278006334a012c21d0025007613c80128033000c66a40178006303200ac0031951001e10c80128007000c38580068007000c0084007800e09341278024800f005400386f10031000e003826b0006005c00a870b00e1006600a8146802f1c2c00080030032147c00a8025028e005c07185e90d49006600a8618802f00540bc4003846a000c00b83b10e1600540428019006e00ac01a828d0512009c2bd852a802f000c1df80010006001c0288265001a068c1d5801c80071c2c0018019002a005c11a8ad70d5e19940428037006a15ec11e85d3000e0a247f98026806f0b841064035802a36bc1768c56804f006456b86af0cca0054042802b0af608f405a85d30bf6015c2d988510c8619a47208306802f0a34001c70b0002001c132828b000618f410e829b053a0d12001c235000e2e7c57786af0cca1ab4085803104ca147401e82e5000600d458c8b05006e15ec20a8597022a2c8c31a834d040e0bcc55289c9002d000e11a8007173e2bbc3578665006214741f18027007e31dc001857b00d61b9a01fc00704ca2a941f683651cc23e4c072807700ce128402c40038a3a0f8c0038bab18ee10740014027800e009c3fb8ba307da106c0ce403d800e00543e08235000e2e7c57786af0cca005401e86e70ba60d940af823d1aae15ec6dc403d802a00fc01e816100ed00f600a803d18ad00fe0138bd1083a357a01ec081174900de00a8007164e0b945b64035802a001c34e4025802a001c303401d8c8616ca00cc015000e049417682e11635005e00a800716420b945b34015803a001c00a801d002e007401a4017804a000400c8016806b00fc00b401d806a001c1358265006e006631c8019003a0bfc7db8289042e0d9c82c82331236010c7724037851a00d6003826b04ca094c17f85a101ae11bc31c85b70bb6246c00c895d114d00ce2bd80bc804b001c00ac57f0021001e3858025002a001c1af83f314be0bb4170813d18ae105c6294015802a00d42458f36802b001c1af82ed07e60a3452f828907de0d4c01885a1001a0054120823f013e255c2088c78802b321c6428c77002a123c05f807a804b0a34003c70b000e000401240318fca025c3d64025800e008449d83f307de00cc0188049017a097c0128c8d07ce0592012c0491276147401b80251f82106c357848718e1009628e8049127606bc5d08bab1e92290c39d80250cc21f940e64037976e32144698c76806300cc172803117ce02046e9403185ca00c449d851d15de1abc33280370af602f42058f4904be345a01bcdc913be36e2019c027033a106c42c8ba2804311bc3178fb700020d6a003c93b00ba001416e82eb006e008406a80330baa15ec1f983ef047a1dec625873b148619840038423013d00de02e800505d624ec23780d70b423ad47bd87ad10ce0d7426183f307de012405e800d04c600dc01e83910fe63edc0578068807b0a4c3918a8d013e320201bc00d0b421ccc1ad828b1f6e024402a859b013e01fc63f848f18e100ce3aa82dd05d630da010c6d90ea5005e1748011806e004443d8601002200dc43d8397007a00cc41a88eb002e23640228021118e01343f9801b1dbe18a4068837f02760774092404d8942056c46f4045802200dc4ea887a80433c340058020807b00cc47640399e1a004a01bc03311da02f43238553002203fc3968013016e3c344634011811a20d400881f5006602f409b809b11da02640588170806720d40198195002202f4327813710f61b8c05280fe8067065404688350452025c01b887b10d6251c09780ab026e03fc47280a502da06340d7819311ae20b434f82210d06004c00586c48043026c01340138042004c483803911fa00cc45c81491441008601c88fd0716014a009c03911fa014c009803311720e2c41f81491226011419d88f100be1b6c48a8021071a0134160890f0aa60c942f084cf030d008601c88fd00a60e2c01988b900be0f1431386db122a0524144827b107e22040ea82c7007a28cc010802280bf00e447e805300be12141c7405f807223f40fd888103a200cc45c805307160524489883f122a280448781851465011601c88fd00a620fc1c5828904f61fcc4f183c10786220448a81cf0c4a07541b7803d058e047201cc039076201a201cc045107e004c489812700c6220419482a30df61a1437b86df03ea111c02f80a30142022403088f1007201ba030c83f024e004c194831100ea241202fc83f024e004c1948311120a111c031888107620a8c37d86850dee03bc078806100be) (q (ReplayFast.packedGroup 4 0x18a004c0050006000400d807900e6098c34680071dca21447fb8009002a0a22004c001000a000c036801a800f00040028041000600e400d803d1f6e002406a800700ca3e441c081d3009a020a003c05f0af60b7c0154005800209ac0008865002100060008003000a1804244400580060014000834101860a3423885b914be07a47554005800a000400780070022006c1a382e905420bfc41380a70a6a01c2003c005001e00040618002800b000404380168003000c1e7800500020c1c1448a6b032a18040fd862906e21b944288057006900161898003051a0eac1de83bf001a00147c885b3003200ba002c011001e002c17485b300a2190a001c70b001a000c003800f000a21fc01b808b008a01ea004c00510be005a001c007011e004c04b828d00ee00ec00e876f07de0fcc10a80030042007c51f800880430a24003809f00920244016827d0b86017200ec013051a007471b401f929a021200ec007011e0994009828d007619c414483070bb617640188243090a152c29680250446079c4db803f00aa008c1b3812a802700747de801d0002001c2ed80970b6e190c2d8808f04ca0cfc0298012803b001c1e78001003a0fbc1f980310b561214010804f013e01d200ec00105160f3c003808f04ca176c04b8031048616ac24280250446) (ReplayFast.packedGroup 0 0x70b0002000c00280070036002432c859b1d6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23014 : (runProg 6 (evenMask 217) (s23014,get4 s23014 0) p23014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h38 h44 h48 h76 h82 h86 h88 h90 h98 h100 h102 h108 h112 h116 h118 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u113 (R u98 Z2575 98) 113) 122)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s23014 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4855 u48 48) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z6096 u118 118),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1918 u97 97) u102 102),Z7018,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R Z3199 u58 58),Z7714,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z5098 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1064,(R Z6370 u88 88),Z1064,Z1064⟩,⟨(R u98 Z2171 98),Z7154,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3392⟩,⟨⟨(R Z400 u88 88),Z5462,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1371,(R Z6696 u118 118),Z1371,Z1371⟩,⟨(R u49 Z2514 49),(R (R Z7287 u82 82) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3642⟩,⟨⟨(R u79 Z658 79),(R (R Z5849 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,(R Z6827 u118 118),Z1510,Z1510⟩,⟨Z2883,(R Z7535 u88 88),Z2883,Z2883⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4904 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z6143,Z952,Z952⟩,⟨(R u38 (R Z1946 u34 34) 38),(R (R Z7051 u82 82) u118 118),(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨(R u63 Z3244 63),(R Z7813 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u38 Z251 38),Z5177,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R Z1179 u88 88),Z6466,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2252 44),(R Z7198 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3456⟩,⟨⟨(R u65 Z446 65),(R (R Z5604 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z6739,Z1402,Z1402⟩,⟨Z2594,Z7363,Z2594,Z2594⟩,Z3706⟩,⟨⟨Z706,Z5956,Z706,Z706⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6885,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R (R Z7564 u88 88) u116 116) u118 118),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,(R (R Z4539 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4963 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z976,(R Z6186 u82 82),Z976,Z976⟩,⟨(R u38 Z2033 38),(R Z7088 u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5243 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,Z6588,Z1235,Z1235⟩,⟨Z2343,(R Z7219 u82 82),Z2343,Z2343⟩,Z3519⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5683 u48 48) u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1438,(R Z6760 u82 82),Z1438,Z1438⟩,⟨(R Z2673 u36 36),Z7415,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3799⟩,⟨⟨(R u15 Z730 15),Z6003,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1653 u88 88),(R Z6909 u82 82),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 Z3045 127),(R Z7610 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨Z152,(R Z5036 u76 76),Z152,Z152⟩,⟨(R (R Z1017 u82 82) u88 88),Z6244,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2113,(R Z7115 u116 116),Z2113,Z2113⟩,Z3318⟩,⟨⟨Z364,Z5300,Z364,Z364⟩,⟨(R u26 Z1293 26),Z6640,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2381,(R (R Z7246 u82 82) u118 118),Z2381,Z2381⟩,Z3577⟩,⟨⟨(R u44 Z580 44),(R (R Z5748 u48 48) u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1481,(R (R Z6803 u88 88) u116 116),Z1481,Z1481⟩,⟨(R u127 Z2837 127),(R (R Z7498 u88 88) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3868⟩,⟨⟨(R u79 Z751 79),(R Z6035 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1797 100),(R (R Z6957 u88 88) u118 118),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z3127 63),Z7653,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4876,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z6107,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1923 u97 97),(R (R Z7034 u116 116) u118 118),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u122 Z3209 122),(R Z7727 u116 116),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5123 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z6388 u88 88),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u122 Z2181 122),(R Z7167 u116 116),(R u122 Z2181 122),(R u122 Z2181 122)⟩,Z3403⟩,⟨⟨(R Z404 u88 88),Z5491,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1388,(R Z6717 u88 88),Z1388,Z1388⟩,⟨(R u49 Z2522 49),(R Z7308 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3651⟩,⟨⟨Z671,(R (R Z5859 u48 48) u112 112),Z671,Z671⟩,⟨(R u26 Z1519 26),(R Z6836 u116 116),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7540 u88 88),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,(R (R Z4174 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4922 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z962,Z6156,Z962,Z962⟩,⟨Z2002,(R Z7066 u118 118),Z2002,Z2002⟩,⟨(R u127 Z3250 127),(R (R Z7830 u116 116) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z275,(R (R Z5187 u48 48) u112 112),Z275,Z275⟩,⟨Z1188,Z6500,Z1188,Z1188⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z7203 u82 82) u88 88),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,Z3463⟩,⟨⟨(R u65 Z452 65),(R (R Z5628 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1406 26),Z6744,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2610 49),(R Z7374 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3730⟩,⟨⟨Z714,(R Z5963 u82 82),Z714,Z714⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6890,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u122 Z2992 122),(R Z7576 u118 118),(R u122 Z2992 122),(R u122 Z2992 122)⟩,(R (R Z4678 u48 48) u112 112)⟩⟩,⟨⟨⟨Z113,(R (R (R Z4987 u48 48) u76 76) u112 112),Z113,Z113⟩,⟨Z980,(R Z6202 u82 82),Z980,Z980⟩,⟨(R u100 Z2062 100),(R (R Z7093 u88 88) u118 118),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z334 79),Z5257,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1273,(R Z6596 u118 118),Z1273,Z1273⟩,⟨Z2348,(R (R Z7224 u82 82) u116 116),Z2348,Z2348⟩,Z3542⟩,⟨⟨(R u15 Z518 15),(R (R Z5698 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1445 u76 76),Z6767,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2738 113),Z7461,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3817⟩,⟨⟨(R u15 Z735 15),Z6014,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6914 u82 82) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z3056 127),(R Z7616 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4755⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z5043 u48 48) u76 76) u112 112),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1021 u88 88) u116 116),Z6264,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z2130 u97 97),Z7124,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3325⟩,⟨⟨Z372,(R (R Z5307 u48 48) u112 112),Z372,Z372⟩,⟨(R u26 Z1300 26),(R Z6648 u118 118),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2397 u112 112),(R Z7261 u82 82),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3591⟩,⟨⟨Z618,(R (R Z5819 u48 48) u112 112),Z618,Z618⟩,⟨Z1493,Z6810,Z1493,Z1493⟩,⟨(R u127 Z2847 127),(R Z7504 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3877⟩,⟨⟨(R u79 Z757 79),Z6067,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,Z6974,Z1808,Z1808⟩,⟨(R u127 Z3152 127),Z7663,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z6118,Z917,Z917⟩,⟨(R u38 Z1932 38),(R Z7041 u82 82),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u122 Z3222 122),(R Z7774 u118 118),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u65 Z232 65),Z5141,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1130,Z6416,Z1130,Z1130⟩,⟨Z2229,(R Z7176 u82 82),Z2229,Z2229⟩,Z3420⟩,⟨⟨(R u1 Z414 1),(R (R Z5503 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,Z6727,Z1393,Z1393⟩,⟨(R u113 Z2533 113),(R Z7316 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3680⟩,⟨⟨Z692,(R (R Z5869 u48 48) u112 112),Z692,Z692⟩,⟨(R u86 Z1534 86),(R Z6860 u116 116),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2912,(R Z7546 u88 88),Z2912,Z2912⟩,(R (R Z4238 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4930 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z967,(R Z6163 u118 118),Z967,Z967⟩,⟨Z2019,Z7074,Z2019,Z2019⟩,⟨(R u127 Z3254 127),(R (R Z7849 u116 116) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u86 Z285 86),Z5210,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1192,Z6570,Z1192,Z1192⟩,⟨Z2319,(R (R Z7208 u82 82) u88 88),Z2319,Z2319⟩,Z3491⟩,⟨⟨Z472,(R (R Z5643 u48 48) u112 112),Z472,Z472⟩,⟨(R u26 Z1410 26),(R (R Z6750 u82 82) u88 88),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2636 113),(R Z7392 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3756⟩,⟨⟨Z719,Z5978,Z719,Z719⟩,⟨Z1606,Z6895,Z1606,Z1606⟩,⟨(R u122 (R Z3012 u114 114) 122),Z7597,(R u122 (R Z3012 u114 114) 122),(R u122 (R Z3012 u114 114) 122)⟩,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4996 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z984,(R Z6211 u82 82),Z984,Z984⟩,⟨Z2083,Z7101,Z2083,Z2083⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z343 79),Z5265,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),Z6608,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2357 38),(R Z7234 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3553⟩,⟨⟨(R u15 Z531 15),(R (R Z5728 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1465,Z6781,Z1465,Z1465⟩,⟨(R u113 Z2745 113),(R (R Z7486 u116 116) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3831⟩,⟨⟨(R u79 Z743 79),(R Z6019 u116 116),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),(R Z6946 u88 88),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114)⟩,⟨(R u127 Z3063 127),(R Z7628 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4764 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1046 u22 22),Z6302,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2135 u97 97),Z7138,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3345⟩,⟨⟨Z377,(R (R Z5439 u48 48) u112 112),Z377,Z377⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z6663 u116 116),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7269 u82 82) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3613⟩,⟨⟨(R u15 Z632 15),(R (R Z5833 u48 48) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1497,(R Z6815 u116 116),Z1497,Z1497⟩,⟨Z2855,(R (R Z7510 u88 88) u118 118),Z2855,Z2855⟩,Z3881⟩,⟨⟨(R u15 Z761 15),Z6076,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1851 100),(R Z6980 u118 118),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u127 Z3163 127),(R Z7671 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4898 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,Z6134,Z948,Z948⟩,⟨(R u38 Z1939 38),(R Z7046 u82 82),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z3237 63),(R Z7792 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z239 65),Z5169,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,(R Z6438 u116 116),Z1167,Z1167⟩,⟨(R Z2240 u108 108),(R (R Z7185 u82 82) u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3451⟩,⟨⟨(R u65 Z434 65),Z5507,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1397 26),(R Z6734 u88 88),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),(R Z7340 u116 116),(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,Z3697⟩,⟨⟨Z696,Z5911,Z696,Z696⟩,⟨(R u86 Z1541 86),(R Z6878 u116 116),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2935 u58 58),(R (R Z7554 u88 88) u116 116),(R Z2935 u58 58),(R Z2935 u58 58)⟩,(R (R Z4355 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4936 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z972,(R Z6172 u82 82),Z972,Z972⟩,⟨Z2027,(R Z7083 u88 88),Z2027,Z2027⟩,(R u127 Z3258 127)⟩,⟨⟨Z300,(R (R Z5218 u48 48) u112 112),Z300,Z300⟩,⟨Z1202,Z6578,Z1202,Z1202⟩,⟨Z2338,(R (R (R Z7213 u82 82) u88 88) u118 118),Z2338,Z2338⟩,Z3500⟩,⟨⟨Z492,Z5650,Z492,Z492⟩,⟨Z1414,(R Z6755 u82 82),Z1414,Z1414⟩,⟨Z2669,(R Z7403 u88 88),Z2669,Z2669⟩,Z3774⟩,⟨⟨Z723,Z5995,Z723,Z723⟩,⟨Z1630,(R Z6901 u82 82),Z1630,Z1630⟩,⟨(R u122 (R (R Z3017 u90 90) u114 114) 122),(R Z7603 u118 118),(R u122 (R (R Z3017 u90 90) u114 114) 122),(R u122 (R (R Z3017 u90 90) u114 114) 122)⟩,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5010 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z988,(R (R Z6223 u82 82) u116 116),Z988,Z988⟩,⟨Z2108,Z7107,Z2108,Z2108⟩,(R u127 Z3297 127)⟩,⟨⟨Z353,(R (R Z5294 u48 48) u112 112),Z353,Z353⟩,⟨Z1287,(R Z6624 u118 118),Z1287,Z1287⟩,⟨Z2367,(R Z7241 u82 82),Z2367,Z2367⟩,Z3569⟩,⟨⟨(R u79 Z556 79),(R (R Z5739 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,(R Z6798 u88 88),Z1470,Z1470⟩,⟨(R u63 Z2814 63),(R Z7493 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3858⟩,⟨⟨(R u79 Z747 79),Z6030,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),(R Z6952 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u122 Z3101 122),Z7639,(R u122 Z3101 122),(R u122 Z3101 122)⟩,Z4769⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5066,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u86 Z1053 86),(R Z6350 u88 88),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 Z2149 44),Z7145,(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3355⟩,⟨⟨Z383,Z5457,Z383,Z383⟩,⟨Z1362,(R Z6690 u116 116),Z1362,Z1362⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7275 u82 82) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3617⟩,⟨⟨(R u79 Z647 79),Z5842,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,Z6822,Z1503,Z1503⟩,⟨Z2871,(R (R Z7520 u88 88) u118 118),Z2871,Z2871⟩,Z3886⟩,⟨⟨(R u79 Z786 79),Z6088,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1873 38),Z7005,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z3175,(R (R Z7685 u116 116) u118 118),Z3175,Z3175⟩,Z4843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4856,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z6102 u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7019 u116 116),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R Z3200 u58 58),(R Z7715 u116 116),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u1 Z201 1),Z5100,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1075,(R Z6372 u88 88),Z1075,Z1075⟩,⟨(R u122 Z2172 122),(R Z7155 u116 116),(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3395⟩,⟨⟨Z401,Z5463,Z401,Z401⟩,⟨Z1375,(R (R Z6704 u116 116) u118 118),Z1375,Z1375⟩,⟨(R u49 Z2515 49),(R (R Z7288 u82 82) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3644⟩,⟨⟨(R u79 Z659 79),(R (R Z5853 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1512 26),Z6830,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2884,(R (R Z7536 u88 88) u116 116),Z2884,Z2884⟩,(R (R (R Z4106 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R (R Z4917 u48 48) u76 76) u112 112),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z953,Z6146,Z953,Z953⟩,⟨Z1977,(R Z7054 u88 88),Z1977,Z1977⟩,⟨(R u63 Z3247 63),(R (R Z7815 u116 116) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u38 Z260 38),(R (R Z5179 u48 48) u112 112),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R Z1180 u88 88),Z6470,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2258 44),(R (R Z7199 u82 82) u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3458⟩,⟨⟨(R u65 Z447 65),Z5605,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,Z6740,Z1403,Z1403⟩,⟨(R u49 Z2595 49),Z7366,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3725⟩,⟨⟨Z708,Z5958,Z708,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6887 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2953 113),Z7567,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4542⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4964 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z977,(R Z6198 u82 82),Z977,Z977⟩,⟨(R u38 Z2034 38),(R Z7089 u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z320 15),Z5245,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1236 26),(R Z6590 u116 116),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2344,(R Z7220 u82 82),Z2344,Z2344⟩,Z3524⟩,⟨⟨(R Z510 u90 90),(R (R Z5689 u48 48) u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z6761 u82 82) u116 116),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2706 49),Z7416,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3800⟩,⟨⟨(R u15 Z731 15),Z6006,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1654 u88 88),(R Z6910 u82 82),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 Z3049 127),Z7612,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4750 u76 76)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5038 u48 48) u76 76) u112 112),Z158,Z158⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z6248,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2115,(R Z7116 u118 118),Z2115,Z2115⟩,Z3319⟩,⟨⟨Z365,Z5302,Z365,Z365⟩,⟨(R u26 Z1294 26),(R Z6643 u116 116),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2384,(R Z7257 u82 82),Z2384,Z2384⟩,Z3578⟩,⟨⟨(R u44 Z581 44),(R (R Z5749 u48 48) u112 112),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1482,(R (R Z6804 u88 88) u118 118),Z1482,Z1482⟩,⟨(R u127 Z2840 127),(R (R Z7499 u88 88) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3873⟩,⟨⟨(R u79 Z752 79),Z6040,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1798 100),Z6963,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z3128 63),Z7656,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4780 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4879 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z6110,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1926 38),(R Z7038 u82 82),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u122 Z3210 122),(R (R Z7730 u116 116) u118 118),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u65 Z225 65),Z5131,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R Z6391 u88 88) u116 116),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u122 (R u98 Z2182 98) 122),(R Z7168 u118 118),(R u122 (R u98 Z2182 98) 122),(R u122 (R u98 Z2182 98) 122)⟩,Z3412⟩,⟨⟨(R Z405 u88 88),(R (R Z5495 u48 48) u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1389,Z6718,Z1389,Z1389⟩,⟨(R u49 Z2524 49),(R Z7309 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3668⟩,⟨⟨Z676,(R (R Z5863 u48 48) u112 112),Z676,Z676⟩,⟨(R u86 Z1528 86),(R Z6837 u118 118),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7542 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R (R Z4175 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4924 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z964,(R Z6158 u116 116),Z964,Z964⟩,⟨Z2007,(R Z7068 u88 88),Z2007,Z2007⟩,⟨(R u127 Z3251 127),(R Z7837 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z5188 u48 48) u112 112),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1189,Z6519,Z1189,Z1189⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R Z7204 u82 82) u88 88),(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,Z3465⟩,⟨⟨Z455,Z5629,Z455,Z455⟩,⟨(R u26 Z1407 26),(R Z6745 u116 116),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2632 113),(R Z7375 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3733⟩,⟨⟨Z716,Z5968,Z716,Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6892,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u122 Z2994 122),Z7581,(R u122 Z2994 122),(R u122 Z2994 122)⟩,(R (R Z4710 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4988 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z981,(R Z6204 u82 82),Z981,Z981⟩,⟨(R u100 Z2063 100),Z7098,(R u100 Z2063 100),(R u100 Z2063 100)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z335 79),Z5261,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1274,Z6603,Z1274,Z1274⟩,⟨(R u38 Z2353 38),(R (R Z7225 u82 82) u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3543⟩,⟨⟨(R u15 Z519 15),(R (R Z5702 u48 48) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6775,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2739 113),(R Z7466 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3823⟩,⟨⟨(R u15 Z737 15),Z6015,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6915 u82 82) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z3057 127),Z7619,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4756⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R (R Z5047 u48 48) u76 76) u112 112),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z6272,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R Z2131 u97 97),(R Z7125 u116 116),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3326⟩,⟨⟨Z374,(R (R Z5308 u48 48) u112 112),Z374,Z374⟩,⟨(R u26 Z1302 26),Z6659,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7262 u82 82) u116 116),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3593⟩,⟨⟨(R u15 Z621 15),(R (R Z5824 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1494,Z6811,Z1494,Z1494⟩,⟨(R u127 Z2849 127),(R Z7505 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3878⟩,⟨⟨Z758,Z6068,Z758,Z758⟩,⟨(R Z1817 u97 97),Z6975,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z3153 127),(R Z7665 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4890 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,Z6119,Z922,Z922⟩,⟨(R u38 Z1933 38),(R Z7042 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z3227 u118 118),(R Z7779 u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5144 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1135,Z6418,Z1135,Z1135⟩,⟨(R Z2236 u108 108),(R Z7180 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3432⟩,⟨⟨(R u1 Z415 1),(R (R Z5504 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,(R Z6728 u116 116),Z1394,Z1394⟩,⟨(R u113 Z2534 113),(R (R Z7317 u88 88) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3682⟩,⟨⟨Z693,(R (R Z5870 u48 48) u112 112),Z693,Z693⟩,⟨(R u86 Z1535 86),Z6865,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2926 49),(R Z7548 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4932 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R Z6164 u118 118),Z969,Z969⟩,⟨Z2022,Z7075,Z2022,Z2022⟩,(R u127 Z3255 127)⟩,⟨⟨(R u86 Z287 86),Z5211,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1199,Z6572,Z1199,Z1199⟩,⟨Z2326,(R (R Z7209 u82 82) u88 88),Z2326,Z2326⟩,Z3495⟩,⟨⟨(R u26 Z475 26),(R (R Z5647 u48 48) u112 112),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1411,(R Z6751 u82 82),Z1411,Z1411⟩,⟨(R Z2645 u116 116),(R Z7393 u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3763⟩,⟨⟨Z720,Z5982,Z720,Z720⟩,⟨Z1627,Z6897,Z1627,Z1627⟩,⟨(R u122 (R (R Z3013 u90 90) u114 114) 122),Z7599,(R u122 (R (R Z3013 u90 90) u114 114) 122),(R u122 (R (R Z3013 u90 90) u114 114) 122)⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z985,(R Z6219 u82 82),Z985,Z985⟩,⟨Z2104,Z7103,Z2104,Z2104⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z344 79),Z5266,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),Z6616,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2358,(R (R Z7235 u82 82) u116 116),Z2358,Z2358⟩,Z3563⟩,⟨⟨(R u79 Z550 79),(R (R Z5734 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1467,(R Z6793 u88 88),Z1467,Z1467⟩,⟨(R u38 Z2767 38),(R Z7489 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3832⟩,⟨⟨(R u79 Z744 79),(R Z6020 u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R Z6947 u88 88),Z1765,Z1765⟩,⟨Z3071,(R (R Z7630 u116 116) u118 118),Z3071,Z3071⟩,Z4765⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z5054 u76 76),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1048 u22 22),Z6314,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2136,Z7141,Z2136,Z2136⟩,Z3351⟩,⟨⟨Z378,Z5441,Z378,Z378⟩,⟨Z1341,(R Z6664 u116 116),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7270 u82 82) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3614⟩,⟨⟨(R u15 Z634 15),(R (R Z5834 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R Z6816 u118 118),Z1499,Z1499⟩,⟨Z2859,(R Z7513 u88 88),Z2859,Z2859⟩,Z3882⟩,⟨⟨(R u15 Z763 15),Z6078,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 (R u98 Z1857 98) 100),Z6985,(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨(R u127 Z3164 127),(R Z7676 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4899 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z949,Z6135,Z949,Z949⟩,⟨(R u38 Z1940 38),(R Z7047 u82 82),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z3238 63),(R (R Z7794 u116 116) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z244,(R (R Z5174 u48 48) u112 112),Z244,Z244⟩,⟨Z1168,(R Z6440 u116 116),Z1168,Z1168⟩,⟨Z2241,(R (R Z7186 u82 82) u118 118),Z2241,Z2241⟩,Z3452⟩,⟨⟨(R u65 Z437 65),Z5508,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1398 26),Z6735,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2542 49),(R Z7341 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3699⟩,⟨⟨Z697,(R Z5947 u118 118),Z697,Z697⟩,⟨Z1542,(R Z6879 u118 118),Z1542,Z1542⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R Z7555 u88 88) u118 118),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,(R (R Z4454 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4955 u76 76),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z973,(R Z6174 u82 82),Z973,Z973⟩,⟨Z2028,(R Z7084 u88 88),Z2028,Z2028⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z302 15),Z5219,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1204 u22 22),Z6579,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2339,(R Z7215 u82 82),Z2339,Z2339⟩,Z3505⟩,⟨⟨Z503,Z5656,Z503,Z503⟩,⟨Z1425,(R Z6756 u82 82),Z1425,Z1425⟩,⟨(R Z2670 u36 36),(R Z7404 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3793⟩,⟨⟨(R u15 Z726 15),Z5996,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1631,(R (R Z6903 u82 82) u88 88),Z1631,Z1631⟩,⟨(R u63 Z3024 63),Z7605,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨Z139,(R Z5011 u76 76),Z139,Z139⟩,⟨Z989,(R (R Z6224 u82 82) u116 116),Z989,Z989⟩,⟨Z2109,Z7109,Z2109,Z2109⟩,(R u127 Z3299 127)⟩,⟨⟨Z354,Z5295,Z354,Z354⟩,⟨(R u26 Z1289 26),Z6631,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u38 Z2368 38),(R Z7242 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3572⟩,⟨⟨(R u79 Z557 79),Z5740,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1478,(R Z6799 u88 88),Z1478,Z1478⟩,⟨(R u63 Z2815 63),(R Z7494 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3860⟩,⟨⟨(R u79 Z748 79),Z6031,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),(R Z6953 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u122 Z3110 122),(R Z7640 u116 116),(R u122 Z3110 122),(R u122 Z3110 122)⟩,Z4772⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z5069 u48 48) u112 112),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u86 Z1057 86),(R Z6354 u88 88),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u98 Z2167 98),(R Z7149 u116 116),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3357⟩,⟨⟨Z390,Z5458,Z390,Z390⟩,⟨Z1364,(R Z6691 u116 116),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7276 u82 82) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3618⟩,⟨⟨(R u79 Z648 79),(R (R Z5843 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,Z6823,Z1504,Z1504⟩,⟨Z2872,(R Z7531 u88 88),Z2872,Z2872⟩,Z3982⟩,⟨⟨(R u79 Z787 79),(R Z6091 u116 116),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1897,(R Z7006 u116 116),Z1897,Z1897⟩,⟨Z3177,Z7698,Z3177,Z3177⟩,(R (R Z4845 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4857,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z6103 u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z7020 u118 118),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z3201,(R Z7716 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z211 1),Z5101,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 Z1110 86),(R Z6375 u88 88),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u122 (R u98 Z2179 98) 122),(R Z7156 u118 118),(R u122 (R u98 Z2179 98) 122),(R u122 (R u98 Z2179 98) 122)⟩,Z3397⟩,⟨⟨(R Z402 u88 88),(R (R Z5484 u48 48) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1376,Z6713,Z1376,Z1376⟩,⟨(R u49 Z2516 49),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3647⟩,⟨⟨(R u79 Z660 79),(R (R Z5857 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1513 26),Z6832,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R (R Z2906 u116 116) u118 118),(R (R Z7537 u88 88) u118 118),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,Z4122⟩⟩,⟨⟨⟨Z35,(R Z4918 u76 76),Z35,Z35⟩,⟨Z960,Z6147,Z960,Z960⟩,⟨Z1978,Z7060,Z1978,Z1978⟩,⟨(R u127 Z3248 127),(R Z7827 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u38 Z262 38),Z5180,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1181,Z6478,Z1181,Z1181⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R Z7200 u82 82) u118 118),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,Z3460⟩,⟨⟨(R u65 Z449 65),Z5606,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,Z6741,Z1404,Z1404⟩,⟨(R u49 Z2597 49),(R Z7368 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3726⟩,⟨⟨Z711,Z5959,Z711,Z711⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6888,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2956 113),Z7571,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4634 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4980 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z978,(R Z6199 u82 82),Z978,Z978⟩,⟨Z2040,(R Z7091 u88 88),Z2040,Z2040⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z328 79),Z5247,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1238 26),(R Z6591 u116 116),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2345,(R Z7221 u82 82),Z2345,Z2345⟩,Z3525⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5692,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z6762 u82 82) u118 118),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2707 49),(R Z7421 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3810⟩,⟨⟨(R u15 Z732 15),Z6007,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1656 u88 88),(R Z6911 u82 82),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z3050 127),Z7614,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4751⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5040 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z6252,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2116,Z7119,Z2116,Z2116⟩,Z3320⟩,⟨⟨Z366,(R (R Z5303 u48 48) u112 112),Z366,Z366⟩,⟨(R u26 Z1296 26),(R Z6644 u116 116),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z7258 u82 82),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3579⟩,⟨⟨(R u44 Z585 44),Z5750,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1490,Z6807,Z1490,Z1490⟩,⟨(R u127 Z2841 127),(R Z7501 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3874⟩,⟨⟨(R u79 Z754 79),Z6050,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1799 100),Z6964,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z3140 63),(R Z7658 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z6114 u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1927 38),(R (R Z7039 u82 82) u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u122 Z3215 122),Z7769,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5134 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z6402,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2189,(R (R Z7170 u116 116) u118 118),Z2189,Z2189⟩,Z3413⟩,⟨⟨Z406,Z5496,Z406,Z406⟩,⟨Z1390,Z6719,Z1390,Z1390⟩,⟨(R u113 Z2530 113),(R Z7312 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3671⟩,⟨⟨Z688,(R (R Z5864 u48 48) u112 112),Z688,Z688⟩,⟨Z1529,Z6852,Z1529,Z1529⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z7543 u88 88) u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4926 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z965,(R Z6159 u116 116),Z965,Z965⟩,⟨Z2015,Z7069,Z2015,Z2015⟩,⟨(R u127 Z3252 127),(R Z7838 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z5189 u48 48) u112 112),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1190,(R Z6524 u116 116),Z1190,Z1190⟩,⟨Z2295,(R (R Z7206 u82 82) u88 88),Z2295,Z2295⟩,Z3488⟩,⟨⟨Z459,(R (R Z5634 u48 48) u112 112),Z459,Z459⟩,⟨(R u26 Z1408 26),(R Z6746 u118 118),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2633 113),(R Z7380 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3739⟩,⟨⟨Z717,Z5970,Z717,Z717⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6893,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u122 Z2997 122),(R Z7585 u116 116),(R u122 Z2997 122),(R u122 Z2997 122)⟩,(R (R Z4714 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4989 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z982,(R Z6207 u82 82),Z982,Z982⟩,⟨(R u100 Z2075 100),Z7099,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z340 79),Z5262,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1277,Z6604,Z1277,Z1277⟩,⟨Z2354,(R Z7227 u82 82),Z2354,Z2354⟩,Z3546⟩,⟨⟨(R u15 Z524 15),(R (R Z5703 u48 48) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1447,(R Z6776 u116 116),Z1447,Z1447⟩,⟨(R u113 Z2743 113),(R Z7472 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3829⟩,⟨⟨(R u15 Z741 15),Z6016,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6925,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z3061 127),(R Z7620 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4757⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R (R Z5051 u48 48) u76 76) u112 112),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1023,Z6280,Z1023,Z1023⟩,⟨(R Z2133 u97 97),(R Z7126 u118 118),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3327⟩,⟨⟨Z375,(R (R Z5309 u48 48) u112 112),Z375,Z375⟩,⟨(R u26 Z1305 26),Z6660,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z7263 u82 82) u118 118),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3595⟩,⟨⟨(R u15 Z622 15),(R (R Z5828 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1495,Z6812,Z1495,Z1495⟩,⟨(R u127 Z2850 127),(R Z7508 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3879⟩,⟨⟨(R u15 Z759 15),Z6072,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 (R u98 Z1845 98) 100),Z6978,(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨(R u127 Z3154 127),Z7669,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4891,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,Z6122,Z940,Z940⟩,⟨(R u38 Z1934 38),(R Z7044 u82 82),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z3234 63),(R Z7780 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z237 65),Z5145,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1153,Z6426,Z1153,Z1153⟩,⟨(R Z2237 u108 108),(R Z7181 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3434⟩,⟨⟨(R u1 Z426 1),(R (R Z5505 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1395 26),(R Z6731 u82 82),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2536 113),(R (R Z7318 u88 88) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3683⟩,⟨⟨Z694,(R (R Z5871 u48 48) u112 112),Z694,Z694⟩,⟨Z1536,(R Z6866 u116 116),Z1536,Z1536⟩,⟨(R u49 Z2929 49),(R (R Z7549 u88 88) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z4250⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4933 u48 48) u76 76) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,(R Z6170 u82 82),Z970,Z970⟩,⟨Z2024,(R Z7080 u118 118),Z2024,Z2024⟩,(R u127 Z3256 127)⟩,⟨⟨(R u86 Z290 86),Z5215,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1200,Z6575,Z1200,Z1200⟩,⟨Z2327,(R (R Z7211 u82 82) u88 88),Z2327,Z2327⟩,Z3496⟩,⟨⟨(R u26 Z478 26),(R (R Z5648 u48 48) u112 112),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1412,(R Z6752 u82 82),Z1412,Z1412⟩,⟨Z2665,(R (R Z7395 u116 116) u118 118),Z2665,Z2665⟩,Z3765⟩,⟨⟨Z721,Z5987,Z721,Z721⟩,⟨Z1628,(R Z6898 u116 116),Z1628,Z1628⟩,⟨(R u122 (R (R Z3015 u90 90) u114 114) 122),Z7601,(R u122 (R (R Z3015 u90 90) u114 114) 122),(R u122 (R (R Z3015 u90 90) u114 114) 122)⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z986,(R Z6220 u82 82),Z986,Z986⟩,⟨Z2105,(R Z7104 u116 116),Z2105,Z2105⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z346 79),Z5267,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1285 u90 90),(R Z6618 u116 116),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2365 38),(R (R Z7236 u82 82) u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3564⟩,⟨⟨(R u79 Z551 79),Z5735,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1468,(R Z6794 u88 88),Z1468,Z1468⟩,⟨(R Z2775 u22 22),(R Z7490 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3841⟩,⟨⟨(R u79 Z745 79),(R Z6023 u118 118),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),(R Z6950 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u44 Z3091 44),Z7635,(R u44 Z3091 44),(R u44 Z3091 44)⟩,Z4766⟩⟩,⟨⟨⟨Z179,Z5058,Z179,Z179⟩,⟨(R u86 Z1051 86),Z6316,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 Z2140 44),(R Z7142 u116 116),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3352⟩,⟨⟨Z379,(R (R Z5450 u48 48) u112 112),Z379,Z379⟩,⟨Z1355,(R Z6667 u118 118),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7272 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3615⟩,⟨⟨(R u79 Z645 79),Z5835,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,Z6818,Z1500,Z1500⟩,⟨Z2860,(R Z7515 u88 88),Z2860,Z2860⟩,Z3883⟩,⟨⟨(R u15 Z764 15),Z6080,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z6989 u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u127 Z3165 127),(R Z7682 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4834 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4900 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z950,Z6138,Z950,Z950⟩,⟨(R u38 Z1944 38),(R Z7049 u82 82),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z3239 63),(R Z7800 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z247,Z5175,Z247,Z247⟩,⟨(R Z1176 u88 88),Z6458,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2245 44),(R (R Z7188 u82 82) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3454⟩,⟨⟨(R u65 Z440 65),(R (R Z5594 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1399,Z6736,Z1399,Z1399⟩,⟨(R u49 Z2545 49),(R Z7350 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3703⟩,⟨⟨Z702,Z5954,Z702,Z702⟩,⟨(R u86 Z1546 86),(R (R Z6881 u116 116) u118 118),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R (R Z7561 u88 88) u116 116),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,(R (R Z4498 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4960 u76 76),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z974,(R (R Z6178 u82 82) u88 88),Z974,Z974⟩,⟨Z2029,(R Z7086 u88 88),Z2029,Z2029⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z305 15),Z5221,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1205 u22 22),Z6580,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2341,(R Z7216 u82 82),Z2341,Z2341⟩,Z3506⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5659 u48 48) u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1427,(R Z6757 u82 82),Z1427,Z1427⟩,⟨(R Z2671 u36 36),(R (R Z7408 u88 88) u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3794⟩,⟨⟨(R u15 Z727 15),Z5998,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1644,(R Z6905 u82 82),Z1644,Z1644⟩,⟨(R u63 Z3025 63),Z7606,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R (R Z4747 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5030 u76 76),Z141,Z141⟩,⟨Z990,Z6236,Z990,Z990⟩,⟨Z2110,Z7111,Z2110,Z2110⟩,(R Z3316 u112 112)⟩,⟨⟨Z356,Z5296,Z356,Z356⟩,⟨(R u26 Z1290 26),Z6632,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2371 u48 48),(R Z7244 u82 82),(R Z2371 u48 48),(R Z2371 u48 48)⟩,Z3574⟩,⟨⟨(R Z562 u76 76),(R (R Z5743 u48 48) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1479,(R Z6800 u88 88),Z1479,Z1479⟩,⟨(R u63 Z2826 63),(R Z7495 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3861⟩,⟨⟨(R u79 Z749 79),Z6032,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,(R Z6955 u88 88),Z1791,Z1791⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7641 u118 118),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,Z4773⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5072,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u86 Z1058 86),(R Z6367 u88 88),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u122 Z2168 122),(R Z7150 u118 118),(R u122 Z2168 122),(R u122 Z2168 122)⟩,Z3359⟩,⟨⟨Z392,(R (R Z5460 u48 48) u112 112),Z392,Z392⟩,⟨Z1366,(R Z6692 u116 116),Z1366,Z1366⟩,⟨(R u49 Z2509 49),(R (R Z7280 u82 82) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3619⟩,⟨⟨(R u79 Z656 79),(R (R Z5847 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1506 26),Z6825,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2875,(R Z7532 u88 88),Z2875,Z2875⟩,Z4006⟩,⟨⟨(R u79 Z792 79),(R Z6092 u116 116),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1911,Z7012,Z1911,Z1911⟩,⟨Z3197,Z7701,Z3197,Z3197⟩,Z4852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z6106,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z7031 u116 116),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R Z3203 u58 58),(R Z7720 u116 116),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u1 Z213 1),Z5120,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z6386 u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u98 Z2180 98),(R Z7161 u118 118),(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3399⟩,⟨⟨(R Z403 u88 88),(R (R Z5490 u48 48) u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1382,(R Z6714 u82 82),Z1382,Z1382⟩,⟨(R u49 Z2517 49),(R Z7307 u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3649⟩,⟨⟨Z669,(R (R Z5858 u48 48) u112 112),Z669,Z669⟩,⟨Z1516,Z6835,Z1516,Z1516⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7539 u88 88),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4919 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,Z6155,Z961,Z961⟩,⟨Z2001,Z7061,Z2001,Z2001⟩,⟨(R u127 Z3249 127),(R Z7828 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z5183 u48 48) u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1187,Z6499,Z1187,Z1187⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R Z7202 u82 82) u88 88),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,Z3462⟩,⟨⟨(R u65 Z450 65),Z5607,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1405 26),Z6742,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2598 49),Z7370,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3729⟩,⟨⟨Z712,(R Z5962 u82 82),Z712,Z712⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6889,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2958 113),(R Z7575 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4658 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4984 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z979,(R Z6200 u82 82),Z979,Z979⟩,⟨(R u38 Z2046 38),(R (R Z7092 u88 88) u116 116),(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z331 79),(R (R Z5254 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1261,(R Z6592 u116 116),Z1261,Z1261⟩,⟨Z2347,(R Z7223 u82 82),Z2347,Z2347⟩,Z3536⟩,⟨⟨Z512,(R (R Z5694 u48 48) u112 112),Z512,Z512⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6765 u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2719 49),Z7453,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3813⟩,⟨⟨(R u15 Z734 15),Z6008,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1657 u88 88),(R Z6913 u82 82),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z3051 127),(R Z7615 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4753⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5042 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1020 u82 82) u116 116),Z6260,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2119,Z7121,Z2119,Z2119⟩,Z3324⟩,⟨⟨Z369,Z5304,Z369,Z369⟩,⟨(R u26 Z1299 26),(R Z6647 u118 118),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7259 u82 82),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3589⟩,⟨⟨Z586,Z5751,Z586,Z586⟩,⟨Z1491,Z6809,Z1491,Z1491⟩,⟨(R u127 Z2846 127),(R Z7503 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3875⟩,⟨⟨(R u79 Z755 79),Z6066,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1800 100),(R Z6968 u116 116),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z3151 127),Z7660,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4885 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z887 u22 22),Z6117,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1928 38),(R Z7040 u82 82),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u122 Z3216 122),(R Z7773 u116 116),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u65 Z227 65),Z5135,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,Z6414,Z1129,Z1129⟩,⟨(R u44 Z2191 44),(R (R Z7174 u82 82) u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3418⟩,⟨⟨(R u1 Z408 1),(R (R Z5499 u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1392,Z6720,Z1392,Z1392⟩,⟨(R u113 Z2531 113),(R Z7313 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3675⟩,⟨⟨Z689,(R (R Z5865 u48 48) u112 112),Z689,Z689⟩,⟨Z1530,(R Z6853 u116 116),Z1530,Z1530⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R Z7544 u88 88) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4929 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z966,(R Z6160 u116 116),Z966,Z966⟩,⟨Z2016,Z7073,Z2016,Z2016⟩,⟨(R u127 Z3253 127),(R (R Z7840 u116 116) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z284,Z5191,Z284,Z284⟩,⟨Z1191,(R Z6527 u118 118),Z1191,Z1191⟩,⟨Z2300,(R (R Z7207 u82 82) u88 88),Z2300,Z2300⟩,Z3489⟩,⟨⟨(R u26 Z471 26),(R (R Z5639 u48 48) u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1409 26),(R Z6748 u82 82),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2635 113),(R Z7381 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3746⟩,⟨⟨Z718,(R Z5975 u88 88),Z718,Z718⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6894,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u122 Z3003 122),(R Z7586 u118 118),(R u122 Z3003 122),(R u122 Z3003 122)⟩,(R (R Z4718 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4990 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z983,(R Z6210 u82 82),Z983,Z983⟩,⟨(R (R Z2080 u102 102) u112 112),Z7100,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z341 79),(R (R Z5264 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1280,Z6606,Z1280,Z1280⟩,⟨(R u38 Z2356 38),(R Z7231 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3547⟩,⟨⟨(R u15 Z525 15),(R (R Z5704 u48 48) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1464,(R Z6779 u88 88),Z1464,Z1464⟩,⟨(R u113 Z2744 113),(R Z7484 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3830⟩,⟨⟨(R u79 Z742 79),(R Z6018 u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 (R u98 Z1753 98) 100),(R Z6929 u116 116),(R u100 (R u98 Z1753 98) 100),(R u100 (R u98 Z1753 98) 100)⟩,⟨(R u127 Z3062 127),(R Z7627 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4762⟩⟩,⟨⟨⟨Z173,(R (R (R Z5052 u48 48) u76 76) u112 112),Z173,Z173⟩,⟨Z1037,(R Z6283 u116 116),Z1037,Z1037⟩,⟨(R Z2134 u97 97),Z7137,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3328⟩,⟨⟨Z376,Z5310,Z376,Z376⟩,⟨(R (R u26 Z1310 26) u58 58),(R Z6662 u116 116),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2401,(R Z7265 u82 82),Z2401,Z2401⟩,Z3596⟩,⟨⟨(R u15 Z630 15),(R (R Z5832 u48 48) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1496,Z6814,Z1496,Z1496⟩,⟨(R u127 Z2852 127),(R (R Z7509 u88 88) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3880⟩,⟨⟨(R u15 Z760 15),Z6075,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 (R u98 Z1848 98) 100),(R Z6979 u116 116),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨(R u127 Z3162 127),(R Z7670 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4809 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4894 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,Z6123,Z941,Z941⟩,⟨(R u38 Z1938 38),(R Z7045 u82 82),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z3235 63),(R Z7791 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5168 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1154,Z6435,Z1154,Z1154⟩,⟨(R Z2238 u108 108),(R Z7184 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3436⟩,⟨⟨Z429,Z5506,Z429,Z429⟩,⟨(R u26 Z1396 26),Z6733,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2538 113),Z7323,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3686⟩,⟨⟨Z695,Z5883,Z695,Z695⟩,⟨(R u86 Z1540 86),(R Z6867 u118 118),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2932 49),(R (R Z7550 u88 88) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4354 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4934 u76 76),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z971,(R Z6171 u82 82),Z971,Z971⟩,⟨Z2025,(R Z7082 u88 88),Z2025,Z2025⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z295 u102 102),Z5216,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1201,Z6576,Z1201,Z1201⟩,⟨Z2329,(R (R (R Z7212 u82 82) u88 88) u116 116),Z2329,Z2329⟩,Z3498⟩,⟨⟨Z481,(R (R Z5649 u48 48) u112 112),Z481,Z481⟩,⟨Z1413,(R Z6753 u82 82),Z1413,Z1413⟩,⟨(R Z2668 u36 36),(R Z7402 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3767⟩,⟨⟨Z722,Z5994,Z722,Z722⟩,⟨Z1629,(R Z6899 u118 118),Z1629,Z1629⟩,⟨(R u122 (R (R Z3016 u90 90) u114 114) 122),(R Z7602 u116 116),(R u122 (R (R Z3016 u90 90) u114 114) 122),(R u122 (R (R Z3016 u90 90) u114 114) 122)⟩,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5009 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z987,(R (R Z6222 u82 82) u116 116),Z987,Z987⟩,⟨Z2107,(R Z7105 u118 118),Z2107,Z2107⟩,(R u127 Z3295 127)⟩,⟨⟨Z349,(R (R Z5288 u48 48) u112 112),Z349,Z349⟩,⟨(R Z1286 u90 90),(R Z6620 u116 116),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2366 38),(R Z7239 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3566⟩,⟨⟨(R u79 Z555 79),Z5737,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1469,(R Z6795 u88 88),Z1469,Z1469⟩,⟨Z2806,(R Z7492 u88 88),Z2806,Z2806⟩,Z3854⟩,⟨⟨(R u79 Z746 79),(R Z6024 u118 118),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1787 u36 36),(R Z6951 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z3093 u58 58),Z7636,(R Z3093 u58 58),(R Z3093 u58 58)⟩,Z4767⟩⟩,⟨⟨⟨(R u100 Z180 100),Z5062,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u86 Z1052 86),Z6326,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2143,(R Z7143 u118 118),Z2143,Z2143⟩,Z3353⟩,⟨⟨Z380,Z5452,Z380,Z380⟩,⟨Z1356,(R Z6668 u118 118),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7274 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3616⟩,⟨⟨(R u79 Z646 79),(R (R Z5839 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1501 26),Z6820,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2870,(R (R Z7519 u88 88) u116 116),Z2870,Z2870⟩,Z3885⟩,⟨⟨(R u15 Z766 15),Z6087,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,Z7002,Z1871,Z1871⟩,⟨(R u127 Z3166 127),(R Z7683 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4901,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z951,Z6140,Z951,Z951⟩,⟨(R u38 (R Z1945 u34 34) 38),(R (R Z7050 u82 82) u116 116),(R u38 (R Z1945 u34 34) 38),(R u38 (R Z1945 u34 34) 38)⟩,⟨(R u63 Z3242 63),(R Z7812 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z249,Z5176,Z249,Z249⟩,⟨(R Z1177 u88 88),Z6460,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2246 44),(R Z7194 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3455⟩,⟨⟨(R u65 Z441 65),Z5601,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z6737,Z1400,Z1400⟩,⟨(R u49 Z2548 49),Z7362,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3704⟩,⟨⟨Z705,Z5955,Z705,Z705⟩,⟨(R Z1549 u90 90),(R Z6884 u82 82),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z7562 u88 88) u118 118),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,(R (R Z4538 u48 48) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4962 u48 48) u76 76) u112 112),Z88,Z88⟩,⟨Z975,(R Z6182 u82 82),Z975,Z975⟩,⟨Z2030,(R Z7087 u88 88),Z2030,Z2030⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z308 15),Z5236,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1208 u22 22),Z6587,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2342,(R Z7218 u82 82),Z2342,Z2342⟩,Z3517⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5660,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1429,(R Z6758 u82 82),Z1429,Z1429⟩,⟨(R Z2672 u36 36),(R (R Z7409 u88 88) u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3797⟩,⟨⟨(R u15 Z728 15),Z6000,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1645,(R Z6908 u82 82),Z1645,Z1645⟩,⟨(R u63 Z3037 63),(R Z7609 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4748 u76 76)⟩⟩,⟨⟨⟨Z146,(R (R (R Z5032 u48 48) u76 76) u112 112),Z146,Z146⟩,⟨Z1004,Z6242,Z1004,Z1004⟩,⟨Z2112,Z7114,Z2112,Z2112⟩,Z3317⟩,⟨⟨Z359,(R (R Z5299 u48 48) u112 112),Z359,Z359⟩,⟨(R u26 Z1291 26),Z6639,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2380,(R (R Z7245 u82 82) u116 116),Z2380,Z2380⟩,Z3575⟩,⟨⟨(R u44 Z574 44),(R (R Z5747 u48 48) u112 112),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1480,(R Z6802 u88 88),Z1480,Z1480⟩,⟨(R u127 Z2834 127),(R Z7497 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3866⟩,⟨⟨(R u79 Z750 79),(R Z6034 u82 82),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1796 100),(R (R Z6956 u88 88) u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z3124,Z7652,Z3124,Z3124⟩,Z4777⟩⟩,⟨⟨⟨Z194,Z5091,Z194,Z194⟩,⟨(R u86 Z1059 86),(R Z6368 u88 88),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u122 (R u98 Z2170 98) 122),Z7152,(R u122 (R u98 Z2170 98) 122),(R u122 (R u98 Z2170 98) 122)⟩,Z3375⟩,⟨⟨Z394,Z5461,Z394,Z394⟩,⟨Z1369,(R Z6695 u118 118),Z1369,Z1369⟩,⟨(R u49 Z2511 49),(R (R Z7281 u82 82) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3620⟩,⟨⟨(R u79 Z657 79),(R (R Z5848 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1507 26),(R Z6826 u116 116),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2878,(R Z7533 u88 88),Z2878,Z2878⟩,(R (R Z4034 u48 48) u112 112)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z6095 u118 118),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1917,(R Z7013 u116 116),Z1917,Z1917⟩,⟨(R Z3198 u58 58),(R Z7702 u116 116),(R Z3198 u58 58),(R Z3198 u58 58)⟩,Z4853⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23014 ok23014)
