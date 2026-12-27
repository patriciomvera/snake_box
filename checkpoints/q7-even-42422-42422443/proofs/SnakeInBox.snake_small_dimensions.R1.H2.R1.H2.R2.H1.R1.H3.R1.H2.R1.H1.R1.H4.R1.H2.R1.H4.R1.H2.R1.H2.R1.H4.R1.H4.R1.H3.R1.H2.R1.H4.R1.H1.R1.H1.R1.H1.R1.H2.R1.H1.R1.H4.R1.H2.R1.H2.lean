import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s30989 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13423370264) (lf 57349) (lf 57349)) (node (lf 12550791307) (lf 136347495432232) (lf 12550791307) (lf 12550791307)) (node (lf 1071978770998050958) (lf 122609103372362) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577650871) (lf 8560172059089269456956) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403029131) (lf 136352865214584) (lf 10403029131) (lf 10403029131)) (node (lf 16443187381) (lf 9298276004821570879540) (lf 16443187381) (lf 16443187381)) (node (lf 121510733373595) (lf 8117414143935113560072) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 120953527566416) (lf 2105583) (lf 2105583))) (node (node (lf 14161436819) (lf 102258474024984) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026781) (lf 963883583645859918) (lf 35738222026781) (lf 35738222026781)) (node (lf 134155989721284) (lf 891789697939456012) (lf 134155989721284) (lf 134155989721284)) (lf 3457325)) (node (node (lf 8117414157133615939724) (lf 918829991964557340) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736550504384708614) (lf 1004423674323501094) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722695761) (lf 828760193877082162) (lf 62129722695761) (lf 62129722695761)) (lf 3375457))) (node (node (node (lf 1597579) (lf 981891931620196380) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594819598) (lf 981897974504865832) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309248211) (lf 134155384815704) (lf 16309248211) (lf 16309248211)) (node (lf 136905775456441) (lf 1098981670956695612) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 112710479126669) (lf 79167521751056) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651925158) (lf 1080966172667019322) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766861) (lf 909801897425715208) (lf 139103053766861) (lf 139103053766861)) (lf 8658067521)) (node (node (lf 12282159239) (lf 927840484519739416) (lf 12282159239) (lf 12282159239)) (node (lf 103916399665309) (lf 9150566962934502342742) (lf 103916399665309) (lf 103916399665309)) (node (lf 15503777959) (lf 76973062422540) (lf 15503777959) (lf 15503777959)) (lf 3277113)) (node (node (lf 1237135) (lf 927827290380304412) (lf 1237135) (lf 1237135)) (node (lf 128106595147913) (lf 1098983324385181746) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577896691) (lf 9002920932959310135346) (lf 16577896691) (lf 16577896691)) (lf 3342697))) (node (node (node (lf 1105927) (lf 1135014320159031342) (lf 1105927) (lf 1105927)) (node (lf 63225610018867) (lf 819754092523339828) (lf 63225610018867) (lf 63225610018867)) (node (lf 1761367) (lf 630578721870413832) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 909834882774548548) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222795) (lf 1116971880478474256) (lf 11745222795) (lf 11745222795)) (node (lf 35737953542169) (lf 113263388508224) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585337443753263136) (lf 7231871351402665394188) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3350935)) (node (node (lf 6107389979) (lf 117653516058648) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 1004423672310235144) (lf 1564847) (lf 1564847)) (node (lf 1117024664621465828) (lf 7231970444888118886438) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3293509)) (node (node (lf 532513) (lf 1135019266753396764) (lf 532513) (lf 532513)) (node (lf 129207314784459) (lf 1004410481660166204) (lf 129207314784459) (lf 129207314784459)) (node (lf 13724936103172250566708) (lf 8560136028093227171896) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3342709))) (node (node (node (lf 22541666230281) (lf 1135014320695902262) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825639475) (lf 1080973873812209716) (lf 3825639475) (lf 3825639475)) (node (lf 1108007568553951382) (lf 6936804508817045258248) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672121417788) (lf 108858899562566) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88520417976457) (lf 981896878617214992) (lf 88520417976457) (lf 88520417976457)) (node (lf 16644513972) (lf 136353133691000) (lf 16644513972) (lf 16644513972)) (node (lf 1990851) (lf 8117396131735627300876) (lf 1990851) (lf 1990851)) (lf 3490077)) (node (node (lf 10478164998020038606860) (lf 138552156323864) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 178127595151426) (lf 1004418175020449804) (lf 178127595151426) (lf 178127595151426)) (node (lf 7584211051) (lf 909818390100131878) (lf 7584211051) (lf 7584211051)) (lf 3244369)) (node (node (lf 127005875364007) (lf 100059853537320) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960038027404) (lf 107764958199876) (lf 120960038027404) (lf 120960038027404)) (node (lf 16443547829) (lf 101160975990840) (lf 16443547829) (lf 16443547829)) (lf 3441023)))) (node (node (node (node (lf 90119) (lf 117660831105048) (lf 90119) (lf 90119)) (node (lf 12483674250) (lf 117661166649384) (lf 12483674250) (lf 12483674250)) (node (lf 5436465169) (lf 122610311200848) (lf 5436465169) (lf 5436465169)) (node (lf 70926621122649) (lf 8117459208518689669180) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 13624270987) (lf 138552156905596) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 1116992771199598646) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 7305793433487435923464) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 134148204101712) (lf 2056431) (lf 2056431))) (node (node (lf 12147990661) (lf 113254932480024) (lf 12147990661) (lf 12147990661)) (node (lf 8389107771) (lf 1135020369486250062) (lf 8389107771) (lf 8389107771)) (node (lf 7047274535) (lf 909804096448970764) (lf 7047274535) (lf 7047274535)) (lf 3162419)) (node (node (lf 221207) (lf 9150395794262824747036) (lf 221207) (lf 221207)) (node (lf 127008023060679) (lf 1099000915765919782) (lf 127008023060679) (lf 127008023060679)) (node (lf 13577312605488510992464) (lf 7231970451485188653106) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3490145))) (node (node (node (lf 872488965) (lf 107214597963816) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 1080981565829988392) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 127558314983528) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956185273) (lf 1044938474623008828) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 918813498284261508) (lf 112159849906192) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1515577) (lf 1135017069743407162) (lf 1515577) (lf 1515577)) (node (lf 14832738461) (lf 990866690986868744) (lf 14832738461) (lf 14832738461)) (lf 1056881)) (node (node (lf 48930482233353) (lf 1116991671687872536) (lf 48930482233353) (lf 48930482233353)) (node (lf 103916332548252) (lf 122607492390962) (lf 103916332548252) (lf 103916332548252)) (node (lf 66527500754985) (lf 6936777503711955402790) (lf 66527500754985) (lf 66527500754985)) (lf 3350935)) (node (node (lf 1826959) (lf 112163609083932) (lf 1826959) (lf 1826959)) (node (lf 1044945627757707400) (lf 891817741928415288) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577880275) (lf 1098976173398556722) (lf 16577880275) (lf 16577880275)) (lf 3260781))) (node (node (node (lf 9597689991) (lf 112163273736244) (lf 9597689991) (lf 9597689991)) (node (lf 11289920815357227327506) (lf 109963242897460) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 65426915254343) (lf 7305658325498614562824) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315707) (lf 107759387934788) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892968591) (lf 9150395787665754980368) (lf 13892968591) (lf 13892968591)) (node (lf 66524279119897) (lf 136353133035584) (lf 66524279119897) (lf 66524279119897)) (node (lf 942183) (lf 747674509863337996) (lf 942183) (lf 942183)) (lf 3293449)) (node (node (lf 14698127515) (lf 13691846680) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705601568) (lf 1099000913752653832) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117024664621449416) (lf 8117414160427787976742) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3227975)) (node (node (lf 335877) (lf 109962840096808) (lf 335877) (lf 335877)) (node (lf 129207314768011) (lf 122608163684412) (lf 129207314768011) (lf 129207314768011)) (node (lf 16980549875) (lf 882806687403638840) (lf 16980549875) (lf 16980549875)) (lf 3449251))) (node (node (node (lf 9740061028098951421956) (lf 1135014320964337722) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 4094107701) (lf 963882482523619380) (lf 4094107701) (lf 4094107701)) (node (lf 5973401625) (lf 828737103596027912) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606975676) (lf 1098987168515063878) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 720655664502898824) (lf 9150666003643397701648) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12685107379) (lf 1080977173689270350) (lf 12685107379) (lf 12685107379)) (node (lf 7852597349) (lf 7305757406889440149516) (lf 7852597349) (lf 7852597349)) (lf 3490079)) (node (node (lf 14832345243) (lf 1135024762163740696) (lf 14832345243) (lf 14832345243)) (node (lf 1459221259480481796) (lf 1044957718492545036) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449731119) (lf 1044926379995037734) (lf 7449731119) (lf 7449731119)) (lf 3277139)) (node (node (lf 126456052375686) (lf 1116992771199516712) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535523139655) (lf 122608834707526) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147495) (lf 1098979471933440056) (lf 8121147495) (lf 8121147495)) (lf 107212047908880)))) (node (node (node (node (lf 1106053) (lf 138551552344088) (lf 1106053) (lf 1106053)) (node (lf 128655344124042) (lf 138551887888424) (lf 128655344124042) (lf 128655344124042)) (node (lf 1728595) (lf 1004423677276291154) (lf 1728595) (lf 1728595)) (node (lf 66527500640313) (lf 8117477222917199183932) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1155085) (lf 981902379597906006) (lf 1155085) (lf 1155085)) (node (lf 101717107957911) (lf 963880283634581558) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369947) (lf 8117450172732132589576) (lf 8389369947) (lf 8389369947)) (node (lf 2023615) (lf 127550597431384) (lf 2023615) (lf 2023615))) (node (node (lf 98966516678788) (lf 136347495235608) (lf 98966516678788) (lf 98966516678788)) (node (lf 68723839311925) (lf 1135024767532761174) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040927463) (lf 76971720179724) (lf 16040927463) (lf 16040927463)) (lf 3375413)) (node (node (lf 1319063) (lf 837755296893321244) (lf 1319063) (lf 1319063)) (node (lf 127007486173319) (lf 1004410480989077554) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194345) (lf 8560136024794692288562) (lf 16175194345) (lf 16175194345)) (lf 3195235))) (node (node (node (lf 4630618117) (lf 119859854393384) (lf 4630618117) (lf 4630618117)) (node (lf 1966254) (lf 1117012562409111592) (lf 1966254) (lf 1966254)) (node (lf 16443400389) (lf 6789032397843495747592) (lf 16443400389) (lf 16443400389)) (node (lf 1121531563521933496) (lf 990895279363031100) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1171471) (lf 918820095554453520) (lf 1171471) (lf 1171471)) (node (lf 66524279136309) (lf 9298140900131284402234) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827035) (lf 945830694444744712) (lf 1827035) (lf 1827035)) (lf 17249050865)) (node (node (lf 10330573015638421454856) (lf 112162400288792) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1135011022429913244) (lf 860288693024784392) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 13282196222757368004648) (lf 7231952430489609371686) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3473729)) (node (node (lf 2214830097) (lf 1080973872201596956) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 1004418177973239864) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 9003001997752602951730) (lf 16309182643) (lf 16309182643)) (lf 3457393))) (node (node (node (lf 11208351879) (lf 1080971125033140276) (lf 11208351879) (lf 11208351879)) (node (lf 133603213615283) (lf 981883680853590068) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104419557713788950) (lf 8117315064743311228936) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9298289549712696230074) (lf 1044942872669519940) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 44531361882121) (lf 112163608985616) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279021593) (lf 1135024762163740736) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925349) (lf 801717704855011340) (lf 1925349) (lf 1925349)) (lf 3375377)) (node (node (lf 14698111115) (lf 131954818023448) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 860288693293219852) (lf 581699) (lf 581699)) (node (lf 1958123) (lf 7453367402570055188518) (lf 1958123) (lf 1958123)) (lf 3162443)) (node (node (lf 1315106070263562244) (lf 109963242799144) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 8634058124478159274122) (lf 1099000917242314812) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980582645) (lf 882806689282687032) (lf 16980582645) (lf 16980582645)) (lf 3219847))) (node (node (node (lf 900799099506311300) (lf 117660831105088) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103916265447603) (lf 1135019268364009524) (lf 103916265447603) (lf 103916265447603)) (node (lf 1794139) (lf 828737105475076104) (lf 1794139) (lf 1794139)) (node (lf 1153060609204125884) (lf 111057922883658) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1237139) (lf 109961631989784) (lf 1237139) (lf 1237139)) (node (lf 16845873339) (lf 1080981571735781462) (lf 16845873339) (lf 16845873339)) (node (lf 7315693637) (lf 8117414146134136815628) (lf 7315693637) (lf 7315693637)) (lf 3309861)) (node (node (lf 12684894365) (lf 1135043453861691416) (lf 12684894365) (lf 12684894365)) (node (lf 13490495621) (lf 1004403883113906214) (lf 13490495621) (lf 13490495621)) (node (lf 16175194287) (lf 945847188461338662) (lf 16175194287) (lf 16175194287)) (lf 3424599)) (node (node (lf 7046766631) (lf 1080966172666970152) (lf 7046766631) (lf 7046766631)) (node (lf 44535523106831) (lf 1044957722384859206) (lf 44535523106831) (lf 44535523106831)) (node (lf 16712130803) (lf 1044936275599753272) (lf 16712130803) (lf 16712130803)) (lf 107212852920344)))) (node (node (node (node (lf 1138823) (lf 878304192388087836) (lf 1138823) (lf 1138823)) (node (lf 7315365901) (lf 131955086458920) (lf 7315365901) (lf 7315365901)) (node (lf 12470512453668770955282) (lf 122610311200856) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445145505848) (lf 103359999246396) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 112709673787531) (lf 1117012567442522202) (lf 112709673787531) (lf 112709673787531)) (node (lf 135802102669463) (lf 9150548930943806783542) (lf 135802102669463) (lf 135802102669463)) (node (lf 1567320846287716380) (lf 891787498916200456) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 2105473)) (node (node (lf 5838675991) (lf 819754091852234776) (lf 5838675991) (lf 5838675991)) (node (lf 4094074909) (lf 1117024662674407536) (lf 4094074909) (lf 4094074909)) (node (lf 16040911047) (lf 1098955282677628940) (lf 16040911047) (lf 16040911047)) (lf 3408183)) (node (node (lf 1269911) (lf 9150422815860589019164) (lf 1269911) (lf 1269911)) (node (lf 8486466154191170060422) (lf 122607492595762) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986913395) (lf 9002893911361545863218) (lf 7986913395) (lf 7986913395)) (lf 3178857))) (node (node (node (lf 13221568645) (lf 107214061174830) (lf 13221568645) (lf 13221568645)) (node (lf 1966224) (lf 1135043453861691432) (lf 1966224) (lf 1966224)) (node (lf 1810629) (lf 7453115184498247565320) (lf 1810629) (lf 1810629)) (node (lf 8389615707) (lf 1098981670956924988) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956875) (lf 927820693310341136) (lf 9731956875) (lf 9731956875)) (node (lf 31339772715033) (lf 119860189937728) (lf 31339772715033) (lf 31339772715033)) (node (lf 8657805393) (lf 990866692060708872) (lf 8657805393) (lf 8657805393)) (lf 3219847)) (node (node (lf 10330573028833030774792) (lf 1116994970222805016) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 516151) (lf 1004411577682149384) (lf 516151) (lf 516151)) (node (lf 136905372803301) (lf 8117396146029278461990) (lf 136905372803301) (lf 136905372803301)) (lf 3178821)) (node (node (lf 4362346521) (lf 963882480913006620) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519691862294538) (lf 1044957721445335096) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727597867061) (lf 7453331383668640809016) (lf 68727597867061) (lf 68727597867061)) (lf 3178869))) (node (node (node (lf 13356032135) (lf 109964250497078) (lf 13356032135) (lf 13356032135)) (node (lf 1089971177462849682) (lf 112163609280564) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 135804116164759) (lf 6936777487219280986120) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329235005) (lf 9003002007648207601732) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10035389081661512712200) (lf 1080973871396290576) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 136351858475188) (lf 113263389507662) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990887) (lf 7305739392490930634764) (lf 1990887) (lf 1990887)) (lf 3424537)) (node (node (lf 10478020867438799962124) (lf 117661435084824) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1630403) (lf 1004410478438940684) (lf 1630403) (lf 1630403)) (node (lf 8389501035) (lf 882796793678037030) (lf 8389501035) (lf 8389501035)) (lf 3457359)) (node (node (lf 10846928735012546469894) (lf 981883680853491752) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 121509793800333) (lf 1004418178778546244) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712114357) (lf 891813888537444408) (lf 16712114357) (lf 16712114357)) (lf 3539325))) (node (node (node (lf 109960827576452) (lf 138551552344128) (lf 109960827576452) (lf 109960827576452)) (node (lf 134702859460787) (lf 9150548929844295155764) (lf 134702859460787) (lf 134702859460787)) (node (lf 12765696388745191374874) (lf 7453331357280361742344) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1007727) (lf 120952453791824) (lf 1007727) (lf 1007727))) (node (node (lf 12013723795) (lf 1116978477548142616) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 1117012567778066522) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 827461) (lf 882782498147827724) (lf 827461) (lf 827461)) (lf 3309863)) (node (node (lf 12684861581) (lf 927827290380107804) (lf 12684861581) (lf 12684861581)) (node (lf 8412634141899923931268) (lf 1004413778718703654) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911023) (lf 990883184735125542) (lf 16040911023) (lf 16040911023)) (lf 3391835)) (node (node (lf 7046897705) (lf 113254932676648) (lf 7046897705) (lf 7046897705)) (node (lf 12322920481182758551566) (lf 1004418179181199434) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577880279) (lf 1044936275868319800) (lf 16577880279) (lf 16577880279)) (lf 107214463729688))))) (node (node (node (node (node (lf 90117) (lf 13690757144) (lf 90117) (lf 90117)) (node (lf 15772115119) (lf 138546787123240) (lf 15772115119) (lf 15772115119)) (node (lf 1071978770998018190) (lf 1099000918181838922) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9150697582724241866934) (lf 882808888305942588) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1155211) (lf 113263389466702) (lf 1155211) (lf 1155211)) (node (lf 16443220149) (lf 918836590779252790) (lf 16443220149) (lf 16443220149)) (node (lf 138003407855819) (lf 8560136001704948105224) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 1098999263142838352) (lf 2105567) (lf 2105567))) (node (node (lf 12147990675) (lf 4295295000) (lf 12147990675) (lf 12147990675)) (node (lf 68723839311931) (lf 981897982155374670) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 8560181039900245147660) (lf 1892455) (lf 1892455)) (lf 3359023)) (node (node (lf 270363) (lf 810733699129049116) (lf 270363) (lf 270363)) (node (lf 118211393167559) (lf 1044957720237375526) (lf 118211393167559) (lf 118211393167559)) (node (lf 70926084153425) (lf 8117396152626348228658) (lf 70926084153425) (lf 70926084153425)) (lf 3408225))) (node (node (node (lf 1597587) (lf 1116999920441557020) (lf 1597587) (lf 1597587)) (node (lf 1433767) (lf 1080977167783411752) (lf 1433767) (lf 1433767)) (node (lf 14698569875) (lf 1044957723861254236) (lf 14698569875) (lf 14698569875)) (node (lf 141303956283625) (lf 945859281747066940) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 112710479093893) (lf 810727101253746704) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925142) (lf 1116994970222854202) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733389981) (lf 8560199052099731406856) (lf 121510733389981) (lf 121510733389981)) (lf 8658034801)) (node (node (lf 14429642887) (lf 963869282075574296) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021045) (lf 9150666042126304673878) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076870068535266164902) (lf 1044912086612508684) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359035)) (node (node (lf 1564823) (lf 1080949679992602652) (lf 1564823) (lf 1564823)) (node (lf 128106595131529) (lf 1099000916571226162) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846332147) (lf 945853783786258482) (lf 16846332147) (lf 16846332147)) (lf 3178861))) (node (node (node (lf 2617319431) (lf 878301994975412276) (lf 2617319431) (lf 2617319431)) (node (lf 63225878454323) (lf 7896026217641687826484) (lf 63225878454323) (lf 63225878454323)) (node (lf 48934106587207) (lf 6789149491433807593480) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599003) (lf 909834884116725828) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706443) (lf 1134986279256391696) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023605) (lf 117661435084864) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585337443484827680) (lf 7305658327697637818380) (lf 1585337443484827680) (lf 1585337443484827680)) (lf 3178761)) (node (node (lf 10537361555) (lf 131948912050200) (lf 10537361555) (lf 10537361555)) (node (lf 11806208975238779568160) (lf 1044957718224109576) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1080992019110461640) (lf 846767994779959334) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342661)) (node (node (lf 10805813393) (lf 9298122869240100470812) (lf 10805813393) (lf 10805813393)) (node (lf 120410282221707) (lf 1004411581171810364) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104933028083) (lf 846777892263657528) (lf 139104933028083) (lf 139104933028083)) (lf 3252619))) (node (node (node (lf 9739988966106397196292) (lf 107214866481210) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 64325255864371) (lf 1117002670831239220) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553853078) (lf 7231952413996934955016) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792886373586534460) (lf 1098987168514834502) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 9731940489) (lf 1080976070419546128) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 138552156946556) (lf 1531963) (lf 1531963)) (node (lf 1089999768121016514) (lf 8560117989505461846028) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3522845)) (node (node (lf 10478164998020239958028) (lf 963883575726948376) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 178125514752004) (lf 105012756414476) (lf 178125514752004) (lf 178125514752004)) (node (lf 7584211047) (lf 8560199068592405823526) (lf 7584211047) (lf 7584211047)) (lf 3293521)) (node (node (lf 100067236438150) (lf 109963377033256) (lf 100067236438150) (lf 100067236438150)) (node (lf 990904631520952460) (lf 122608700719172) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298276040563618513076) (lf 990893079265935416) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3506559)))) (node (node (node (node (lf 155655) (lf 119859854393368) (lf 155655) (lf 155655)) (node (lf 15704998062) (lf 119860189937704) (lf 15704998062) (lf 15704998062)) (node (lf 62127843434513) (lf 127558314950736) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306077785) (lf 8560181066288524214332) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1269899) (lf 963883583041880142) (lf 1269899) (lf 1269899)) (node (lf 93696104730989123407855638) (lf 1135007169977516086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 7453367386077380771848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 1044950569250914386) (lf 2056415) (lf 2056415))) (node (node (lf 1286277) (lf 117653515862040) (lf 1286277) (lf 1286277)) (node (lf 68723570860061) (lf 981902380201885782) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449927751) (lf 8560199054298754662412) (lf 7449927751) (lf 7449927751)) (lf 3277107)) (node (node (lf 221199) (lf 9297969746852769595420) (lf 221199) (lf 221199)) (node (lf 118210990497927) (lf 860288695843356722) (lf 118210990497927) (lf 118210990497927)) (node (lf 13577380161132323242064) (lf 846774591849726002) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3514795))) (node (node (node (lf 73733) (lf 13086752808) (lf 73733) (lf 73733)) (node (lf 16040452239) (lf 1117010363385823272) (lf 16040452239) (lf 16040452239)) (node (lf 14832787653) (lf 1099005867393450088) (lf 14832787653) (lf 14832787653)) (node (lf 1153058410315284712) (lf 103361341489212) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 918820095555379338) (lf 1116971880478343184) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 35737953558581) (lf 1135019268766662714) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353181) (lf 1044909887320621064) (lf 16980353181) (lf 16980353181)) (lf 8657969217)) (node (node (lf 48932092911641) (lf 1135006070465789976) (lf 48932092911641) (lf 48932092911641)) (node (lf 138551150198964) (lf 127558314950719) (lf 138551150198964) (lf 138551150198964)) (node (lf 66528037642281) (lf 801732000385220646) (lf 66528037642281) (lf 66528037642281)) (lf 3375425)) (node (node (lf 8191210140627507527822) (lf 927851484870721564) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1044945627757707400) (lf 1004411580903374904) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577880243) (lf 9002956961756329164850) (lf 16577880243) (lf 16577880243)) (lf 3309933))) (node (node (node (lf 10134560903) (lf 963869282075697204) (lf 10134560903) (lf 10134560903)) (node (lf 102816619602099) (lf 112162266153012) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426915254295) (lf 7453232278088559411208) (lf 65426915254295) (lf 65426915254295)) (node (lf 16846250203) (lf 1098986069003206724) (lf 16846250203) (lf 16846250203))) (node (node (lf 7600842263877932630150) (lf 109960826978320) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953443865) (lf 138552156323904) (lf 35737953443865) (lf 35737953443865)) (node (lf 942187) (lf 8560036924712169029644) (lf 942187) (lf 942187)) (lf 3326217)) (node (node (lf 12550627475) (lf 113263120072728) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705568800) (lf 860278797688422412) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925227) (lf 8560136018197622521894) (lf 1925227) (lf 1925227)) (lf 3260743)) (node (node (lf 827433) (lf 112161863352360) (lf 827433) (lf 827433)) (node (lf 8043708269824413548682) (lf 1004423675799896124) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104664576181) (lf 882806687940509752) (lf 139104664576181) (lf 139104664576181)) (lf 3506553))) (node (node (node (lf 110510650499207) (lf 13423370304) (lf 110510650499207) (lf 110510650499207)) (node (lf 7852204085) (lf 981896881033134132) (lf 7852204085) (lf 7852204085)) (node (lf 66526426882073) (lf 828737104132898824) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445872513900345000124) (lf 111056580640842) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1204243) (lf 9298275985030361579536) (lf 1204243) (lf 1204243)) (node (lf 103916399648923) (lf 1117005970708299854) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258181) (lf 7453331359479384997900) (lf 7047258181) (lf 7047258181)) (lf 3178789)) (node (node (lf 103914386186381) (lf 1117012562409111576) (lf 103914386186381) (lf 103914386186381)) (node (lf 13758963909) (lf 122604942622732) (lf 13758963909) (lf 13758963909)) (node (lf 16175194347) (lf 91266713518118) (lf 16175194347) (lf 16175194347)) (lf 3293523)) (node (node (lf 1035927981531652230) (lf 1135007169977434152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 61028331806795) (lf 1004418178912763974) (lf 61028331806795) (lf 61028331806795)) (node (lf 8121147479) (lf 945857082723811384) (lf 8121147479) (lf 8121147479)) (lf 109964250185744)))) (node (node (node (node (lf 1138821) (lf 107212853018652) (lf 1138821) (lf 1138821)) (node (lf 499725) (lf 113263388508200) (lf 499725) (lf 499725)) (node (lf 63228026216531) (lf 1044957723190165586) (lf 63228026216531) (lf 63228026216531)) (node (lf 113643749955258445950943288) (lf 8560199080687033729084) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1946296333) (lf 1080981571400237142) (lf 1946296333) (lf 1946296333)) (node (lf 135802102669491) (lf 1080973873946427446) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869853) (lf 8560172030501967134728) (lf 6241869853) (lf 6241869853)) (node (lf 1958111) (lf 134148204101720) (lf 1958111) (lf 1958111))) (node (node (lf 1237015) (lf 138546786926616) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 1080983771027472474) (lf 4362575901) (lf 4362575901)) (node (lf 16577798375) (lf 990868890010124300) (lf 16577798375) (lf 16577798375)) (lf 3391797)) (node (node (lf 1319055) (lf 900822190524940316) (lf 1319055) (lf 1319055)) (node (lf 8486466157489772093634) (lf 1004411580500721714) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 17248952553) (lf 9002857882564526833714) (lf 17248952553) (lf 17248952553)) (lf 3228003))) (node (node (node (lf 565253) (lf 131954482479144) (lf 565253) (lf 565253)) (node (lf 16107552912) (lf 1135026961187029032) (lf 16107552912) (lf 16107552912)) (node (lf 1728709) (lf 6936606350433440595976) (lf 1728709) (lf 1728709)) (node (lf 1153058410315186360) (lf 9003002003250161090620) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3154255887) (lf 79169132494864) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558569) (lf 13691846720) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827031) (lf 945830695786921992) (lf 1827031) (lf 1827031)) (lf 17249018097)) (node (node (lf 10330573028833030774806) (lf 1116992771199516696) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 138551150149788) (lf 1004403881100640264) (lf 138551150149788) (lf 138551150149788)) (node (lf 136905372803303) (lf 7305739406784581795878) (lf 136905372803303) (lf 136905372803303)) (lf 3506497)) (node (node (lf 4362346525) (lf 1117002669220626460) (lf 4362346525) (lf 4362346525)) (node (lf 58829979639883) (lf 105015709204536) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224480056519836713138) (lf 9003056040948131495986) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3482023))) (node (node (node (lf 13355835527) (lf 1116999922052169780) (lf 13355835527) (lf 13355835527)) (node (lf 133603213631667) (lf 1080962874132135988) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104419557713690646) (lf 8560036922513145774088) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2072701) (lf 107759388000324) (lf 2072701) (lf 2072701))) (node (node (lf 10035172900632860393480) (lf 927851484065415184) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 94300641405253634983526424) (lf 1117024657037197376) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1990885) (lf 9002812825677532119052) (lf 1990885) (lf 1990885)) (lf 3457297)) (node (node (lf 14698373275) (lf 136352864600088) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 1004403881369075724) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 882796791798988838) (lf 16846250187) (lf 16846250187)) (lf 3195211)) (node (node (lf 1368103) (lf 112162266054696) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 1004411581708681284) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104933028021) (lf 891813886658396216) (lf 139104933028021) (lf 139104933028021)) (lf 3375485))) (node (node (node (lf 900799099506311300) (lf 119859854393408) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12416622771) (lf 7896134304032744914996) (lf 12416622771) (lf 12416622771)) (node (lf 51133398278219) (lf 9002839845076273135624) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 1044946171472969802) (lf 1056887) (lf 1056887))) (node (node (lf 1269907) (lf 112160655245336) (lf 1269907) (lf 1269907)) (node (lf 12550824091) (lf 1117010368754810966) (lf 12550824091) (lf 12550824091)) (node (lf 893029) (lf 8560136003903971360780) (lf 893029) (lf 893029)) (lf 3326245)) (node (node (lf 14832378013) (lf 85766202261532) (lf 14832378013) (lf 14832378013)) (node (lf 15369609413) (lf 1004406082137194534) (lf 15369609413) (lf 15369609413)) (node (lf 16040943823) (lf 1044926379995103270) (lf 16040943823) (lf 16040943823)) (lf 3539287)) (node (node (lf 57728185999399) (lf 1116994970222805032) (lf 57728185999399) (lf 57728185999399)) (node (lf 43435743043599) (lf 122608834936902) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130791) (lf 101162318233656) (lf 16712130791) (lf 16712130791)) (lf 13086556184)))) (node (node (node (node (lf 1204359) (lf 107212853215260) (lf 1204359) (lf 1204359)) (node (lf 164933992415244) (lf 136353133035560) (lf 164933992415244) (lf 164933992415244)) (node (lf 14698602707) (lf 127558314950744) (lf 14698602707) (lf 14698602707)) (node (lf 113643749955257345633878072) (lf 990895278289190972) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 112710479093899) (lf 1135026965952036954) (lf 112710479093899) (lf 112710479093899)) (node (lf 100617327796375) (lf 109963645550650) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853197) (lf 8560181037701221892104) (lf 14832853197) (lf 14832853197)) (lf 8658067577)) (node (node (lf 5838921751) (lf 98960341893144) (lf 5838921751) (lf 5838921751)) (node (lf 8389107765) (lf 1135039061183922288) (lf 8389107765) (lf 8389107765)) (node (lf 16040911015) (lf 945832893468000268) (lf 16040911015) (lf 16040911015)) (lf 3424567)) (node (node (lf 1269903) (lf 9297996768450533867548) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 1004423675128807474) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679251) (lf 891810588123512882) (lf 7852679251) (lf 7852679251)) (lf 3211625))) (node (node (node (lf 1155205) (lf 109964250431534) (lf 1155205) (lf 1155205)) (node (lf 1466419) (lf 918833291707449390) (lf 1466419) (lf 1466419)) (node (lf 2007261) (lf 630578719991365640) (lf 2007261) (lf 2007261)) (node (lf 8389615675) (lf 891820483728162884) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956871) (lf 963849490866176016) (lf 9731956871) (lf 9731956871)) (node (lf 66524279136297) (lf 131954818023488) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241787937) (lf 1044909887589253128) (lf 6241787937) (lf 6241787937)) (lf 3285391)) (node (node (lf 1269787) (lf 13422297112) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 122604673957896) (lf 516143) (lf 516143)) (node (lf 132506789388489) (lf 8560118003799113007142) (lf 132506789388489) (lf 132506789388489)) (lf 3195205)) (node (node (lf 270361) (lf 981896879422521372) (lf 270361) (lf 270361)) (node (lf 120410416455883) (lf 105015709368376) (lf 120410416455883) (lf 120410416455883)) (node (lf 13724936103172250681444) (lf 846777890384609336) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3195253))) (node (node (node (lf 7305658333200028598407) (lf 927848737836482614) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089973376486105234) (lf 927851486481334324) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 135804116066455) (lf 801715505831755784) (lf 135804116066455) (lf 135804116066455)) (node (lf 68726792364093) (lf 1044942872938086468) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 79724190736521) (lf 1135017066924834832) (lf 79724190736521) (lf 79724190736521)) (node (lf 136351858475188) (lf 117661436018774) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892547) (lf 7453313345080875483148) (lf 1892547) (lf 1892547)) (lf 3490073)) (node (node (lf 10478164982626875817996) (lf 119860458373144) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1663171) (lf 1004411577950584844) (lf 1663171) (lf 1663171)) (node (lf 8389533805) (lf 891803991053746214) (lf 8389533805) (lf 8389533805)) (lf 3490127)) (node (node (lf 10847144907794660253702) (lf 1080962874132037672) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 120960038027460) (lf 122608700555332) (lf 120960038027460) (lf 120960038027460)) (node (lf 16980549861) (lf 909828285704781880) (lf 16980549861) (lf 16980549861)) (lf 3359103))) (node (node (node (lf 1138699) (lf 13691846851) (lf 1138699) (lf 1138699)) (node (lf 16443154611) (lf 9298122882434240004148) (lf 16443154611) (lf 16443154611)) (node (lf 12765696388745191309338) (lf 846751502105542664) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14093889000144529899582) (lf 127550328864848) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 14161207443) (lf 1134992876326060056) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 1135026966287581274) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 8560172032700990390284) (lf 16443580645) (lf 16443580645)) (lf 3326247)) (node (node (lf 14832345229) (lf 1080949679992406044) (lf 14832345229) (lf 14832345229)) (node (lf 1630279) (lf 122606687223846) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 1044926380263669798) (lf 16040714415) (lf 16040714415)) (lf 3490139)) (node (node (lf 7046766601) (lf 117653516058664) (lf 7046766601) (lf 7046766601)) (node (lf 12322920481182758518798) (lf 122609103208522) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577880247) (lf 1098979471933669432) (lf 16577880247) (lf 16577880247)) (lf 107214597963800))))) (node (node (node (node (node (lf 155653) (lf 13691805720) (lf 155653) (lf 155653)) (node (lf 15772016779) (lf 13691846696) (lf 15772016779) (lf 15772016779)) (node (lf 8781650092016033906830) (lf 122609640030288) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2039929) (lf 9002893916859104002108) (lf 2039929) (lf 2039929))) (node (node (lf 13624254603) (lf 117661435977814) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675520925874) (lf 109963377115190) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9224371956933029675210) (lf 846751503984590856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 127550597431376) (lf 2105535) (lf 2105535))) (node (node (lf 1286291) (lf 13422100504) (lf 1286291) (lf 1286291)) (node (lf 68723570860085) (lf 1080977173957705806) (lf 68723570860085) (lf 68723570860085)) (node (lf 7986815079) (lf 891789699281633292) (lf 7986815079) (lf 7986815079)) (lf 3408175)) (node (node (lf 270359) (lf 900818891990007836) (lf 270359) (lf 270359)) (node (lf 127007486189767) (lf 105014501408806) (lf 127007486189767) (lf 127007486189767)) (node (lf 111225898279995991999184976) (lf 828760195219259442) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3440993))) (node (node (node (lf 873778601320824964) (lf 1135014318951071772) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1433743) (lf 1117005965339246632) (lf 1433743) (lf 1433743)) (node (lf 133605361377491) (lf 122610311331932) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956283577) (lf 8560235109484052758588) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 702640716170477700) (lf 79169132363792) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9076653869361651826838) (lf 1135009369000771642) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766813) (lf 909801898767892488) (lf 139103053766813) (lf 139103053766813)) (lf 1056889)) (node (node (lf 14429905047) (lf 981883680853491736) (lf 14429905047) (lf 14429905047)) (node (lf 139100906021021) (lf 9298276023513268551766) (lf 139100906021021) (lf 139100906021021)) (node (lf 1908841) (lf 1098955282677858316) (lf 1908841) (lf 1908841)) (lf 3391803)) (node (node (lf 1826967) (lf 1116978477548437532) (lf 1826967) (lf 1826967)) (node (lf 127556839325892) (lf 1004406083345154104) (lf 127556839325892) (lf 127556839325892)) (node (lf 16443662547) (lf 97862441107506) (lf 16443662547) (lf 16443662547)) (lf 3195245))) (node (node (node (lf 4764803079) (lf 107214463828020) (lf 4764803079) (lf 4764803079)) (node (lf 11289920813158069854226) (lf 9150404814656219037748) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 65426915254355) (lf 6936723444023752441864) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980598971) (lf 107758045757508) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745222791) (lf 900818891184701456) (lf 11745222791) (lf 11745222791)) (node (lf 31339638497305) (lf 119860458373184) (lf 31339638497305) (lf 31339638497305)) (node (lf 843877) (lf 7453232280287582666764) (lf 843877) (lf 843877)) (lf 3211529)) (node (node (lf 10537361547) (lf 136347495432216) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601592) (lf 105012488142856) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1117020816129425608) (lf 7748479278952925855782) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162439)) (node (node (lf 10805805200) (lf 9150666010240467468316) (lf 10805805200) (lf 10805805200)) (node (lf 129207314800843) (lf 122608163618876) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712114419) (lf 9002857885863061717048) (lf 16712114419) (lf 16712114419)) (lf 3375481))) (node (node (node (lf 9740061023700435124228) (lf 1080971125435793466) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4094074931) (lf 1135017069340753972) (lf 4094074931) (lf 4094074931)) (node (lf 9076798001593970114710) (lf 7305739390291907379208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245757) (lf 108858899628102) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10805715085) (lf 1117004867438575632) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550665754) (lf 963883583377424462) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 828739304498331660) (lf 1876069) (lf 1876069)) (lf 3359007)) (node (node (lf 10537361549) (lf 1117005965339246616) (lf 10537361549) (lf 10537361549)) (node (lf 1459221259480481796) (lf 122604942458892) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211023) (lf 909818391442309158) (lf 7584211023) (lf 7584211023)) (lf 3342673)) (node (node (lf 126456052433063) (lf 112162400288808) (lf 126456052433063) (lf 126456052433063)) (node (lf 120960037978252) (lf 1099000917779185732) (lf 120960037978252) (lf 120960037978252)) (node (lf 2023543) (lf 1044936275599687736) (lf 2023543) (lf 2023543)) (lf 107212047581200)))) (node (node (node (node (lf 155659) (lf 131954482479128) (lf 155659) (lf 155659)) (node (lf 15704899722) (lf 131954818023464) (lf 15704899722) (lf 15704899722)) (node (lf 7583965201) (lf 12818677840) (lf 7583965201) (lf 7583965201)) (node (lf 66528306077753) (lf 891816087560699964) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624369291) (lf 1117005970372755534) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 112163609296950) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 882780299124572168) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 1098993765584666706) (lf 2023663) (lf 2023663))) (node (node (lf 1482909) (lf 119852807553048) (lf 1482909) (lf 1482909)) (node (lf 4362575925) (lf 1080981572004216918) (lf 4362575925) (lf 4362575925)) (node (lf 7986798663) (lf 909804097791148044) (lf 7986798663) (lf 7986798663)) (lf 3309875)) (node (node (lf 10551816850932691550222) (lf 918834390011133980) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 127008023109831) (lf 1004403883919212594) (lf 127008023109831) (lf 127008023109831)) (node (lf 13577380161132323209296) (lf 7748479285549995622450) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3539297))) (node (node (node (lf 4630585349) (lf 13423370280) (lf 4630585349) (lf 4630585349)) (node (lf 16174669969) (lf 1135024762163740712) (lf 16174669969) (lf 16174669969)) (node (lf 16443482323) (lf 134155384815724) (lf 16443482323) (lf 16443482323)) (node (lf 9445854497302812360888) (lf 1098981670956761148) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 918820095354028164) (lf 702640709391581200) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339772813353) (lf 8855419042361449857082) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103053652125) (lf 74774039101448) (lf 139103053652125) (lf 139103053652125)) (lf 1056833)) (node (node (lf 48932092846089) (lf 100059853537304) (lf 48932092846089) (lf 48932092846089)) (node (lf 1135011022429913244) (lf 1004393985495842824) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 13282196226605860044900) (lf 9002812839971183280166) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408193)) (node (node (lf 1318945) (lf 963880281889751068) (lf 1318945) (lf 1318945)) (node (lf 127556839325832) (lf 1004413779926663224) (lf 127556839325832) (lf 127556839325832)) (node (lf 16846315731) (lf 990889780731117618) (lf 16846315731) (lf 16846315731)) (lf 3285391))) (node (node (node (lf 11208302727) (lf 963877534721294388) (lf 11208302727) (lf 11208302727)) (node (lf 100617462112403) (lf 927840484519837748) (lf 100617462112403) (lf 100617462112403)) (node (lf 47834326425623) (lf 747672310303211528) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250171) (lf 945863679793578052) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187857) (lf 112159850233872) (lf 1187857) (lf 1187857)) (node (lf 66524816023593) (lf 1117005965339246656) (lf 66524816023593) (lf 66524816023593)) (node (lf 13060808272824844976194) (lf 6936777489418304241676) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3293453)) (node (node (lf 14698111123) (lf 117661166649368) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 1004393985764278284) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 846767996659007526) (lf 7315742795) (lf 7315742795)) (lf 3293511)) (node (node (lf 434181) (lf 819754091852234792) (lf 434181) (lf 434181)) (node (lf 8634004080183119200394) (lf 1044957721713770556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662517) (lf 8117450199120411656248) (lf 16443662517) (lf 16443662517)) (lf 3539321))) (node (node (node (lf 110510650499205) (lf 13691805760) (lf 110510650499205) (lf 110510650499205)) (node (lf 7852236853) (lf 1080976072835465268) (lf 7852236853) (lf 7852236853)) (node (lf 8120901657) (lf 8117396129536604045320) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606779068) (lf 111057922818122) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5570256915) (lf 85764591550488) (lf 5570256915) (lf 5570256915)) (node (lf 138001394393267) (lf 1135020369217814606) (lf 138001394393267) (lf 138001394393267)) (node (lf 860261) (lf 846753701128798220) (lf 860261) (lf 860261)) (lf 3195173)) (node (node (lf 121506572230797) (lf 1135026961187029016) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840344261) (lf 1099000914021089292) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175194343) (lf 1098969576328790054) (lf 16175194343) (lf 16175194343)) (lf 3342675)) (node (node (lf 3825541159) (lf 102258876825640) (lf 3825541159) (lf 3825541159)) (node (lf 44535523139599) (lf 122608834773062) (lf 44535523139599) (lf 44535523139599)) (node (lf 8121147447) (lf 945857084065988664) (lf 8121147447) (lf 8121147447)) (lf 963877532305375248)))) (node (node (node (node (lf 1204357) (lf 878300893853155356) (lf 1204357) (lf 1204357)) (node (lf 892989) (lf 117661435084840) (lf 892989) (lf 892989)) (node (lf 12470512453668972421186) (lf 122609640243282) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955258445950812216) (lf 909830486070214716) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9887580933094851559428) (lf 1117010368419266646) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101717107859607) (lf 1117002670965456950) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 882780301003620360) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 1098999263142969436) (lf 1958079) (lf 1958079))) (node (node (lf 1677910035) (lf 95661806960664) (lf 1677910035) (lf 1677910035)) (node (lf 8389140541) (lf 1117012568046501978) (lf 8389140541) (lf 8389140541)) (node (lf 15638257863) (lf 1044912086343876620) (lf 15638257863) (lf 15638257863)) (lf 3424565)) (node (node (lf 1564833) (lf 7600896313666168111132) (lf 1564833) (lf 1564833)) (node (lf 7896134315035445444742) (lf 1004413779524010034) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140753663541480) (lf 882803388868755506) (lf 140753663541480) (lf 140753663541480)) (lf 3260771))) (node (node (node (lf 9463472261) (lf 136352529055784) (lf 9463472261) (lf 9463472261)) (node (lf 16107552912) (lf 1117024657037197352) (lf 16107552912) (lf 16107552912)) (node (lf 2007251) (lf 7231754255613330292744) (lf 2007251) (lf 2007251)) (node (lf 1153058410180968632) (lf 1044938474891575356) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5301739535) (lf 109960826781712) (lf 5301739535) (lf 5301739535)) (node (lf 35737953558553) (lf 113263120072768) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 1044909887320686600) (lf 1827023) (lf 1827023)) (lf 141304157634800)) (node (node (lf 10330573028832560988168) (lf 102258876825624) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 532543) (lf 1004406080123928584) (lf 532543) (lf 532543)) (node (lf 132506789404873) (lf 828753596270444582) (lf 132506789404873) (lf 132506789404873)) (lf 3522881)) (node (node (lf 270365) (lf 1135017067730141212) (lf 270365) (lf 270365)) (node (lf 12175328519692063694914) (lf 122607895248952) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2007157) (lf 1098976173398786098) (lf 2007157) (lf 2007157)) (lf 3506545))) (node (node (node (lf 11208417415) (lf 1135014320561684532) (lf 11208417415) (lf 11208417415)) (node (lf 837769598330101906) (lf 1116991671687970868) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 135804116164807) (lf 747672312182259720) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 1098986069003272260) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10035389081661512728588) (lf 963880281084444688) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 136901614297269) (lf 1135039055815114816) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876163) (lf 6936804511016068513804) (lf 1876163) (lf 1876163)) (lf 3490065)) (node (node (lf 8043618171440365453450) (lf 138551887888408) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 1004406080392364044) (lf 680003) (lf 680003)) (node (lf 2056427) (lf 882796792335859750) (lf 2056427) (lf 2056427)) (lf 3244363)) (node (node (lf 30239724216359) (lf 927840484519739432) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 1004413780731969604) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712114405) (lf 891813887195267128) (lf 16712114405) (lf 16712114405)) (lf 3391869))) (node (node (node (lf 109960357789828) (lf 131954482479168) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702591025331) (lf 9150512901047276126260) (lf 134702591025331) (lf 134702591025331)) (node (lf 67626072694811) (lf 7231970428395444469768) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056879) (lf 115454627168336) (lf 1056879) (lf 1056879))) (node (node (lf 1466515) (lf 963856087935844376) (lf 1466515) (lf 1466515)) (node (lf 16845856947) (lf 1135024767264325718) (lf 16845856947) (lf 16845856947)) (node (lf 7852564549) (lf 9002857861673805905932) (lf 7852564549) (lf 7852564549)) (lf 3162407)) (node (node (lf 103914654638221) (lf 109961632088092) (lf 103914654638221) (lf 103914654638221)) (node (lf 13758931077) (lf 1004410480183771174) (lf 13758931077) (lf 13758931077)) (node (lf 16040943791) (lf 91266713583654) (lf 16040943791) (lf 16040943791)) (lf 3277145)) (node (node (lf 57727112241161) (lf 13422297128) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028197556239) (lf 1099000917913403462) (lf 61028197556239) (lf 61028197556239)) (node (lf 16712130775) (lf 1098979471933505592) (lf 16712130775) (lf 16712130775)) (lf 107214061027352)))) (node (node (node (node (lf 1597575) (lf 927848736091652124) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 138552156323880) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 12818677848) (lf 16309215443) (lf 16309215443)) (node (lf 136905775554793) (lf 1044938474622943292) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86321394720901) (lf 1135039060579942512) (lf 86321394720901) (lf 86321394720901)) (node (lf 135801968418967) (lf 112162668806202) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980353243) (lf 891787500258377736) (lf 16980353243) (lf 16980353243)) (lf 8658067569)) (node (node (lf 12282159251) (lf 109963242799128) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810909) (lf 1135043459230433400) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781959) (lf 990868890010189836) (lf 16577781959) (lf 16577781959)) (lf 3506487)) (node (node (lf 1564827) (lf 109961632284700) (lf 1564827) (lf 1564827)) (node (lf 128106595147973) (lf 1044957721042681906) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852679219) (lf 891810590002561074) (lf 7852679219) (lf 7852679219)) (lf 3260777))) (node (node (node (lf 13221601413) (lf 1080971124630487086) (lf 13221601413) (lf 13221601413)) (node (lf 32439284441139) (lf 9150395804158429397038) (lf 32439284441139) (lf 32439284441139)) (node (lf 2007237) (lf 630578720528236552) (lf 2007237) (lf 2007237)) (node (lf 8255135803) (lf 891820484265033796) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745239183) (lf 981863889644093456) (lf 11745239183) (lf 11745239183)) (node (lf 66524279136281) (lf 136352864600128) (lf 66524279136281) (lf 66524279136281)) (node (lf 8657772625) (lf 1098953083654602760) (lf 8657772625) (lf 8657772625)) (lf 3318163)) (node (node (lf 3959660571) (lf 13690732568) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 1004418174752014344) (lf 1564859) (lf 1564859)) (node (lf 136904835899593) (lf 828753598149492774) (lf 136904835899593) (lf 136904835899593)) (lf 3227973)) (node (node (lf 4362346513) (lf 1080976071224852508) (lf 4362346513) (lf 4362346513)) (node (lf 129206509478091) (lf 122607895412792) (lf 129206509478091) (lf 129206509478091)) (node (lf 13724918087124272316468) (lf 846777890921480248) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3277173))) (node (node (node (lf 1122313) (lf 1080971125167358006) (lf 1122313) (lf 1122313)) (node (lf 1089973376620322962) (lf 963880283500363828) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1108007568553951430) (lf 801715507710803976) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658419772) (lf 1098986069003436100) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 9731956877) (lf 927853683088670736) (lf 9731956877) (lf 9731956877)) (node (lf 136351858475188) (lf 119860459274330) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990891) (lf 828739302619283468) (lf 1990891) (lf 1990891)) (lf 3375389)) (node (node (lf 10478164998020239958042) (lf 131955086458904) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1728707) (lf 1004413776973873164) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 891803991590617126) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178833)) (node (node (lf 10847144912192706764806) (lf 1116991671687872552) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 990904631520952460) (lf 1004423676336767044) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104664461493) (lf 8560199078488010473528) (lf 139104664461493) (lf 139104664461493)) (lf 3383707))) (node (node (node (lf 5033271307) (lf 113263121031246) (lf 5033271307) (lf 5033271307)) (node (lf 12685090997) (lf 9150566944242804670516) (lf 12685090997) (lf 12685090997)) (node (lf 121510733439179) (lf 7748479262460251439112) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 7248478288) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 98959536488472) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026805) (lf 1117024662405972080) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638241477) (lf 882782500026875916) (lf 15638241477) (lf 15638241477)) (lf 3424553)) (node (node (lf 14832607389) (lf 1116978477548240924) (lf 14832607389) (lf 14832607389)) (node (lf 12027664488512300269574) (lf 1004418176765280294) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8855513644349823500462) (lf 6936804531906789441586) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277149)) (node (node (lf 57728185999369) (lf 119852807749672) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998051014) (lf 1004423676739420234) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781975) (lf 882808886426894396) (lf 16577781975) (lf 16577781975)) (lf 107214866432024))))) (node (node (node (node (node (lf 548869) (lf 113262784528408) (lf 548869) (lf 548869)) (node (lf 15772115083) (lf 113263120072744) (lf 15772115083) (lf 15772115083)) (node (lf 7583965263) (lf 14965997648) (lf 7583965263) (lf 7583965263)) (node (lf 70926621122665) (lf 891816085681651772) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1171595) (lf 136353133650040) (lf 1171595) (lf 1171595)) (node (lf 1499191) (lf 112162400370742) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 9002857859474782650376) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 1099005860212703312) (lf 2056439) (lf 2056439))) (node (node (lf 1482899) (lf 13690535960) (lf 1482899) (lf 1482899)) (node (lf 4094124061) (lf 1117005970976735310) (lf 4094124061) (lf 4094124061)) (node (lf 7047274567) (lf 9002902897670079692812) (lf 7047274567) (lf 7047274567)) (lf 3440943)) (node (node (lf 270351) (lf 918833290499489820) (lf 270351) (lf 270351)) (node (lf 113812943986823) (lf 122606687453222) (lf 113812943986823) (lf 113812943986823)) (node (lf 13577380161132323242088) (lf 9002839868166017318962) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3473761))) (node (node (node (lf 1089541) (lf 107214463729704) (lf 1089541) (lf 1089541)) (node (lf 1958063) (lf 1135020364117164072) (lf 1958063) (lf 1958063)) (node (lf 120410953375891) (lf 1099000919389798492) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641238713) (lf 990895278289256508) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7526974222789667537028) (lf 109960826650640) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653868811560468630) (lf 981894682412531770) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353229) (lf 74772696924168) (lf 16980353229) (lf 16980353229)) (lf 8658034753)) (node (node (lf 963870385950048390) (lf 1080962874132037656) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139100905971869) (lf 122606687084582) (lf 139100905971869) (lf 139100905971869)) (node (lf 62129454243881) (lf 6789203551122010554406) (lf 62129454243881) (lf 62129454243881)) (lf 3506491)) (node (node (lf 1564815) (lf 1134992876326354972) (lf 1564815) (lf 1564815)) (node (lf 110514207752328) (lf 1004410481391730744) (lf 110514207752328) (lf 110514207752328)) (node (lf 16443662515) (lf 97863783284786) (lf 16443662515) (lf 16443662515)) (lf 3244397))) (node (node (node (lf 4765048839) (lf 109964250480692) (lf 4765048839) (lf 4765048839)) (node (lf 11289920815357093109778) (lf 9150422829054728552500) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 48934106587159) (lf 7231871349203642138632) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846315739) (lf 1044942872669454404) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706439) (lf 918833289694183440) (lf 13892706439) (lf 13892706439)) (node (lf 66524279119913) (lf 131955086458944) (lf 66524279119913) (lf 66524279119913)) (node (lf 876647) (lf 747674509326467084) (lf 876647) (lf 876647)) (lf 3227913)) (node (node (lf 12550643867) (lf 138546787123224) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 122604674187272) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117024664621465800) (lf 846767995316830246) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3211591)) (node (node (lf 434217) (lf 9298275991627431346204) (lf 434217) (lf 434217)) (node (lf 120410416439435) (lf 1004418178241675324) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905641320629) (lf 7305793459875714990136) (lf 136905641320629) (lf 136905641320629)) (lf 3424633))) (node (node (node (lf 9740061028098481635332) (lf 1116999922454822970) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7852171315) (lf 927853685504589876) (lf 7852171315) (lf 7852171315)) (node (lf 8120901719) (lf 7453313342881852227592) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975708) (lf 1044943972449714246) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10805715081) (lf 9150548910053085855760) (lf 10805715081) (lf 10805715081)) (node (lf 11585104751533025091610) (lf 981897981886939214) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 7315726437) (lf 9002839847275296391180) (lf 7315726437) (lf 7315726437)) (lf 3408159)) (node (node (lf 12684861595) (lf 1080981565829988376) (lf 12684861595) (lf 12684861595)) (node (lf 1459221259480481796) (lf 1004423672578670604) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584210991) (lf 91265371340838) (lf 7584210991) (lf 7584210991)) (lf 3162451)) (node (node (lf 126455515504774) (lf 1080963973643681832) (lf 126455515504774) (lf 126455515504774)) (node (lf 1695823) (lf 1004413780866187334) (lf 1695823) (lf 1695823)) (node (lf 8121147507) (lf 101162318168120) (lf 8121147507) (lf 8121147507)) (lf 107212047712272)))) (node (node (node (node (lf 9518817189505810874372) (lf 136352529055768) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 15704998026) (lf 136352864600104) (lf 15704998026) (lf 15704998026)) (node (lf 1513271052884099088) (lf 122609640079442) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 66528305946681) (lf 909830484728037436) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1663115) (lf 1135020368882270286) (lf 1663115) (lf 1663115)) (node (lf 101717107957927) (lf 927851486615552054) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 882780299661443080) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 120953527566424) (lf 2023647) (lf 2023647))) (node (node (lf 1482885) (lf 131948911853592) (lf 1482885) (lf 1482885)) (node (lf 35738221977629) (lf 1117010369023246422) (lf 35738221977629) (lf 35738221977629)) (node (lf 6912794663) (lf 945832893065330700) (lf 6912794663) (lf 6912794663)) (lf 3326259)) (node (node (lf 1319067) (lf 9150404801462079504412) (lf 1319067) (lf 1319067)) (node (lf 118211393151111) (lf 1004406082942500914) (lf 118211393151111) (lf 118211393151111)) (node (lf 13577380161132188991568) (lf 846774592386596914) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3162467))) (node (node (node (lf 106501) (lf 113262784528424) (lf 106501) (lf 106501)) (node (lf 1425552) (lf 1080983764853276712) (lf 1425552) (lf 1425552)) (node (lf 1810643) (lf 6124949611188743929864) (lf 1810643) (lf 1810643)) (node (lf 1153058410315284664) (lf 8560280145480326545468) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 918820095555379332) (lf 900805697044971536) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 31339772813337) (lf 9150566947541339553850) (lf 31339772813337) (lf 31339772813337)) (node (lf 1135028616763637916) (lf 1098953083654373384) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 17249050873)) (node (node (lf 10330428900450345598984) (lf 109963377033240) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138551150198940) (lf 1004400582565707784) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282160193960349040680) (lf 6936804525309719674918) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440961)) (node (node (lf 2214830105) (lf 981894680399265820) (lf 2214830105) (lf 2214830105)) (node (lf 127556839309448) (lf 122607895183416) (lf 127556839309448) (lf 127556839309448)) (node (lf 16846315699) (lf 1098976173398622258) (lf 16846315699) (lf 16846315699)) (lf 3375473))) (node (node (node (lf 13355786375) (lf 981891933230809140) (lf 13355786375) (lf 13355786375)) (node (lf 133602945179827) (lf 963869282075672628) (lf 133602945179827) (lf 133602945179827)) (node (lf 12617969311018801217558) (lf 747672310840082440) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16846119099) (lf 990899676335767620) (lf 16846119099) (lf 16846119099))) (node (node (lf 44531361898509) (lf 1116971880478670864) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524816023577) (lf 1117010363385823296) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 7305712370893166362636) (lf 1892581) (lf 1892581)) (lf 3326221)) (node (node (lf 12550627467) (lf 119860189937688) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 1004400582834143244) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 7305793449980110340134) (lf 16040943819) (lf 16040943819)) (lf 3342663)) (node (node (lf 827445) (lf 98960341893160) (lf 827445) (lf 827445)) (node (lf 8634058123378647646346) (lf 122608163848252) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104933028069) (lf 8560172056890246201400) (lf 139104933028069) (lf 139104933028069)) (lf 3187075))) (node (node (node (lf 79174032212100) (lf 113262784528448) (lf 79174032212100) (lf 79174032212100)) (node (lf 11363716799950966136882) (lf 1117004869854494772) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549304248486510616) (lf 8560117987306438590472) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1139548161054572732) (lf 1098989367538090058) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 5570453523) (lf 85766202163224) (lf 5570453523) (lf 5570453523)) (node (lf 12685107355) (lf 981902379933450326) (lf 12685107355) (lf 12685107355)) (node (lf 7852630117) (lf 846753701665669132) (lf 7852630117) (lf 7852630117)) (lf 3260709)) (node (node (lf 10805813389) (lf 1117024657037197336) (lf 10805813389) (lf 10805813389)) (node (lf 15369576645) (lf 1004400584578973734) (lf 15369576645) (lf 15369576645)) (node (lf 16175194319) (lf 945847187119161382) (lf 16175194319) (lf 16175194319)) (lf 3359063)) (node (node (lf 2751782921) (lf 109963645501480) (lf 2751782921) (lf 2751782921)) (node (lf 61028331806791) (lf 1004423676470984774) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986667575) (lf 990893079266000952) (lf 7986667575) (lf 7986667575)) (lf 1135014318145765392)))) (node (node (node (node (lf 1597573) (lf 878301993364799516) (lf 1597573) (lf 1597573)) (node (lf 892941) (lf 119860458373160) (lf 892941) (lf 892941)) (node (lf 12470512451469747699730) (lf 1099000918718709842) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643491687329514818043960) (lf 945859281344397372) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 86321394720907) (lf 1135024766928781398) (lf 86321394720907) (lf 86321394720907)) (node (lf 135802102669479) (lf 1117004869988712502) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369885) (lf 891787498379329544) (lf 8389369885) (lf 8389369885)) (lf 9445859000902036996286)) (node (node (lf 3691192343) (lf 112161863352344) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311901) (lf 1135026966556016730) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257831) (lf 76973062357004) (lf 15638257831) (lf 15638257831)) (lf 3359031)) (node (node (lf 1826977) (lf 8855274910680699322396) (lf 1826977) (lf 1826977)) (node (lf 8486430125394151096454) (lf 1004418177570586674) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990771) (lf 882803389405626418) (lf 1990771) (lf 1990771)) (lf 3309923))) (node (node (node (lf 1122437) (lf 138551552344104) (lf 1122437) (lf 1122437)) (node (lf 16107552912) (lf 1135039055815114792) (lf 16107552912) (lf 16107552912)) (node (lf 16443482309) (lf 7305541231908302716936) (lf 16443482309) (lf 16443482309)) (node (lf 2056315) (lf 9003056046445689634876) (lf 2056315) (lf 2056315))) (node (node (lf 5301985295) (lf 112159850037264) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023607) (lf 117661166649408) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241853521) (lf 74774039166984) (lf 6241853521) (lf 6241853521)) (lf 3187075)) (node (node (lf 84628054252200188107210760) (lf 112162668757016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516155) (lf 1004410478170505224) (lf 516155) (lf 516155)) (node (lf 136904835915977) (lf 828753596807315494) (lf 136904835915977) (lf 136904835915977)) (lf 3547567)) (node (node (lf 2214797329) (lf 927853683893977116) (lf 2214797329) (lf 2214797329)) (node (lf 12175328513094792527882) (lf 1004423675531460664) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727329415221) (lf 7305757431078695960632) (lf 68727329415221) (lf 68727329415221)) (lf 3539313))) (node (node (node (lf 13355901063) (lf 107214598045750) (lf 13355901063) (lf 13355901063)) (node (lf 1089973376620331187) (lf 1135006070465888308) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 118211661586583) (lf 6789203534629336137736) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366077) (lf 990899677409542212) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10035389081661512728584) (lf 981894679593959440) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12416630964) (lf 1135043453861691456) (lf 12416630964) (lf 12416630964)) (node (lf 1925351) (lf 7231952416195958210572) (lf 1925351) (lf 1925351)) (lf 3375385)) (node (node (lf 1286173) (lf 113263388508184) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 882810539720867852) (lf 1614019) (lf 1614019)) (node (lf 1925323) (lf 8560172046994641551398) (lf 1925323) (lf 1925323)) (lf 3359055)) (node (node (lf 56628540153895) (lf 963869282075574312) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793849485) (lf 122608700489796) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905641205941) (lf 8560181064089500958776) (lf 136905641205941) (lf 136905641205941)) (lf 3416479))) (node (node (node (lf 109960827576454) (lf 136352529055808) (lf 109960827576454) (lf 109960827576454)) (node (lf 12685058227) (lf 8855401024664405458996) (lf 12685058227) (lf 12685058227)) (node (lf 12765696388745191374922) (lf 7305757404690416893960) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1007735) (lf 1098993765584617552) (lf 1007735) (lf 1007735))) (node (node (lf 1728659) (lf 981870486713761816) (lf 1728659) (lf 1728659)) (node (lf 16845856923) (lf 1080983770759037018) (lf 16845856923) (lf 16845856923)) (node (lf 958565) (lf 7305793435686459179020) (lf 958565) (lf 958565)) (lf 3211559)) (node (node (lf 121506840682637) (lf 112160655343644) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311429) (lf 1004411579695415334) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911055) (lf 1098969576328855590) (lf 16040911055) (lf 16040911055)) (lf 3359067)) (node (node (lf 3825541129) (lf 13690732584) (lf 3825541129) (lf 3825541129)) (node (lf 12322785372643846045710) (lf 122609103142986) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16712130743) (lf 990893080339775544) (lf 16712130743) (lf 16712130743)) (lf 98960543219736)))) (node (node (node (node (lf 1204363) (lf 963877533110681628) (lf 1204363) (lf 1204363)) (node (lf 1360147564766552078) (lf 963883575726948392) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 14430134419) (lf 14966161496) (lf 14430134419) (lf 14430134419)) (node (lf 136905775554745) (lf 103361341423676) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 112709673787525) (lf 1135043458626453624) (lf 112709673787525) (lf 112709673787525)) (node (lf 7010591510958326464662) (lf 927843783054721082) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 909801896888844296) (lf 14832853149) (lf 14832853149)) (lf 1056893)) (node (node (lf 14429642899) (lf 112162266054680) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 9150548944137946316878) (lf 8389107741) (lf 8389107741)) (node (lf 16577781927) (lf 1044912086343942156) (lf 16577781927) (lf 16577781927)) (lf 3178809)) (node (node (lf 1826971) (lf 112160655540252) (lf 1826971) (lf 1826971)) (node (lf 110514274869385) (lf 122607492759602) (lf 110514274869385) (lf 110514274869385)) (node (lf 7718199347) (lf 9002902918560800620594) (lf 7718199347) (lf 7718199347)) (lf 3309929))) (node (node (node (lf 1613957) (lf 1116999921649516590) (lf 1613957) (lf 1613957)) (node (lf 30240126951443) (lf 112163609231406) (lf 30240126951443) (lf 30240126951443)) (node (lf 134155184259268) (lf 8117197971152999383048) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980599027) (lf 891820485607211076) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892722831) (lf 1080943082922639376) (lf 13892722831) (lf 13892722831)) (node (lf 35737953542185) (lf 138551887888448) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585337443753328672) (lf 6789149493632830849036) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3326211)) (node (node (lf 6107144219) (lf 113254932676632) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 122604674023432) (lf 1564855) (lf 1564855)) (node (lf 136905372803273) (lf 9002839861568947552294) (lf 136905372803273) (lf 136905372803273)) (lf 3260741)) (node (node (lf 270353) (lf 1117004868243882012) (lf 270353) (lf 270353)) (node (lf 113813212455051) (lf 1099000916973879352) (lf 113813212455051) (lf 113813212455051)) (node (lf 13724936101522781798452) (lf 8117414170323392626744) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3309941))) (node (node (node (lf 22541666164741) (lf 1116999922186387510) (lf 22541666164741) (lf 22541666164741)) (node (lf 1482805) (lf 981894682009878580) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 9002812823478508863496) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672658288700) (lf 909835983628353606) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9731956873) (lf 963882480107700240) (lf 9731956873) (lf 9731956873)) (node (lf 16644513974) (lf 131955087179888) (lf 16644513974) (lf 16644513974)) (node (lf 1925315) (lf 828739303156154380) (lf 1925315) (lf 1925315)) (lf 3391773)) (node (node (lf 85837127663781805736280076) (lf 136353133035544) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 122604942393356) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 891803992932794406) (lf 1957999) (lf 1957999)) (lf 3211601)) (node (node (lf 100617059360903) (lf 1135006070465789992) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713499443340) (lf 1044957722250641476) (lf 112713499443340) (lf 112713499443340)) (node (lf 16980549813) (lf 909828287046959160) (lf 16980549813) (lf 16980549813)) (lf 3408255))) (node (node (node (lf 9597722763) (lf 117661167542358) (lf 9597722763) (lf 9597722763)) (node (lf 134702859493557) (lf 9150666023434607001652) (lf 134702859493557) (lf 134702859493557)) (node (lf 138003542139083) (lf 846751502642413576) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 134148203937872) (lf 2105591) (lf 2105591))) (node (node (lf 14161240211) (lf 100059182333976) (lf 14161240211) (lf 14161240211)) (node (lf 4362575931) (lf 1135039060915486832) (lf 4362575931) (lf 4362575931)) (node (lf 16443547845) (lf 891789697402585100) (lf 16443547845) (lf 16443547845)) (lf 3391789)) (node (node (lf 121508719730829) (lf 1134992876326158364) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027736546106338197510) (lf 122606687289382) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974385) (lf 828760193340211250) (lf 1974385) (lf 1974385)) (lf 3318163)) (node (node (lf 10920940896786378440712) (lf 131948912050216) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 999912930287337614) (lf 1044957722653294666) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577781943) (lf 882808886963765308) (lf 16577781943) (lf 16577781943)) (lf 13086752792))))))
set_option maxRecDepth 524288 in
private def p30989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24be7be892f120a0ad44f1492f859624ba7bec93b150a0ae44fa4f7b827a05727bcc1b50f1a0574371c7370dc53d9e0e08f669eef145c2a24f758ada15ac2714f738f0a1f1e3e487c69ee33dc47b98903056e23fa7b9c2cf057a27827b8c2d105760b34496482b9ee21fcc167882a9ee30b4416687fe9edf145c2a04f6d809a3dae01b806e9eb3088c10549e98cfe1a1c333493393d224ca4cccf59134a0bfc4cc4f69906a21dc165880e9ecf1ab425f8f0f1d593d961ad855709c53d8e01d80789513136c00e81e885f30cf417c49e995120b2c15a89e89513280415c8a88926724cc48882b312893d8600b801d00dd3d7e12e820100493d7602681e89eb7147c28d86969eb30c1c1898aa29eaf191417c4f038d623c0a497c92f056624ea7aac79f0d931dfc3644f53905e201c165886e9ea30a9409080749e9f145c0f24f4d816608827a5c14703013d262ab808f041d3d1e27585309e8b15e42ba84e288df110c237436789d60d9a522cea91e8a3d1c52082cf14893d1e15a82bd14a93d16754892912320adc48d4f438d0e19f43194f419626124458d47418efe1d0279fc5930b221a5a758c5211d613cf62b3833b0166087a1a4c69f066a070418a83489e771a841a34f398d5210342604365869e13c41b24f37815e1abc34b4f3586b212d4259839a9e67188431486969e631f3c3844f2f817e03a2796c1f703de34c272ec4f709e63972795c10108510a2e19c828a9e5300b41b2806309cb139439d4f0b866a3c2a793c02d06c93c961478eb0879702141e54f23829205141e54f2189663adc012814303552376206840711b91c0e39581a78fba1c0a0cac195034e03a276dc7831d971f5c36f475788da3b6a31fc6a90aca0fec2c68ecb0ead02be320863f09c502ae0558013015d3c7e27d85d10a813c760c580d49e3704fc23d4f198ace1632200c4b50192100278bc085079d3c56323842109113c4e0e08f0b1e231304787c7330f131e2c3c44f0d86720acc785c1c106953c2601d80f100493c1e31e814105c93c1619e864d1e0715ac34b4efb89620cf432786969df300fc1bc4ef78ba219aa779c5b102020962776c2cb05722a1a773c4ed03a13b3e287804707011bd604584db09ae08440a580248d8b019435ec6ed09cb1f4436240db9be6036c10a8dbd09ca085c66f8bb3176a3b9c7678ef31a6e07bc63580351df61ade071806e81b7036c6f886f10d7a1d0427e8eec89cb036c6f884fd1b9600cc27d8df51be6139426881d11dce3bda06dcdf301b631ac7818d37008614240fd802b09a23b9c77c820d0dd6087435b86f503b53c0e6f98ecf89a23b9c7674f0187d2378231ac411087d18c631a867f0c613bd6358866686d3085c66f43618c86199a06dc0db1be505d61a7836081b73b9c0ba84d506d2372c01c802501b637ca779c4d1041d036e5d98bb5042e337c10a80db1b793bae01a80e301510da601b803302ea3bcc6fa84e509aa009407087410d7a1bc477581d104ce03d46c040e1869e0da206dc0e102f203c406d80a482eb3bd40178cdf1dfe05d46de4eff842a37ca77ec0a502ca05bc0d54efb8096012400880e105de06aa3d3c7c30f4d3bd677a804d1df234da0bac04b009200445d98bb51df503860ba80e101493bee07180a502ea05ac0d54ef99de637d427284d11be607c40e88ef7842a099c77b4ef589a2013c6ea8507009a34dc37586b70dea01040f881db043a0832779cef31dea13fc6e580331be613942688bb3176a085c10a8cdf1b7a083411182251a6e07c40e8825f007605e40794ef7841e36f41748d809dd7133c0f88eea9deb3b9c6f94ef38de21af43a084ff1ddb372c019834f1dd91aee35d87bd0b7d3bc639c83689ddf180409282a29ddb13941b447518ea21f3c39c4eeb9a6e3ba611181e69dcf085c0418cde9dcb180409284609dc706d40c684bf0dca1f743c046e7831a1de43eb86e69dc3187431186969dbf00f41bc4edd8db61e2c3e54edb8672045c2f6828d0c321f1638b87dd0f893b66321848880f3020c052407780f2004403b4ed386b63b4a76bc5171dab0a54736c05503d10fce078811087db39b41f683f31cc139b673683f11cbd3b4e2ab808f07993b360028ecc9da3020c767c223041903ce088801f01e2039405240f181e603c40d54ec388b6180a75ec5310ce33b0c37a44018af61002337c66f0cfa19c2753c0570049001e13d8ea68007001c0018ebc9d9b167412246fb896a1002360c6c10df51d363bf874c9d971f743d74ec98f9e1d423a2c6b70e893b1e000850903b53b163a28ec38f9e1e623a3c7470ea51c7e38f82d28ed31aec3b44ec1800e00043cdc50706fd1ae635c879a9d7f14c426485ba8e171aec38547478d721d1a75ec54d076d1bde3e886f69d771f3c37a4eb98f0e1b4e3d986d29d6f047c09180249d6b048408e80249d67190c0a484889d6301640f44eaf89620eec2004ead866a0d22755c27301ea0962069c09301a53aa67548eab05920ac44964eab9d522a2415789449d530b0c15582c112653a9e07a8ea58b4e0962751c19103320602750c95f08d22c3a74fc14502920f3a74ec193033606026bece9b1d3a35f2666cccd04ce33d274ec26b04c2364a74dc2691d3535f66be8e9b84da09946c34d7d9afa099c6e24e99881a234274bc2c10586203a1b1c34f06c5) (ReplayFast.packedGroup 6 0x3c44399848f09221b543ad8a6f14fa05247ff88c90656193c24583b1077629d405a83f701ae0dec531805d200b0dac1d3500395023e345378fff1192102453a9003092229f47ca80c9045d400e7ff88c9081229d45318a6f05f629540e08fbd0e5a1ef4399872906662a0434f8477080208ba23bc3b1077629f431c84770cbe10442da84a906d610fa800c14108f53ffe53783330142298c7e3c4a91f8d3ff61dd8a7c9ff70dac1ef4ebf87620eec75f8a7c9ff303440b14ff78a2e3fc27fac3bb07b53fce1c284e29fe301340f34fef84123d2404d83e09f373e6c2604f1d9e3a057a7f6c5710b293fae28b81e69fd3046409b4fe78d423ab27f2c14909153f8e29083989fc3066c0744fdf827e12547eec63908f53f660fd8cac9f1b0bec53f8a6f1f1a3f6419284ad14aa1aac0e08ead0e661cac3c481a704723f0e52a81c114fe1aac7e1823106823f742618a6303860284074885300d601b4494846914f20dac790808f07b93f762038a751fb73d242004fd994fe3e345378a550d560bec4c48fcd03663f64788849314fa123c3998789098624a4194846902a629e420d8ed89fb30bec4c48a551f9a1ccc370840714c629d42538fb7092629f432183bb0916054c1944fb7931229540d983290c8a3edc09d813f14fa3f261dd848a9f6f0bec7e4815e9f5b06d47db4f8d94de29fc17d8a810d3a0ccc52a81c11d5a1cc43d88f8d1e22123c2488a7d02922a0434e832b0ab6193c2c5848b0aca3eb27c6c2fb14aa29fc540869d03823ab439786d913ba214c206840714c6232453a80a1038612d405f8f2f00ba01ac036892905960cac118833d028e10040d583bf02263c847c681369faf0eec2004fd586f60e9a7e9c3bb1fa3054c327848a8ceb0e0c1ff458f8706100c34684628b13163c33a85889f9f06d42604fcd83663f2e3558eac9f9302447e3c36b07c93f161a084b508021a5c1de85a109c53f0e05880bd147a159c10f4fc18daa1cca252c4b308361292380c7010e613efe7dd8a629f7b1ab47564fbb9eea0dac1ed8595078214d42714fb98bb6199a7dbcf391f6b3b6c0af4fb3836a0bec52a8f118d5a3c447564fb18f6216327d7c13d02bd3eb61dd8a749f5702140564fa98e6a1eda7d3cfa309853e9636d87329f471e243da4f5d8a2e3d727d0c7690e7d3e7e31c84789f3b15fc11c4f1b94fa0ec478d4f9b8cc23e663de87829f2f3ce47bdceb901ad3bc62b78f951de21bea7b8c7410dc93da608c81329ea3052453e4f4d8092012c0d54f3b82163ca608280249e4f15bc20140d38126034c0c5815e9e2700640374f0d89ea3e22781c7ad09993bf62b785949def0e0c2314ef194fa0ec475fc6391e3524ce05a80d690571a7c3f1c497097d1f8639182e48fbf04042d8825a8fbb13d477840f3807603ca3edc03b1df91f5e2748ebe8fab0cfc7a847d1869e3ca23e7c3351e251d5e15e87568c7f101c31f40d38362034a1b3c02d06cd19063208f028f9320ac7b447c386763d323d9cf7112651e6e19a8f3a8f170d3c793477f86a21e6a3bdc6ad1e191cde3578ef686970cd41a5421f8676087a1c0c35107010a3619c828c84430cec11043b786a60eda1a3c335068d0d1619a834486870cd41a1441786aa105a1bec35106f90dfe1a8837e882b0d5420a47358e6e1cd20c6c78b03191b863c586e08eb71e2c3ad47298f161dea36ac78b0da91b6e3c586da801f1ca400746f38e521bca367c7290d9d1b2e39486ca8e1f1ca438747638efe1d8a366c77f0d991dae3bf876a8f631ecc3d847598f661d62380c7b30e011c563e487148ee31f243b847bd8fae1f523bcc7d70ef11c963eb87248e271f5c38946ff8fae1bfa3c9c7dd0f251afe3ee86be8eef1f743bb476f8fba1dba391c7dd0e451c5e3ee87168f5b1eb43de477d8f5a1df23bac7ad0ee91c863d687208ec31f0c3b047558f861d523afc7d10ebd1ba63e786e88ecf1f3c3b3467b8fbe19ea3cbc7e30cf51e563f0867a8f271f6c33d44cd8f2a13323c8c79309991e3e3c884cc8dd31e3c26646e58f2e13320c6c6e903191afe372818c801f1afc00746df836a13043c187d70dbe3dea172c33705c90b9e19b82e687730d4c1dc43b586a60ed220cc35508313df60e08f7c9db312c476c4f57867a3d5a792c5211e493ce60df8f389e571ab47854f2386b63c8a1e5c35b07953c5e2d88f2a9e2b0d6c78b4f07866e3c1a767c3511d9d3be61ab8ef89dbf0d5c76f4eb389623c52252c4a51d65101625a840486f30d5c1bc4485896212121e8c35b07a10ffe25a83fe87fb12d41fe4403896a100a150c33f05410a9619f82a4854f0cfc153442986ba10a21ccc35907311196259846488c712cc23144618966118214fc33f053d0a8e19f82a287370d641cd439786b20e5a1c9c35907250e561ac8394879b0d6c1e643cf86b60f3a22ec4b308b9117e259845e9f2b15bc757448d89621232244c4b10911121e2588486891712c42454e9f86b63a7a062c35901893b962598ee49ddf0cfc7774f9389f6178a7c8c1331f1f1e1436cc7c90db13e362348a789f1713ec2a084d90bc51c2638487cf0f7216f237ec7c90df91c6e3e4871a9f1316f47c3c0e10e821efa7c2c225010e08327c1c0510182079a7c0c04d00b20eaa062c0590a420e6a060c0c5018200927bfc4db003a079a7bec6ad097d)) (q (ReplayFast.packedGroup 6 0x3a204dca7f1192026c2278a808137232404d819308ee295204dc1b10dc623242048a7514de214c0a180a301362954678847783621b8c53f81bf1f7a1cb43de87330e521a7c2048a750ade298c5378f950df629f4248847699e3031c794414394fe06c43718ebf081229d42b78a6301a6214c74e81811ea233c42018143028a03441c38025006e320253fca7f1f3a232478d8a750dc6070c75f80d310a629bc53180a11e5e06047e1c03700d640d278dc40703613afe75f8a6e9e233fbc1a54ebf89521b8a53cc31514a9291e01b8f4d004928f67a6806e8dc71b8c5374989990207bc6a446e3947a2a047f9898914aa06cc0698ebf01220c4c7de87330dc21b8c53f86b10cda40743229023148d1b8e52a898914f23afc1898091147a2a043568ff3036606c42038a75017e1b8c820849314fa0eec37d868120393afe52a8989062628f45408ff3131229540d980d31f7a1ccc3948ebf14fe1ac433683e1203a18dc3218f1a9d7f3fcc4c481b1080e298c53a8ebf09263c4275fc1b1080e29d45318a55131206cc7de87330dc23fcc1b583dd07763f0a51eca6f131229540d98fe70e661b8418b8497147a02440b14a3d931229540d98fe70e56069c53c81b11d7e29d42038a7f045a402451e4ebf931229540d98fe70e661ca453184971fe63afc7784ff39fe629ba817c3132081408636c872f06953fce2538ff314dd3ff62ab86fa9fe7262452a81b315023f9c39986e1062e123c24d8fc394fa3ece09f815c9f3b10340d84a7994f223247a5c1b1081a29fc227c6b1089d29e65408a7911913c4653e83bb1de30dac1ee4a79931229540d98fe70e661ca43c483350362103420484971efa29fc5318a7514de3bc42b78ebf01620ff41c18a7906d6277453e849b07b52776394813f0c7206342238478925332140f78d4c889f06c406988530812298c53a8a6f0ade165429a853b015e113a1fbceb1075906c60d883f712520284537492983620fdc0e180d313ba29fc11689291e9606040a2820893bb29541fb81c10362070c069857f12523d2c52382ff1f7a1ccc3958a6f0f12069c7e1492993ba2a0452a83f7038224a24eec4ab07ef29bc4c483f706262952227c4a70cd90fde4c481b1089e06d40698a551e22123c2498a7d0c8640e404c80e318f60fdc11189dd03de350a1fbc20d0412155c1fb444f950226240da8989203e1e3439a8fe714a906c60d88a6e846b11a408c84c3089e1dc43c241b194aa23240d88fb3037e08d417f8a470c8a40bc7ce8a7e846b08d47d98a550d5a3ff48108091119206fc06988531f1a02c405a8a75080215ec20183bd0cde298c2ed85c91fe508d67d98a550d5a3ff48108091119206fc8188234a08b0e1c20150438d6219b2810ca6f01a63ff48108fb29ffb06c47d984ad14dd3ece4648a8114aa06f43508315208602447d98f8d147a02d453a84011e2212447fe8a6ea0872a0452a88c9037a24a40d84f1d995607c462641b1919226240d88f1d1502410c53f86b114aa0c4c80e8f10a08723244c480930362295418986ab1f9a3e34399818b0dc2056278ec8c91312024c78e8a54a0833ab40af903f8dc21cca81ec0b501a940ee25383e4a073034c788848f204319bc21e83e49e3b23240d88fe70e661b8436a83172042035478e8a3d016a125453a8a6f1fae29f281bd00701c13c8604e8f20a06b050c0a28024a0671ebc2c54f3d8f02069c79e50318d62034c51e8fb305fe291c322866ca05f1ac4069902f0cd924a63568928a05f123c2568f11062a2a02816c5f90d2d40ae2d5869692530c541a489291e2140a629886b90dd924a649490278e661e24261492981a6123c7518f510922063c53e892908d229e4812c41b09121a1c2304f5181a6123c2488f510301408e09e830102bd3f9e18b8fe6a04302cc06a501f892e1a7c2604f198f0e1ec43698781034e02cc2b38f190f8607d406b4fbf862e3efa80ec0d3091e124c336864314f9406e35090199d5a405e33090158f7a1cb2809c36b075d40467ca83bb018e030c24384230049403e3218fc982923f22806c1c11e213e9e7d3858aa017130c7c781368dc704fc09e8a7d148e190c37143f987620fe2803c6f30e85400e75c84c28da3069c3684ff9868e3fbe7d281369f8b3ad41524f39892e3ce27dfc1b3092e3eda7d6c64f09193ce60da840d01263ce47d6878703161b4c06a4fbb883612327dbc40d1e213ece0598f8d9d5a3f0406a47d99f52162a371c3bb07ef054c24540d98dc61f62069c2fb13ba3e341fb8a6f01a60c942568a5503823ef439986d51f6e3ecc4648fbb01b201844944fbb81223d241f04fb7895a1ac44298fb3119208bc204857114c629d42ca853b0a6a02bc7e286669f6708b47f740d387ee3e3453786b110a62624069848f092629f432190031f723eec7ba8595065215142898efa81a7034c7d9898881a726241fb8f8d14de1ac44298fb7119210245318a750ade165429d8535015e034c247849320063eec53e40d3836a0bec52a8fbd0e661b543708ff901a53ede4c483f71f1a29bc3588853065219147db848f0926400c53e8fb91f7d3ede17d8989036a3e3452a8fbd0e56069c39986e1045a28f41fb8a6f14c6401c7db8a75201302dc2b4821ea00f29bc25383f6a007123c7ffc5c90ccd0fde17d8a8114aa070480183331f7a) (ReplayFast.packedGroup 6 0x44a6027839f0729445e066822e9657137421446dd896212d423dc08f0aae0f42223c5a704b50fd61fa8c1a8827006405243f5a27a10e48a1913d09524504247911716561a0c3478bdf228e30ac894862b09ea18e489f869f08ce23e44078175027e06d439f87ad082616f418e842f1826111c222815d0dba1ddc35f879307ea11ea209c4b30962104c2ce8c131e2e2e728a3c43b227944fe25a913ea28345048a1cc0b0d261a0c2ca9143228b101c4ae5143896a255a8a0d13d0d0612cc34784a70876306c315904ca27f119c4b251298962445c341868f183618ac894513d9846306c89dc4b7181544e63de865ca26f085c5b451358caa30a2844c4b1211144ce25984b1221544c634586830ccd44be1748328a25b124c4ad512b96d2085c614512988ce25aa839c1ef20e5449e2ef866a92db043447bc8f70926125c4b65125896612c458584911621448e2ef8666a24316d4333511f836a44767d184c0a2371ab4785821f816e15a410f5119880e2c027d8cfb106953e8e7d1858ca22f12cc25a8963222e259c2038c0aa22f1a4c34185949f633ec4398507d83821ab431c8491062241f480ad0150cbd44561d28074a22703dc21451118f5a1e72887c28f05ad44362cd859d16c22d3c885c35d1e2d44265ad80c51699198e34f86629d9b13d43dc87bf1e621d0476680e0a0331a8431c90189fc701647f1505d86463d5a82bd05d135523de82b88f6a20f1acc319510581a614ba881c4eb220318440f985309fc3063c7f048e788da239a87fc04703b543f628b90dca10301f484050fb8a2a0e5a87cc25b21ef137410750f585d23d22879c68909091dae3b5870ca1e31acc31590ef8d1a1652876c41700160e02875c643090943a6305852ca1cf0834872c4d703cd438e2ab83cea1c301f42a683b6a1bf141c022837ea1bb0a3c0f450db8a123e5286cc5070a61435e2ee8668a0b3180482c50d587260e6c02783ae986b00bc0158c349f433e8407046f78dee1bb2869d0cb0c29434627b859d03a20914867cf310dd541060d99040a19b03bc2cf841885a70a2416950cb8e6a1f32558cab10926266a23ec3d708f94326353834aa18f132412250c5802a007c05450c3803202a284fc035213d43060708fa1082d42fe02190b496632d2c0f681ef166142f630685bca10311cc1dc4b4b8d2a1a145a59080a177141c760c5810a5d1d1e0328f550a5d000e1f480030e8e3b0285cc5070a5d16962d284e2a16f05e405650b5805a03842728064a1671ce407050b18232414483fcedd0265273683f89cca15f0114033503789ba178a541c033048740dc0e84241867a0cfc12182411505084619e83410aae023c10850ad8056099c77346cf8d9e14c2851c441209e25625a5d0a3169542ae0088378888311042338ea0a1530e0420b90a78ed21d2a814c4ed20523b9a852c4f704ce0742473c8e708d222aa0c6c0b70319428e19f83411e9d428629f862aa13f01c400c80a688fb11f478a509d809e0e6236dc71d0db604ca840c34121012d2e8498b4aa13704042d8825ca1330e8c84bc03906f14256329810d065d424e19e83412123020c104508f8a0e01141c04f478a0e3d1a846c03306c5422e2cf80ef082d422649284911255421e3d685bca10b16f45c2c7ad0ddd2d2e5c282171695420e2ce85bca1031654118507fa0fe0acc15c891aa0ff23f415a89cea0fb0c443cd507b866e18ec3c950798d563e360de8f8c91a741e4206840711a541e646c840915d140ae2d7902a8cc318ec33050778142070c0c05075805607dc27b826b0d7b019c35e81d0a0e7010c016806709ca0d8a753c1ab01fe3a9a838c1530c9e1222837c6af0ba218ba678c69f19e141b605c80bb004941ae7e0834aa0d304f431d82e4a0cf17fc15350658d3e1244260503d837e102481e50638bde046c1464b2588da11a459250619d6a009412682a29e13020c784505f95fa101c575505d880e26c27dac1b5027e124c7da84bea0b7156c3315059824a1192805c1bb2015415e24888fa950318e45405055837604da4a6d05315e611b44a6505388ce11a44a950518bd61852827c46d1d4103fe07f80fb035541364b8846712d1412e20d845ca093258424b88f2955b18ec31c8aaca08f06e418886a105820d1a822c33d028e06aa81cc0c70ade41121e0c1490782122a819c4a901460dd41f250318d52156c31c84910cc13ff610685731ff9408e2bd80c90805407617387250e59064e0c980e08e031c0410d421f8e06087a7dec1c11f79400631e9000a01f12848074ff3828e3d5a7f7c36b094e3fd22a4c7932065151e2a384cf0a913ae675c80d49f8700d40524f9d883611827cdc6d9025d3e5602181dc9ea315541074f4b8c721982393c72702b93ca601b80708eb31d643c34f1b847a3c1a75fc0f504a93a76092846299e312fc7cc865e95031a7c7cd4a7d94fa106c343848894ff0d741ad848694fb106c243846107863ada53cc781098129d61e18151091529be00d811094c70eec33e868114ab122c0cd86fa919303640af47278dc21c9a0fec1fd0b19214e01d80a48dbf125c36f46e38336122a367c6b90f1d11de20d8ee4889f1b3c3a141b18cf219820c9c53101a71ae439d409b8136034c464409b9e962a0453c809b01a71b8c0e18ebf01a6214c5318a6f0142050e74e81811f86))) (q (q (ReplayFast.packedGroup 6 0x1424283917322de459429281f900ce442426284c915062c7c8a7904f087a302c8b687b90f821d9c37981d1000a1064239843917e145ce284850722ca420430884c5099210d42198c0b163e3e260198f88a2e32e4c0628b6ea2df12cc25a8b7d018a2faa8b6c4c5099242f28b5c4b3096a2ce40628b2ca2d3131407042d98b6a019c88486830d1e097c135916522ce2ddc14782d8a2cf00ec25984b5018a0e4c79a8b730032013c0bc90130159459625984b5175603145b850ad83f642b2884c4b3096a44228b1cebb0d8545862df80331f0d0b6631582d8a2bf020c106515d82f23a828adc03b01ea020c01251598d961d3a35ec0430d79455e233846d124545560718f6ca2a712c425a808507a14546111822ea29f12c425a83d507954536305905ea2931b745ae5147985a309c32d8bd0a2870b0489fc1331f4a0d1a600cc0108e6305289dc5090a0e420289bc6550b75019e36e8066984712cc25a85090a0e308a89ac01f022144a607a8110a1db03bc1234f7387d22e72069c0d301c12d0e284804303ea076a31ac4eb01c1019e03382170c6a084c5e74635885e00bc0be843b08723054616859b05f60fd45f184ed01c21d0c39f86f30f5a18d413e8b428c6b30b47b98ea10652194c17486350b7d3dce5de83f50d061a3c616862d0c1a09ac04d4f69899216f2750c27d06652d0e0d2868f04be3b9c0fc81f103f62e945b88b3304ee013411182a303c523860e086ad06963c3c7be460787be12ba1d9c4931365019e5a18067076643b430384330d061a3c31588e1162b12cc829836b1d4123862588c0f08e62c541b58af88c0f019c5a183b321da10cc1fa84b3096244ac89a860b0c0e303c2398f73225223845858f690985238625884b516060fa44708bec9ed312c489482a90f0a1b647b4895aa25306ec4ad48e1812206a40cb84b122522cfc60380e901a223827b9c473012206a40cb84b1096a0dac5738f7317da44a459f8c0701d2034446b51359842305c23984b30962119c577836b161544ae895860d0c162ed2895cc210c222efa876d0ed17f5414e259905315e543b625b8bf6a09f12cc25a85090a0e2de40628be6a007132c26390ec9643102405a81bf2006035a58fc4b3096a1424283878f96ea03145e943b380ce2d0c1fa86830d1e18ac58f8bd517ca2f6c305904f16ea0ecc5908bda8767142430584e906a611cc5ec8c290766165c3c786b921bf07c4298504f97ca2f6c30584e906a612cc25884b5018a2f4c2838b2108e62f641ae8f1718522e441d985970dd21ee413385bc964312cc2588b2108d225aa58fc68f16861a0c315806707ea13ac01880e10e721d0c3a286f3209e2c7c30590df03e23b9c133913d1731437e1fa84b3096a2dfc06283a521022dfc5fd90d5167e437c7b9c3e9180d2c7e7b98b1ea10312cc25a8b7f018a2fb2827c3f5209e14242838c0aa09f0fd4610803109d6038439c87430d961d1434786830c562c7c21f8c2909b2413c1bd908117120e9423690d51692444e0fd90aea1ab00dc854c04d00e942062338ecea09f12cc25a90d517e93dce27584c90a12141c6058031096612d4070873f0f5a16ec32a8c23970e03145f94c0b896612d45c480c517e92c7e01884eb069e02442588c0b1806308407087391d92308c37483b307ba2c521d9c4b3096a0ecc58f8469227d30a625984b12225308e25984b10996165c8409113182d302e01884eb01c21cfc3d68c0b087d306e07a825a981713ac25984b106ba3c5c07b84290b2e16ec2de86550c6b099c5cf406796860fd425984b1184e13a4605806717ba18d4608835d1e2e2e6c60c859d0c16099c7c4463596860fd46138c0b0c6a019e1fa8c2709d21a0c3478433182218ac60c860b17e212cc25a8c1308862fbc062912917022d0402181f50a621e7c364846900cd304e2598af306d62c3a605cbf100020014018802917ba2d042199129182230645f7859b088642a25f8c4b3096a14242838b81018a2fba5efc47321992ee62d380f504f6096a5a1c435087a085c04883e3096612c46008c25183e30542398b0b08d2256a1fad12b07ea306a473c40715e10fd61fa846917be1ce43b3803b1686239c088817917e1239e47381a50d1e09ec14085d917722ffe15187b29687239c21a8c1301d603d45a14bf1a28630a25efcbf117be05d42788c2897e310f44734bcd87ae0f2a5cec0470a1e0dfa5a1cb9d0b3e105a473cc1b11ce2f345ef83f50d061a3c3158bf107b2302a473cbcd17be239c60d868f0d0618ac8a38b4317fe0fd45f883d3181744ec6114bf18966413a5a1d12917e20fd45a18c230856304c2218f7307d2302a7b9c4b3096a2da62368b1e968711cc2198c1291cf1a0c3478c1b0c562d0c5b483f5035212cc0cb8c0b01d203444734bcd80662f32615c1bb0d4a12fc7b98618979b2f341fa846d18352f3661591490b3613d4070873f0f5a1ce43b383f50b7616f489a8c231852195c5e6817d183644dc0758469082d44de12f8111007644da8a5c17d0665452661584f501c21cfc3d684b30962304c1ae8f17173a16742178c1b1846452489a85baa29311b41fa514787ea1a0c259868f0962306c315846d08d22c827c8c119037611a434f8f91097d450e10a8bcca283013c79a5129896612d489446bb8d761cfa4c3c987092629aa89ed133087d) (ReplayFast.packedGroup 6 0xd405451b38b3a3c328d8c04f072d46be51b831513fd46b688280e0a357280c18f8972a353006410647dd869e1f720c9c4eb032542c623590b0a17b13a485e513789de44da760c4e71d81434613390d095031244540505b8d3a416a36fc3050dbd45e60da9178a227124c8894b1589da2c528d3c0e31f85440e2849102a34b00c4070418d867606327dcc4a71f713ce618f8f389f6f06fc7db47578d4a1d5a8d1c3131f99436e0fa90da986b00cc61a5069861641a21e0c4a307813f9e0d98fe6a03f06d480f4fc989463f228d0c6ad0689467e05f8f269707149c5c1519d89d61e2a7d5c03d07aa3eaa8cdc4091425466627a80e08287070c0a15197877e030c1ff4e9d8c023a728cac5110a261a5a169c1ed04c20b4a774c5171dd1426627e9098a32713f476f518f893e463a8c8c5ed05151d66260875907f5463e20d918d829212228c5c68d0d1216cc7ba439580ae0e528c4c54f07a1461e28c8396a30b014c0d55183881a2b7a8c0c1c3017606aa8bfd02b04b545f625a80bf035545ee0dc8132a2f3124c25f48099012138a8bbc605088211b44ac510988ce44228bac23d04dd45ce2b984e2a2e31a2437d502f836a1ab481747cf8d5a1f3a8b7c083041d45b634086890ccd45a6357862aa2cf070c0508f2ea2b717643185113827e444a8aac1b502b9444e0da815ea2131a9482850c18f1a1cd479550b387d22c12601c6dd18053d1e25889af092e2bea585c4b30962124c5854bf1896626e21d5c43d07552bce248896087570b641a880050a4a45542758067086a2bcc1d58b65183e303c5cc80330b3e2fc437490b297e3152c2a6915317f50eae5798525086a019c8aa84eb05b20eac5a78b610b3e03bc2218bbd806643021d5caf30a4a10d416c915506f60e941d582d90a4e4354275803301c21ce43a187670d96444c59e8b2f168f110c84543ab89d60b6429383ab08da43545a38b798f3e1d040ba4b4789d600147a3852d168e16040fd8b3a87570b64293837b0a4a0eaa579c52500ce4554293800717720a3c5bc8af309d600145a9803303f22fc2579c2d906f645542928bb90a4e001c147843515e62de427580052212456c5d88bbd175a00cc221854d01c21ce43a28ec9070200241dc847308762eda8add1550a4e001c1478bb916f218442758005006607e40c94b7989d62ed401981f901c21d0c37981d104d20ba45e44af38d1e1494341863309d62bcc60f8bb5006607e46038b7906c92bce3498683096612d4292859522b61844579905f088630128adc6930d0614942ca84b317622ef45d784430b022bc28aacbdb0876456c5ee43aba2aa0eaa8adc4b717ad42ee0bc8f62a15b0ba41044b4783f62d1a829c22305d23fc4801c4d70415308e374854b22a52dee13f82e096f31cec35c90ba8a4f149c5bf4b4d8ca612ba293c2d90a4a2dec6118b75096612d40338b4d0866453c5be8b790886149c5724c2396f60b6400286830d1e1494275803300ce2d348018b7d086a18ac6119052a0070d44259844310fe038439c87450ece400c1c086e90082167c8ad8b6e96f70b641bd852516f60e92609c01f002a02925bdc2d90d061a3c2928b7b170210dc3158c23085642b46095109a29e0e92856c44316f93c5e221847315dd2dee25b8b7a98472e243058b7e8a4f0fa45bd436786d602a216cc52722d607ec27684b309620b648b7835d1e2e10d4219908918161e3c1338a8285b3149403391090a4e45ac01584ed000a0d541b38c0b0b36459c5bb91690dd21bac58a90ad04da308c84484d905b145a62a58ed0a2cf12cc25a80c506ce302c2cd83550a4a019c88484ed000a2e1c8b486e90f32459a8b4c54b0a9a454c5bc436786aa0d9c21e878e86cf149c8b581fb09da001425984b506ce1cec35c9167018a2fcc7608be8a2cf149c8b581fb09da00145c38ec116f51e3e25984b50f1d149e29384b509660314292806722122e1c10a8b7322cb020c89dc0e31e6b05e44294c2384ce09ac8449165051e3aaa5f8c611032518d60fc84ed006607443788741006618d258fc03501c601ca293cb770a4a019c8aa9108800b149428185090a0e001458f916b22822ddc293908904ce302c86a843d0749149e28185090a0e2c7c8b59141000a149c8b28bf104d2302c5e182e91771149e8a08526963f07ec28185090a0e2c7c5bb8c23211200142928067221209948b34b1f8a12141c61190891e6a459489d805d000a131425984b50a4a0314133826500ce302c5e1910902f210f458f83ab22d211b482985d11d4145a601580e10e861b2c03480cd1ec53cd61308004984744ec02e800504be141c28485030d0612cc34784b50a4a308c8b28633025a2fc430889531816169c79a80c507560dac4af4f35834a1a3c5bb82a51e6a006c12c4c238a0e1424281852500ce442461191691816001c1478b77042a459a8b4c5250a12141c002850304da0b62844c4b3096a45c25f8c26b000b141c284800521012e1601c90a8962b07ec0e84529970a0742293cb77009a4372002c5090a0e1a3c2928683000a18ac605860b0a4e2c5458f45278c1613142648f88800b141c2848005086a45ba263c5d10665001621e843b163e001426284c9098e2fc41408c2300662a0c8b485270a521ce439e809b0ece1e9c2e8855d211212442348414a09f1cf43d3855c800b)) (q (ReplayFast.packedGroup 6 0x13963c5802d09c94bf602280431abd4bee27981d080d300ac03452f989e239728cecc851c6a380c803c02d233a401c58a52f7808a010c6ad52f58d121a04932c5df24c94bce2c08adea5e317742804993932626741838a9a9f471aa47d1499386260bfc4c952758d121a041919274a5df38ac10b8ceea5db085c6fc52eb857a41fa7d3c6a903763e9a964c21719e5185e35386170695265e18982ff132d4ace9598abc931f4a8c4c787330f121ab47b392cf25914ace236893a931f4a8c4c786a71d594ac695992b0a2ab04fc2499154956b2ad455d52e987d221f2973c4f9217d4b96355834aa5c7101c56c52b3a56649de16792768b171aac2c552e19526101c5475229864e1a243409228956b101c55a49c5864609444e252df83824b7635684c31e1e3ef296dc6ab0b0d4b662e9862ca5af174c31752d587760ffa969c6ab0b0e3ea47e552d18132027c75a526795ce101c57b49c5a4ce3d5a4ccc191034203a24c7d2a3138a0aa44c7905d13323ef24c7c98f06263ef24e2c34306961aac4e252cf88da2522966c46d11e1271618989c4955f0d641ab83a6931f263c15a88f882bf1b844df8aaf02bd4b2e7ce84aea5931304953d2a716314ac6958880ea427146490952c7a322062417252c5893a199a30bd0cb0c2d4b0e02381dc8fc71a6c23687e2a583186c4a652bf9bca182c6f452bd9bc239fc3068e7aa57707042614ac7881a2b1a95cc03500e11d6634f875882b306bc0ac52538d1a494c8b952b781ee10fa95ac38700b53ffe34486811ffd4a0e346845d24864a0a959d277056e1fea958c877056a217a957c49315894ab61328da89b17362c1338e2096470c0c4c94967964611b42338966a55714641cd52a9817e0ffa953c407160d477e35391de817702ec02d51e18d4e4782952c41f08c14a8e0e081b5037623ba950ca650922297a94fce9d12994a7628c8392a4df046408b8a908c37490c30d4e97a4de3a5c04d82cf0ff149be422887705921ffa0b1c30f24de40fc0b1529b88ce2b6a94ccac7080e2b02557c13f027a2aba94bc5db22d94a5627890b4a527020403f81aaa337466c45b52918aa20832947c08b03553a4e1358e92a51b0594056505d849641740cc82a2a5170d741ab843ea513004400c80aca43f177c90f5287824a16c415352618ad6082c106832301164982942c019072d4a0e20e8f74a50312445354ee3892604fc771527f86ba41c444d527d8aa2082a93dc04b024d49e6203894aa49b127c92652778ffe0af442b52758bbe19a2939c6810d1a4282938c5110a8549be0d9830f068d49b60df8409098541fe08b85ed20fd49ae160809aa453177c914526985460a8409081e6a4cf053c10651fd8d3e125c8fe5265894e199a869c2cf208e16e48695263883a1182930c56b0d120be4128820d00423dd292fc1991db149761c1845ca4b710841dd8484a4b300ec08852578aa2457a8fec1af097e1e143c186d91d9647f409952558d121a041938668a0d314442a04727a0d20c2c09e8726a4a70e0c32f51738aee45ca928c25105f1493e00b8021015944fe160913ea49b10848c6524b85f619b2924cedd22f544fe0dc913e8b9b1a24346841d0b9a16ca89fc30f227d491e13e8668a48b118422e8123072d490e1ae835908b916c61ae85b109c519ce12782a28c373adc23146178c3619cc30b465f883a11720aec41d1dc9036631c813f0cbe03640ae5241862a0b3c3cd52318f8e1ef42dc9230a0ff41fc30a523f85d2082a91ec24b1ddd48ee09282a6a473046c22852378d021a343154f799ef2130291ac6a5146948ce2348a2aa2b30114847915900c948c632e86770c29198e3de8662a45f34543068d18a45b013c1ff517d838645f2915c497062e4712914c4ab0cd5485e20381bb242d489e125905c9f5f06d41838faea44b0c3481344538bd6114a911c6a90985488608b8132a43f0c9c3354f55808a3d5485c521d81e2049a90dc2f3035548662f682bd0c31485e3548585098548561b785e10a01484e1c1857ca4231a847fc520f81fa06aa906c46d0d4a04dc76e8614a41700cc0178cfca4130494152520780660742902c02b005e3102901c3250cd948068468e42a1ff143c87f51ff8366435e18b879a91931de43964331827e23247a541858662122a0b0c1610306058a09cc6890d02435a09ac139030a04d28fec18902b93b6e24b901f1db6058a8fdc6050a8d1b7e34f86de964725bc2348b22a3f3252455982cf15c147de25483e2a3eb1a9c7fc48b9917e101c45c4fb58d523ed24a1c2d1128547ce48789ff056a279a7fcc1b91ff147c61ec80aca3df0f6c05451ed8fbe0a9a8f5c04b08c947a62ad8ae2a3cf11a457851e580b2079a272c4e500d1478e2ad8a1c8ce314245a186710a5d47860dc91df868e432c30c433182a6052419851dd88da2bf28edc49b083610fa8ecc6d90265475e216845ca3ab1a6c2dc8614a3a708348e8c013003201d28e7c04d00960a9a8e6c6a5037611b426144138022104a8e1c03b2385472e37c874d1d9d409e0e09026a373004c8dc51c988d63b3a8e3c2ef041d0566099818902b147167be8f0f2341409e356902723413d567aa8064a38705e4088801f0149470607f8428a37f17b430c51bd8742013c87d45858f0e1ec42c251bb810602a28dcc01900e146de8b18064a36b) (q (ReplayFast.packedGroup 6 0x1cf22d0c5a30b421a5a92dc64724b54e5e18a8eaca72b041408580c0a72706f417f8eac976b0c5c8aa4bb3976a2ecc0d5539182320b3c35681c1271f0d2c39786d922f53b1639787330ee21e24229926d21723b143bf538d8be617c4271538b8cf219729bdc2cb26f541ae0de906aa71317ac2358618a70f17d431553858d5e174429f92730b294e0e2fa938187063bdc0d08402a6ff14fc883537d837a0184835d06b01ad4dee03090551f4b3e947954453823211ac22953798a6e4de29b9c6a926e54de629e80aea6ef1abc33353758706408a9b9c1bf081a130a9b8c2cf1e5511d62b4833b0e5e1ccc3958771031a1e4c23a8450a6df00e403a536d806e01d29b5cd8104ce37d29b4c5f508c54a761c9929d26cf147434b5365837a162a9b1c74121194d860de8616a6bf0d6c1ab83daa6b34cb41fe50cba1960d12997d32f14920c54532532f861a0c6c55f407380e601240278402a0f3102c83c532d8732014c37d5301809e01ca43dc2cd10f5405618886a1202a411a97ac5d125e312ac33752638d1219f42ca52618a6a14ec05751ed824a3a747728ff323d949362ef866ea48f17448b452098a7214cc057421f843e3ef21d5c3ab07e91f6635587d90689447e354911e95ab1aa434f8ad4a3d717e493146738bf619ca32fc5f90cbd47960169198962b00ac58a51898c8e4932808c60124113fce29091e48783192c1e04ea7864a3fca543c10f00dd29f61ac8ea68bbb29fc53e451b94fe404220ec04f23d504e62ee92470d2a1a24349868d260204e479f85468273491c98085dd02721a348e8841d007201d4026804f0faa186c3d992f52602425c4a680da883b04e42ee851b083a47441f283df09422a5c8c4441d8272177492393010d1a2a5c9a3931d150e2534921845d083a4bc47ba932c952f15ec2b78230950f036c6f08df11be6160456f822724c10aee9978a8705762b22543c2b3059a2a5a15dc2bb150d3e8e7d19222a66f4cdc542d35905760b345425359952a0acc55e535795ee124c4d845dd8bba04e41d1932d0ae2485493045dda48e4c042ee92f5263941a60f68d548bbb4bd42ee49c5a6b22c622eed247027217741d292f106b2146411389c48bbb4c0434486810d1a16441d090690bba036c33390a3085e117298ed31d26be4d5c564535f859a0b4449e535d9bca07c469a535b8d4a12fa3d2c55d0ebe1e929acc46d12b94d5e165895ea6ab005400d8074a6a7144427e8542a6a33a440f88d74a69f1bf4397534d83e24cea9a5c58125914d266a681f11c694a1e9438ee4a68f013c8c3457d8a2215f29a2c3831d394d0e09b93419f4a0d0a99fc04d26054cf60cc8488a67713e454153099a8207c47005123a646286228dc0e3027304e49968999248e1a342c893090ae2097c06691230a360a943d98c6f261634dc6f98aa718d5146e346851b20ba49f2891d123265a164421c83aea48f1a243408281248d146e28d81e49f533ea49724ac3927a11a456153399a8e07bc63f533793ea283c15b89e2a66b27d450782cf120948ce919891108ce242a919c46d2465161635485850981448e344868122454cce27680450d894cc648389f7056a2792997ca1b13ee0adc4f2532d844e08c2995d32b03ee07b462a532b98e207bc69e5329996a07c462753279ad607bc6565325996e07bc6ba5323880e284a990d3211af607bc65d532183f607c462a531f940e101c506531b862625ea7d4cfa925b544764cc911c9f9727d418989748b17162c7e55279a4f22542971d2e315bd162e7d4858aa36f0b7c6374d3f83ee07bc69f45cd808646da0afca1508d2241a09cc15f02724c6c2ef85cca63b241c50d82cf13ed4c6e344868d0d2a1a4c79f83aea6331eb439f908ca53700b48d941398bbe04e42e6c6810d1210e4333413982be1a0409c86890b9a4a6c33445cd8272057c2e6929b8ba641a41d745cd864e04e40af86810d1a4a6c28885410c5e09c497a9289249e0e9c118857b1e8a1734955529b875e057a637d31918de07e40f68c5298df4a6c637531983ee07ec0f78d3aa60b13b427984f91cb54c0e28d81e6a53707c462150298a1207c48145283805a3c3209cc4d102720c8c8b7527583de4c1292ac59d0b7d447615287b2a227166c2df4faf9f5e320c0f88c449f5f07bc0fd8d4a954f07bc981498f8f9e24ea43dc52b0c2d057e97a815e8b9731ac0f78d3682bf263c43d8327249e057c2ee85ca82bf263c344868d0d2a1a4c79f91690d021a243338439131e15bc344868d0d2a1a4c79f887b064e4a2404882fb06461a04333848f1566461c28081c11ece3ef4399849d25064a6c0af487b90f61a2434086690272172e2e58f74931f024434486810abe1a34118857b131e174c31792550cd2199c8b482a9254649d417d848f0a4a127488e8ab306861ccc370905722263ebc553511da6321aa488e53198f9e2aea98bcca703de359a4c7c2310af61a2434085df0cd2199c17d898ea453283c2338a08931f123c914868d131e2aca989d30d26254c5655982cb12914c360fb930ca62734d40f78c68a6230b7c138923aa61f15cc78a92a89e3b4c1c78e530d83da3132967d2cf15c14c2e507846d12094c262e99168a60f07ec0f78d68a60b010c36249c58aa2082c4e284e2a607010c97f53018d021a3496b52ff89e61b1601586c503a1) (ReplayFast.packedGroup 6 0x2cc05b908f0fd10cb6436835706b20d6c1ae8fad0936121453f868903361014437832d0bb210fa196c8630616125c0ab865306b20d6c422832d0dbe38241f48e10a3ef0d641ad942aa11f4aa44374331a89a47dc43c833128a250d443a942d10de0d641ad832f0ab6383470a83e91c3d0cc6a28944d23ee21e4a1a88750d3a206c011801d00420d5c00b835b06ba3eb44398495211e156c1ef8091066206bc3ff5451a3ee513443c831f103550d61169434a8772084a1d8824a89f0b141648834a89b21b4a25c35706b6129c1ed51f7a3ee50d2a24c4a910d947de436835706b602848fb5447893e50a2a22c0a110d9510e1ab835b07c621b2446c46d08d22234a18888aa01711a4805460786ae0d6c30346618ab61982a19c4e109aa0d5c1ae9433087d51067b08aaea87f008c1ab801706ba10fc2ec8110a87b205c82c881ea877124c44d543988d21fc2410c4970922208242bc35906ba17b42f5885720b221c2a1ac86d06b60d5ca1a83daa86f50a44395435895200841ab801706b602941ef5433821a178aa18c5f5248550b62bd942ca85f218c31c8fad10e550b61ac835b01921012a15c56f07f950a60a48a7e97df092c5f7537b88d24deaa13c53f2785509616882cd128d508e6f482691c4148f616a923ca84311b448e45a38b46103aa0fd22b12e950764bb922b1439506e12582e0a68f101c5034f79836a124c7bc50d78ade4d1a4f0c2c1055e27822eec49b0bb9198e24b90d7062e198c39645a586b20e242d293fc857b11b408b82bd20a9506616489cea50f1804943521b84d609a4716429b8536486aa0bc28105c150562fb906ea8271abc3194c118802304281bc4d1206d288e2048a22a82348ec080c1011dc93b662508ed8a81f047c9fe52a58bea4a92a06c68d0d0218ca2e7c5c30b9e138aa05c90708da286aa04c5f50c020b72a03c17924b105761ac838902ba138aa02c46d121d500e05f80b907995006275850923594ffe05f93c8a7fb17d423053fb818a0e9a9fcc1b5092613029fbc1f716754fd606d85411be14fce3bb818b08f14fc69f09386a477180491d53ef87064f1a9f6c50922014fae09690ae98233044062447f8aa611fc1e753e98a724e329f3c08f0aae08327cdcf9b0e5d4f9624a8330a76315bc1c78402983b17443334b63983a424c10b8b6287f31364269854481ab1ccc3ad840b0aca02d41fc80b508161ccc36a80d501220f82816c4b320594e2e815825ca7130b84777414d829a108c243445b88b60e6a947c0bf0b1e0e0c4cc83a707aa4aa2928c0372761439611190e51da145168a28956a493066417c521d8d4204fc24a9040a0f302d483c501d8bf60a94153824f05c13f361808fcd027a4072907c64924a11c460f281e309ae46a2182c3050e211f0e1048087251d1b461668f2a81af075405985670f861b4406b4f3d9e7a4dca8f7c27305c1423e4368024900b20140125087a10e49ac4af508785860b3c48f4135826a06e4810424581de0912762c0ef21a1309e90e81aa984b00c4070844f889e0252555c31505fe2aaa4a1c2cd128525be4b782cb15a525c616589709833135c268854098233b947584c099d3a3fcc8084bfd867e04749078bef8bee0a8a126c24d053d2f8627e8515073a15125eec6a7023249249c44b5797ba424c5ab4bdd842e2f825e5c33d067e09cc12a4bb788da1cbc3e387710db20b3c0e08f0f0d4a114c08c938922124dec82a84e9008a3b125cdc4b3096a0e749ee4b81985210fa5b3c443211d2d0660c8c0917362d9c5a08c25182208545e586dd17fa309c25984b507b62f740e381ef03ee2e045db80c504fe2fbc1f48a669823010402183ab1dd22e025eecc2717ba309499d825f16ce2d0410a8bcb252a03348e14b6798222d9c01a8c270dba020c07191ee984f10f45cd4c1996ce304610b8c248a5313dc29491129737309c6088b9b09ee1a2c3418c250cce085c5b3808302f2469c7508b41176e00ac13581f725f63064377860f210d30465e5821518492e6e2ce859b173644cc60847d98d42156c9c587d8a4631a84161879b0e5e48c439652c78b361062053c3d5007a029a388c2b1047a18ec2dc92c70e2245d2963c7170e464b1a787d3731e1e4b929f1c5f508b94f862ea85c509c54f7e1a085790d2d4f7628a8392a7a705449e953b3806a4eca9edc41b090d4f6624d8a62a7af4f2c27183c50915193e0a9864f05f1058e1608162a7ab145484e438d8aee0e3420153818d0219fc9c053d3829a00929e8c56f24e145c60cc81a122e212329e7c45f08ba06843468402a79b070c7975017a02e0d1a371c3fd07fe1a243714fad82a63eb29e5c6470c96138a9e4c56f0df54f1e05f8402a78b144c2fc84e28ec3088c7f947498ec21d223a9c75f0ea54f0e3599386a783013c1cf8074a77f0e7c98053bd807e44a29ddc08501514ee63b4873f02e94ede0bd8852a76b013477453b3810a009203fc07f010a1bea3b2c0650d961d929d8c0f700494ebe27c81ef217d09162cf8244877315341dc53ad805201929d5c8d108122b629d4c5c30b9e45ca9d3c33f0bee1a5a871c08f21c54e8602c93a0a74b0c9c33753a38a7214cc27153a18a420e5a9cfc5fd08c53d461788f50a73b135c26885448b5b40ac12b45a98b5a16a434b539b8a2e07a29ccc94911a2018450245a38ec2))))) (q (q (q (ReplayFast.packedGroup 6 0xadc1ae8357087e16d427084d509be136c404846d112a50fc2e885d92852225c426889109221c2215bc2b70c0e215c234880090af21b415b860708d22034a208445108e1594203848f06ae0d6442b83a50a4a447a436c2b70c0e112c424c46708d2203a423c88d100d112e1ab835908951fb618b921c856f1fb41ab8359074e211c15b80211dd5211e4238157286221c2423c359056e00841ab87ed234e0e9a3f6d43110ea20023f4c4a70159181e19682b702f6181c44b82b7094e493a303c81f0c0e137c26d84d509c220240dc82b70122123c1ab8359062e1fb443f888b108e3b6a303c4e109aa137c26d880908da225215bc7e9056e008c00e8021002e212215bc2b72862181c011801d0042005c438886d100921c6438846d09521fc2438c4a91045181e1ac924306b60d7422f81990d0e12340ab88710c0d21d6236888090e7101c2b2858490e3008c00e8021002e21c4253880490e350c4253886d88da221a430c6e122a91c26384832c90b712a4255888890af008c00e8021002e50e4254884988d2201206bc06101ad211e20383a50a7e224a3f6c35906b6211c95487ec908f3edc8fb889290870cd44ee87331fcd20d6011801d0042005c40247ff8d420d123b6c1b31f651c3e234880a8e13138426a84df09b6202444888970c72405215bc35706b60f7c442426399a6091e10b8db483d7024c82041dd839a07740f582a90b6a0d641ae82810ff21a940dd907f2162210c82c884c83d7216c0eec24704c2091c131835706b63904727835d1c9a1c241ac8e3d039a007426d8bdf0eda1b0438781dd048a355414382b7066207aa131c1cd0c0a08ec22684e109aa008426f87ff0bc6211c4248263042620d41ad835d1a361f24684484980420d5c00b835b10ae0f8c424485782f20f6c0564847839a181427084d50bc608ec2268021108e389c747821722763472423c44d0042137c1098d1d106b038c1078ea71ec51ffe22680210506043413182130ffe469c68e47ff821a1ffc226801d06ba1f2454380e31a351ffe226802106b6469c68447c9806613e441a4263806613e41ad835d1c46211c707424786ae215a0e6c35704c6073412387c90ffe215e6e584f9006621823ffc281013650c42e8884d10aa50fc3fc94290ffe213a3e4d28b048f0d7421d8857039a008426f83570f92393472a80ef09ee091a3e4c4f900660d7442b81cd0042137c1ab87c91c9a395407782478b7a1ee479882468f930d7442b80e10e723cc43e448578b3e167474647c9839a008426f835d1e1a3a340778247848e0b8c10741cd839a09940e7826710ae21b412f8023002e1f22436c1cf039a098c1ab835d10c2216c21f486186ae0d6c1ae8dcb1bd6376c41a8dee90b7073413281cf04ce215c226886116f5215e1ab835b06ba37fc7118e2d1c1e10ec423ce27106b3e845ef47c982fa0442131c26104c61c3601084df0419098e131870d047650b419882b30f92216c0f6835906b635846ae83e91acd1f26154886b0f911c3600e844d06ae005c1ac9115003a136c0f48287108e1494438824526c61c32131c84704c620d442b82231efd218e27c9206906b21b441a426384c60a1c1448a891aee20d42ec882690af0d746b784f9048a433c9034847889a211c7b0470986ae00740fc887320d1098e00e835704c6218c42b8a89050e21c438488739dd23942438c01d06ba3ba4745470989ea1674384485790ae098c2ce88708e131c24122487186ae41a40e48f0c90af098c2ce883510da215c27a886fa10a481a42bc35706b20d6c71e8e411aaa3dfca16885690db0aa411d81d3051220a4435c5f70541218e2da82a90a4a18c40fc88348ea30fa48d2875121c10776023850f03ba0a1c14480071b2d218600e8357002e0d643139114908f0d5c1ad8e4106b238f422288471ea5215e417884787d2391240dc24b05420a7c34392488fd30d5c1ad83de889b2abc2268a890fd2206c26a8aaf09b6150c3f4882d0042137c40080610fd608b4106481b903620b4422c1ef1ae5206e0fd882c8fd32abc41687e926511136557882d103611343f481f919691fa61ad8ca106b2326455784d509b6150c8fb92e9194d11361ac8c99155e0d7482c887f196211343f48c6b05aa0cb44008881107306e43538f1090372abc1ac835d20b221fc3f4881b10720b541968801110206e408c86a7271d20e6557881b105a0d641ad8ddb1baa172c7bf942d1e0221f240dc1f710591ffe2488f908fd32abc42381c710591ed6135933a8f2f099c78646e78d0e19f431746df8d5e4b5a34dc50f258511e64309059112d11161ac835b25510cb6196944d10f10cb623c8445065a206c2478491286d11e61ab835b0d361fa423c83df10d91a6e206840910ea47dc4374445865a206ca24869f066220e4a21809108f211143f44479865a511440d444b8a7e0e92222c0b3037e3ae4260432d88960cb443b869b10ae0cc441c833b06b60d740da8497088a12fc3c087890f2e41eca17444b866220e41ac835b0abe15a41fe886e888b11b43ff432d8dbe0cc441c833b0d3e06d424b943110e20cb4439813f0c7221144ee886b0f6a218c43785690f2e111422586e708f1218e1ab835906b64aa41d283fd0fd2149429f855f10ea10342c64845a86221c4198883906763b8c08c87fe8dbf0cc441c835906b6) (ReplayFast.packedGroup 6 0x4df2270c1c10b15137e29f8efc89ab1a742ad865c889b1a74330444b87762952222c52b06410d7600e86310bee0b5a1adc1b5092e4d6a1acc1af092e1c9a1abc6a5237d0d3627c92748673167476685bc8663005c2e8868726f245a2196c2f90aaa457a190c1c1080e159401042fd88d20d3215bc223046107f6493855b1255063628484ed21bd04562f98522816f005c324864d2745008e9c08efc80431aac7d84017856e113400b857f06ae0d6c386942d066208e407183df1106101c0114017864207f419082fd031a005c010811506b221643f5919f045a21f441d80b70ad2075411087070e36418ca18887e8643005c42e818d0672008415b85e7112620342f7811b20aa1b5c36c87170e5e0a340ea883d0ef60cc20c6c82d03fa20ca011c021056e073200ec6b32141005e00b82b7003a06340fe8022839b1ab426a4023822a008c19682d506b20d7482c8021056e2034449885103720464226805d061a4d0a011c32d064220341ac835d20b2224c08c82b7089a017401081150c0a07346c085f709c2008c0dc81370db21114397886504b60bfc36f879b11391116190880d06b20d7482c889302320adc226805d0042045430281cd1b0217dc125885120de0c34908889c86430adc22681150bee007400b937f00e9063603a844c80430c8415b801d002e063401081fd88960452010c021056e1fcc3f2880d26e610340df86a90f0e3c643d887f5285a201c2ac856503f90c8601083210fe61fec159832c86430cb40108801022a008415484450fe60c8415f853f22b61fe2190c1150bee008415482b70fe6201c40682bf0d5a070420385650ff2488c96e87870f62163429285e3062a2042010c3210042137c10745e7a86204522f1c6af25b1156605a84091ef649b2190c32d056a0b2c414832d05820b2c4138559065a0b2c0dc81150552092c5f781130bee41741ae833506b63eb415b8831106e1a8431c8ee30922204c1908285062a16d467842fd856e033417e4559865a0b2c386942d0ab202d44174559865a0ad41658829065a0b2c386942d055215647a987e7045a04542fb905d106e178c8ad81148bc720cc2b282b70a4a156c90b4559865a0b2c160882689b71a7c25f44538a56477a13dc1b925c904c634f83151efa3e647a5411582620454a25888682630454a258835056e09ec226835906ba117c08992430bca017408a81bb026216d42ef84532419135686092ba84f709ec08a944b110909ee08a827b0046007401080172896201223cc6a522f109ee19c827b065a046415b8838826306ec15b835706ba113421f805d091e04c40eecf8f26b504f682887c52321045609e811510aa227c40881dd056e0cb435381b9061a450a08ac13d065a3a5c08a809b0ff206e492087330f120adc7be84912456213ca238814822b04f41968e970e1e135427085e3056e045440790470e661e2423c8823288e22642488f7c88f3008c00b815702210d3608c917a822b1a8415b8115069a432c8ea434d89c2135426f84db06b20d742f585ed101241643fd41158b721a8415b834d06ae411c0dc90d30e5e1cac91886770bce17a42f686d90e2a1c8c2ac92f922f609bc0c48115099a0b9c385824888a7114ca27882688a70d1c40782c70ff10d1e16282d101350cee24b8f6685fb3d84226418d80e2113209ec13d031a0adc24b869f036a12fc3c687351fce0cb20c6c18d021a1fc20c6c18d021a208a0c6c1bb027a1a7c15b835906b60d740c686d70db21dbc3c291cd097e123c08682fd10423eb453f84850dc620640cc8687103a41ec23283ef08a6207a0c6c35906ba0cec82c827b021a0adc40f8119031a415219dd27703760adc0868133022e205a19cc2b7031b0174226413d827a0434412413d86b60d740c6813f027a226c7d68868831b0adc40881bb113e1a940c6848f097e1e3439a87811022077444f81bb067221049b8833086730cec35f80b3016e1c220c6c18d251507761ac835d0232045c23c418d83ba063442d935f111106360ee889f0d4a20440dd85b5056e20940c6848f097e1e143e38346831b0ce41988841031a1f2c1a3c34705a220da0c6c6a503760adc1ac835b06ba1e248bc889b14fe1214371813b03321a1c447818d08ca046444b43478d4a0adc1ac835d068d0ce635281bb056e0d641ae82cf06720d1e30a91090bda11e219cc2b70f961f343c4873522f20d1c93f830110d10bf61ac835d0bd617b4a1e41dd887604340ee427b859e0cb20eec2b706b60d740ee827b050636b46c7849710420c247d68818856f008c1ab801706b20d6c1ae82b70c0e416492194310d0e121421f82fd0222177c141828128760ce49588dbf0e1f0c5419643398c0e50c4408846d113d0bf615b860728620434a19860728620d641ae9059056e1384011835704b210fc75385b5148a0d641ae860708be0adc921868d06b6068420288470d0e121408985e52862416419c880f10be226404d88670376050411e828b0e3a1c640c68713107e45d417e833086730d641ae860708be0adc921868d06b6068420288470d0e121408985e520b211b435287fb10161fe43fe83390c7a08f48c887190e361c4c3ca91750ad20bf419887f48e131fbc222888e8c0f0adc1ab835d087e16d43038469109250fc2e885d9285220443fc870f065a41f415f87f28c0f)) (q (ReplayFast.packedGroup 6 0xdac258865512d210cc57d8b0b229e27724b4c47506d612cc5fc8b1712d12fe623a836b08d225525f7c4b308ce2bd25c1c475091e2e0a5e2c3e517022e5626e915297072e6c1ed4b238b3a1aea3ebc4b309622e548858bf88d2712cc2588b9f221630521f1c3f5170607c41f184ed091e1a2c3418b230d262f44333915c8d270fd42768b8307c607c45918475091e1a4c34586830d1e12d4333915d179e1f5c5e0836b0b2a2f14315914d17911f5e32a87d717912c8e17d848f16461a2c341848f05f619ac23a84b117de0dac1ea8433042a300457d4bef97de2fc610a8c2c97df09b45418bdf842a2f8a1f1c3e308ea0dac34184b30d1e019c315894d16c92ede4698c068bdf17bc4da4b6997a2420c5c74b238cb2451a58bc46915e92bae1f48bfa958b13d47c443e388ea123c36e83e290ff06e443f4aaf972e110c5c94a8796da099c5a74a6b8caa19645e74a3b8d161a0c89349dd93ba1b7410b8c0093bb2d842399148930f305c1338b9689332c8c6104475896228ec24c8a8715d627745578a6b130e2b140dd811908d212c435682c1227e26ec912830d0812468445889a9270a26fc11685eb08ea2602535ca3b13ba12c4557811908d22bac247868b0d06177c951866b05f62b1453591a123b21cba562d2af133d2abe89688f294d712c41658a17092625da51dc4b1147629ac5798ac505962a22535ca3b14d62abc584d087159224f41648a4a955f123c3458683183929ae2478b089477043451d849914d62abc04d938514b129ae53584b1038e2a22589cbc904da3082585cbfb08e6303a535c48f0d161a0c60e8a3b038e286a51dca3b096645dc3528499091e12c425a8a17142628544838a890bd604640dd8b0913a627dc18692252342466c23a822d139528ee24c8b0b021a070425991770d4a12c425a81c71e5629a45358a67123e17ac08c8bb708ea28ea585c48f09622b1458481c714952c263458683243d28ee51d822d118d2b16562849115952a2650e8491142d1df61668976893312640ab8a8709622a244ee8493036a2c4c4ad846924461e3439a91a3158912662588b0b09323d043b78af30efa0434557477da24a046423484b1096a1df45848acb080e0b04912477d8376124418d914315891266329848f162e2da45e5843517b6303c01984f901c21cfc3be849908e61b745fd4bcb891e44c25b4c68b0d0610f43334b2384ce2e6258bc48f0d161a0c2598c1d21452bce579895a961712c45438a8911e62fc4575848f0d161a0c234899f24964b7a581c4691f4d2bae2588ad595aa270424889ba95ab124c24b8b16955f12c49408a70930f12c44c34a89880e26f42498b12950f12c425a8b03092626da53fc043008a0b62523c011218529162cd859d17b244cc5c849dd96162fc24b1c4a70ba227a244fc68d0d0215dc2b9889d8bae18ba2f7cb231339146e2f792388147052428d837501450d862e986af06c1226e0098f12913300d451e45d78bae171c2714897a50e22567f98e9c91272bac236894a9123223c4b2846712c5223e2348b68911b2b94234894a9117129c851488981ea501a443c4f922c11aee27a86550d760d922fcc5f9023e117a3ebc60b02ea1cfc39d87ad0d721f5a442c6eb25f5220e20d8398910317d4317487f8232450a43ec79b0cfe216a42cc49510b1214608b811910a121e602b918490ef14f429b84e290eb1aa47e748718ba221b6357879a90d3024c7c648678f1a1cd49b8435d8a7e0d72432c0c70049217e189900c90bb129c337485b88363e7424e925e90b304fc7cf88c923fd215e7f984012741215620681bf1f2d17e622e8e9d0bf209623bcc63907020df428583e90cf61de47ee408181024a32428d1cb0d35173e28c9366814712a40a4851b0776028c1ee4017802e173a427c01727d1213600b93f09093005c9284847802e4f82420c017276520fe00b93d6907b005c9e5483b802e4f1241cc01727a520de00b9394906b005c7904833802e40d2418c01726f120be00b9208905b005c9c64829802e3f12413c0172751209600b92609047005c9d14821802e4b4240fc01724a5207600b91729033005c8c54143802e050a40bc01720d9205600b90609027005c79d4811802e3c22407c0171e89203600b8a469017005c7c14809802e3dd2403c0171ebd201600b8f36815f005c0574801802e3ad23ffc0171d6d009600b802489c7005c27147fd838e1fee8ab809a8ff30464356900a8feb005c770855527c11fce1dd867689bf1acc26f47f189e21f423f7c493205d1fae0dc93428eaf07543ab47e78ebe103a3f2d23b05bd0926077859f04911f8e01883628fbb14fc2fa91068f9732fc0f88ce2889b0c242264445859a11123e2c3150ffd1d4627887508f37190c962479583823c3a3c3c2d517dd1dee35692ba88b7147422d424d818e4ec2053c085014d047608e824c8edf1ab456a47278936496a38ec0831ea11c6607a8bca8183005c06040d9892a036228dc49b0a351c5e01987dc8e274c3c9e341638372058a387c2cf23c10c7618e91fc8e1b159490b470b859e47d2384c1fb26651b5e0d787e28d7f031c95a4677817e1bea110cfbd0e060882330c5d105c1185610e91168c0f177c9d245f3819a08e22f6c6b10b2917a605a906a8bcf102480645e39a7a07c46fc458b997e07bc61845698596) (ReplayFast.packedGroup 6 0xeac0e982a5087a2ac41fa81f315a2184404d828317bd0ece5588475091e12cc1d985270ce610fc1b5894d0f3b09ac610467389320ecc293826104be019c1f1913301ee35f4a038b4e8a4f0ecc1f1848f12d62efc21f826716250ece1f1849907ea44ac24783b312d62efc5d38b810b2e2b121d9cab107c612641fa912b013604342768005091e069425983b317022e0c26c85970ce625343ce91010a4e3e040f4479d89320fd4276879f0f3a1d043d68175217a2f921d9cab108ea12c41b583b292db29442488a5692d711d41b5849907c606a40d286830966065c0cf868f0c6623e64a68bb28f9325ac1f1868f034a126447c83ab03a60a941fa84ed000a019c21e8435000e2d4c5d38bb1171a0d3c0ba87c90b3e1ce46118bac92d70f8c34781a5093223e41d581d3054a0fd40f88005156210f40038a6b0c2225ac04d8261172200cc0c9496b91f212c42ef896c91f32dbc585848f096612c447c826b04c22cec5d148f989320fd45b781f916161a3c1f186830c5a13b42588a8317ca183404d810d11f2124c4b54b6f961612641fa84ed07c62e9c5df81750e7e1eb45b78b8d04ce167489585bc96df123c89e4b3ba21610fa58bc27711112c4e8998b8c961711d41b584990d1e0f8c341862d07ea44ac4a94ab189320f8c341868f0c652a467988244950b043442947bf896612d44ee44998f7e12624eec515073512661f18bf913ba2eac0cf81a9034a065c5d9849916e21a3c1528683150a18bc21a800717622e342218bc5214e422a542c3e313ba067c0d481a5032e300c5d949dd8932277454883e30d1e06941528b0b20de2a145584b0b8962253c2488954956312cc9144a9187c61a3c0d282a50d0612cc4a6862f20de176425984b125420abc2348a9093bb12645bf8bf917da0f8c34781a5054a07b45588c2104d613dc54189dd17b52b461f181a9034a065c0cf8bb3156310f40038a6b97b62e6427c826115051ea63d482c5057e24ea3d4c905058227d224cc7a91eee1a3c1f1906f16de042c3d48f77215212623d4c4fb14d512661f1819f035206940cb8499176611d424786830d1e12c4317906f0bb210f45b792a107ca05e41348bc889330f8c25b8baf167604b49fb890487c7126425984b507c603143df8a3b17ea13dc0e982d907ea2ac430284b117e6195456887a90f5a16ec35d859b1726442c5f54ad1893212cc25a83e3018a1efc51d8bf517e619540e982d907ea145c53585430afe13dc2ae86dd0a9a2f9a3dfc475091e0dac5fb449987c6074c3df849907561f5e31382e089330f8c23a84b3096a031424c836b0fae0e9a4b4cb0b17a209945d147d7891e11d424c836b087e0f8c07b87bf006e3db408885bf81423f1a24cc7bf07c61a0c259868f1476126431580670b7e253403383e31476123c345868316262d940bc8c048b7f123c3458683096612c404d92a114ba297c335846709262d940bc898489330f8c51d87bf09622f2c9508499096a12c41f1828f1d56137428b90dd00320f4456884330b7e1f5a24ccad108660f8c51d8bcb096612c424c898712d2110c2488aee95a30f8c51d8bcb1562181423a848f087e2e04899859715a22dbc58b8ba304ca2f440bc83e4962f13dc1338b9102ea1cfc3d69137173d2b461f18a3b17961efc25892a094d7123c2698a6a95630f8c51d848f1eee0fe4535c4fd170128ee0e983ab09f6189c7bb47bf8f7e0a0413e8a6a9387145c2a147bf84fa1efa47bcb1712a91efe3df848f14761a2c0cf84b10502043413988f705f22ac460a89c318422f6c5cc93190d75270e259846913860c045684c15821a123c51d847506d62dba3dfc48f14762f24140827317a22e3c27b86bb0f7e1d040ba8969178129ae2478a6b228d303e00290e896572cac1e84c058cce2dba601c4b312992fe625984b527b90f8e1f1843d08ea123c5fbc6dd07b50ece1d98af897bf0fd40c6879f0e8242345ef8bc097df30545e28bf2979f2dcc0f78b34965b2cfc5968b3d178b110c7674b7d96fa2cf40f790fe973712cc5cac7fd24652e0e2478b810b2e30845628bda96df3d1c249849113692c2e133826d171d1f5e25984b1180e301478b8bf68b7f16fc1f484b717f516fe25884b515ce12dc58543e387c611d424785bf0fae2fd45cd8b6e8faf16fc341868b091e199c1f1847509ee1f5c5c1836b17362fcc219865517d62fb42cd8bef0b761ee476487670dba2f9c239800d877200349634b8388ea123c5b78bd28faf16fc1f18475091e0d7c3eb865517e62dbe5e28b828faf13dc0ba873f0f5a0d7c2df83e3091e1aec21f8475091e44cc5c98b8318522e541f246bb89ee099c92a45bf93ba2f3c5fc8351091e10fc5c084112266165c2df850f170e2dd45b7803304ce1aea2dfc4f70fae05d45f18b9104ce16fc3dc86e90a9a300636e8bd48faf13dc39c873f0dd21eb42df82670d26153436e87d697f327741a8848f171230b45f2850f25f205d439c8b810b2e2fe25e7c9dd06a2123c5c08597179e4be432a8b8917ca143c0ba873917f31ba42a68c02979f123c4ee8b810b2e10fc20884b3185a2f8c60f86930cb200cc1338bcf1e1a09f48ab49dd8d061a2c247866708ea0dac4ee8433182a307c2218bf912d1277623a836b0d061a2c247866713ba30842198969182e110c5fcc491096612c457749dd88ea))) (q (q (ReplayFast.packedGroup 6 0x3840d2cc1f17b6067c10b8b6480c700141fa8bf917da011401580ed03e62d0403280d116ca4cec0cf8bda800b03b425a800514fe07ec58a84ed0d8a1bb406686b90a5e15fc5db401d870200740314129966e00cc094406381da07cc5a080630b6a13dc2938b3700660d8c99d87390e7e3cc43d6842f167a166c8898129034a09f41398b35165e0c2487641a58c0a12cc3fe406383e62d0421d8b48803b12cc0d280ed0702018c00e87fa882f0e9c28a8540834b0e04031801d03e62d0421c82730966069434784b505be4fec153428f89a6150200ec28f003a11bc2ce859b03e62d042178273172d007614781f316821a3c140801d0872105a237c6050a4e03b4941802b09ee1262147c60501da0a3c313853f0056149c20b84f708de291424cc5bd0f821bcc0e881ef1faa1e3a237c6050c4e14fc20b84f7005603b41b18f0d0e7e16742cd87ad0b82194c2378499042a1a4a24ccbc722662e3a237c1f322962d0220bc0ed17ca4cec0f782b717110a3e341868f055e18aa031c1f316821a0c3478063180610ec315406380c60a3c0f984b30f9e0ce655b846912750a3e04881a90966065c19c40638702105c14781f3168206a40cb84b500c612641f4846f16b22d7407483d3275512660f98b4116be067c5eb446f83e62d0425884b5033e2f345ea4417896612d4446419f87b2464a031c02d0702300c313860501da12cc25884f906c61cfc3d6806316da44342de4063805a0d8c39f87ad0e861b2c27c83811806189c302828f008a018c20b81f3168205ec0cf441781da12cc20ac46914b9067e076868b033e09f413982f913262da2031c4b5129607cc0318409131d0a3e5fc81a90966065c5f4828f16b60ce607480d111aa11a4453428f97f2149c5e984f901da4cec0f78b7714762fd41118ed11e9e4e74143828f0c0a0ce45c943e380324eda1d9c02b03de1af21c0c1f316822ccc07684b3096a10ec21c8381174e4cec0f793fb16e10e060d481a50d0612cc0cb819f0d1e18bc47c437d89de2f8a16cc40913f107667b782a6825303b459b8f0d169103b6281861501da076412f81f3168210e40be8673055e04a45a48b370f9213dc5bc412981da076412f81f3168205f433983e302521efc5c9888916b6085c5f9412981da076412f81f3168210e40be8673055e0ecc0d286830d1e0fd4315806705b2074c16d8287054e436c4448ebb16b21c5c3ce40ed8a0612640ec83b307c6097c0f98b4101da2e5c59e817d0ce610e4444912900562f645b0801306c6019c39c90fd1d762df410e90ac81db140c30a874d093203b41be81d903e62d040be812886fb07cc5a083f516ce10e459b41298e9a18545e284990a0603b41d983e304be07cc5a0867308722e4487e8b7481db00cc1b187390ece2f1422181d907660f8c12f81f3168205f433987e90b36105c0058381000a0fd40768b2f21fa2cb2076c44300660d8c39c87670b36105c0058381000a0fd41be80ed082a1cfc3ba87ad0e861b2c5e284f903b20bec1d983e304be11bc094860921fa2ca428586051735142e1c0850d0a1607cc2dd46098702143428581f3164e11b42ddc5bb0c721a7c3c9877914f111be22184b311ea018c23784090c123de23f4c2af07660f8c5d18b4917122d9c87e83f48e9b140c3a28739211a1d3c360874d06a20abc0ec83b307c6097c0f98b4102fa19cc21c8be5166e2e4427b859b008a22245ac806721fa2dd428781ef0dca076c2a5821d247d1f268b58b390f7e0fd4305818c8f3b2fd45b687bf00cd18561f18b9901ea07640f98b4102fa097c92c8b65042e307a281c50309320abc0ec83e304be07cc5a0817d006e0444894843901d62e8c5cb8b910b3613dc5de450389320abc0ec83e304be07cc5a084b502fa00dc894843917462e5c5cc8b91155e110c01991bd228242241fa850303e2182c0c941d9855e07645f88bd083b309b45e4826d0f920f8c5c7879d0766097c0f98b41096a076401b91bd22522f0c0bd843916aa2f0401783630e721d145e28b73009a43f20ecc26d03e62d040ec8439178107661368b3523ca1ce475d84f707c62e3c1d987e9050e0a3c5b98bcf0086076430a90b48fd30ecc12f82d68f930f8c5c780f504be07cc5a0806716aa05ec92c479d8932305c1368bc6893307cc2178b4087670ecc1578bbf093209b45d2449987660f8c5c6825f034a1a3c1748ebf18360a9426e8f5888eb007c10743e384760f8c24c84748ce70044537452783e610e45a0449983e62d040be843b085e08ec12f8267130e308421c8be509f200cc24c8a8724b2006c3df8bf51f422d1a24cc1f3168210ec10b8c2c88eb07cc5a0843b076611d41338bbe88eb019c0f98b41087608ec54381f3168200ec0be8ea101061fa21f1c2af12d10ece15782a907660b1415f82c70d1e1a0c317894487670abc1f181f316820ecc13582691712302c5e8879d08722f9427c803301c21d0c36593eb20a62d221f1c26104d62e8a1d9c2a90d1e06940e982a5055e098412f826b04d22e8c5e883ab85d23afa157c1f308762d020f9c1a509661a3c1f184990f922ac41d983ab03a60a940f98475055e0b141648a9908d22b4223ac3b307c6069424c83ab15620fd40d484b3032e067c5d981f1246507ce1d9843d09320eac1fa83e303e64d345d341f387c61a3c0d284990766) (ReplayFast.packedGroup 6 0x507c5084b81a46e50342eb82d696ff1abc30a4b7d8ae20d04359882d07010b6616c88b293d70ad44f54b79852e0e025bbc0f1096917e677985f896eb19242714b73a05a17f42714131892204c25b8c40915812dbe0dd88a496db408c23d416b85de05ac19745ff8bfe17ec2714b6b9072122a1b3c03d06cd15e62bc857516d3211c91b4b678aa60e0221bc4370c612d96177815496c3187c3128380824f007c0934b5f84ce33425aec341041e1ffc5ac4b5b8a1a3aaa5acc2ef035516be2d7865095430c7c4a349a393460c1c5504b4f969e2d6471b860f1c512d6630686111c592d563ff839496a748bc66e4b4f9b8a37043058dbc969b36ec6dc8f731b6d0cb6041832d0411205630081250d0620525a4c5d3168f1abc3344833829606aa0f4c1e9106620040d54b4193a20c6c50841638d5a058a59fc4f1167b168c3c54b3b8d0e19f43164b1396722c4c4ce4b39862a0c4c4da475d82ee05b40d54009881e1d743a28ec900121ba259bc9b106262aea59ad1ab06260c544bf47498e92103a599c12703551f9e39d83e90fcd2cbe07a8768965b20b41f94b29a03a0b7a593c5a109c52c4e18f8abe961713ac8d64aeb89d644148d24747808614243a34ad199d633a41f48cec956320cc0d54aaf81ea009254cc0e501ba06aa543c04924592a0e1b588d294ff13b42798d22898f028426340af815e199a263c5d9098d29f641e87de94f3508404d4a7387a229be41c84888cb7196c32c8e8894d71ffc22f4a5d8132009252dc83b08b9294634886850c5d29162fa9244947b211c1b149939cfe099c6d240678872019a3b4c50d04b106764c98019067a0d0410440678ed2039c0ce80e32132019c1f048118b3636320cec3a30ed206740719099007220441f048878b2249c23efc55307a10bde17b820e8f230acc0ea88868ed30e8c03b44cd8b3a13323aac33d016e0e02277c7df1fa2442a266c4ef0caa1e4437487a70f72157489b857f23f50036277854d06a611cc2cd8791099a1d543b4800c947708544d7c2131a41264e01c898f874601d21e1c3c3090d261e66381ed19b925ae530840714b525a624b8491135d053e0a7894b8296009247cc43907c123d627e83a327a200e443c48d58c124a22453c2ff25bd226640b80e890cf219c8e6488f8386140a443c1ff269e3caa43cd3c700e52046073847b00ea12cc0a98f48901b283445a93c7268d20167b283de8feb106c24d9070812b00dc078827d0f3a00940ab807b01291fa611193e68fb7015402881aa8f93066c7918e9f0ae6100a3e1c04b00d6012425847c181ce06aa3dfc2f303551eee0b281aa8f3b00dc1db40c981923c9a3c7c46d0d4a486476e82bc8ef3022c0d54775a3d22b7a3b2c1ab10660eda3a6c601024a47b4a088025102e053c0d54005800a21e23a5c00514791c5e00288988b9f00142e746dd800a1fd22d6c0050b590a6e002829a8d7b001461346b7800a1f0a34bc00527151a4e00293de8d1f00145fe468b800a45fa341c005252516a600285a88b4300142d04641800a4a7230ac005274d182600291808b7700148ca4527800a3cfa286c0052055142e0028a7c8a07001482244cb800a204207fc00501fd12d6002880c896700147a644b1800a1f6a24cc0050c8111be0028f5a87eb001479943f3800a20121f1c0051dc10f2e0028f04876f00141f940f1800a03c2079c00501e50e060028696835700140d5437d800a16a48e04363905a18ba157c0350d6d07ce2008ffc81f70fa40228765081d03b627485bd222214c2033c00527ce02f47a482110aae023c07481ab044e00e47a6802500ea03ec1cf9071278e0f42031c0051e924f9c2ab808f007a0f5478a8fab23763b4ca01907102a6070c53e9022800b03b410b8c1f00c603b410b803109f2038439c874503e62d0421784b5000a03b403391bd17de4ed45c340ed81da001401a81f31682038c1f186b681db2dac031803309f207cc5a0842f16c20d7c07684b106ca1cfc10a87ad16aa10ec0be86dd16da0f7c5a691128013132c26483b700120dfa0d4c46d159d0696583840911c9018e2938062832f182c2218b0e80c7018c5ed412989b2134c2a14063855e0014341868f096a018c31591bd17a62f5c0cb84b5000a1a0c157868f0c5646f45e9862f0c0a2f9452280ed02520b547ae8b75173a1d2c3d6837d0b7904a607684b3096a24842348a7280c7001425a8063237a2f4c5eb8129032f0fa46004129896612d44484063855e2f9452280ed096612d41fa84e90c1616f43dd86b9181e018c447896480c7101c5eb400580c600142938b36800b018c59f800503e62d041af82af1692183c217806316922cf42cd812880c7001415781f701da07cc5a08063025a4cec0cb843917c9065e00281f701da4cec0f98b4109ee41d41d9804508721e3a031c00503ee03b40f98b41267610e45ed401d8b36221a002c381003a0014031852717b5018e59f80ed06be0e9c1bd908103de4cea002cb3f000a0fd40f98b4100c61bc40cb81a501da218c0f7915116fd065e6038b3f000a0fd45fc8bed005607cc5a081a9032e12c425a80cd01d202440cf8bdb09f2038439d875f06c602841eb8c1f17f608541f48ae713563ed42074363896212d41e58aeb15b1018e6038b3f000a0fd401586c90e82018c0f78b7f1476308427b81f31682)) (q (ReplayFast.packedGroup 6 0xe8c0ce803d0a7614d43c5c5930b2208b4849808322be424426e8b750d8e2a6405d894a8d8f1ffc363473d87ae0204042853b0a6a29f45fb46c79002180a2aec19d0d8e225a22dc46d185509267b983e90e91051e10a84f308b606748498083045a424492b93e711f24ffc8af85550a96225c2bf80cd04920e9c06e859301ca149c5fa82ef0296054c17981470aba2a9455381ef1b12099c5cc8e0508760f6a2aec0cd1a8e3504694878b0e721cf43b387a70aba12dc3298d49095e027c012804107161f441be846921163512124c21509e6116c0ce9093045a424492b93e711f24ffc171915f0aaa13742a588970afe0e9c06e859301ca149c5fa814b02a60bcc0a3824905de423463a42498106424c39c873d1e621e9c2ae865302d631fc62c84b7190212bc04f80250716180c1be8287049231f25fac0e517e92fee6238c4918962fe6019899b8fce0d92363c0e3074d116e0ce889701c60854279822d27ce4ffc8af85550a964244849857f019a0e9c5fc802b08b62a9c0f7804304be019494a8b990d8e37f405087a713360cca5ccc9f714360b0c4e5445ba12608b4848915f0aaa4f9c9ff821517f2350c5cc82ef0a4e010422d8a9897f331ec1778bf781ca149c5faca99000a116a5ccc215045a495c0668d531a864a5406e859301ca4c4c5cc82de843f2a9c0f7821e957b0b441658abc8f4b1e942074bf387d22fc62d1908c972f09ac3624ae183ee09ac97f4aa5808607bc94a49a784fa0b824cdc6530ab923e6071819c912f4e740ce822d22bd1f16027936c840f25242348ada834f03c4012419d845a16442c9820727ce4ffc29c85330a7e14940d382a90c422dd410585550c2a0e040ca819d00ba0f7c57089ca834f08b42c88593040e4f9c9ff81d50a7214cc29f81a713324da43e28f4f125e0da45e08bde8f8b18542aa88968e0f085c67f444191f23be20eac5330a7e2f341c985f50ea9069e9f385330a7e16448d8806707be069c56c8a05262a11045f641a7a7ce0f7c29f805d0a4a2b645028a3f1566402438381a70dfa1cac98a81ff0f8a11640ea8ae3172e2dfc5464991954a266c4c88309134d2fbe4a68ba70a892fa6365874321192f3e74e8bab86d6428a59fc06717c223d2570ca3f15661e445464897867e138c2ff850d24d1212602788488e1f238452544419756376214cc3e9167d081e11693e727fe110410382990a7614d42c985910e1e225c5708ffb0552428c4e5932517a2085c0f78cc8939727dc509911b13952b8629d85350b261644774829700322dd41044897867e180444b89af8aaa0e02387c22d27ce4ffc220820705323fec38747ab935e38aa3abce7d042e3442387cc0921462f3a14ccfe113324f9c9ce820b041a006477490fb253e4e74292829905c2092c15385e50d0e17fc17c84fd05f60f7c5708ab30e1e252214cc369054a4c742ff84fd07bd081e11693e727fe019c1ef8ff701be039c22085930b224c745f485350a7601ac03682072022428c1b4420797320b8414c824b16ea1a1c2ff82f9040e252a220c4410eae14ec29a822d27ce164c2c8857f0f663fec16f87aa97831e3c99581ef042e32fa3d5cf4f0f562f841b4899921462796219845e8f570da43c78bed1fc206549f383a721462f04a058f2d265613c43c5873d0f4e12dc3d58459172e0e0441d854b0aba194c0be84ae8f57085c670478f9862085c63844418eae14ec1168f4f27ce4ffc2c985910a4a15fc02e80e701be019c8de806d07be1ecc16f878f08821a4622c8dc30426339222cc215042e3352220d3e707be0da40e386912146110422c4691813611b448f445988c61a445ac4441972e4f9c1ef83692146068c3ff838108b220ec2a58207050611023d1c2171ba1110612f8441212a1e8c6fd8dd1003a37b23d1d2f90aba1e8c3d587450e8205d46988ecf1b8d1e3e4f289070f1e286a5f6ccdd17d7085c6f34757845a4f9c2928beb13321ecc16f875709fa15145d3894d06d11d5e1ef875697d708b45f4d39d23a52f9e0e689f497cb274410fc9f5140e2724186821e97c7022c0124bdf920a11a45044bdb80ea474425982ef04112e6614c833f172e0bbc5cc4bd9a7420e4c1ca906697af48ec9d08e9c97ab253494f93a124750a6619f820b0d6e155414c47bf867e1efa5e9c8fd12060b0c4884bd1842e30f23dfc1250f7e3bba5e7d31d06d30da46f94acb9f5e08549904aab920e286c43389f68eaf2a345028ae1147e1d5c4a446038a26180a4cdc2ff062a266a54ecaab153a0c245654aa586260c7c1838aa4979b082c10484d7250919a6358866897970c3418c831b134d0c164b08937060a24c25e4c955127623c43f6894e978f07345594bc58116471a5e1c2e904ae13748b74bc1907a123422a8380977f070c1974bbd883e117a5dbc90308d227ea326c64d0c9221da5d9c36b23b52ec67bb9066975f1a8c30c40818076020205cc0b910252eb634686810c5d2eae1f48dde820304047774ba78a2a4e7a5bac33d07020f2c5ba4ba58d22068c2314ba3820e00925accb590d6d20d604b8834972f15545cb4b9fa3ba25425cec68301592e6e2b5884724e5049e00c8126973306ac14cc29907012e5e178820a97270efc37d4b918fb6078a5c7c68705da0a9a5c6c5ff07012e26197813906512e1e15282a704e20b825c1d22913ea) (q (ReplayFast.packedGroup 6 0x1cec001c21519e633ac61981fb000603ea382c2e9177e1ada1f5c78f17da085c66d8cd919c629fc00183f083c7078c38283eb045a1a1435985a381ce0b8416f85a31d3a09f45d587aa8c07345c1098e1e8b4700e45ed929f0f55078e38283eb0072037c073822d0d0a1acc9f381e31a0a376410987b31c1a168c5ac8125175639920f1c705028e0fac116919f0cfe1acc2bf875f0f16033403581e31d3a180a0f1c7b303c60fb23c5c0390f564744960475f8e0a0fac0a3822d233e1acc2bf80df01ce1a140668b5903321d7c3c581250c07180c5d58e711be63a441f481f90f4f242451282cf13f1180e742860317d91e2e3d98b9107d91d7e342803917b51cee10a8ce88e0b15fc0a3822d233e1acc1f58705042e1cec3af82df179e1cf23afc2df253e1cf651d8cee8e7715fc0a3822d0d66467c1f589a70e0b19fc9f380090e0a085c66c47058072039c3d98217042a33a42d18e9d17563402381c36b263900261a880cd0e062fb410b8cdb19c629fc2a683e90a0e0022381c705042a085c679870315a207e45034707842a33b2382c7b300720bec38187d51fe2133c22047038f663a7410b870317564c746848d1f07c20fa40fc848f1ece27e2381cd150c071d5c0fc92328b471a145ed43ed9bce377c1248d3c87d715fc0a3822d233e1a14359819c85df402438183488443332c1248d0a833b03340ce822107520bbc1f58e6685df4c1490582ef075213341f5d3e707be252c0fd8a0485df398465683f11d0908860ce9305019a039c06f81d505de399c6828e3f27ce084c8d283df1cbe1cec3af840f07da0fac1d2822085df4f9c066930503aa13341ef82ef19fa2fcc68642ef84260e9417744cd9a46396c9f391a50fce39ca0eacd171cc23924742850715d607e40f88bed1ad601340f190e7052a1de20ced305019a085c0ce83a9186a12040ea8cf71a0630dc0fd855c83ab085c10a93e707be0bbc0ea4481842e1c1c61d8d1507e307ec7aa419da7ce06721f7c3d109020f920cec0e701be06741ef83ef042e0854674931d134e3362110ca3f1566088450243ef842e085406681d505de01ac036931d139607240f883ef1fe2078c37a81ab052a335c4cd8cda87df33044cd8cc485df2b6451f8ab3140a0fc41f7822183e208820eaccfb17f2342a0cec217042a1c1c67c8ced1a2a141c0198b0b03f207c45f68cc71fe201340f184d7052a2f140d5408d811a20e41e84147845a4f9c0ea84cd233e0bbc0a3822d0a7e1acc0ce80910afe0334849808327ce4a448af80e30aaa18541f183f51e9e4cac50389c913ea402438287d1140a1bfc0cf80a104363bd459c44cd85de051c066819d045a39840718591195a011460686b322be155430a83e307ea3d3c744932b1bce13dc5cb42ef845a4f9c17744c78b460d92177c2ef03ab051c11686b327fe16440ea42ef85de08b49f3435387aa464a177c1470d660674116859121260bbc7a785f70eaa4242177c2ef033a164411688f9233e08540a385330a7e1acc2bf80cd06a6131c015821f099a067c8af85550c2a0fd44978d37096e34e2266cd411a9e354438e80fb07ea3cb2263c0cd098e067c8af85550c2a0fd44978c6b096e31b2263cc8b188e09246444353842a03341a9821f25ee354c6a191930e3a131c1fa8d6d15c234d21a9cc8d033e31ec64f8c97189a32a484886dd05d20d4c2a6850f195e133462d42ef8b2208b447c919f028e14fc0ce857f019a085484687430de60bbc2ae81c70c0607dc0f7915f0e7a15541fa8d2e8e7b07bc0fb860521221c7417483e307ea34fc94d8d268c070d7c84687390e8a00cc5fd81ed22be180c2aa83f51699180e30290910e3a0ba41f183f518e646cc62b455d97ca0df612f933a85df00cc10a84f305de087c97b8d43216a1c741fa931285df085463d90910e3a0ba41f183f518b632bc98990a4828f15743d388970aba0e845f081470afe0334301837d05dd180e1f383830c0629f4207875f0e7642346ac8e5303de48ca301ccad17e23252177c0cd112e051c2ae8be107420bbc0ce873d0c0629f43c58e53096e395a3c5d3af1aea12dc6bc4603995a32dc25b8cb885df225c2ae83a117c2051c06682ef06fb2d2c5ab93af16890bbe2ae8be127fe1f6c3c583db033a027c04c80a1019a225c0a3855d17c203942c9859101ba08b429d853522be424426e8b7517ea052c177815305e60094020838b06fa180c1438a911ab2380c0f784a716692a4627c908d275e42d439c8d2b1ae2071c548478ba7fe1e2a53ece49264e4b9c6b5478b833a164c2c8822d112e1e2c2ae47db833a225c0a3855d17c20e849ff822d192a423439c8f310fb6026404f80e50b26164406e83a10a7614d48af909109ba2dd45fa814b05de054c1798025190a31741c582650c060df4143824519651f6e9ff88970aba06742c985910f1714ec29a909116ea02045fa455d833a039411688970aba1e2c0e98feb16961f6c1b580808f17067444b85350a76038c2ae803d0f15252e6568c9d192a2fcc65247d18ea600ac97e87d100ca1b2c3a1908d1c7e390c1248d588fa3072c0f78d591abe35941f48b3c8ea7315464e82491949051e0a387530f4f08b47f94753828e225c0ce80830aba00f406e822d01ca3ba484880550a061e9a1dac40f0ea60ed23d3c36b0159051e44b814717c2) (ReplayFast.packedGroup 6 0x33417080fb012a097c0e182090416264400c84d707363b9414d842b1de2502a14dcbd1154e351a14cc147045a000c2ca867f0d621acc0ce93e727fe078c4cc8ff318de0a943d9836904a7404ca05422198de0a9415d89ca83c726647f98bcd03c602548db41d5a0221eca0cec003009e051c07385950d661a1433e867f045a3fcc9f3800927fe0e7c1ef931d1396052c16f89a701f60664092829107360be4801414b842e1f2a07dc6b7012b0a94a0d82a680531ecc16f878e8013000c11693e727fe46c426b91d28007051c0018595045a495c004400b8066002a004c147001202540018595045a15fc06680fb1cce341464e802909da4a443a380192606357a07dc147001202540018595045a15fc06680fb02964f9c3af848082973a149f38752812b00240a380030b2a08b42bf80cd012a4a4400c93030296139c10b8cc3053630da0a5c2171a0502560a3822d0006165404a80fba606006494840958afe051c1168009019a4f9c10b8a7f0296025407d8249053230e207dc2991875025614c8c2e8013051c00185950ad61a54116857f019a039c06f933f001203ec7338d051abe14240f884ed042600bc948852f1c1a00643cf87a1247e1b343798d9d1dce098404a8dd881f7051c11680030b2a15b4948819d028e08b40018595001203ec9f3927d03aa051c11680030b2a1a5400485a301f5075601c933f0ada1a342bf80cd07da4c743d992690faa094c1b6880881f700240a3822d0006165499f857f01f6399c6828d5f1c7e00c411040fb828e4c1400480df01ce000c2ca8695045a15fc06693e703aa133428380fb0c0a14b43cf87410ec6103c1f492008013051c11680030b2a15b4948819d028e037c00185950d2a039c004822d2522022c0d5927d0ad615b4344868d07520b7c14889a705f10ea610b8cd9042a1ecc674923f24d10b0e01982218a12002a004c14700061654004822d0ada4a440cecb9b23a1052e1108d148013051c11680030b2a467c2bf80fb01be039c34a86890d1a4f9c948927d0012022c17081ab05be0a4413e82f881f715fc0a3822d233e000c2ca86950339011614382d6801707c45854003a33e051c116857f0cfe1a1435886b30006038c005814b01f6327473380e501ba033401584ed03f61d1c6af804521222d642818b351c1903ee0a58c9d1cce039406e80cd005613b43a38d5f22be424426b80fa843f0b0c4fa414b81ca037406680832122087c1f583a9007a07245ac8503015a0ed40a58e34875342441d481e3264201145ac85031626071c8ce43eba2be135c8488083019a03ec99081e3075200f436287b31bf20ed62768298843f42448af84d727ce020c07280dd019a252c01e821f03922d642818c85029602b210fcc710d8a1eca005c57f028e08b48cf867f0d0a1ac4359800301c6002a022c29505bd002e07280dd008a002c848808301ca037410a821f076a07ec0f183a9007a0724281836b17390ed68ae8e0a843f0aa48af84d70106326c63b8b591daa0724624809f03e2272a0a5c36b1625002e8af84d70a9642449f3808301ca037406684f3042a002c10f803d03922a645ac8503029602b401283d90176074c14c83eb1c2638bc1f483b509221e9214cc02b07e1087e10a93e70752087c0f181fb07d6157476a8b591c020a64709455d9ac60a646ab43eb9c3a35a476a8b58801708548af84d721224f9c04180e501ba0334005803d07d6072454c8b59029631ec63c802507d201043a4877e8393200416f400b842a4f9c1d4800b03c607240f8855d1daa2d6463d8c79133631d22aecbfb1e3901168af84d72122020c06680fb18de078c1d4803d0d8a1ecc0228d331bae3194177c4f3053700ac3a341e3940e27244fa82ef142103ee0f2829b24d101168af84d72122020c06684f3042a078c01e86c503ca31bc02290b90f321d143d980fb00561cea07dd3e701f6319c7b98c4281f71ecc6344045a7ce0fac02280fb0ab91b16934829b105103ee015804503ca31bc97f8ea901f637722aecde51c3a07dc5ac92ff10023aa21f5d3e71906328c6558b59049220047368c5283c70ea40f183eb005607ec39d43eb842a0fac3df926904960ba45f287fd18fd0fae99b81e518c631bc2ae41e3842a4f9c005821f03c649a4174829b1a95078e99b81e51a75002e6498ca317f232aa001c6b30d62051c116857f03c60fac00189990d0a03343c58e671a0a32740fd84ed240a084c706870505be367414382e116f6097c734800b0d891e2e066878b1a461d7c620478b819a084c170825f0f161c2413e8e348f1709f464247539ce609246bd44818ea632b2001c3eb03c6051c11686b10d6615fc4cc800309011d1e0fa874689031a140668215042e33a461b8d030e0a00ac0fd8ccf05be0a1c1708b7b04be341c97f800b80164342001d3e7019a13cc10b878b039212044d380028f17085c10a80cd05c2097c3c5804525fd1e2e170827d18650fae0f18147045a19fc34286b10d6615fc1f580cd0f1626649f387d105461c1430187db1a0a084c70647db8fb607dc0fc8cba8fb748143ed8d23188229fc7aa47db8426385407d8c848f171e2c6ec47d1875a4cda3c5cc711bf21d7e276920507e10fae0f18147045a19fc34286b10d6615fc1f5473b89ce3d521f5c999019a4f9c1f5873b0e0a2ffa39dc2170e0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd444d80a8853717dc14d4195a3e6156c0ca4127815a049c5ce49a398223fca419c8330049225e01280f981f2225a4cbc997134529de14a876493c323fc1558902843f087c4e842c5858a2782536c92708d229da12bca6d04ad105620a891c84af247c1658a4a81fb081c5e340099d4a169c07e80f90012095a5b3c09b13a214ac5304b0b8a9e0f3a496c95d161a11ac58c42bf858a0afc156892c8c5b1abc3164b058c622eb45854a6d858a0afc49e454f8a9e2d9a471c54f0aee2da246ec8dd11c610245824a6794ce101c5364b5993aa101c4ed496983c60f0a47cd299228a1ab409a47a991f21ea44b48a4881f703ec5e98b59059e49aa5acd41914012d365bf82d6968b199433e4b3d863e0c4c52b4b39a39e0b5a599c5550aa22d82596c8a9081a257257dcafb27cd19ae357866a95630cfc5c6480986461ad21acc90512ea28441ac89ee832b20240ca496f89ae134426e88049287250c4878ab113fd250e4a1896e961f135c26885429447288c4b3497192e22b5a585c3a1278d2bee8118ed28cfb1a1c33e862a95d71a3434485b310390a3e26c828e95c320b42d94a9b862e2a6a422c84526611cee037873b09c5288e2038890917322e4511840d11712b66214843e95a320742014ac19432103445b4abd937a101c4db4ab1859e28d2227c44f26692aa64de852b137d025612582f90d0e0252552c5ff10512a4645488e508d6237a545c15d1d3929fe7b68a3e94fb29a408c891e8ff3292c53487f9123d28fe44d803700de20a48f791ce8eab1acc3aa47c380321f0a031c21100c521a618988689397147476148f5859e272a415c1b510550f0e47a806682a305441e14a3b87424f52516c11f254911be0e9846e9087125442147d9862a1f624f5c31303d5198e0da8662939711ac5ee49c988d64e42338c1f50ce126d64da8409160e11b44ab49b5915211b4472471796e223322acc17702da1c5a1adc35b0d4a1a7c58e435ba5460d6c56085591199233e16888ce93373bbc0f085b087df0fbc1ef498b87be0f444c1c49b07c92116776884492d30b2c48e476ba19a1dac12242a390020a8a245c48d0856122a4b2cbb10a89252e98e800a928f0b34165896486b7471482491a11ff21ccc08c878916222c3c1ad89b891f31ea44e84305860a257a00bcb2d002e294244ed02713ed225e07e81aa912b372c6ea8cdf1be637843a8c7511bb5223e29986b3109e2272422c93d056624c241cc49715c506560ca8946901327ac48947fd8d42405a3f5c7ff08c10c061808aa88fcf06ec49e47e396e60e023edc82f07e91f566a181ef18f51f4601d90b68f4b14ec271478f812e0274012478b8666223c195477f83660d2a3b1c6450cd11d7e08682e08ea7070c06f806b00da2ac23a6c103021200923a4d32903f6211239dc04d02291c160e180a101d11b3621a8ee48d8b1cbc36c82fc8d7b07dc0f68c448d6f1adc0fc81f719051ade6e081fb18c10fb61f681f903da352a342c6a7068918260cc86bc8baf09dc60d45a583e234f22d1c6b3281a16522b6cf2d18c515ae6f881fb18d515760fb81ed189d14b694b852c88df2d2c237452d9ffe2022283c6b30b2218843aa4503912a48ea273c6b30a7e13362ca84818ada2e6a227cabd12760b344a9440f92d226d42498afa87e3284424b897487db34bc0f88dc087d732040fd8e2e876b00c422787e287532f2c4c1831513150db6167831512250c7603f839a85df284418a89f485370cfc4008025035603f4153429992ea2414508831d13a1065650182b9151502e605081c3032a26647f080e90c1202e2116ca2d08d2244a110c4b31665082e410899881f70d1c07d82bf058e251207dc0fb0135078e01c93c08297047c5de41479a6207c46e740fb85a20b3448d402982321faa005d41d13ed002619e81aa800700240a3822d00061acc92b85948007051c00480e501ba038c0ce822d00063fcc2bf80cd2126457c84884990016015c07d8b590a060b7c3d98c6f166a37046978dc305de3182005c0092126037407284ca8013000c0a380090d663bf42ca800b028e002435985951dfa08b400189990ad64a4400c92ab230e0ebc1109426801715b42b5822d1fe6039c02790d7255601b4a1386950bae1d345c04009828e002c170825f05be052c0ce822d00063fcc0048999170e00a2004c147045a4f9c9ff81e300160aa40a580031fe600241cf83df21464d444e541e3828e002c170825f05be052c0ce822d00063fcc09293110053051c11680031fe6067404a833f019a03ec10580e7038612644c88e351a9a321427692748017051c0ce822d00063fcc01482a51332052c9f38009073e0f7c98e800a8053052c0a3822d00063fcc2bf80cd0f6634f46728df909da00bc00587470051002e0a38df9045a000c7f98d3d0a1215fc004839f001637420cec67f21dd052e0a58999033a15bc2b586810d1a000c0a3822d252200648c392ab03c60ebc315822189fe16920f1c14b028e08b40ce856f00064a4400c918724fa4f9c4cc868d1fe6025416f8ffb0441052e0ce856f0ada15ac0a3822d00063fcc07380df21ae013c1cf92ab0d2a4f9c94883df011606ac0928b8105760b7c0a589ca833b06744cc81470b2a1acc35886850cfe08b40018ff327ce4ffc0f183af05320b7c153870515963fcc153870527ce) (ReplayFast.packedGroup 6 0x12441f8918f141516b6489890f1212240c2ad81c10aca4b4a12cc5ad04b21eac2d682590e9516b607d825984b21ea42d682390d6618bc2fa84150e7517ee630821518e116b631886e714a22eb46be8239045e1acc29c8b7d0c2a080c2d6435b8d6608e212cc00304b2151c07d870f0bf61cf212cc25906b6028404f8a5101ca03741db466b9b7e08546fb435b8f521b9c335932f0b4d08662c582192655096612c835b0e961eae53c873a8e971cf40e3930a8e7b36f41368df48e1f151c53c8b671be117ee2fd930a86b7096407d434181f2096a12cc341175a1b9c3d4870f218a08e4359862f0c2a17c42fa82591afa0d6a387c70f0e773bfc6de470f94b218c4001812914a235f407280dd01f2096412d87bf040d1ade27e8ef88b4f335410b8dc28683169c318834100060adc0948a590cd235f4103901104b23bcca07461fa3c628622fdc6b7061a4aca1a0c3410b4f19a49858579838e29e21a0c22f047215c41a086e70c62149c4278603044a155c37d93aa8ab3103446043b595861f3c1da9144805300a4118c341045f1c3c11740298052474411882df0ab218040928e9d109211822acc23105c209f4118802900ee038c4a686688787084c6914231805201dc00180e701be4d548e885790bee0b5411885d10d5e45a4094879b0786049474e884927f90f0e51d8429078610fc255879c846315e416a802900ee039c06f935523a208c43c58199096908c601487c5005201dc00182310af20b542fb80e701c64d548e885590072009425991cf05e643e22bcc2d704fa00a43e282d7005201dc001823101c603349aa91d12046169c1e180390af20094854804b26d219a43018ab524f22034086905706264d249a591e68b4f00a403b80030462038c8e88559a046180c971896f13150a569648e3484cb23845594029852a09942fd8003045e169c16f82e104ea187c14a82650bf6000c11785a705be15c41d285350a76164c2d08559005119a63d582170e7900a61708003045e0aa416f83a50a6a14ec27182031d3a408c33485df00ba428c01487568cd30e9429a853b10091566001822f0ae2156230fcb3f007206748e7806e8bf709942fd94168b8f38ac2e38e288bf708c413282950c4e0e9427f86250c3e2ccc11382b70a462c9a2e3c5811c31169e313861f074a00e427f806f0bf6171c2d38b388bf7189c4078b610aaa1cea132c26505c20d743fc435b94fa231a132c29504ca23e474e82de84cb099447c82df0ff2285c1d185350a76164c2c8835b0ab308bc2ac8a4b1e910d6e132822f0ff20a548118a170b22164c29d8535074623e416f826511360aa402e835b07ca428c3ab8a4b041e1554333802886b71fe414a9023142e16442c9853b0a6a0e8c47c82df04ca0aa402e8f6d149609f451f874b0d0e17ec4028669153a0d6a525cb75040617fa50bc7f9033a23e416f826514fd00a654e8717034a1a9450b8b2112ae00a45804a17915200a446f48f989ce1fe613282388e9700dc0b981690e951c2e2fa81390d5e0cc41c0426584ca01b406f80030e160b8416b82310ff217dc8b48831044e0fd23fcc78b17360caa385c27d04c91bd668a82171d09182694c91450e164a9a1dac46922322c32132c06d00d6039c06f860905c20b5c2fb8b990dea06ac400808f0c120b5c03680e701be01ac17085f717321bd40d5880100f6049408980e30006033414a82a900ba0ffc47c815702863f1c21c87f904ca29a467683b51bf91bd60cc82a704461bd47f848f981be039c304879c8c07180c10b870690674084097460981ce037c036806b01e2009404581ab052a000c154860905be0494071808f1ff6037c1ff800300ba23e2304c0f1004a022c0d582d50c124f8c11882050cbe10cc43b83a48ea70bc4195467d9c96099c6ca44cd960e2c042358956852b19f441982950c4a0e842668fed0471133631284cd046d19f602780df01ce01b433e82d70ea6049477281ab01fe2f8a3a9c67d05ae01b4071829510660e840278a1714961c3c5c08b610ea620045a28bb094d34a648a281b9268204ba525c43b0285285e06f867d01ce1e72387c003046119f614a85d910650a561d0883321e20a5411c4457915211a446f429590660e8433e923708ae0b5c5bf90f103c60aa407180df01ce01b45348a4b0ea60a54092880100f62ec4047814307be1c3c24f8a1d1432285c4fb815f23c604c2534c45701ce037c3ce4a4b85221d4a3fcca670ff11c3e066879d02ae050c247870f04ca292c666445790660e84878823910660e840f190f101be039c036823107420b5433e8501009e03c40128205011620b411081ab0712115c27182730b65292e1da930884cb09b41328cd3076a3662408c5bd21062042387c91f14d211a438748c7918e292c48f8a6926f6274a5d8c003046208041954b9b840220025c0c57b255520ce5c082df03c6013c11c80e301be039c0368b9b07be023c7a4880110652e6e5c0823900da039c06f80e305c20b7c02782a900ba2ec40788273004a48ec5cd808f0cee23e685188f90ead2ef6871840097632e0415b4b9b952e4aaa5ccc29101f22f8c0d54b9780063fb411744679282119c4a24b91877a138a5c6c40911212e0602780031ed50d6e851835a96e72834503840717cd2b661ff92d507ae2b622acc89b1f862da42ac83da96d3)) (q (ReplayFast.packedGroup 6 0x14943738bad045a243c48182ab061a3ef447f872d16fe18543de89130b5a40c448393d9121908b629f82c5025a0b045db89ff268a3a744fc839d080e32343da8cae8347061429f801707ee068c4ed85d113be156c99d843d1ba1068e1fb85d107ee16d40c2853f002e068c48789030a3e244a0d1c3f70c4618742da81850a6e14fc29e801708d208b44ff8a371452211c83e8a2f107a3e740cc81a30a9e3eea116c3f70b6a149400b8185045a1b6c5018321144e06ec29e881f0ae908b65db851f04591b6e2ad843b1bee12dc6f34663881a101c450890712120ef4095463384ce37a21fbca51175a061429b853f0a7a149400b83f711fa243c48186ad061a07040d8891307e6258c48343f7975a061429f8525002e0fdc4ed89cf08d20c844eb938313a90fde00b83f70d5e18bc2e1c5f512c6057a1fbcbad030a14fc00b81bb08d2170c4ff91af146e28a479587330f121b841fb863320ca28645d98a2e8c6722e489180b906d625ec8ed9155145d0fde29f83f68b872eb437385250aea2edc501831b0ab64e0c4fc840710e62a0424b89fd231e25ca2bac53f0ede14941868321036208b451383f7a7de08e20d8cf2b0e621ec439687bd0ab609647d484b703610fc61b58dca802f005c15fcc6f0573088c11742b3857e0ae448d82b312310ae616582b91481005e00b818507e2157429f82b687e314fc15b85ca851b088c7a7428b8b860a2c1f9412b903a19da00bc18507e20d6c00b81850a4a2cc409585b5038e0a34493891b0d5607042e8892b03fa0c541a492d30e5a19e489c428d85960ae452084690202293a095c525002e06143738bad038e04ac493891b0566070448c8b7f125607f418a834907ee4b4a095c2cb057204ac5298a4108d22dfc5278a57268a11dc2ad8a4d12da21ca00bc18507e2005c2da81c7051a249c48d851f0ba224aa28fcf2b0e5a1ef418a87d9096e416a146c0170ba2005c0c282ad08d206ec00b8b31038e0614292853d0a6e18cc080870f265608bc3d583e30b8a203a080c53d2022302477781011dca266c22385750c9a0f8a145c80f045d005e0e581850c6214dc29e8bad0dce071c302851f0ca61abc5bf862f0bca17d414687f71236246449180171e56046c145428d8d5e18bc2fa85e50dce2eb45bf86530c0a11a44258a4f148628f479581170517152c397871b051a0a2c0f781d718e617042ce8f028a3f0614318853f0a4a071c3318927123624ac0fe81c10a3e3caa1fbc3f70e61198e0c286310a7e08e411780bd030a18c429f8525038e06ec2348633145a198c63885fb042e0ccc3c58c3102461e3a331c22f0a6e07bc331870f0db64cac10a8d2e8e1f3ac473693688db702f4199832b0f16042c10087fe8cc714fc15b90108c6729b45278a7b1e56156c28fc3150e623ea41fbc7b10cf2096425b901a87e34dfc29f85f707ee31ba156c43d075d087e05e822e830b061424782ad0a3e4c2c10f809b11fa1a940dd84bf0f1a1cd49b889ce843f0ab407d82ad0a3e4c2c10f83f10e79147e15681c714f203ec38742c7861a3d9a156c7a9055a061424782c711c227d220ad36b0c2a2cba163c0db18d6172c2b581c70a2e24742a1806100062312156c185091e0ab45ef89050bea06ec8378a111682087c318862f0a4a1acc4fa823d14190ab60c2848f043e18c429281c7123a10542fa81bb0c5e1acc3578a49265e2984532823d8ab63ea433c87fc843f10ec0c2c23d030a087c1a38953058e24720c2c185047a0ab428f870f141e16d43198a09141e16d433189e320221d8474e4663920a06ec35292ea8c6724140dd86a52161147e4a6930b18de117e21a83cb9dca3ac422e845f0a3e39b2156c23d0a8e0fe40c28f9309f6151428a86b1055a2d8c2dd80fb0af10ab62a3930b14f21d2c94f82ad058e2a5214ccc6d03de34e211ec7a9047a0a642bf86b3079631ac2b58df1120a13b40dd86330ce2087411743cba20e17d45ef81c708290a6611e87a90c0a0f2c635856b1be2241450681bb0cc618cc3578b7304720a648b38a048c673d0ca0686330c2a17d44f18a0924de1b6c83146638056063402185090f321e7c75d86c903b63cf403243cb847a3d0c3d481850b6a0f2c5ef89d1141a17d4a098a1113ea156c83e86631416463c4ba43cb847a0d6e15b8c6e847b1ea40c286230c3a1cec1ad85330e962f7c4e88847145a0f2c22389ef1dde278c11e8d83096e35fa3a5c003038e2474462806118da12dc634435b8c4613ec2a185170e962cc41ad85bb0f571eac10b821503de162c38e8d2e8f5717ec10b871d18611d2e27d85430a2a1cec5ef843527c51cee27d8b63110e0f8c2bccdf3042e085466f871d1b790d6e27d85430a2e4caa12cc55b0b11061612c818506b60fc42bc870f81b615ac7bb85ca8af309640c2835b0af20fc69858df32616085c66f91c30006151c6f08df10b0228321adc18501f5087e10f8a0e830b1ea41ad8df51bde18c406d8bad0dce09649bb8df30caa0fc4359862f0c2a085c4168cdf0aae2f0c0c2936b25410fc606d85430a2e172c508435b8f521b9c9bb83f106b61cec462891d14ca0184387473b838e0d6e5ef85f506b618ba1f8c6e726ee1ea412c800307e210545328a610ab637dc950918f06651c3e6398c6d0caa31c21f8c7a9038e000c373937717be2844506855b1bee) (ReplayFast.packedGroup 6 0x129c08691db11da2434249933b1cb10366488860f04b648cc9858913045a0364a05422d983213ec54587b281b30dac354810d23b623b448681b5063e03620e7c141016248cc9858017045a502c2ef825f06d6129c08691db11da073c486422d8162050412d930b002e097c489855b28160dac99d8dd0828302c412d92332616005c2368141025a08b4a0585df04be0dac253810d23b625f4518849326763242116c25f1472156c086897d092e32e499d84391929050623680b104b648cc98580170282502c2ef825f06d6129c08691db12fa28c40e7c493267637320a0cc191472156c0a041878162094c985414184be4cec6e884fd039d02c600b915b002e0d140a080b117be17d436f892f021a48f4777823b06b105064878469145217d436f8a3723e627fc8d7923d08ee3bbc1a489f1155a28bc11d872b02821f82058c0170162170c36f40b18162478c1a28187120e04b41f84187a3c62b04656812d120d02c6292801707a208b4489836b0ab60e9c1f9837b121218fc20385650162061c2c28705092e23b2116c3d1068a06ec234812d002e0dac11683a7096e0ab41fb43d1868a005c1e8841512263ce408688ec882b1034096822d86d608b21f8c01704be32b489183ab073a4cec64a43478936112a116c25f04590d1600b915b002e14941a2890503762f7c50685f50d521b7c50889f503630c540d843458be60d141a3839d116e005c50c815f0bea4f8c1d586df209610ac9918a891bc50d1e1a28017074e28640af85f5068e1b7c30f434586d6005c1e8825f068a243c1f98909080e0fc21a2c01707a211a40dd801704be0fc425b84bd07e617640868a5107ee28a44bd870b23b628dc517831f22aa27fc81f834487ef1764528810d080e287c4bc870b23b6289c510855b063e40644fc43f3855a0e9a1f8d33b1b910f4645f88a1037611a445d85f50bb204341b586df23b622b446188bd063e125c2ad901911650eae44f93c6868f0e0c9918de6855b227c33b838704df0efc0a5c10f174502366048f4e802f052c046801701f60ab20a5c01701f6052a0c2cde503f631a20a5c34704de023400b81850756052c0e3891e82970eac1e883f10812071c3fd814b12410fc6989836b0ec20e9a1e8c003038e228a1d5c003246622840a586a51212102405a8de7042a085c7c68902868f09bc00b809b038e2442190c43307950c6e1b5940a858f09b46dd426f802e03ec137808d055b000c6f98215042e36f48e18cde84df005c07d846d04de005c0e3809a84df0234137801700062e540c2846d0559052e81c856f0706100c0a583a701860dc401242ad855a2302137c26f042a379a156c409144a502c1c1900484df000c6dd8de72386085c66e41fd8922419442a878103161ddc7cf408d802e03ec04640f783ee32d2046c26f055a06140469013123d023607b8017058e005c60c826f055a03dc0c287fb047207f4046891e83fb07f4495932b0796106c4928491085e37da156c01704de026c07b834708da036c156856a858f036c156cf6f0b9502361b5928f094e068c05c83db0132027c339808d0bba0f42137c1c701ed073e219839d14b503ce06e80f283470dac81d40f7802e03ec00b8185045e03dc04d88fd139e219c4e48b5926ea275a07bc0f7002e073c51a890f13fe1a94186868503461cbc15687150b6a21fc1378a2904763bba0e7c0f7039e08e40668c6b030a0b1c48384e507e10b1e00b80f7047208bc16386a9030a068c15685b50d9a06ec35490b113f6185c29290131429068e0dd81cf063616d4858800703450c6e39e83ab26d50b1e35480bd1402489479584070e66286c51287890e0a3f5c4be917914610ab639e936b162e0da2145c36b1431068e6c08435087a37ac6e593b9211503de07b801704a6061207bc017034603ec07b41a3813611b447e40f7802e48cc0c281a301ee3c7c289851508ba10c41d340f7830a005c0d1940b094e0dac337843f01ee501c81d425ba80a28d20d1c28f1f16068c51a8a390636156c6e18dfb04ce361407a82e904b5068e236890f122616e42ad8dfa8203080c1174017802e06141568630802f005c0c285250a7a14fc29b810116c6068c14588fd13b606ec163861d06420fcc2af882716b23e8a190c5250a7a14fc16389db11fa2d8c29b89df0ab61c344ea89cf152e04c41f1883d13b10b1e4ed88fd0dce2eb44e689cf16fe18544ef855b062a04c43868f6713b227542478a6313a50a2e0d1810116c6061429b853f0a7a149400b82c50bee0c841458415121e240c489830d058e4b7c24b840d120e0fdc4764415858227fc501831b0ab61c3471589f713f208e48b383328643005c0d182c50202061429f86e7175a2dfc19042c5858a2782190d21b05f60ccc190890f12064b7c206890707ef02e44504321858227fc501855b1d25068e08081850a7e005c635802b03460c843028df509ee074437787ad07ee194c2e043f793b6277c2ad8df28347068c31186af0e7a4dac174832a8347068c190cb630af237cc1f1821719be0aae0418259844e4a420d1cb630dce2eb420a4101830a14fc00b81a3020223f44e68469025a275c9a28e9d16b20e74116d33b1919040629b853f0a7a149411686230202243c481830d1f7a1cc43d88a3d0ba21714489866304b1040616282c1067e04045db422d8a7e))) (q (q (ReplayFast.packedGroup 6 0x23419080b100ae31bc046831b261502360588057011a073c1118c08839f02c402b805f011b31bc1d7930a80af073c27d80b100ae08c42c985910b42023412d894d0a6a3d94151425b8162023402b81cf09f6000c2c982310b2216844a68535129a020c7b28367074e428c1ed84a908260e6c0eac401045d023604680570b22164c11881cf09f602c4985939d055a3ddc99587ab0fc50236046825d039e13ec02b8593046216442d0853509c6096c05881d484bb015c2c885930462073c27d80b100060974985939d1eee15145f7931310761f8c28a81a10806412c22e93ab086210b41ed80850fbd09760e7845f045e073c27d80570b2608c42c885a10a6a138c05890110462000c04182250aaa0d9c29383a7139612c20e7c1cf0162015c001801704620a1412e894d0f664a7c80880590639097602b80b1039e0a141468003002e09741d3838b0462000c3d9831d821a043c0e28814851b14d42c88003002e097414683a6850b073c14282ad8162113a142c0570b22164c11881cf0162005c29d8535055a138c2868285021a14ec29a84e3063a2094324832e863b16442c98ab10f650ab60e780b1055a154c7fd931c855b015c11881cf0162149c15686010f650ab62ab82a39ff6428a0e7c05704a6073a146c10d08260c74429425d86d6043405542538006020c5428016839f015c34885910b2608c4058801704b6073c985825307020bc47ac8bc084a72534129930a839f1a442c88593046214ec29a84e30a1a16a408681cf0b662dd4412832e839f20ec2ff81cf2465096e02b823101624e742ab85551ff6149c851940b04a718040e7c05f178102c600b85d900ae18c429f86b3175a1b9c30a892f002e1764058416b88820f7a058c057002e000c058816b021a043c03c869082d7005c318888f021a0406080832e81631acc31785f50c6214fc4b1820680bf088c3884057856e015c63780b080af05ac2a3805f016208c400b82b704a6073c02b42518bfe0a820e5cee9044646a20b5c0170bb2005c0b5812704a6017c05882b7045e09440bd81ca84a30a1435e899104a2080c43b8b1282d7094c02f80b1002e08c413b803b02f2041c15b886b010601e43e8802501ca072c1ec84a702d600141d3892e84a702c402f82b7265607b40fb8217185d073e21c81cba61a12dc0fb81ed18a106c627584f11bf1055620b854681b3176400b40ad92ba156c4b040818aa215541f1405f80be0d6c058405f816208c400b805f0a8e0204348825300af041c041803b004a015c0e5810d00f10206058805f02aa06c40bc803b0a8e005c083808300f2072c3e8405f80be02c400b80ad04a61764348803b024e17ec14280f5010600940408b0f1da2073c9954081808208c402b80d91ec6033415b932b0fe215b202bc03b010246ec46a8057074d094e21c866b096e379c10a8dba824f2d2434386de815b017c0588017024e06c4129825b02522c3c0bc803b00f2457c05e8bc5010602b400b828304620adc072931301e2132c5ae9279000a2b6212dc1790076020c05682830519094e0d880b109fa10e412985170a860dac116c0830fa106c60d880b0839f25442ad8954824f005c1418bad0dce02c419386df16fe17d40d8803b12c6049a0d8c2b71781061e07482388283070c074405f8162017c1ad412b81f2097202fc12b0162017c27d843b0281017e058812b02aa005c083810f0a8e11b402f81870362073c2fd845900c208b40e5c0990395073e0aa8107021a043c0e78546845b23ac2ad88e8839f08b40e5c025074e0e2c02c838714464c4a0d8c9c50ab62c720c3c0b1025605541478547030e072c1d34187816204ac0c3815589fa10e40a0cf6f04a504ae00b85d9028206c4095846908da02c400b810f021a017c3ba81cf0bea476c20781550cd608e422c842f01321faa0aac0b108d204ac0a08017036211b402f81cf021a041c0878b0f02aa457c0418079018203945ae41cf95ea156c5784155856e073a0a0c1b1025602c400b846d0462043c086810700be096c14284590532050404180790936009407283a7000a0bcc0aa4299810602b2146c107021a043c118814109360a3403c8083004a0e9c02b8b6515310a36197822d056e08bc11c80250406266435f898a828305041ed425b84ee043429e86e7045e0cbc12d8203085e2b8443b425b856e094a0d8c6e7025602c4118801703620a34142810d0872096c335824b096e26446dd41b189fa149423481bb0a8614542dd84330d324f8c55b8af503622bc2146c01704ee00fc0958537051a17dc1519269021a0804197428d8162096e21c828d04a504ae00b86df0d5e174c2f885f513d2123c253879b21c608e410383b50a7a04aa129d313096e0a62093c23101560394093408d84460232116c32f0433080411741cb8162072c01d85a70ec208620e5c017050a03d4337842f002e0a14337888b07163b94403822e830f005c1918547183202c41d3818703964cac8b781cf842e162a0e5ceb104ee3bba0c3d0a322de40ea06cc0b90471017e638805f039603620a0c36b087e0e9c1f28085004a0e2c1c385571656108443b40d99bf6097c6e880d91e1a1cfc2ce859b0f5a36146f685c104ee10bc6e186590cd503666388dfb23ca3742058c187016248cc9858017028224440e7860f01b2502c2ef825f06d6) (ReplayFast.packedGroup 6 0x11e4933421f843e03a202fc05f159507160e085d282bb2dd41a6407f80fe0d74170410f9df60a4c32740c18a3a0e6a03fc10d00fd02ae102822e80ff09f42f7853f05be0cfc01483a704e6041c08780ab038a01fc0928ee506b2030203fc53b02ba104c03f89dc82bb260c7fd83e5085e20642bc847a815709cc2f7853f05be00a41d3853b0156140c1c5815d040a052a055c5ef0a7e02ac85186688bdf00a41d745dda31220fa20fc01f083e1faa2edce9d0bf10ea659e83a88ba706fc5b745cb862a406a19ec33d0ed115d6008801b0ae917264ee83a6830b06140fb81f91955170e1c28ad08b83235452343898bfa0e2215fc49f057d16e635093968b5b502c4a5436d859a0db21b0c4a106c106ce0d988428b4f2eac4a6458b892628c22c2c57b0af311042bac38708b115b661d81fb1a2915ae00991348abb09641c045279826496217ac2f50701147e56388cc858f0b1c13594228a270e941d7804f1ed513ee95e84fb257d0b1e163942289f7183c3088e8689e303e412a44e5a42611721c4c38908b912f637d83ff0aee0e62258c9ad08d223c2180c4011fe60c0223ac3f1103a1bea22fc17102ce12ca22cc3f108050cf619e8254888300941f88b92886b146484e443187e221041ff4429887e4adc21442c582de0b12211c64d05f110862548ea2882f28e424b897c882b09cc327430b88022372180c3ff07fa031c98142e38bde0c0454d82e3061617ba1fbcabb15fe0c5c4d843f395fe101c57643f1818621921f1ccaf03de35b21b3ce9915bd035e0db80d682e70d9c6c5416982e605a40d543d99aa607bc64643d18c1640a21dac801054d0c061808abe83b317fc0ec43aba7de26da1cac149090d0e4e139910e826b018409a436784da4ab212ec947159a0b4412e42f781160bda17ac55505ea11d434b435b810e1de21acc68310a50d3607a868a86430d3419088ee869b0c4c55042eb85d60a7a142c24f04a105de14281768167257c48b893d11e61a9c0598868868b1acc5cb4321862a23ea18ec2f503d10c6e35987550d150b6684989af22dd0b160828165000a009215fc42323190ace278904f06c90ab6564846d12790a8e2e485db09c50a36435825a850b0a1416588ce850b229416688aa84bb251c49f405387324f7402983bd0df5096e15982c51399094e99693dc83d3155432841e1a5da338a07bd3a101ed06563198d7e80ff15bc001807f10a5049e45a8409140d016e1c5805a81b32eb427d9270819309dc89740c1885e0f92058d023045d023604f8a5c80c714fc11c4057885e4ff200bc0c9002e456c15c80b109fa03240468057002e030403185d9175a03642a1851504720334406875681b3032400b80570162018c060808d073a1d5c06c83ab0519036611990231171018e02b80b1018213f4064808d007a03643738bad00c62c3c0cf91930a864ddc28a8239019a02644068aa51bc2065473e406381b2015c05880c100c60e7406486e7016200f400b8083024e4ddc19391f0824f02c401e808d00ae0dac8dd8afb25520ab206cc0d90191018e058803d09fa03240468057002e08bc09382270872018c20082ad06d6150c086851500f2033459a880d1c3103062ae85ca81630ae400b8057011a02c412f825c8163005c02b80c10162157412f81e12676323a0f0c25f03c2394c6aa8aa7019a42ea058c0c1016207862ae837c8183097c06040f7a0220e4c1ca851d0549032607b8057002e097c06482b904a608bc10e825b019a0a12064c0f700ae2d8c00b80c904a6037407282a3007a0afc11787b3089e08a40f081df075a2054062867700fe07a47d542bf802e015c07b80c904a60a8c01e80dd16c608bc3d99011023a4c7404c83d5104220a401284010cfe1a1c02d836b0c810ab630f91231cf90a8e1d7844e84b73a4465b8d75162a1bdc5a140c98192097c6358df11be62c5415c86ed1a6e1ae42848ec11bc103de046825b09fa15042898f6f17c20a3c60c805701ee1d5c7c28ad106d2157488e88b881ef023412d84fd1ede306402b8017007a03dc0418aa50f650a361b5912284b7023402b801704be096c15c825d8472033412e8285842e13cc61e92751991096e04685471832015c5b1801701ee094c12d83a684bb32dc6ba834d1ca5096e07280dd057245bc3d984cb10362f140024253811a08e2058c0b11ca503de60c852516c637cc2bc93f5042a45bc2dd88091b79023600b808d22b6094c04680170a7e14cc29c888f09ba0ae407b8f65088103de0468017111e14e4299853f04a6015c12f84dd018215744028a04811b0ae404640c98ad607e407b408d8afe015c04680c9045e087412d8593273a0fe427e84e30a261a4c227857884b7113c6358d371be213b433841779142230416788b28193023402b801704be113c060c5cb2676372a046c01704be015c0468703075e015c00b825f011a157400185930b2214ec29a817717c203043ab866905f608bc3d980c91496466c16c8f4907c2123c7b340c1807a08bc3d9811d0182020c012880100b505de29a853b0b22164c00b825f00ae02340018b63074e08bc3d9901114963d24200839b02ee073e1ef931c82ef004420991bb07b605dc0b68004816308546ff408d98d6172c01580031be6085c97d8cdf0de2020c3a0836506ce372a02bc0570162023415f9232811b)) (q (ReplayFast.packedGroup 6 0x940048205039e485412841cf81c60a6c03682a90f6603ec08e806b004a023c09c80e70c2a0d6c004829d039e48540f1852304c50a6e11782310552039c06f806b00da0024149915b0c62171412d81a7053608041a0429380060ada131c20509c50796343867f08de0792123c67f05260cf209ec0f5113205c4894411b850e3b12065c2a9002d01a627b802b04d607dc0e8400184c60b1c6d9800118be01a428740019b6a04f40178cd300663664000802702360ae469682c71b6614240f884ed1b522e842c0852f0f321d1475d8ec7043a4efc6cf8f7306fe36841f3808507aa029c06587c902de2dda09ec11b057234b41638db30a1207c42768da9048e334c6da85810a5e1e843798ee700520f2208dc531058e36cc6d484551b3e0ae46968047019a14240f884ed18be0b74015806524ea1d1c8ac86c30d96160c75d87a11f2a436408d82b10279115622a85271b31115606682b91a5a1154298c0e304c5149e6d781e305bb033415c8d2d058e36cc28481f109da317c015804300ca49d436186cb04be3aec3d08f950a624fb4143860505ba361a277c515073a150a22ad3af18bd0b1e15c8d2d08aa317c02181ef1b522e842778d9909f242d499d80d104be334c163850f9b2608546da44ef9b5236bc21c84b71b611156004803708aa366427e83a300ce4f440394455857234b422a81ed0052361a22ad08d0e723aec3a280371b520ae469684551b3e3dcc87f8da1043a4f9a22ac00907424c021e4c25f238635f21dcc0f30a4d0cae2fb862c80d32e840bc82c704be2c5480386eb0de2366476486c91f5610e421980691b4236c46d58f3508e601ec1dc8db4858f05e407991c280d307ec0bc8ba1019a03cc13e8d8700d204b46d742ad81be1f02127c3d51dbd0906170922705bd08864188b4883ff1914901418189fa270a0a2c181028a204a0eecb3b0ccd074e1b5856f07060e941fe865f0a7614d45c840538b2613f41ce85150b52138c2a784550732014c85541958c421f6c3aa832a80ff000c03f417585960d2a097c2a9048904a602e80168213238455d40db842a4d2a06cc6a9246902ae23681bb03ba04ca045c5c9075d02060848380801300241d091bd14760e3c9b6400981be000c06c808b00123a7401480810252081c6f080db0c39020601480ab001217dc06c808b01c6149402e800317da0204582862f2246451434c866b25320d2c39786d90dfa07fc0e982a5023f044c097408181c6036406f80ab011602045f6853d000617142ec8ad114cd020600480ab0a6e0cfc08f8081108d047e0358ee901ce02ac0048e9d01b217dc317866b0d322c1412f806b00da037c34780250a7a14dc19f808b12d2017400182a50542044c3ce811f02fa0b1c8a288332531047e21f84ef22160f242d8400981b2039c055808b12d2037c127825f044200a408f820700da01ac0048a5101e249ec3b24009840e14dc12f8009108e152c0408b4b16ae2ea45c5834f09f205d428782411ee1047e07380ab174a4da408f8199032a171415691d109690ab60558ba5010221da0cac0ab26d2044c127825f0bb6022c01480d900ba000c5d681951d364f1c534424f81b2022c06f80e3000600a41278afb07fe299c5f6424f805202ac04580df01c6093c5f680e312d2022c01480d901ce02ac06f800325c601b4035800325c614dc1188605045e089c36e857704ae2b140788597004a081443b42578f46335a127c89f080502ae0458525000602ac267824f00524fd2127c2310006306404580d901ce037c071805d005208bc8118691178a06ac089866b138a0ab4972872f0db22fb409791448157036400180e301be022c1108029051e2b440558bec8443022c06c896901c600a46f98de119be372c6ea8afb0ea102ae00192a708da4512045c0d9263a037c07380d90ce21a14341820700d60aa452880f100da00941548a511dd2022c2ae82210cfe0a8412b824f015621da342ce9d10891a0e15480d901c6000c42282570bee19a415b8277054119c606c931d01b2176412b4615867e1eca2aecbad0dce2944440861504410a367a8855c84af095c4fb89070582274a0d3c28d01f5036606c896901c60f9424d847b07bd03668cb80d901be100c03680e700d61a540d340d98052037c201800301b2151a335c1c10fcd198e0019279156a0ad497046598dde1eb42de90830b36368a2cfcebb110915de67382171bf510569c093830aee207c2b9853d1099091603b801683af167c12281d70dc90a5e13e84148197012406541e5852e079217fd2cd136508364738ae482d30bfc4cb41098aaa0832081c1c30302040c084816886f313f41bc46519ad649d4656464b86264a622f7cd4124ea31d218fc5ef15ae0c7c4d246499d12085c68c464185220bcc0d540ad800602b231fc5f522d10bfe203863f132a0bfc4d0463f860e0c4c54f431d8a1a0c741c04633842e35aa0b4c81702d1173e2e783988c4748ec833839a8c3f38746a181f518f5162e2c5897c8c3b2b44971461789f239722ffc059004917ee7308cad0e123a122fccacd080e2b4a114c22916f10bce04582f321ee0d021d4cbcb07510c662e8885c861b0c3418c899c8be3000c2f845f386622d1a2f8cf2f25c517be18a8313138d174e11881aa8a3b08c45ce450387ea151a1c5d0711e92083c325848486b3) (q (ReplayFast.packedGroup 6 0x8c413e80290c4218a41fa8195051a0bc438e82390026007c19481711131043e5e88cb6810308c407a8273047e47bc314825701020bd41fa834d021e0a445c74257844e08ba087c2310c5209cc1fa834d0c8a08c413980f5047e095c1a6810f063908ee11d938885f30c1448f42eb8bea3e7208cc1190d5a11a489f42e59fc628b42ff41e587aa4eea040c2311dd2088c00c81e501010b7627e84ee859b0c34524831313090b1e1638213042e38e2163cd25042a33d2162c56f031a50aa158c7f3077643ca0f0c19905d501f6284807c828f165c43b411da2c61a6a069c0d3220503de00180170a7e01da018c0e30012051c9ae87cb03c200c400480cd0bc6047426383e701ed078600480e303c10ab6355877e854b013486a800f1ed50a863598fec853f000c487429d8caa2c6a05bc0b705f10a6e007806e85173d249f3864f16d90a163a091e484f3101c8e64267812e05944008a98811302241f883cc84c709e422342578e322d6a03dc55100f505d60dc8174802b005420f425384621f0a128c00f20250926007928e848f08c4265423f8d1a091a11ac00900ed029601d80a5042305bc11887ba840b08c41dc41fd8ae2292a0fac33f14ed02563c3809483e310340fe41d5806a10c20d8c03b058906ae0e18834831b14541294183893e403c7e483bb01462bfc3448395029a063434f87f30822106c0c188d915e210140df837b046a25420c6c49f02ae234c7e483bb0d120534757818382160fc20abc0b901be04dc75786891f91053e571849115b904de01480f6823f499416d40f7829e03dc08f800f0012038c118813723a2000c97183e5024617d431891d7072e135c4c5413781c603dc08f814f0006003c97182ad0bea002400791d1026e119420e839709ae0fba09bc3e5085a18c207bc14f001e04dc07b8e9c826f003c004805d01c6000c82f9279156a1ecc35281b906961cbc36c8157022e04dc8ee930b0a5607820abc9e315261114547411f801e053c01c8157029e047c0f18462823f003c0a785fd2362000c2fa905f0d1a49e4066811f05a220320abc12300e9047e001800f029e17f48d89279156a06e42fa905f0d4a01741a5872f0db2047c4f2414f801e000c55a8003001e053c93c82cb263d053e007800324f22ad40dc820d023201747cd8f2a827b175429e86308257123c1f08ad482271ffc8f340ff84be0b8207cc3f5002d03b695c909f0092012c3ae40e182420a7a055c605031901f60fa8ebd21b501ee113857c80db09dc09e406b802e003e014800e808f099c1e8400f81560ae407680e301ce037c035806d001201ec0f180e11b0a37641a88d3d008e379c5dd8ce51bf21a442f184ed005e03e46ef807d1ee61d3c36086f3001e1a6c11f81d081f3023c2ab93e715f600947a8902307a603fc53940e180f60ae407680e30012000c10b8ce319ba1f2c2c0828a80f70ae407680e3001201ec6718cdd19ca32fc66b80c18b020b0a03dc0ed057201ac036800901f203040d8803101c21d0c3798217001206c411880e701be03346fc8d3d03e2218c12f80f1076e00940ab807b184903e607680e30572002412b8031042e37e469e85a5280102ae07380df00d601b410880aa818337246e885811b9d02ae05580ed057201ac036812b03aa037c073823101f200940f180e307be002402e800301820e6c08984d904320d045f6869105f609e431890a30c1104ae07680e30572404409582e90d2104ae11880e301ce037c27882770d2103060d5814f0256404406082a4825704ac84d84d90b5611841cd40ab857203b407180e701be01ac0368009019a02ac1028cdc8157002497680df01ce084495480e30012085c6ec8de71a7a377c7b983e903061d144848a130f3221441f0818d091e02aa108c211011e225a102cce319b22d446728cbf0b0203e41248025011e336a0c1c7cb042e178a08ec5810b4903b6149829b01f61ecc154806b00da0474012821901da060c0e7c1cf05960b4455141cf92720b3449a418381da01b4154829b0f6603ec08e806b004a073c808800312860cdc0c186a30a560b441669425128218ec2f582050f261ebc2ad8586840b0b34168855f0aca159c12e8915080215e41e38bbc830703b40e7829b12e20a6c98e80ed03060a6c11783090006250c2ad806d05521ecc07d811d0b0a09742b2840709c1060e001829b128608bc2ad80ed05521ecc80880fb023a01b44a28acf0306161412e85650bf22c0a0c1c29b263903b614d87b301f601b4154811d00d6009410c81cf030628e44f98911140206e415487b32022000c4a1869d01f6097c31d83031d5a1cbc395872d0ee21ef42ad84d5040a03b4969855f0aca094451240ed8d3a03b42b1850520f5081651589110232166c2cc923308a1060e03682a905361ecc07d811d00d600940e7818314060aa43d9901113f617ac0018943045e156c131820113da0c2410242638abe15944fc8251811e19da102c63b0d4641ec3d787d30b0e183432e418380060a6c4a186a300da0aa43d980fb023a01ac01281cf20220cd41678913121617ac117836d0ab6060c100808f120219dc31d89090aca101c2a44183866a1a342af82a10476092c480863b20f619ec39587250b72060c17241cf853603ec3d982a9039e13742698284839f08bc14d80fb00da0aa43d9811d00d6) (ReplayFast.packedGroup 6 0x2a0c066880c8303387c32a8e1a820f28b41f840bb81760434133896909fa3b7c01e8003013202840c09353161e0b742a39313105a0c3430d93171ea212c419c83130fa902ee4b484fd1dbe0d4c0cf803d086604340838279000602640c0935305ba005c012867704fa02ec82b8ab50cde06641898487081e262213cc10d04cf00f403c425b89fa221a114d3d107f907f61148353007a041c0fe825b197a0854643808321760ae413b827d04b2009433b8c7301c2198a12dc35303fa041c0868229033e00f412f825b1d2a0854719808321760ae413e8025019a34fc020c04125fd096e12d866f04ce2c4c71c4267842a097625b8e2c84b709f400b422986a6067c12f8e6f1d123a0c2198e7708e6085471082b904ee09f46b680011bd20a243b541fd807a019c543898e83e33aec79890c71f29073e58e842d163107168d38016836f1674019879682ef3e947f4412f9d02195c74140fb85520ae40db812f0b2603ec3d99011000605dc12f81c5045e091400b853500ba0e844b481fd204607c40d4923311222e3435681cf12663f049c941f183e2097420481ed1acd07c60f884090f4d07c699d8e44836f000c29d824481f703ec097c0030a7e04ba0bac2a902ea17440ee8003036d0776154823903ba07c4004801683e30c9c0ba85d105520cac12d41dda5ea05d20dbc4ab0d5e199c0ee882f047105d6255860701f505160e181050f1e051209ec6af0ba20cc433340d7a2ee4d1496740b5816a04f40ba8003116223cc0db80d7137211ac4bb80611fd21b6439790c9133d05d606b89b9016a05d423588f282eb02d43028977155226f409e80d7137217ac5d787cd0e6a267c09e827b11e504f64cf877d0169035e4d480b501ae22c44cf88f3059e11b49b888670f2a1cbc20489bd0f8e26dc09e898d06ae14940ba413d87063c9c0d0813c82eb035c458899f016a23cc4338409136e0e0c9b8872f0db20af402e83ac827b180477b40d78006035c09e868127de2af209ec97701ae000c55e93ef0d1202d4479846d037626f4351813d26b6123c4cf8279224221ea09ec8f3016a1e3439a9371133d035e05a8003137a1a8c47991cd0f1a1cd40ba8976816b02d44de86a911e625dc06b87b70e6a05d206bc0d7137e02d409e822911e611a44dc89a904ce07c42fa82a9137a1aa42c68525248e13543e7899e81af035c11488f3135211a44dc80b5137a157c2b283aa84cf14f42ea836f0a0107c620a8abc81af25dc05a88b111e604f4154806101ae099c4cf40d791e6018405a89bd081a26fc1148469137217d44d481bb268a49744c684110836035c4dd898103e215ec20f89c0845323cc4bb82cb116204f415480b5133e26a400781cd157a26fc1bd86250c4e0eb41c383850e92079c7588301108e154c114437b816a04f4154899f039a2af44d488e1059622c44df837b137217d49a29383270218ac16b81390a7a13521bdc0b5027a0aa44cf89bd0d8a09ea165c13d055202d44de8795133d04f605a89bd11e60b2c4c6899f056a09ec3998789027a4dcc1bd413d933e23cc05a89bd0596263415a827b0e661e244d481bb0d5226fc23489b90bea04f483784d509822af440f938289ab123c56a81af08360e2441e42cb816a26f4165840d06f726a403588b08597267c1bd88f3039a0b2c4bb437b91e606ec05a89bd137e11a44dc89a91d3a3b9423b9345282a0dec20889bb136e2af44e08ad50c721594832875927e61e0205ac0b5136e26fc26f89a8816b000c45880b50812267c35689770ad223ca133c8b1137a1aac4db82670bd1134e2ad85ca84f306e416792e50e661e242368279097e2b544e489a9136e26e41c1841b279d05d60ba899e87df031402c83ee8997310410a8c32898f09c43f2440580921012228d1b908a23ca402480a4897b491423081a1279112d63528618884b20f42448425107d107620e92b88967020c7e1449984ea1982237c3a3002d119e4b48016841308941044465895608e435881ff1771118e4078232835703740d5445f81c6005a22ac22724f906a62338469035111460258f288897145452293dc8423012c0248210888f0aa4218d31d108a17dc9bf442da4c63bd2213c30d2739107e357833106110fd600290fa87df00942138a6e80b7077c02d43e98ade112a1e9c1cd14010f465a986f50c9218345f541f9a6ba07b40fc8d6884cf22c44db840b137908c61188266879b08c48be40ed846203b21e4c23108bd014e1188052851b08c414640f3846203ca081c23102050ee611885ce876f08c432042f384620bca18ec231063908a6118822882bb08c40ae439b8462140a17ac23105e906c611881b0863708c418d439784621d721c0c231161506ae11881aa86ff08c45b0436d846217021aec23115310016118800486b708c43454351846216821a6c2310b750d06118850c867f08c4285433d846212d219bc23109650c3611883f481e308c4078430984620e02182c40d25bd0bc609f87ee84af08c435886430b7506be7ce841b267906561188ef509320a8a0c8c093136103e611880f8830f4b8c00193aa81fb06bc91040b7810200a4117822504460b8416b8621054e06440908247030e08bc111808105ae0b8431082a7032208940908247033248ec313801f0552000c05b835d0a723d2425e816b275603f200fc27d05c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2892059c0bf001e0e0c33a858f074e3eac4cc4089804625740448961127a19ac05980b520923efc7f3831711521cb439887bd0f622524007855b089a134c8188907126e18dc33c895b25b6054c29283af09161fa499040b38112258449e8315016624f40448961004625747de8fb7201a1cb445491450dfe070c05f80d70122156c10d40b3927a0cd4011895d0112258434e848f15e602cc1f38565080e3b4c7f283951fa218dc20d893712b20c0c7de92df0e661cac3ad87230f260b9c224818b07f502ce0448961004625742ad893d0112258418a802312ae02cc59688a90112258449e895d0d3a200c7de9365060a1cb439886790ac615843de87b10cba162430584e9021a247c2db81c70d9d02ce49e81c3016602fc7de872d0dfe035c048821a81d30cdc14d40d781d2003c4a440b381120c544b0408981122522057c5f510b5022605780890046257449e80d711522cb40ca80b3016a0c4c049830504f64dd485140d7815e0224011895d127a1aac06b80b523461ccc3c48211214606f48a293f910fa256a108c0af12be035c05a893d004625748d187330f120c4c335808908f23d9c96f895b091e45141088b09042606f44ac4213927a008c4ae80d7016a0c4c057895f0bd6114c48342118c8604e452a8575078e052a0dec00f27de4dd41c1868d22da15cc272842b074d065649e802302ea22a44ae80af12be1a8c78587950e56428c39184a512b64bc417d8327064a247c49b8f1b1e0e08ec49840898bbe022206bc93d015e257c044813901ae070c0078f2f0aea025c3a640d7804625744ab8445120d02be2e880af126e17cc1918088815f02bc25583310e6e0c9c04440af8ba221b44ad863d016a008c4ae8fcd1279022648f81c7120d01be753800308ca1d8a011c949088e24f435680af000622a479587330f12008c93689570ade17b449e8f2b0e661e2400188a90d5a008c936895711c21cbc3e38949011216d426f895f00de41444ac4089815e252449e802311c2123c79587330f12000c45486ad24da255c8248af3011201fc060408982923acc81c837106de498c5b585dd057e0f1404485c2804724f479587330f12252435680af000622a40de80d72146065403784c1004626d2037c48f15e611dc20d838920e201bc17c836f0bc210fa0cac0d7015e24f40ca87cf091e14b405785ec832b1ac40018efd1369035e4a484810d661654057c211127a1ab448380031152257c98e86d10e5e1ccc3e38789129214d429d80d712ae102493687cf2146123c03786b1015d01be579806f209102be29d85350a4a209405781950b6a179430940d7927a241c00188a912be1b4439787c7263a149429a853b049e035c9b088e1042616d424780ae81af257c4838525127a428c06b937505be24c448b801700ba1e42127c95f0d62084c9c090a2842724f425a88e10bd6123c8248af312b2052421242118a7e25220eac52d0bd9073e4c4912282df132c10b8213190900d601a84b3217608440b740d389d6034a0cccd530d3638ea0cbc5510aaa0c32063c5350f49029e019802f19f101c61ce844a804f009c61a8439005600bc61e8c3b096e30fa013c071001e009c053856f0af608ca053c575053501c60138071001202fc063804f014d031e013807480e3065c0638070832f4c0411a80a681db17dc414407386ce50ac9d5406f907a463a033c02900de01cc033843d0c6101be0398067087a10cc21c8b4f01da003c1b5839f039e01bc0ce845d034a381c7108e17032e3872037c07300ce10f421c80ed001e2d3c1b581cf073e10cc01c806f1136075453581991c3507560398067087a10e45a780ed06d6073c1cf800f0cde10cc01c8019009a29ac1f681991472388432a8e1e839f38ac7138e2d0b8e19540e740ed887a01cc0338b4f26de01341f68a0e80e701cc1cf80b0814f0ffc471840280e700e4039829d06021a34340868903aa0dcc219807500322a1c1c080e301da029a0eac24f150e3b7c346803908662bac12e80f5086a0752180c03903c621e214ec07309fe093c5438b1e84bb1fac04c841c80e710e418084ff09fa0dcc039866f0612097471892f31c5d097612e829d096e38aa14ec29d096e171a184c66f1c3e386c710865515c501ce01c800300e50c0601c830112d2078c03a88790096207447191eb129a4bba180c039150e01d2112c13711a505be7b1808302ca05bc5578025065a08940784115a81a0452177c295042a0f0a176c04f08090b2e27b826b0c1e4214034429b853601d2094c36b024d03060608dcb06d204a4635803905da46ec0948c6b06d61142060c2cb1be237840948c6b06be37cc0608d37009a1d843f490e511290bb60948c6b01c60da2165c369025231ac6f98009042a42ec6de42bd846a005a14cc2a5002d059e0b381710ba509ee49e895d115241e44ab4279869a1512133c3cf08fe120c1c5425b9fc21222053c485231a029a039c56f00e508a618482ed06b507f62388f1483cb023c1c590e2833f2d34170412b88f604aa05dc10d01760dac01e8298833324b4266840b1521041e01e81e48017057c00540bb81760d4c01e84fd27a208a437d818d020e2f8205dc0bb00ce005a05dc27d04b602ec27e8edf033e06640018126833f067c33780bb03fa099c70d8e1f0caa2842133c19f0cde02ec177419985ba) (ReplayFast.packedGroup 6 0x3912102c02903ff085c65641bd8d6606f477e40c784ee4ef2054c22705e901ae01f84330fd61184210856a80974cec72440138032004c14d403d807a02a2024c06b03b2164c2c88351040a031c104801703fe155c001889b07b60f7c157804b00920e5c7e141ff841a076400b81ff04220aec3488283035d084610281d9002e0e840ff8e9d088e428c060420d83b2005c0018b688413076423342058006076412241ff83b203dc035c1d903fe01ac11c41ff83b20af20f8c217198d077610b8e7c83b30a043eb4199a61a32346a98d9500560a24130859f0331075699d81d3842a1f520cdcb5f1a31064e7238d53168632320c7c1350409058e2848192829f08e4255814e81e3066c0c780f082b30b040b184b702b1070614481f10e3d056e09a8f62822f08e44ff81c112f6056c08b8a37062e0cea08bc15b038225ec98d8fbd1ece4b7c39784930db228bc438894302b6045c0d1c2e10181045e0108a19038225ec2498a2f03a6190c53a815b053e04e42ef80110fe6003c1b581170cde068c4f489e7013e20845c383ef074d074e0e0897b091e056c1898f66838328642df8a0c82b70a7c236802102b6005c0078a0c82b728340e08a2905523cac3998a1900520dac05c815b04a225ec51b8627062e476c4308a2e83830aa4795872f0db20bf414f41bd8c421d520dac55505ed06ce8b78668835f00dc14d83c90ce5069e9f3929105d90656129829a831718c401041898c962af20bdc003173d045e167811722f505d60718135002d05761b5815c82cb3f9c4648fde82bb126c7fa415b894e04f20a7c5d11dea20bc216414d983207620a2c27301ea08fc0ae4135821a02dc09a82e1068a08e209ac17902f604340b2803b20ee051404b836d10020b5a05bc10d05ae00ec11882390b2202da07ec4fb0041036610a92c88127133c04940d78a7e08d2043c087041101ee2c8807a80df066c03740d586b21dea051c2a9034d024e26c85c280df063c179402391a60eec3718023099e0dcc1ee806f0d123f242428413110501be1dd8eaf26b2066c9ed402387760534393847506ea0f6a008c023000a123c03783bb14c61c9c3f982b10dc60534344841b0772004423a837307b501be00183f3092e043482b40238c86123c00285df1dea01bc09c87f324f22ad401182cf1e561cbc36c92650cfe06bc17e820c80df190c4698a630e4e0d1c7dc881c804704e43f9836120bd0016011806f0126190c4a48ab3000a0b0415a91f914b2028c5464005804601bc25b80051292000c4d48ab315be0ab439786d905fa03f456d84771519033e20d825a814704e45bf4093800a20e44d44005830e01bc00293c7091e008c0a48689057e02fc05183c700060f340498121231a10448c784b7151a2b6c28d87730e6a033c57183491565033e0ee8f2b156500162478187004601bc05f800501471bec3448fe4800b070c0a48005030e0f1c1e2809304ce0afa049c78f03860cf49e6406f8046061c247836700de190c2b78a551dea0f14151825703a901be0c38367004612e425d84b7091e2b8c24b80b501262b6c03782a915660d2c39786d9055202249cc8fe880df061c1b380930ade041408583f108b24f24051839100dd028e84e801681270524126841b090e01be1e388128047053c25c84b7091e2b7424980b500de0d9c0ba8a051566234409a802280df061c05f90e30df60ffc34086890a3215cc1518666804301bc0108a010316286c0378021082e28e44be80cf032a28c2010c0210126036451a806f12fa06d4051848f0b16286c3fa8fd3144a101c91984c301aa1e32051c093146a01bc4be80d70ab2028a06bc09301b228d4037897d036a03543c68875097e101c98592330166289206ac73523462802010ca1b00de25f44f98307012628d40da84a714023ef406a873311821ca4507800f06d6035c7f78a25080e1594065802081af01bc4be8a310b160bc4800809107620f7206ac093146a01bc4be81b51f6e3ef4247858b1436033451a80d5046e3f5c51240938126286a051c85f1401024e00188c100de25f404980a314620bc450040a380062304037897d0126028c512903d0da61cc43588643094219b417d8fbd1401028e00188c100de25f40498a01045e0bc47eb8a3080df035c51a8003118201bc2048a1b144a028c51c84ad0d6208bc0ff8fda8147035c51a8003118201bc2048a25141e286c50081c10b721ccc0e980a30f1248cc518849109b501be06b8a35000623043af8a01038201bc51c85b9062a1ccc80686d51436124451880170146056a06bc57f0472280406b818914720c5496f930b0b7e286a0c4c0d7140201bc0ee822f00520b8416f83d30f9e02f4193930b2466123c0a2812500b5008650083d300424c2c292825081af000c51a8407141e289450d800f22cd01be50081890472035c45392df13e60bec03740d7845e06244608a01002e01743568175261648cc2f480d68313000c0ee83d300d64c2a0adc05d12662892099c7850f061b6476581330312056a067c00311821fb418b900d1ece10240678a0f144a06cc0e98a2a832b000c460819514720c5c8068f670812283c512856f07760ff41c19232832b000c46084a10c86410c1f482fb0bce28920c5ca35147228044be8317082e3efc4608f67201a16b49859233080e092451240d7a6ea)) (q (ReplayFast.packedGroup 6 0xe9208dc05d03ee15b40ec8cdc820b03f4043835f1a32046c61d8017074e15b48fd81048237021c67f821d054a042e663810b03de04744c3410b821603f2043c087002e013e02780ff806e0a6a043c029023603f427c808718761d8466380ff0765046e04380fd06be046c0ec80290ada0ebc482411b9a32046c08ec0291875046e07e8605010e41cc0db8cc71e4a3342088c0fd06be33fc053808718762fa4857410ba1fe4d8c37c408781fa021c27c835f014e042c66e82d10592090a085c0870c0a269c30140d383de0ae466340879a22021c68c80d319ba03f40ec8d15005230ec016856d0572058c66340d3825a30ec0438d1901fa0d7c0538049054a34540698cc6810f03f40438cdd025a30ec13582a5130e4cea043c087005230ec082c0fd036e07bc6688393198d021e07e85b52676097c0cd80870c0503f60008602803b346400e85970b3a334417485d6803b346400e800101fa344200ec00106be029c68c827d010e345c00e8cd103362c8c689401d82fa344400e842f1a1d007668c80010b3603f475080870ca6066c00e40fd89ea337407e860f04d621ba07ec2b9130d03be117822704fe03bc332819e81df09fc11782270ea60dfc5bd400d81de128c0a4800d204a463c20d868702a2042c5aa904a801b260c1af80fd02ae003207ec94d23120f0411c8823068903be25183bb072a10cc1ee40e98ab604c200dc01b145a0e62064c8af1196236c0b288d6818f00e407440c5800a3d9a03cc201051901c6592904c80db0c8c0cf406b8c2e01249824055873606d41fa40478176063a006c00100d2018c023843d08720154006818080ab10e4023843d001a3882023c439087a19bc508403f82b6180a006c65b025d000603480630002011c21e800d007e119c0c5403f8c0a00fa006c00d087a09f41c9899313a1011e03480630002011c15287610759011e1d18017008e0154028816704fa19ca023c00d0746329c015846f03b243f4219939b1cfe369408d8e74807f00fc27d400d887a011c006846709f5011e0068605134d00fe27e8f76801b0a6421982a5007e00340108047020a01ac1d685171dae202c0b3406ba7c62f7a023c03f053209f4219800d0ad629ac5ef836b02bd003614c800d004200fc13e81110ad6148402c84390866503c0f382e5018a0dac0f28400801b148402c803f053209f40b881e7106e07d4758400180c601a4000800d087a011c6b48d6d0c16062c0238d6b042207c2023c43d0002011c13e806c808f01ac038860b087a01e41088029010e02dc01580471b4e085c66840b7840a30ea043c0f501920ba40b88087076e095203cc001031501c621e803f0c9205e4079807880db18c407e406b80021bd4041821102f20712006c069001a10f473f400d80d2018c03584330b6a000473d8d671b4a39f44c984e90a1210e473a83550b3a39e432a800d0d7614a473587b9005e1d9c3748d11219a152c1ea81fc80d710cc0008e7b1ace39d473e8509087239e400690f51cd50006035825f04fa0a0c13b80bb12d200046b380c1194e39fc6d2802b0512434407784331ce900064b4800100da2f84302843300e2009c27b865903a101b60368c69189a316c64b8c3b051200bc34d86f7214901b6036802b09ee074437886c9016e34d49f58d5a816f13dc0e886ef0e421eb437886c9016e04b49f582d31b3502de27b90831afd01b63078d3518d235fc6e9802b214a13dc37583b30e8a4722000c9691bd232bc6b6800100560a24036860517c2398c08e93ea80db04b40c981c080d7119c0358621134d01ae1088969007e01ac036810080d710cc27e89a700d602da031c069018e018a080c2d713320a9a063c18503b625a415c89a700d61884108827d086613f416b82a7133202de00f81d90d1216442d9846280d71884314821104fa25a401f80f500da040411482330456031c0b3829105ad018e15c806903b606140ec8969264e1f5498b81ed07c6195c1048063277a05cc532836b14e1018e0ec8209007e02dc031837911ee50240354063816e10e40a1806305c1082621c866e83db06140ed81d90176180a0edc1850052066615c8f1c830b119c0c282a503f1064e07784331ced05fe7ec8e84820316442c9822880d33924109806904be04046fe88891b2a09841088dc88203097c134818f1b9101a601a80691c8e323458a86eb1d76064c0cc81db02fe08b4253810083b700d40348e47191a2c543758ebb0326155c0cc808307b61f420ccc21b1c91064e034915f1da2064a01ac0e30069064e10e819280d301a47248217042a33e46fe845f217501a60348e49032e066430280491c9613dc0e58d53005232341ec802b00864bec37586ef1d761eb4117821d1ed2076a0ccc049010219f2034c069033207b40148dc883db07b415c8d52833300840248e4b041201a47248199043708546fe41998012226c12c801e80d339240248e4b00d2135c28885150a2e0f640cc82371b9101a672480690b2208dc00b40698a8213440e583d90a821344724821b044e01a411bc215003e37f211ac55b022d01a62a084d10436087464681cb1aa6010c0248e4b1b9201a472286eb1d76076c26482ca843739248af8213842e33e20cccd53191a01a43758ebb1c9238ec0cc90ff043a48fc8af8602842309f40c7420d84be063a104cdc90c1e) (ReplayFast.packedGroup 6 0x1ccc37089b10056125c0b0402b812206e4350865307ee3ab4399878913621b5c4158afd08d22bc40158af705d600bc016836700122662017c2251332234a016c1b90d42194c1fb8ead0e661e244d886d710562bf42348af10bea00ac57b83bb1f3a106c8b8402b8dc22ed2013c013003300bc01b807b004e006415c800913323f84081800100060b7c11786210c5208840cb80f9015221dc323864d005604ac01684af039d00de017802700120064000800300be0944891402f804e00640048fe1017e024c16f822f1fb6100490782031eca21dc90a40278012006415c89991fc2040c0008003019a097c01b80b105be08bc54b8605004e3f6c2008203040200e407c8267009200bc16e8645058e01ac1f28b13085e17bc7c3881080730bbc02f81171f96036c8148d4c806f002400c803700be0004001931e806f002415482b913323f84081800100060124163821f035a061c55a905706260d0c98f873312521b8442e83f30caa156c4c4876d09362bda017c2df045e188431480a8805b3d247fd402b8442108c4c84019857200244cc8fe102060a1c04a80190012000400180cd08aa3d2433b816905de05bc7d7811701b635349028050803300244cc82b905aa2ca47f080950006151c60c84551e92083c33b801900560e9c13986228057306427e84e3174e169c33440018072004c000802f045e0104016825f006e13cc01581d10dd63aec10a8211043a026c5a18006808308bc00480010081010e00483ac807300e40174037806e00bc12f8039831e004a01bc02f002604d40008009019a17ec74284ed00ce00dc7d58433134500de000800902fe012a017c009000600dc00981ff057218cc02180010dea13b40fd8217005e03340338051275a097c14386cb05b61e840554001808e180c01c835f0001011e01c801303b2011a01cc0130072180c13e80090026087c0e1822f05c20ca4310862900f100e600980690072063c108825f057200240ea93268073004c106933a806300ec11888010a39004e00b800980520022007c003022e284450589f517be03a2004c04f0012004c318843b0012004c318803101be003c071801300ba17642ea85c515a204dc1f2802d038e2962018c00f01c6004c0048b8503c610dc01885d50b8a045484b84e30aae0f82018c013001218c2009c00f089e0304009800f00064c2c15b803080270d7c02e803903c6004c81181368073018c016401380720a6c00981a7026d00b6016806f001e00a407180e7007200240099355170a0a6c063860300ca24bc07680e103c2008413183d080df32b4016835f0002085463d402d805a01bc00b802d00d20df416b406f801e038c014892f00cb000c5f58036805b01a41be8065005a08bc05e806f11120504897406f80060adc0518c69031e02da032c1af005b00b40718602805b31ec0168069009232bc136933a805b0a4c037802d042a32b2016c06f00d20a1c066802d014a35a402180650d863aec7ca84c5217d02960168287019a014410a8d6a80df01a414380cd18f6001c01682930c3e350c028c5cd21b5007e0018117003e038c0cc801f0106000c071806f022e01443108629056e0a340e99326803f01bc00181170c0600a411782b91e3a089c00f406f8006045c15c81f900124c4a033c0cd0ca101460288003022e250c117822300ce018c1af80312625019e117822300c60d7c001802902aa3c72028c0031286014401b8603134e2faa028c003022e038c11784d10082072c99381d301c6269c989404184463c7201ec00501420044079400785de00d471a80071c0203ec03740079c3a001c07d82ef0106041c01e822f080204a2003c0a501ae33cc02880671906033471a80e501ba001c020824681af024417740a580a2019c06b406f800e4cea028ce01019a0ae46a58051275e320a028c0e30529001e06c808304be00ec0c78dc104c209ac6c88e37155e01bc003812106ba3d8c05284651f0a0144076903681f70ae47d740d79c6a3ebc21e8433087238a471b8e2507960fac33786550ec2382c2218b1106d62bd2069c0d301ae0434001889b236a06bc34840d381ae01d408680d31611035e03a9033032a3f1a069c53f0b45029e1f0842b07bd00fe0c3801d814e000c01f80a704220072053c0d3014e005a069c017006a180a053d1650039026e1118d42810f0a040c7401d845e021c00e836b06be018c04d8aaa809b0124053401d809a0124043801d014f01fc00b401d809a007402e820501f62faa026c04d0052029a026c01d17d6021c04d801d0dea0134010861103b9029e00b80870136088c78e8021075e180c37a80a70c1603bc32440a78c060bec154836b1139026e29f82a0810f01d400b80870ae2007c30140878542013403b82a913ea4c2c0e64077802e01d60018076809b007415c81f9260e081200ec01d1a3200dc0248d150572331c2bf82c301f900762da804d04da0074676404d809a30ec07e8075050a1bc203ac0fd09f20d7c05380d303a1013668b8707009a00a466e404d81fa09ac02686351a290136688860f04d603f401b80d7013609dc0db8cd0806f08bc07e808719fe0874085804d006e34643da933b19ba0e4c0cd4037809a021c088821d010e33fc08580fd06be00da026c21d010e33fc08580fd06be041408d8c3b006f00dc02680750092))) (q (q (ReplayFast.packedGroup 6 0x4c043821110b90036003800b0006045c048800112fe280c20382f1000a289c0ae8a328017194c002800f001a002a007c0030469003600181170002001c04892a30ca62cd420380830d3a00344b989f927ca03740f983bb13f90036003809100260aa43808f2a8017000c00982a90002448c059800a800f0014007800d045e001c27e80110026188431480090446065c1138037020100360098007001e13f400886210c520034013822f00f20cba008c0130012266400182e105be05341388026801f001400483a7001e001c29e80130c4200241178515001a1d84113819701f2193441e85af065e0042007c013001e0b82008c0270201001e008843d000d005600480fa802300241d78004800f001c0078012800f004c1708007000a1d840214007801a0ea430280110012004c0008023000e00642c08045002900660048003003d005671c8d4d09d201f2008c333001b00442e8800d002217cc0024011801a009c008400d8026003413e8328801b00247f080130c8a00341178241168e089c036400d80123f84009849901de3d5a002c003000a0032008c2e10025001600982a90002000c002818724f22ad40dc86ab25ca1cbc39986d90f121b84203801507e600444d58019111a2b948bc89c915ce21c482f40198002061c001801507e600444d58013156a0aa400480191126417c47080d508363b647f0803d000100660008187000600541f980190d5e000c25385d100564e1a00cc00300022ad493c8187012202844d582f106260564573836112d50056001800100262ad40c382a9001200444d5922b1126223451680151332048c0464015a7fa0bac208885915cd00160028013002a003e13e8018800b001452481c713e900160048015279a006c00982cd05c20b5c2fb822f080200944cc80051fae103c1de9023152e02fc15488e1001e0e341c78a2d23d600cc22084e306ee0f92007c5f7002600247f1800f11ee0a9c18e855b0c524c82019c0091332015a002c00100062acc00280c50eea38c49658206804b0c6443886af0ad60e0200dc009279a004c19983290c8a2a5c0cf401580260aa400080150142027404b800504ca4b3c0208206802b1aa400a8ab3133a0094249801b157100960128013127626749518091055204cc25f40259566026404f92b300960ce200ac09100260aa40008f2b0e661b8400a8005016a0c4c0b040158026026404f8091017e0aa400a803307761fcc344801b11c2013c817813b091a039419f401b8fe615cc000848f096e3f4c5c481b2802b004c1548047009e2384247840f002a4f1c94b8fff1039005604c809f00260aa44788f2b0e5e1b6400a82fd1359005605f8013071a0e3c012801b002a19fc3438601023d013e04c809f05fe012c25840478132027c00982a91e561ccc370872f0db20244000831305e2253c0ac8a5f008e2384236846915f22bbc025c5f5002a186c1c7808c808f004c247840f04fa4932020c1ab0bea0e3c30d40398002000c0b44037868221da019c0bf25a900be8b7855105b100b677d81530d8e0d72011c023005a31d40198c85019631840ec8c87005e32048cc8655006d00be0b78023005a31d464280cb18c200cc01783d718f2153415c8365188a1ce43a08f3109f20d3c0c7808104be3164217933b03ae31f2017c023005a31d40198c85019631840ec8c87005e156c1b280378e7e1eb435d808118b100be0168c7518f632140658c61004600dc08b81c7055600cc0178c790a9a076464384f906ca0acc39f86530f5a00e40728677015a42cc63b805518fe11b44e285bd032e051a01cc30b046500de011802d18ea00cc0658c61005e07642c8807f006e457c200803e806f1554213402f83b2321c64285571e2a11f42388c7d0b360d9439c849f0ece106486680eb18b209cc92c402d98fe31ec21c84b71901008e0118c33042e3212011c01702b631ec0018007190a160415c801f9f5e045a008c0090171003611c8abb0022003457b8951004626c49ab801f15fe2b7c1788b371ece05ec23485d115e218fc048802b801226649b482dd07c9008e0008009038602e42f88097001a061c0d887128023003457b801115fe008c004800112a22aec00f84a9038617c40b683150059008e56f88d900222bfc34f848f001a2bdc25489b1027e27ac55d4011894e2b7a006cabb001a004418a8afe8023003417d801100461274321873715fa219c4a8400d8022008c96f900d091e00340158aff15be0eec875841b15e211a44a8402b801a00440df86ad1d5a1ccc3c48023203e26c40c18ade801b00440df86ad1d5a1ccc36a878900464b7c574903d012200ac57f901f1362003456f402b8022008c96f80cd005612940a7894c805700440df86ad1d5a1ccc36a8ae9032240f2008c8d9157600ac0088afe805723644a88001005600bc0868a60805f2544000802b0292002405c8311005b070c4a880010012061c2f880c5079a027404b81128023000424e8643005e2aec01682fb0e6e113c08480050022055c530830f136100b655d802f00023d9c062801102ae298401689b0805f25440bd8469015e2bc2016c95103761ab475687330dc21cbc36c8643093a00040048159023202440678af0804703348c1849b0045007e4d88495027e1a840158317003e07ac46c402b83721a8432983f71d5a) (ReplayFast.packedGroup 5 0x9d4138824b10ba008c08682e2800f0014170801a800b0d142c8800501ee14cc29c830d107a000c000847b02d500163598efd000e02c40028003000200940534005816200143598efd0a0e1884299856f1e9212f40c640078d66000c77e800107be00142838f48800b1acc0018efd009214e44408363077a00b2001c089002200340028003000e17649e1815f00c2003a001c011000600a415c800102de09fc0068005002e4f0c2738206802f131c8514007811211b4a058061000d00460028003068a0b82006c00d0d6600145cb400d8006002e00089a70cd1001600e80030a4a003435b80190a7e0e74008808900160b7c47a8e9d16021024002400d803a000c0178017001a007c01f8857279209340d080c3029600ac170401780060764017802d00fe00fa006c027000701dc00c801d0062000c3ee800d0181000e0188089002e034c951805d000600cc0078177000900ce0188089002e034c951805d000601dc00c801d1e5610243978b010db211a47f44031886201da017c0311da63d24871802f052e0b82018c01700ea00647694001806a000400b402b8b22188416b82a701ea0c6a00acbd717b1000e0018ab300562dc400c8014805f15bc0de402d80320b12015c01d001100962c88052803300942c9802b06d60062015c02b004a137c2b7857502962c249c090a3034500ae061808f279100962b784df0aea00942b785950a7614d426f857501fe005c0a2802b17c20a2ca15402b8ade16542ba80ff0099009e024807e804b269c07f8016800300040ad40218002032200fc00100e5006e00082448033000428940158002147a009c001024d004600081a4801f000422b400d800226d2005c0010e2d00260008238800f000447240058002237a001c8cd000300040e18009043e05d4000c0050006004c000854705be001c006801105c20764004820b06ba03c4046822f03be037402d8099013e306414780bb0a4a4a8c00582a904e6003c1da86b5055645bc2f2802d0852123c00a831f08b60c8200ac013055200240019339035201c411e89668023001c009800505c20b7c072800103b24a2411780bb0006151c004803b0062147404281250802022a000c001001b00144d38012800b004c003818f000e006400680050012193415580f8801b0034000c00b000e00040018015000a0044128818880330034117800b1fb600e400a8007002618a4310802e802303740728a970aea091a006c27d0025002e0008003001600348918a050022123c50e813d0042022400989f705c2272409c93ef14290046000800d140a000c8918013055227dc47080b302bd00360068007001f)) (q (ReplayFast.packedGroup 2 0x1400783b5039225940ce400f80060dcc002800b253e007401491970432004c3a483f90b2609e4047800300020f84253849b03d1002e0028015001e48ec4a6800a801f001c001885700b209ba006c029001a0004087400d800e00140018001253e253477280a7001a2f541df838f0295003600380290006) (q (ReplayFast.packedGroup 1 0x3fea002c077000a0b7c0038273001a00741548005000600040058e9d001e0f941ef903b130612a41d88b83004201840688bc8801f0ae4001837506e6) (ReplayFast.packedGroup 0 0x240028003003200041b5898308f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30989 : (runProg 6 (evenMask 217) (s30989,get4 s30989 0) p30989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h48 h74 h76 h82 h84 h85 h86 h88 h96 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u21 := (R u85 Z1023 85)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u81 := (R u113 (R u85 (R u65 Z856 65) 85) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30989 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4084 u36 36) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1063 85),(R (R Z5266 u84 84) u96 96),(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨(R Z2027 u104 104),(R Z6624 u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3063 127),Z7694,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4584 u36 36),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u74 Z1330 74),Z5586,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2330,Z6835,Z2330,Z2330⟩,⟨(R u127 Z3250 127),(R (R Z7828 u104 104) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4925 u76 76) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1503,(R Z5790 u38 38),Z1503,Z1503⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7004 u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3531⟩,⟨⟨Z721,(R Z5093 u38 38),Z721,Z721⟩,⟨(R Z1789 u36 36),Z6280,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2871,(R Z7573 u108 108),Z2871,Z2871⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4172,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1154 u24 24),(R Z5287 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2115 106),(R Z6688 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3106,(R Z7717 u104 104),Z3106,Z3106⟩⟩,⟨⟨Z288,(R (R Z4734 u76 76) u84 84),Z288,Z288⟩,⟨Z1389,(R Z5660 u96 96),Z1389,Z1389⟩,⟨Z2382,(R Z6858 u108 108),Z2382,Z2382⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z555 79),(R Z4971 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1532,Z5855,Z1532,Z1532⟩,⟨(R u113 Z2636 113),(R (R Z7029 u108 108) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3585⟩,⟨⟨(R u79 Z751 79),(R Z5140 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1854,Z6446,Z1854,Z1854⟩,⟨(R u113 Z2940 113),Z7611,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3800⟩⟩,⟨⟨⟨Z88,Z4368,Z88,Z88⟩,⟨Z1239,(R Z5510 u96 96),Z1239,Z1239⟩,⟨Z2189,(R Z6729 u118 118),Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R Z7743 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4782 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1406,(R (R Z5717 u38 38) u96 96),Z1406,Z1406⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6922,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3328⟩,⟨⟨(R u15 Z634 15),(R (R Z5006 u76 76) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6016,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2695 u84 84),Z7343,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3639⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5164 u38 38),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1905,Z6496,Z1905,Z1905⟩,⟨(R Z2991 u42 42),Z7640,(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3849⟩⟩,⟨⟨⟨Z158,Z4468,Z158,Z158⟩,⟨(R u18 Z1290 18),(R Z5548 u36 36),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2238 u108 108),Z6818,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3201,(R (R Z7780 u104 104) u118 118),Z3201,Z3201⟩⟩,⟨⟨Z390,(R Z4871 u38 38),Z390,Z390⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5759 u36 36) u38 38),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2537 113),Z6978,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3456⟩,⟨⟨(R Z696 u10 10),(R (R Z5028 u38 38) u76 76),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6080,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2808 63),(R Z7372 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3691⟩,⟨⟨Z961,(R (R Z5236 u84 84) u96 96),Z961,Z961⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6562 u118 118),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u106 Z3011 106),(R (R Z7668 u104 104) u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4100 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u85 (R Z1070 u81 81) 85) u86 86),(R (R Z5271 u36 36) u84 84),(R (R u85 (R Z1070 u81 81) 85) u86 86),(R (R u85 (R Z1070 u81 81) 85) u86 86)⟩,⟨(R u48 Z2039 48),(R Z6640 u104 104),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3083,Z7701,Z3083,Z3083⟩⟩,⟨⟨(R u65 Z233 65),(R Z4620 u38 38),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,(R Z5606 u96 96),Z1343,Z1343⟩,⟨Z2344,Z6839,Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R (R Z7832 u104 104) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u74 Z502 74),(R (R Z4929 u76 76) u84 84),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u22 Z1509 22),(R Z5795 u38 38),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2598 49),(R Z7011 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3553⟩,⟨⟨(R u15 Z731 15),Z5113,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1799,Z6292,Z1799,Z1799⟩,⟨(R Z2882 u24 24),Z7578,(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4204 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1162 88),(R Z5300 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,(R Z6704 u118 118),Z2135,Z2135⟩,⟨Z3115,(R Z7724 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4742 u38 38) u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1394,(R Z5671 u36 36),Z1394,Z1394⟩,⟨(R u106 Z2392 106),(R Z6865 u104 104),(R u106 Z2392 106),(R u106 Z2392 106)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z583,(R Z4977 u76 76),Z583,Z583⟩,⟨(R (R Z1547 u86 86) u96 96),Z5902,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2656,Z7321,Z2656,Z2656⟩,Z3613⟩,⟨⟨(R u79 Z755 79),(R (R Z5148 u36 36) u38 38),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1867 u104 104),Z6458,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2952 113),(R Z7617 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4388 u38 38),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1261 u17 17),(R (R Z5532 u36 36) u96 96),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2197,Z6770,Z2197,Z2197⟩,⟨(R u127 Z3163 127),(R (R Z7752 u104 104) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4824,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1410,(R (R Z5723 u38 38) u96 96),Z1410,Z1410⟩,⟨(R u49 Z2515 49),(R Z6927 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3357⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1630 u24 24),Z6028,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2699 u84 84),Z7349,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3645⟩,⟨⟨(R u22 (R u18 Z876 18) 22),(R (R Z5212 u36 36) u84 84),(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z1917,(R Z6516 u108 108),Z1917,Z1917⟩,⟨(R u106 Z2997 106),(R Z7645 u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3861⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4512,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u18 Z1299 18),(R Z5553 u38 38),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u48 Z2249 48),(R Z6822 u104 104),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3225 u118 118),(R Z7796 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z401 u104 104),Z4901,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u85 Z1478 85),(R Z5765 u36 36),(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨(R u49 Z2543 49),Z6983,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3465⟩,⟨⟨(R u74 Z704 74),(R Z5046 u76 76),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6092,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2826 63),(R Z7380 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3703⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5245 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1978,(R Z6576 u104 104),Z1978,Z1978⟩,⟨(R u63 Z3023 63),(R Z7672 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4008 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4120 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R Z1075 u81 81) 85),(R (R Z5276 u36 36) u84 84),(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z2083,Z6660,Z2083,Z2083⟩,⟨Z3091,Z7708,Z3091,Z3091⟩⟩,⟨⟨Z247,Z4676,Z247,Z247⟩,⟨Z1370,(R Z5611 u36 36),Z1370,Z1370⟩,⟨(R u48 Z2351 48),Z6844,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3259 127),(R (R Z7846 u108 108) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R u74 Z506 74) u76 76),(R (R Z4935 u76 76) u84 84),(R (R u74 Z506 74) u76 76),(R (R u74 Z506 74) u76 76)⟩,⟨Z1513,(R Z5806 u38 38),Z1513,Z1513⟩,⟨(R u113 Z2621 113),(R (R Z7017 u104 104) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3563⟩,⟨⟨(R u79 Z743 79),(R Z5127 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1810,Z6412,Z1810,Z1810⟩,⟨(R u88 Z2892 88),Z7585,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4236 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5305 u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2170 106),Z6719,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3121 u108 108),(R Z7728 u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z300,(R Z4759 u38 38),Z300,Z300⟩,⟨Z1398,Z5701,Z1398,Z1398⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6869 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z587 u10 10),(R (R Z4982 u38 38) u76 76),(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R Z1551 u86 86),Z5982,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2671 u36 36),Z7333,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3617⟩,⟨⟨(R u15 Z760 15),(R Z5154 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z6472,Z1871,Z1871⟩,⟨(R u113 Z2958 113),Z7629,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4412,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1268,(R Z5537 u96 96),Z1268,Z1268⟩,⟨(R Z2212 u47 47),Z6775,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3175,(R Z7760 u108 108),Z3175,Z3175⟩⟩,⟨⟨Z366,(R (R Z4859 u36 36) u38 38),Z366,Z366⟩,⟨Z1414,(R Z5742 u96 96),Z1414,Z1414⟩,⟨(R u113 Z2526 113),(R Z6964 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3392⟩,⟨⟨(R u79 Z659 79),(R (R Z5018 u36 36) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6054,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u85 Z2739 85) 113),Z7354,(R u113 (R u85 Z2739 85) 113),(R u113 (R u85 Z2739 85) 113)⟩,Z3661⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R Z5225 u36 36) u84 84),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1923,Z6532,Z1923,Z1923⟩,⟨(R u106 Z3003 106),(R Z7650 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3868⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4532 u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1315,(R Z5558 u38 38),Z1315,Z1315⟩,⟨Z2295,(R Z6827 u118 118),Z2295,Z2295⟩,⟨(R Z3229 u118 118),(R (R Z7810 u108 108) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4911 u36 36) u76 76),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1482 85),(R Z5776 u36 36),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u49 Z2547 49),Z6988,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3495⟩,⟨⟨(R u74 Z709 74),(R Z5056 u76 76),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u106 Z1753 106),Z6248,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u127 Z2841 127),(R Z7386 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3719⟩,⟨⟨(R u18 Z974 18),(R Z5255 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1984,Z6592,Z1984,Z1984⟩,⟨(R u127 Z3045 127),(R Z7679 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4144,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1096 22),(R (R Z5282 u38 38) u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2108 u42 42),(R Z6676 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3096,(R (R Z7713 u104 104) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z277,Z4704,Z277,Z277⟩,⟨Z1377,Z5641,Z1377,Z1377⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6851 u108 108),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3264⟩,⟨⟨(R u15 Z519 15),(R Z4966 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u22 Z1517 22),(R Z5814 u38 38),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2632 113),(R Z7021 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3574⟩,⟨⟨(R u79 Z747 79),Z5136,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1815,(R Z6432 u108 108),Z1815,Z1815⟩,⟨(R u49 Z2914 49),Z7596,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4328 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5312 u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6723,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u63 Z3127 63),(R Z7732 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4776 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1402,(R (R Z5712 u36 36) u96 96),Z1402,Z1402⟩,⟨(R u48 Z2468 48),(R Z6879 u118 118),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3320⟩,⟨⟨(R Z591 u10 10),(R Z5000 u76 76),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5996,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2684,Z7339,Z2684,Z2684⟩,Z3632⟩,⟨⟨(R u15 Z764 15),(R Z5159 u38 38),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1896 u38 38),Z6484,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2978,Z7635,Z2978,Z2978⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4432 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1285 u81 81),(R (R Z5542 u36 36) u38 38),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2231,Z6807,Z2231,Z2231⟩,⟨Z3196,Z7765,Z3196,Z3196⟩⟩,⟨⟨(R Z379 u24 24),(R Z4865 u36 36),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5753 u36 36) u38 38),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2531 113),Z6973,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3434⟩,⟨⟨(R Z692 u10 10),(R (R Z5023 u38 38) u76 76),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6064,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u22 Z2762 22),(R Z7360 u118 118),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3684⟩,⟨⟨(R Z938 u17 17),(R Z5230 u84 84),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1968,Z6548,Z1968,Z1968⟩,⟨(R u106 Z3007 106),(R Z7658 u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4552 u96 96),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1321,Z5575,Z1321,Z1321⟩,⟨(R Z2318 u47 47),Z6831,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3238 63),(R (R Z7823 u104 104) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4919 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1496,(R Z5781 u36 36),Z1496,Z1496⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6994 u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3505⟩,⟨⟨(R u74 Z714 74),(R Z5065 u84 84),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1761,Z6264,Z1761,Z1761⟩,⟨(R u127 Z2850 127),(R Z7393 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3735⟩,⟨⟨(R u18 Z985 18),(R (R Z5260 u84 84) u96 96),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z2001 u47 47),Z6608,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z3056 127),(R Z7685 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4068 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4087 u38 38) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1064 85),(R (R Z5267 u84 84) u96 96),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R Z2028 u104 104),Z6628,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3068,(R Z7695 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),(R Z4592 u38 38),(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u74 Z1333 74),(R Z5589 u38 38),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2338,Z6836,Z2338,Z2338⟩,⟨(R u127 Z3251 127),(R Z7829 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u74 Z491 74),(R (R (R Z4926 u76 76) u84 84) u96 96),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1504,(R Z5791 u38 38),Z1504,Z1504⟩,⟨Z2594,Z7006,Z2594,Z2594⟩,Z3536⟩,⟨⟨(R u15 Z726 15),(R Z5104 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1796,Z6284,Z1796,Z1796⟩,⟨Z2876,Z7574,Z2876,Z2876⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4184,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u85 Z1156 85) 88),(R Z5289 u84 84),(R u88 (R u85 Z1156 85) 88),(R u88 (R u85 Z1156 85) 88)⟩,⟨(R u106 Z2116 106),Z6692,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3108,(R Z7718 u108 108),Z3108,Z3108⟩⟩,⟨⟨Z291,(R Z4737 u76 76),Z291,Z291⟩,⟨Z1390,(R Z5661 u96 96),Z1390,Z1390⟩,⟨Z2383,Z6860,Z2383,Z2383⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z556 79),(R Z4973 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1533,Z5860,Z1533,Z1533⟩,⟨Z2645,(R Z7034 u118 118),Z2645,Z2645⟩,Z3589⟩,⟨⟨(R u79 Z752 79),(R Z5145 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1860,Z6448,Z1860,Z1860⟩,⟨(R u113 Z2943 113),(R Z7612 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4372,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1242,Z5515,Z1242,Z1242⟩,⟨Z2191,Z6767,Z2191,Z2191⟩,⟨(R u127 Z3153 127),(R Z7746 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4783 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1407,(R (R Z5719 u38 38) u96 96),Z1407,Z1407⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6923,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,Z3351⟩,⟨⟨(R u79 Z645 79),(R (R Z5009 u76 76) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1627 u24 24),Z6020,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2696 u84 84),(R Z7346 u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3641⟩,⟨⟨(R u79 Z786 79),Z5182,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1906,Z6500,Z1906,Z1906⟩,⟨Z2992,(R Z7641 u118 118),Z2992,Z2992⟩,Z3854⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4472 u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1292,(R Z5549 u36 36),Z1292,Z1292⟩,⟨(R Z2240 u108 108),Z6819,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3203,(R Z7781 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u88 Z391 88),(R Z4873 u38 38),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1447,(R (R Z5760 u36 36) u38 38),Z1447,Z1447⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6979,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3458⟩,⟨⟨(R Z697 u10 10),(R Z5030 u76 76),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z6082 u108 108),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2811 63),Z7374,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3694⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R Z5237 u36 36) u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1975 u118 118),(R Z6564 u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3013,(R Z7669 u104 104),Z3013,Z3013⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4104 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u85 (R Z1071 u81 81) 85) u86 86),(R (R Z5272 u36 36) u84 84),(R (R u85 (R Z1071 u81 81) 85) u86 86),(R (R u85 (R Z1071 u81 81) 85) u86 86)⟩,⟨Z2040,(R Z6644 u104 104),Z2040,Z2040⟩,⟨Z3085,Z7702,Z3085,Z3085⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z4628,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1364,(R Z5607 u96 96),Z1364,Z1364⟩,⟨Z2345,Z6840,Z2345,Z2345⟩,⟨(R u127 Z3255 127),(R Z7834 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),(R (R Z4931 u76 76) u84 84),(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1510,(R Z5802 u38 38),Z1510,Z1510⟩,⟨(R u49 Z2606 49),Z7013,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3559⟩,⟨⟨(R u15 Z732 15),Z5114,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1800,Z6402,Z1800,Z1800⟩,⟨(R Z2883 u24 24),(R Z7581 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3763⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4212 u84 84) u96 96),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 Z1165 88),(R Z5301 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2167 106),Z6708,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3118 u108 108),(R (R Z7725 u108 108) u118 118),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4749 u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1395,(R Z5679 u38 38),Z1395,Z1395⟩,⟨(R u106 Z2393 106),(R Z6866 u104 104),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u63 Z3273 63)⟩,⟨⟨Z584,(R Z4978 u76 76),Z584,Z584⟩,⟨(R (R Z1548 u86 86) u96 96),Z5942,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2665,(R Z7330 u118 118),Z2665,Z2665⟩,Z3614⟩,⟨⟨(R u79 Z757 79),(R Z5149 u36 36),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1868 u108 108),Z6460,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2953 113),Z7622,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4399,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1262,(R (R Z5533 u38 38) u96 96),Z1262,Z1262⟩,⟨Z2199,Z6771,Z2199,Z2199⟩,⟨(R u127 Z3164 127),(R Z7753 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z349,(R (R Z4849 u36 36) u96 96),Z349,Z349⟩,⟨Z1411,(R (R Z5724 u38 38) u96 96),Z1411,Z1411⟩,⟨(R u49 Z2518 49),Z6929,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3359⟩,⟨⟨(R u79 Z656 79),(R (R Z5013 u36 36) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1631 u24 24),Z6038,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2700,Z7350,Z2700,Z2700⟩,Z3647⟩,⟨⟨(R u22 (R u18 Z877 18) 22),(R (R Z5213 u38 38) u84 84),(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1919,Z6520,Z1919,Z1919⟩,⟨Z2998,(R Z7647 u108 108),Z2998,Z2998⟩,Z3863⟩⟩,⟨⟨⟨Z174,(R (R Z4516 u36 36) u96 96),Z174,Z174⟩,⟨(R u18 Z1303 18),(R Z5554 u38 38),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2252,(R Z6824 u108 108),Z2252,Z2252⟩,⟨Z3226,(R (R Z7798 u104 104) u108 108),Z3226,Z3226⟩⟩,⟨⟨Z406,Z4903,Z406,Z406⟩,⟨Z1479,(R Z5766 u36 36),Z1479,Z1479⟩,⟨(R u49 Z2544 49),Z6984,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3488⟩,⟨⟨Z705,(R Z5049 u76 76),Z705,Z705⟩,⟨(R u106 Z1749 106),(R Z6096 u118 118),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u127 Z2834 127),(R (R Z7381 u104 104) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3704⟩,⟨⟨(R Z969 u81 81),(R Z5246 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1980,Z6580,Z1980,Z1980⟩,⟨(R u63 Z3024 63),(R Z7673 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4012 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4124 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R (R Z5277 u38 38) u84 84),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z2095,Z6664,Z2095,Z2095⟩,⟨Z3093,Z7709,Z3093,Z3093⟩⟩,⟨⟨(R u22 Z261 22),Z4684,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1371,(R Z5614 u36 36),Z1371,Z1371⟩,⟨(R u48 Z2352 48),Z6845,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3260 127),(R (R Z7848 u108 108) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z512,(R (R Z4936 u76 76) u84 84),Z512,Z512⟩,⟨(R u22 Z1514 22),(R Z5808 u38 38),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2622 113),(R Z7018 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3564⟩,⟨⟨(R u79 Z744 79),(R Z5128 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1812,Z6416,Z1812,Z1812⟩,⟨(R u88 Z2903 88),Z7587,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3769⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4244 u84 84),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5306 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6720,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R Z3122 u108 108),Z7729,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4773 u84 84) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1399,(R (R (R Z5708 u36 36) u38 38) u96 96),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6872 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z588 u10 10),(R Z4989 u76 76),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5984,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2678,Z7334,Z2678,Z2678⟩,Z3618⟩,⟨⟨(R u15 Z761 15),(R Z5155 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1885,(R Z6474 u108 108),Z1885,Z1885⟩,⟨Z2961,Z7631,Z2961,Z2961⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4416,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1274,(R Z5539 u96 96),Z1274,Z1274⟩,⟨(R Z2214 u47 47),Z6776,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3177,(R (R Z7761 u108 108) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R Z374 u24 24),(R Z4860 u36 36),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1418,(R Z5750 u96 96),Z1418,Z1418⟩,⟨(R u113 Z2527 113),Z6970,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3395⟩,⟨⟨(R u79 Z660 79),(R (R Z5019 u36 36) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6056,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),(R Z7355 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3663⟩,⟨⟨Z917,(R (R Z5226 u38 38) u84 84),Z917,Z917⟩,⟨Z1955,Z6536,Z1955,Z1955⟩,⟨Z3004,(R Z7653 u104 104),Z3004,Z3004⟩,Z3873⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4536 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u74 Z1317 74),Z5560,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2300,Z6828,Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R Z7815 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4912 u38 38) u76 76),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1490 85),(R Z5777 u36 36),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6989,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3496⟩,⟨⟨(R u74 Z710 74),(R (R Z5062 u84 84) u96 96),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u106 Z1755 106),Z6252,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u127 Z2846 127),(R Z7389 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3724⟩,⟨⟨Z979,(R Z5256 u84 84),Z979,Z979⟩,⟨Z1990,(R Z6596 u118 118),Z1990,Z1990⟩,⟨(R u127 Z3049 127),(R (R Z7680 u108 108) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4056 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4148 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u22 (R Z1100 u21 21) 22) u24 24),(R (R Z5283 u38 38) u84 84),(R (R u22 (R Z1100 u21 21) 22) u24 24),(R (R u22 (R Z1100 u21 21) 22) u24 24)⟩,⟨(R u106 Z2110 106),(R Z6680 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3097,(R Z7714 u104 104),Z3097,Z3097⟩⟩,⟨⟨Z282,Z4708,Z282,Z282⟩,⟨Z1381,(R (R Z5653 u36 36) u96 96),Z1381,Z1381⟩,⟨(R u106 Z2379 106),Z6853,(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z4968 u76 76) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1518 22),(R Z5815 u38 38),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2633 113),(R Z7022 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3575⟩,⟨⟨(R u79 Z748 79),Z5137,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z6436,Z1817,Z1817⟩,⟨(R u49 Z2920 49),(R Z7598 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4332 u36 36),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1235,(R Z5422 u38 38),Z1235,Z1235⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z6724 u104 104),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u63 Z3128 63),(R Z7734 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4778 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1403,(R (R Z5714 u36 36) u96 96),Z1403,Z1403⟩,⟨(R u48 Z2469 48),(R Z6881 u118 118),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3324⟩,⟨⟨Z618,(R (R (R Z5002 u36 36) u76 76) u96 96),Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6004 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2685,Z7340,Z2685,Z2685⟩,Z3633⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5160 u38 38),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1899,(R Z6486 u118 118),Z1899,Z1899⟩,⟨(R Z2986 u42 42),(R Z7636 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3843⟩⟩,⟨⟨⟨Z139,Z4440,Z139,Z139⟩,⟨(R Z1286 u81 81),(R Z5543 u36 36),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2235,(R Z6811 u104 104),Z2235,Z2235⟩,⟨Z3197,(R Z7766 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z380,(R Z4867 u36 36),Z380,Z380⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5755 u36 36) u38 38),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2532 113),Z6974,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3437⟩,⟨⟨(R Z693 u10 10),(R (R Z5024 u38 38) u76 76),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6068,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u22 Z2768 22),(R Z7363 u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3686⟩,⟨⟨(R Z940 u17 17),(R Z5232 u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6552 u108 108),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u106 Z3008 106),(R Z7662 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3880⟩⟩,⟨⟨⟨Z194,(R (R Z4556 u36 36) u38 38),Z194,Z194⟩,⟨(R u74 Z1324 74),Z5576,(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨(R Z2319 u47 47),(R Z6832 u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7824 u104 104) u108 108),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4920 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1500,(R Z5782 u36 36),Z1500,Z1500⟩,⟨(R u113 Z2569 113),Z6998,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3506⟩,⟨⟨(R u74 Z715 74),(R Z5070 u84 84),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1765,(R Z6268 u104 104),Z1765,Z1765⟩,⟨(R u127 Z2852 127),(R Z7395 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3739⟩,⟨⟨(R u18 Z986 18),(R (R Z5262 u84 84) u96 96),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z2002 u47 47),(R Z6612 u108 108),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z3057 127),(R Z7687 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4072 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4088 u38 38) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1065 85),(R (R (R Z5268 u36 36) u38 38) u84 84),(R u85 Z1065 85),(R u85 Z1065 85)⟩,⟨Z2029,(R Z6632 u104 104),Z2029,Z2029⟩,⟨Z3071,Z7696,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z227 65),(R Z4600 u38 38),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1336 u82 82),(R (R Z5598 u36 36) u96 96),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2342,(R Z6837 u118 118),Z2342,Z2342⟩,⟨(R u127 Z3252 127),(R (R Z7830 u104 104) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1507,(R Z5793 u38 38),Z1507,Z1507⟩,⟨(R u49 Z2596 49),(R Z7007 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3538⟩,⟨⟨(R u15 Z727 15),(R Z5105 u36 36),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1797,(R Z6286 u118 118),Z1797,Z1797⟩,⟨Z2880,(R Z7576 u118 118),Z2880,Z2880⟩,Z3760⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4188,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u88 (R u85 Z1158 85) 88),(R Z5290 u84 84),(R u88 (R u85 Z1158 85) 88),(R u88 (R u85 Z1158 85) 88)⟩,⟨Z2121,(R Z6696 u118 118),Z2121,Z2121⟩,⟨Z3110,Z7720,Z3110,Z3110⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4740 u76 76) u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1392,(R Z5662 u96 96),Z1392,Z1392⟩,⟨Z2384,(R Z6861 u118 118),Z2384,Z2384⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u79 Z557 79),(R Z4974 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1536,Z5862,Z1536,Z1536⟩,⟨Z2647,(R Z7036 u118 118),Z2647,Z2647⟩,Z3591⟩,⟨⟨(R u79 Z753 79),(R Z5146 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6452,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2946 113),(R (R Z7613 u104 104) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4380 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1259 u17 17),Z5519,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2192,Z6768,Z2192,Z2192⟩,⟨(R u127 Z3154 127),(R (R Z7749 u104 104) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4816 u36 36),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1408,(R (R Z5720 u38 38) u96 96),Z1408,Z1408⟩,⟨(R u49 Z2509 49),Z6924,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3352⟩,⟨⟨(R u79 Z646 79),(R (R Z5010 u76 76) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1628 u24 24),(R Z6022 u118 118),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2697 u84 84),Z7347,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3642⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5190,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1911,(R Z6508 u104 104),Z1911,Z1911⟩,⟨(R u106 Z2994 106),Z7642,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3858⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4504,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u18 Z1293 18),(R Z5550 u36 36),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2241,Z6820,Z2241,Z2241⟩,⟨Z3210,(R (R Z7789 u108 108) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u88 Z393 88),(R Z4874 u38 38),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1470,(R Z5762 u36 36),Z1470,Z1470⟩,⟨Z2541,(R Z6980 u118 118),Z2541,Z2541⟩,Z3460⟩,⟨⟨(R u74 Z702 74),(R Z5034 u76 76),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6084 u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),(R Z7375 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3696⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R Z5238 u38 38) u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6568,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3018,(R Z7670 u104 104),Z3018,Z3018⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4112 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u85 (R Z1072 u81 81) 85) u86 86),(R (R Z5274 u36 36) u84 84),(R (R u85 (R Z1072 u81 81) 85) u86 86),(R (R u85 (R Z1072 u81 81) 85) u86 86)⟩,⟨(R u48 Z2050 48),(R (R Z6646 u104 104) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3086,(R Z7703 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z238 65),Z4644,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1366,(R (R Z5608 u36 36) u38 38),Z1366,Z1366⟩,⟨Z2347,(R Z6841 u104 104),Z2347,Z2347⟩,⟨(R u127 Z3257 127),(R Z7836 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),(R (R Z4932 u76 76) u84 84),(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨(R u22 Z1511 22),(R Z5804 u38 38),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2608 49),(R Z7014 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3560⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5118 u38 38),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1808,Z6404,Z1808,Z1808⟩,⟨(R Z2884 u24 24),Z7582,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4216 u36 36) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1218 88),(R Z5302 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2168 106),(R Z6712 u118 118),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3119,(R Z7726 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R Z298 u86 86),(R Z4751 u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1396,Z5699,Z1396,Z1396⟩,⟨Z2394,(R (R Z6867 u104 104) u118 118),Z2394,Z2394⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z585,(R (R Z4980 u76 76) u96 96),Z585,Z585⟩,⟨(R Z1549 u96 96),Z5968,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R Z2668 u36 36),Z7331,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3615⟩,⟨⟨Z758,(R Z5151 u36 36),Z758,Z758⟩,⟨(R (R Z1869 u104 104) u108 108),Z6464,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2955 113),(R Z7623 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4400,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1264,(R Z5534 u96 96),Z1264,Z1264⟩,⟨Z2204,(R Z6772 u104 104),Z2204,Z2204⟩,⟨(R u127 Z3165 127),(R Z7754 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z353,(R (R Z4850 u38 38) u96 96),Z353,Z353⟩,⟨Z1412,(R Z5730 u96 96),Z1412,Z1412⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6960,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3378⟩,⟨⟨(R u79 Z657 79),(R (R Z5015 u36 36) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1659,Z6040,Z1659,Z1659⟩,⟨(R u49 Z2706 49),(R Z7351 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3649⟩,⟨⟨(R u22 (R u18 Z881 18) 22),(R Z5222 u84 84),(R u22 (R u18 Z881 18) 22),(R u22 (R u18 Z881 18) 22)⟩,⟨Z1920,Z6524,Z1920,Z1920⟩,⟨(R u106 Z3001 106),Z7648,(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3864⟩⟩,⟨⟨⟨Z180,(R (R Z4520 u38 38) u96 96),Z180,Z180⟩,⟨(R u18 Z1306 18),(R Z5556 u38 38),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u48 Z2261 48),Z6825,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3227 u118 118),(R (R Z7801 u104 104) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4904 u76 76) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1480,(R Z5767 u36 36),Z1480,Z1480⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6985 u104 104),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3489⟩,⟨⟨Z706,(R Z5050 u76 76),Z706,Z706⟩,⟨Z1750,Z6100,Z1750,Z1750⟩,⟨(R u127 Z2837 127),(R Z7382 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3706⟩,⟨⟨(R u18 Z972 18),(R (R Z5247 u84 84) u96 96),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1981,(R Z6584 u108 108),Z1981,Z1981⟩,⟨(R u63 Z3025 63),(R Z7676 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4136,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R (R Z5279 u38 38) u84 84),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R Z2104 u42 42),(R Z6668 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3094,(R Z7710 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R Z269 u38 38),Z4688,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1375,(R Z5615 u36 36),Z1375,Z1375⟩,⟨Z2358,(R Z6846 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R Z7851 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4955 u76 76) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u22 Z1515 22),(R Z5809 u38 38),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2623 113),(R Z7019 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3566⟩,⟨⟨(R u79 Z745 79),Z5130,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1813,Z6420,Z1813,Z1813⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7590 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4248 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5310 u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2172 74) 106),Z6721,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R Z3123 u108 108),(R Z7730 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4774 u36 36) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1400,(R (R Z5709 u36 36) u96 96),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6875 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R Z589 u10 10),(R (R Z4991 u76 76) u96 96),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5988,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2679,(R Z7336 u104 104),Z2679,Z2679⟩,Z3619⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5156 u36 36),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1892 u38 38),(R Z6476 u108 108),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2965,(R Z7632 u118 118),Z2965,Z2965⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4420,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1282 u81 81),(R Z5540 u96 96),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2229,(R Z6777 u118 118),Z2229,Z2229⟩,⟨Z3194,(R Z7762 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R Z377 u24 24),(R Z4862 u36 36),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1424,(R Z5751 u96 96),Z1424,Z1424⟩,⟨(R u113 Z2528 113),Z6971,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3397⟩,⟨⟨Z669,(R (R Z5020 u36 36) u76 76),Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6060,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u85 Z2744 85) 113),(R Z7357 u108 108),(R u113 (R u85 Z2744 85) 113),(R u113 (R u85 Z2744 85) 113)⟩,Z3665⟩,⟨⟨Z922,(R Z5227 u84 84),Z922,Z922⟩,⟨Z1957,Z6540,Z1957,Z1957⟩,⟨(R u106 Z3005 106),(R Z7655 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4544 u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1318,Z5564,Z1318,Z1318⟩,⟨Z2314,Z6829,Z2314,Z2314⟩,⟨(R u63 Z3234 63),(R (R Z7818 u104 104) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4915 u76 76),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u85 Z1491 85),(R Z5778 u36 36),(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨(R u49 Z2549 49),Z6991,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3498⟩,⟨⟨Z711,(R (R Z5063 u36 36) u84 84),Z711,Z711⟩,⟨(R u106 Z1756 106),Z6256,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u127 Z2847 127),(R (R Z7390 u108 108) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3729⟩,⟨⟨Z980,(R (R (R Z5258 u36 36) u84 84) u96 96),Z980,Z980⟩,⟨Z1993,Z6600,Z1993,Z1993⟩,⟨(R u127 Z3050 127),(R Z7681 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4160,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,(R (R Z5284 u38 38) u84 84),Z1129,Z1129⟩,⟨(R u106 Z2112 106),(R (R Z6682 u108 108) u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3099,(R Z7715 u104 104),Z3099,Z3099⟩⟩,⟨⟨Z284,Z4728,Z284,Z284⟩,⟨Z1383,(R (R Z5654 u38 38) u96 96),Z1383,Z1383⟩,⟨(R u106 Z2380 106),(R Z6854 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z550 79),(R (R Z4969 u36 36) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1519,(R Z5816 u38 38),Z1519,Z1519⟩,⟨(R u113 Z2634 113),(R Z7027 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3578⟩,⟨⟨(R u79 Z749 79),(R (R Z5138 u36 36) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1847,Z6440,Z1847,Z1847⟩,⟨(R u49 Z2921 49),(R Z7603 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4360,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1236,Z5429,Z1236,Z1236⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z6726 u108 108),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u63 Z3140 63),(R Z7736 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4779 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1404,(R (R Z5715 u36 36) u96 96),Z1404,Z1404⟩,⟨(R u48 Z2471 48),(R Z6883 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3326⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5003 u38 38) u76 76) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6008,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2687,(R Z7341 u118 118),Z2687,Z2687⟩,Z3635⟩,⟨⟨(R u15 Z766 15),(R Z5162 u38 38),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1900,(R Z6488 u118 118),Z1900,Z1900⟩,⟨(R Z2989 u42 42),(R Z7638 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3847⟩⟩,⟨⟨⟨Z141,Z4460,Z141,Z141⟩,⟨(R Z1287 u81 81),(R Z5545 u36 36),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2236 u108 108),(R Z6816 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3199,(R Z7768 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u88 Z382 88),(R Z4868 u38 38),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5756 u36 36) u38 38),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2534 113),(R Z6975 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3451⟩,⟨⟨(R Z694 u10 10),(R (R Z5026 u38 38) u76 76),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6072,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2774 u38 38),(R Z7365 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3689⟩,⟨⟨(R Z941 u17 17),(R Z5233 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z1972 u104 104),Z6556,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3009,Z7664,Z3009,Z3009⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4560 u36 36),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u74 Z1326 74),Z5579,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2326,Z6833,Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R (R (R Z7825 u104 104) u108 108) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4923 u76 76) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1501,(R Z5786 u36 36),Z1501,Z1501⟩,⟨(R u113 Z2570 113),(R Z6999 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3510⟩,⟨⟨(R u74 Z716 74),(R Z5071 u84 84),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1787 u36 36),Z6272,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2855,Z7567,Z2855,Z2855⟩,Z3746⟩,⟨⟨Z990,(R (R Z5263 u84 84) u96 96),Z990,Z990⟩,⟨(R Z2024 u104 104),Z6616,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3061 127),(R Z7690 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4076 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4092 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1069 85),(R (R Z5269 u36 36) u84 84),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u48 Z2038 48),(R (R Z6636 u104 104) u108 108),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3082,(R Z7698 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),(R Z4616 u38 38),(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1341,(R (R Z5599 u38 38) u96 96),Z1341,Z1341⟩,⟨Z2343,Z6838,Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R Z7831 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨(R u22 Z1508 22),(R Z5794 u38 38),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2597 49),Z7008,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3539⟩,⟨⟨(R u15 Z728 15),(R Z5106 u38 38),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1798,(R Z6288 u118 118),Z1798,Z1798⟩,⟨(R Z2881 u24 24),Z7577,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3761⟩⟩,⟨⟨⟨Z35,(R Z4200 u84 84),Z35,Z35⟩,⟨(R u88 (R u85 Z1159 85) 88),(R Z5291 u84 84),(R u88 (R u85 Z1159 85) 88),(R u88 (R u85 Z1159 85) 88)⟩,⟨Z2122,Z6700,Z2122,Z2122⟩,⟨Z3112,(R Z7723 u108 108),Z3112,Z3112⟩⟩,⟨⟨Z295,(R (R Z4741 u36 36) u76 76),Z295,Z295⟩,⟨Z1393,(R Z5667 u36 36),Z1393,Z1393⟩,⟨(R u106 Z2391 106),(R (R Z6864 u104 104) u108 108),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z562 u76 76),(R Z4976 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1545,Z5890,Z1545,Z1545⟩,⟨Z2654,Z7320,Z2654,Z2654⟩,Z3595⟩,⟨⟨(R u79 Z754 79),(R Z5147 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6456,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2947 113),(R (R Z7616 u104 104) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4384 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1260 u17 17),Z5530,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2193,Z6769,Z2193,Z2193⟩,⟨(R u127 Z3162 127),(R Z7751 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4817 u38 38),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1409,(R (R Z5722 u38 38) u96 96),Z1409,Z1409⟩,⟨(R u49 Z2514 49),(R Z6925 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3353⟩,⟨⟨(R u79 Z647 79),(R (R Z5011 u76 76) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1629,(R Z6024 u118 118),Z1629,Z1629⟩,⟨(R Z2698 u84 84),(R Z7348 u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3644⟩,⟨⟨(R u22 (R u18 Z875 18) 22),Z5192,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1912,Z6512,Z1912,Z1912⟩,⟨Z2995,Z7643,Z2995,Z2995⟩,Z3860⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4508,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u18 Z1297 18),(R Z5551 u38 38),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u48 Z2248 48),Z6821,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3224 u118 118),(R Z7794 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u88 Z396 88),Z4892,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1471 u21 21),(R Z5763 u36 36),(R Z1471 u21 21),(R Z1471 u21 21)⟩,⟨(R u49 Z2542 49),Z6981,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3462⟩,⟨⟨(R u74 Z703 74),(R Z5044 u76 76),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6088,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z2815 63),(R (R Z7378 u104 104) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3697⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5244 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1977,Z6572,Z1977,Z1977⟩,⟨(R u63 Z3019 63),(R (R Z7671 u104 104) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4116 u76 76),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R u85 (R Z1074 u81 81) 85) u86 86),(R (R Z5275 u36 36) u84 84),(R (R u85 (R Z1074 u81 81) 85) u86 86),(R (R u85 (R Z1074 u81 81) 85) u86 86)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6656 u108 108),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3087,(R Z7707 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z4648,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1369,(R Z5609 u36 36),Z1369,Z1369⟩,⟨Z2348,(R Z6843 u108 108),Z2348,Z2348⟩,⟨(R u127 Z3258 127),(R (R Z7844 u108 108) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),(R (R Z4934 u76 76) u84 84),(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨Z1512,(R Z5805 u38 38),Z1512,Z1512⟩,⟨(R u49 Z2610 49),(R Z7016 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3561⟩,⟨⟨(R u79 Z742 79),Z5125,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1809,Z6408,Z1809,Z1809⟩,⟨(R Z2885 u24 24),(R Z7583 u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3765⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4224 u84 84),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5304 u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6715,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R Z3120 u108 108),Z7727,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4758 u36 36),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1397,Z5700,Z1397,Z1397⟩,⟨(R Z2398 u112 112),(R Z6868 u104 104),(R Z2398 u112 112),(R Z2398 u112 112)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z586 u10 10),(R (R Z4981 u36 36) u76 76),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5980,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R Z2670 u36 36),Z7332,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3616⟩,⟨⟨(R u15 Z759 15),(R Z5152 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6468 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2956 113),(R Z7626 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4404,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1265,(R Z5536 u96 96),Z1265,Z1265⟩,⟨(R Z2211 u47 47),(R Z6774 u108 108),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3166 127),(R Z7759 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z357,(R Z4857 u96 96),Z357,Z357⟩,⟨Z1413,(R Z5741 u96 96),Z1413,Z1413⟩,⟨(R u113 Z2525 113),Z6962,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3380⟩,⟨⟨(R u79 Z658 79),(R (R Z5016 u36 36) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6052,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),Z7353,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3651⟩,⟨⟨(R u22 (R u18 Z882 18) 22),(R (R Z5224 u84 84) u96 96),(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨Z1922,(R Z6528 u118 118),Z1922,Z1922⟩,⟨Z3002,Z7649,Z3002,Z3002⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4524 u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1311 u10 10),(R Z5557 u38 38),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6826,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R Z3228 u118 118),(R Z7802 u104 104),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4910 u76 76) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u85 Z1481 85),(R Z5774 u36 36),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u49 Z2546 49),(R Z6987 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3493⟩,⟨⟨(R u74 Z708 74),(R Z5054 u76 76),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u106 Z1752 106),Z6244,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u127 Z2840 127),(R Z7383 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3716⟩,⟨⟨(R u18 Z973 18),(R (R Z5248 u36 36) u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1983,Z6588,Z1983,Z1983⟩,⟨(R u63 Z3037 63),(R Z7678 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4140,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R (R Z5280 u38 38) u84 84),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R Z2107 u42 42),Z6672,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3095,(R Z7712 u104 104),Z3095,Z3095⟩⟩,⟨⟨Z275,Z4692,Z275,Z275⟩,⟨Z1376,(R Z5623 u38 38),Z1376,Z1376⟩,⟨(R u48 Z2364 48),(R Z6849 u104 104),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z4957 u38 38) u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1516,(R Z5810 u38 38),Z1516,Z1516⟩,⟨(R u113 Z2624 113),(R (R Z7020 u104 104) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3572⟩,⟨⟨(R u79 Z746 79),Z5135,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1814,Z6428,Z1814,Z1814⟩,⟨Z2912,(R Z7592 u108 108),Z2912,Z2912⟩,Z3773⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4252 u84 84),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5311 u84 84),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 Z2179 106),Z6722,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3124,Z7731,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4775 u38 38) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1401,(R (R Z5711 u36 36) u96 96),Z1401,Z1401⟩,⟨(R u48 Z2465 48),(R (R Z6876 u108 108) u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3318⟩,⟨⟨Z590,(R (R Z4993 u38 38) u76 76),Z590,Z590⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5992,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2681,(R Z7338 u108 108),Z2681,Z2681⟩,Z3620⟩,⟨⟨(R u15 Z763 15),(R Z5157 u38 38),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1894 u38 38),Z6480,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2972,Z7634,Z2972,Z2972⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4428 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1283 u81 81),(R Z5541 u96 96),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2230,Z6806,Z2230,Z2230⟩,⟨Z3195,(R Z7764 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R Z378 u24 24),(R Z4863 u36 36),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5752 u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2530 113),Z6972,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3432⟩,⟨⟨Z671,(R (R Z5021 u38 38) u76 76),Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6062,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 (R u85 Z2745 85) 113),Z7359,(R u113 (R u85 Z2745 85) 113),(R u113 (R u85 Z2745 85) 113)⟩,Z3680⟩,⟨⟨Z926,(R Z5229 u84 84),Z926,Z926⟩,⟨Z1959,(R Z6544 u104 104),Z1959,Z1959⟩,⟨Z3006,Z7657,Z3006,Z3006⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4548 u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u74 Z1320 74),Z5574,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R Z2316 u47 47),Z6830,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3237 63),(R Z7822 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4916 u76 76),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1493 85),(R Z5780 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6992,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3500⟩,⟨⟨Z712,(R (R Z5064 u38 38) u84 84),Z712,Z712⟩,⟨Z1757,Z6260,Z1757,Z1757⟩,⟨(R u127 Z2849 127),(R Z7391 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3733⟩,⟨⟨(R u18 Z984 18),(R (R (R Z5259 u38 38) u84 84) u96 96),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R Z1999 u47 47),(R Z6604 u104 104),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u127 Z3051 127),(R Z7683 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4067 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4168,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1153 u21 21) u24 24),(R Z5286 u84 84),(R (R Z1153 u21 21) u24 24),(R (R Z1153 u21 21) u24 24)⟩,⟨(R u106 Z2113 106),(R (R Z6684 u108 108) u118 118),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3101,(R (R Z7716 u104 104) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z286,Z4732,Z286,Z286⟩,⟨Z1388,(R Z5655 u96 96),Z1388,Z1388⟩,⟨(R u106 Z2381 106),(R Z6856 u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z4970 u38 38) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1520 22),Z5826,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2635 113),(R Z7028 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3581⟩,⟨⟨(R u79 Z750 79),(R (R Z5139 u38 38) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1848,(R Z6444 u118 118),Z1848,Z1848⟩,⟨(R u49 Z2932 49),Z7604,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4364,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1238,(R (R Z5464 u36 36) u38 38),Z1238,Z1238⟩,⟨(R (R u106 Z2183 106) u108 108),Z6727,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3151 127),(R Z7739 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4781 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1405,(R (R Z5716 u36 36) u96 96),Z1405,Z1405⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6920,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3327⟩,⟨⟨(R u15 Z622 15),(R (R Z5004 u76 76) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6012 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2690,Z7342,Z2690,Z2690⟩,Z3637⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5163 u38 38),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1901,Z6492,Z1901,Z1901⟩,⟨(R Z2990 u42 42),Z7639,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3848⟩⟩,⟨⟨⟨Z155,Z4464,Z155,Z155⟩,⟨Z1288,(R Z5546 u36 36),Z1288,Z1288⟩,⟨(R Z2237 u108 108),Z6817,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3200,(R Z7774 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u88 Z385 88),(R Z4870 u38 38),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5758 u36 36) u38 38),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2535 113),(R Z6977 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3452⟩,⟨⟨Z695,(R (R Z5027 u38 38) u76 76),Z695,Z695⟩,⟨Z1712,(R Z6076 u104 104),Z1712,Z1712⟩,⟨Z2806,(R Z7368 u118 118),Z2806,Z2806⟩,Z3690⟩,⟨⟨Z960,(R Z5234 u84 84),Z960,Z960⟩,⟨(R (R Z1973 u104 104) u118 118),Z6560,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u106 Z3010 106),(R Z7665 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4568 u36 36),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,Z5584,Z1327,Z1327⟩,⟨Z2329,(R Z6834 u108 108),Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R (R Z7826 u104 104) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4924 u76 76) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u22 Z1502 22),(R Z5787 u36 36),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2575 113),(R Z7002 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3528⟩,⟨⟨Z717,(R Z5072 u84 84),Z717,Z717⟩,⟨(R Z1788 u36 36),(R Z6276 u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2859,(R Z7571 u104 104),Z2859,Z2859⟩,Z3756⟩,⟨⟨(R Z995 u24 24),(R (R Z5265 u84 84) u96 96),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2025 u104 104),Z6620,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3062 127),(R Z7692 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4080 u76 76) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30989 ok30989)
