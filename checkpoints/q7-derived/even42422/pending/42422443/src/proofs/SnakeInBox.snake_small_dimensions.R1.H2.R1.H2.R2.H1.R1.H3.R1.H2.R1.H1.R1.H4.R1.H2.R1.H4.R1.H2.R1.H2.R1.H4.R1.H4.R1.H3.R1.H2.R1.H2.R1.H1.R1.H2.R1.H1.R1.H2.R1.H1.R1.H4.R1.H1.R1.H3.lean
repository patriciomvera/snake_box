import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s19354 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12818087948) (lf 90117) (lf 90117)) (node (lf 131403384971431) (lf 14495809548) (lf 131403384971431) (lf 131403384971431)) (lf 794719) (lf 3490127)) (node (node (lf 24740957921293) (lf 122608163455012) (lf 24740957921293) (lf 24740957921293)) (node (lf 499771) (lf 7305757411287486660628) (lf 499771) (lf 499771)) (lf 13429734148749317144620) (lf 85771570872336)) (node (node (lf 14698127515) (lf 134155384815664) (lf 14698127515) (lf 14698127515)) (node (lf 8634058124478159274122) (lf 990907372917112868) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1153058410315284696) (lf 138550143057966)) (node (node (lf 96218610196615) (lf 122610312216668) (lf 96218610196615) (lf 96218610196615)) (node (lf 121510330671253) (lf 134148204101680) (lf 121510330671253) (lf 121510330671253)) (lf 17249050865) (lf 9297996777246626889772))) (node (node (node (lf 1335435) (lf 122609640030220) (lf 1335435) (lf 1335435)) (node (lf 102816619585683) (lf 120952453464076) (lf 102816619585683) (lf 102816619585683)) (lf 1892581) (lf 3162467)) (node (node (lf 11745222791) (lf 120952655151140) (lf 11745222791) (lf 11745222791)) (node (lf 139100905906333) (lf 972892978165727252) (lf 139100905906333) (lf 139100905906333)) (lf 16040714415) (lf 1080956279210246160)) (node (node (lf 121508719730843) (lf 882808887433527356) (lf 121508719730843) (lf 121508719730843)) (node (lf 16174932113) (lf 93465736511530) (lf 16174932113) (lf 16174932113)) (lf 16846119099) (lf 16912449632)) (node (node (lf 1400875) (lf 134148204068959) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061571222) (lf 972886383780216892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3457297) (lf 8855392014166615818286))) (node (node (node (lf 10000343173) (lf 1004396185324437524) (lf 10000343173) (lf 10000343173)) (node (lf 7852154901) (lf 14496399372) (lf 7852154901) (lf 7852154901)) (lf 7047258181) (lf 3187075)) (node (node (lf 10403094675) (lf 1098983323579875366) (lf 10403094675) (lf 10403094675)) (node (lf 680003) (lf 93465468026916) (lf 680003) (lf 680003)) (lf 16577880275) (lf 94568469331996)) (node (node (lf 1319055) (lf 107764958167108) (lf 1319055) (lf 1319055)) (node (lf 120410953375891) (lf 103361072824368) (lf 120410953375891) (lf 120410953375891)) (lf 1153060609606975708) (lf 927827291588378652)) (node (node (lf 1417261) (lf 74774038741000) (lf 1417261) (lf 1417261)) (node (lf 9224371956933029675210) (lf 990899677141106756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162411) (lf 8855401042256591503444))) (node (node (node (lf 1188959098322862084) (lf 990873288258060308) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 9076653868811560468630) (lf 801722100888240148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040911015) (lf 13087653934)) (node (node (lf 954848892909928580) (lf 122608700391472) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8486466157489704943750) (lf 97863514603556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1135043461982863588) (lf 2031784)) (node (node (lf 270353) (lf 945866978798223434) (lf 270353) (lf 270353)) (node (lf 64327135043605) (lf 118760812396592) (lf 64327135043605) (lf 64327135043605)) (lf 2056439) (lf 94569275064364)) (node (node (lf 59926672416781) (lf 990866692060708872) (lf 59926672416781) (lf 59926672416781)) (node (lf 12839492374438441861204) (lf 120960775454812) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3522881) (lf 1004384089891045384)))) (node (node (node (node (lf 286739) (lf 105014769303564) (lf 286739) (lf 286739)) (node (lf 1071961176664260750) (lf 134148203511820) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1827035) (lf 3424599)) (node (node (lf 9887652997286160605194) (lf 108864469516324) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 68723570860061) (lf 8117414150532183326740) (lf 68723570860061) (lf 68723570860061)) (lf 1957999) (lf 12214992912)) (node (node (lf 14698111115) (lf 1004410480989077554) (lf 14698111115) (lf 14698111115)) (node (lf 14765605060) (lf 14496399396) (lf 14765605060) (lf 14765605060)) (lf 140754200477912) (lf 16912924796)) (node (node (lf 100617059360903) (lf 14967046252) (lf 100617059360903) (lf 100617059360903)) (node (lf 8117540287063797563540) (lf 9002857882564526833714) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3187075) (lf 8855392013067104190508))) (node (node (node (lf 7158066364012550996100) (lf 120952655151116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1089971177395601554) (lf 1098976173398310924) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1876131) (lf 3244397)) (node (node (lf 26939175854093) (lf 14966128676) (lf 26939175854093) (lf 26939175854093)) (node (lf 1135011022429847708) (lf 990910675210174484) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 13577380161132323242088) (lf 7822203192758487072784)) (node (node (lf 121508719730837) (lf 1099000917242314812) (lf 121508719730837) (lf 121508719730837)) (node (lf 50033618231379) (lf 93465736970282) (lf 50033618231379) (lf 50033618231379)) (lf 70926889558109) (lf 6862963500321660567580)) (node (node (lf 96218878664843) (lf 74769206706184) (lf 96218878664843) (lf 96218878664843)) (node (lf 136354006221012) (lf 990895279094595644) (lf 136354006221012) (lf 136354006221012)) (lf 3522845) (lf 113261912260686))) (node (node (node (lf 4764803079) (lf 801722103908155412) (lf 4764803079) (lf 4764803079)) (node (lf 303125) (lf 801722100888141844) (lf 303125) (lf 303125)) (lf 7315693605) (lf 3416479)) (node (node (lf 14161207443) (lf 1004410480452206634) (lf 14161207443) (lf 14161207443)) (node (lf 1728707) (lf 107756703318052) (lf 1728707) (lf 1728707)) (lf 16309182643) (lf 10469769244)) (node (node (lf 1269903) (lf 122608700719172) (lf 1269903) (lf 1269903)) (node (lf 8929206032956583854226) (lf 909834881834975280) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1139548161054572732) (lf 9298113862040845713436)) (node (node (lf 59926672416811) (lf 909801896485978120) (lf 59926672416811) (lf 59926672416811)) (node (lf 9224371956382669815962) (lf 1098986069003436100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326251) (lf 1080980466318442580))) (node (node (node (lf 92368171745412) (lf 81371108990996) (lf 92368171745412) (lf 92368171745412)) (node (lf 103916399648939) (lf 945837291111579668) (lf 103916399648939) (lf 103916399648939)) (lf 1108016365720617126) (lf 14362894422)) (node (node (lf 12282159251) (lf 122609103093808) (lf 12282159251) (lf 12282159251)) (node (lf 7046995977) (lf 990895278289027108) (lf 7046995977) (lf 7046995977)) (lf 1135043461982748884) (lf 116559775957036)) (node (node (lf 10805805200) (lf 122610043666506) (lf 10805805200) (lf 10805805200)) (node (lf 119311307530389) (lf 990907372917112880) (lf 119311307530389) (lf 119311307530389)) (lf 2023647) (lf 16644489384)) (node (node (lf 59927477723149) (lf 846758097832804364) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832853205) (lf 1098999263142969436) (lf 14832853205) (lf 14832853205)) (lf 3227973) (lf 105012487651336)))) (node (node (node (node (lf 1204357) (lf 97862910623756) (lf 1204357) (lf 1204357)) (node (lf 3288719377) (lf 118758664650764) (lf 3288719377) (lf 3288719377)) (lf 12987084341976450695200) (lf 3293533)) (node (node (lf 5301739535) (lf 111057050353700) (lf 5301739535) (lf 5301739535)) (node (lf 8389107757) (lf 7748515297854340235284) (lf 8389107757) (lf 8389107757)) (lf 16175194347) (lf 131951059927056)) (node (node (lf 15944730714125) (lf 118760075051058) (lf 15944730714125) (lf 15944730714125)) (node (lf 13893198023) (lf 7248609316) (lf 13893198023) (lf 13893198023)) (lf 8389615675) (lf 119860995244116)) (node (node (lf 8486322021408760414342) (lf 122610311299164) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9003002018649834291348) (lf 990910677223440434) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293443) (lf 8855419034664868462636))) (node (node (node (lf 2483101701) (lf 7248535564) (lf 2483101701) (lf 2483101701)) (node (lf 417829) (lf 118760409694220) (lf 417829) (lf 417829)) (lf 1892515) (lf 3285391)) (node (node (lf 10035244966473436872712) (lf 134153237332004) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1564847) (lf 9003001981259928535060) (lf 1564847) (lf 1564847)) (lf 1990771) (lf 9297942718657935556624)) (node (node (lf 990895282651873428) (lf 909834883244310596) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 102157552558725185994768402) (lf 945853783786012720) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 114852675792889672658288700) (lf 8043564128240474112028)) (node (node (lf 102816082649227) (lf 666607514057605128) (lf 102816082649227) (lf 102816082649227)) (node (lf 16644776148) (lf 972886384317087812) (lf 16644776148) (lf 16644776148)) (lf 3195173) (lf 954865382027067450))) (node (node (node (lf 11208302727) (lf 1004410478975811604) (lf 11208302727) (lf 11208302727)) (node (lf 7852236821) (lf 945837291111481364) (lf 7852236821) (lf 7852236821)) (lf 16443547845) (lf 3383707)) (node (node (lf 1220629) (lf 1004423674591936554) (lf 1220629) (lf 1220629)) (node (lf 1026937276495052932) (lf 120952453464100) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13724936101522781798484) (lf 11544100908)) (node (node (lf 1564823) (lf 945864779774967878) (lf 1564823) (lf 1564823)) (node (lf 64327672045651) (lf 107759119401008) (lf 64327672045651) (lf 64327672045651)) (lf 1007711) (lf 8855419025868775440412)) (node (node (lf 33538124898317) (lf 74773770403848) (lf 33538124898317) (lf 33538124898317)) (node (lf 53332555816989) (lf 990900776921169990) (lf 53332555816989) (lf 53332555816989)) (lf 3244337) (lf 981902372954128470))) (node (node (node (lf 2885787659) (lf 122606686879780) (lf 2885787659) (lf 2885787659)) (node (lf 138001394393259) (lf 81371108605972) (lf 138001394393259) (lf 138001394393259)) (lf 7181262891) (lf 16913031292)) (node (node (lf 14429905047) (lf 120952655151152) (lf 14429905047) (lf 14429905047)) (node (lf 12175328513094792527882) (lf 945863679390810148) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712130743) (lf 16644407340)) (node (node (lf 1368227) (lf 111057922941002) (lf 1368227) (lf 1368227)) (node (lf 117112149942421) (lf 14496366640) (lf 117112149942421) (lf 117112149942421)) (lf 9445859000902036996286) (lf 8855220876281263800364)) (node (node (lf 12617883818) (lf 81371108376588) (lf 12617883818) (lf 12617883818)) (lf 14832853149) (lf 3162439) (lf 945830694914506760)))) (node (node (node (node (lf 1204359) (lf 108858027065356) (lf 1204359) (lf 1204359)) (node (lf 7583703085) (lf 107756703318028) (lf 7583703085) (lf 7583703085)) (lf 876645) (lf 3473761)) (node (node (lf 11745239183) (lf 14497079332) (lf 11745239183) (lf 11745239183)) (node (lf 68723570745373) (lf 972886381095862292) (lf 68723570745373) (lf 68723570745373)) (lf 16040943823) (lf 7822122127965194256400)) (node (node (lf 51131384569869) (lf 105015306682418) (lf 51131384569869) (lf 51131384569869)) (node (lf 131405532717255) (lf 846770192460939306) (lf 131405532717255) (lf 131405532717255)) (lf 16980599003) (lf 138552693194836)) (node (node (lf 11342758024) (lf 1099000919389798492) (lf 11342758024) (lf 11342758024)) (node (lf 119311441748119) (lf 1098976173398753330) (lf 119311441748119) (lf 119311441748119)) (lf 3244301) (lf 1116994973846683694))) (node (node (node (lf 4630618117) (lf 105013292859412) (lf 4630618117) (lf 4630618117)) (node (lf 4094058517) (lf 118760543928332) (lf 4094058517) (lf 4094058517)) (lf 1990851) (lf 3539313)) (node (node (lf 3422724115) (lf 882796792805621798) (lf 3422724115) (lf 3422724115)) (node (lf 1441222253529661472) (lf 93461709930532) (lf 1441222253529661472) (lf 1441222253529661472)) (lf 16577896691) (lf 8855391997673941401616)) (node (node (lf 778255) (lf 118760409915460) (lf 778255) (lf 778255)) (node (lf 120410953392339) (lf 1098976173398310960) (lf 120410953392339) (lf 120410953392339)) (lf 139105067049149) (lf 136351656935452)) (node (node (lf 8633913991695816810658) (lf 9002677715489687502856) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 138003542139091) (lf 990910678431400004) (lf 138003542139091) (lf 138003542139091)) (lf 3326245) (lf 981897974907617358))) (node (node (node (lf 11208417415) (lf 945837291984273428) (lf 11208417415) (lf 11208417415)) (node (lf 855784546461073558) (lf 81371108507668) (lf 855784546461073558) (lf 855784546461073558)) (lf 7986815079) (lf 1597608)) (node (node (lf 85771907383428) (lf 105015306240048) (lf 85771907383428) (lf 85771907383428)) (node (lf 1035945575865442498) (lf 846774590507466788) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 139104933028069) (lf 14228455508)) (node (node (lf 8191210140627507527822) (lf 108858899685446) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 64327135158293) (lf 990900775847247920) (lf 64327135158293) (lf 64327135158293)) (lf 2105591) (lf 9298239962830412316700)) (node (node (lf 26941055082509) (lf 972885280778911752) (lf 26941055082509) (lf 26941055082509)) (node (lf 68725987057749) (lf 1098997070428012626) (lf 68725987057749) (lf 68725987057749)) (lf 3375425) (lf 1135026961187078234))) (node (node (node (lf 11476885643) (lf 6375735332) (lf 11476885643) (lf 11476885643)) (node (lf 9224227824150620029082) (lf 972875385979420692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16846250155) (lf 131952670957680)) (node (node (lf 6107389979) (lf 7248535600) (lf 6107389979) (lf 6107389979)) (node (lf 13893197963) (lf 1098986069003108388) (lf 13893197963) (lf 13893197963)) (lf 16577781943) (lf 119858445107246)) (node (node (lf 1368103) (lf 990907373118521426) (lf 1368103) (lf 1368103)) (node (lf 121510599237781) (lf 120953527566384) (lf 121510599237781) (lf 121510599237781)) (lf 8657969249) (lf 136351657066540)) (node (node (lf 11142049619144025096206) (lf 97859890610188) (lf 11142049619144025096206) (lf 11142049619144025096206)) (lf 139103053717661) (lf 3260747) (lf 1098953083654496264))))) (node (node (node (node (node (lf 286725) (lf 6375637004) (lf 286725) (lf 286725)) (node (lf 131403384971407) (lf 120952453365772) (lf 131403384971407) (lf 131403384971407)) (lf 778331) (lf 3162451)) (node (node (lf 80999653353768227677749252) (lf 107764957872164) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8389107771) (lf 7453331363877431509012) (lf 8389107771) (lf 8389107771)) (lf 13429788193594314407980) (lf 11275468816)) (node (node (lf 12550627475) (lf 1004406082942500914) (lf 12550627475) (lf 12550627475)) (node (lf 1663173) (lf 1098993765584617508) (lf 1663173) (lf 1663173)) (lf 140754200477940) (lf 14228570196)) (node (node (lf 127005338443943) (lf 14967046248) (lf 127005338443943) (lf 127005338443943)) (node (lf 134705007206549) (lf 7231970451485188653106) (lf 134705007206549) (lf 134705007206549)) (lf 17249018097) (lf 927836087681400876))) (node (node (node (lf 1597579) (lf 14497079308) (lf 1597579) (lf 1597579)) (node (lf 133603213631667) (lf 6979715084) (lf 133603213631667) (lf 133603213631667)) (lf 1925349) (lf 3309923)) (node (node (lf 13892968591) (lf 122610311200804) (lf 13892968591) (lf 13892968591)) (node (lf 103916332482716) (lf 8117513229723985657876) (lf 103916332482716) (lf 103916332482716)) (lf 8855513644349823500462) (lf 6420241635954756255760)) (node (node (lf 103914654638229) (lf 118760075132988) (lf 103914654638229) (lf 103914654638229)) (node (lf 1974417) (lf 846770195682263082) (lf 1974417) (lf 1974417)) (lf 9298289549712696230074) (lf 16644964464)) (node (node (lf 90068884478223274941366282) (lf 134155384815720) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798002144061472918) (lf 8117477222917199183932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490065) (lf 9298122879135705120814))) (node (node (node (lf 13221568645) (lf 105013292957716) (lf 13221568645) (lf 13221568645)) (node (lf 499749) (lf 7248609292) (lf 499749) (lf 499749)) (lf 7047258149) (lf 3219847)) (node (node (lf 12013707411) (lf 1099000915765919782) (lf 12013707411) (lf 12013707411)) (node (lf 1614019) (lf 93465736462372) (lf 1614019) (lf 1614019)) (lf 16577880243) (lf 95667980976156)) (node (node (lf 1564833) (lf 107759119622212) (lf 1564833) (lf 1564833)) (node (lf 8929206034056162730178) (lf 103361341259824) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1153060609606975676) (lf 8043735265026314502172)) (node (node (lf 26941055131685) (lf 765686710691774472) (lf 26941055131685) (lf 26941055131685)) (node (lf 8191345281055680184474) (lf 990899677409542212) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3195179) (lf 981901273442500692))) (node (node (node (lf 92918464454791) (lf 1004423673115541524) (lf 92918464454791) (lf 92918464454791)) (node (lf 1531963) (lf 846758097833033748) (lf 1531963) (lf 1531963)) (lf 16577781959) (lf 1597622)) (node (node (lf 116558702747780) (lf 108864469516336) (lf 116558702747780) (lf 116558702747780)) (node (lf 7047012421) (lf 97863783039012) (lf 7047012421) (lf 7047012421)) (lf 1135043461982863572) (lf 16912810108)) (node (node (lf 6509830161) (lf 1004418179181199434) (lf 6509830161) (lf 6509830161)) (node (lf 121510599237843) (lf 111057654333488) (lf 121510599237843) (lf 121510599237843)) (lf 2056431) (lf 1080958479844114476)) (node (node (lf 33538124849165) (lf 81366276538380) (lf 33538124849165) (lf 33538124849165)) (node (lf 12839366271999406669852) (lf 14496399464) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3547567) (lf 105012487553032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6375735308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664227982) (lf 93461709930508) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1827031) (lf 3178845)) (node (node (lf 9887652997285959254020) (lf 108858027065380) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 499757) (lf 846758100785922068) (lf 499757) (lf 499757)) (lf 7584211023) (lf 116557896908816)) (node (node (lf 14698373275) (lf 891817741525762098) (lf 14698373275) (lf 14698373275)) (node (lf 1695823) (lf 134154915053604) (lf 1695823) (lf 1695823)) (lf 140754200461528) (lf 116560715481146)) (node (node (lf 127005875364007) (lf 134154915668084) (lf 127005875364007) (lf 127005875364007)) (node (lf 9003002018649834406036) (lf 9002893911361545863218) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3219847) (lf 963864884700430380))) (node (node (node (lf 1089541) (lf 122610311200780) (lf 1089541) (lf 1089541)) (node (lf 1089973376418857106) (lf 990895278289027084) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1925351) (lf 3260781)) (node (node (lf 26939175837705) (lf 12818677796) (lf 26939175837705) (lf 26939175837705)) (node (lf 138551150084252) (lf 118757188763668) (lf 138551150084252) (lf 138551150084252)) (lf 13577380161132323242032) (lf 8043564121643404345360)) (node (node (lf 846764701413228692) (lf 891820484734795844) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 63228026200147) (lf 846774590507466800) (lf 63228026200147) (lf 63228026200147)) (lf 68727329366109) (lf 9297933718055750565916)) (node (node (lf 129204361732267) (lf 765686706262343688) (lf 129204361732267) (lf 129204361732267)) (node (lf 14564376788) (lf 990895279363031100) (lf 14564376788) (lf 14564376788)) (lf 3359007) (lf 119858982027354))) (node (node (node (lf 4765048839) (lf 846758100181942292) (lf 4765048839) (lf 4765048839)) (node (lf 958501) (lf 846758097832935444) (lf 958501) (lf 958501)) (lf 7852564549) (lf 3473789)) (node (node (lf 12013756563) (lf 118760074985514) (lf 12013756563) (lf 12013756563)) (node (lf 1613893) (lf 108856349163556) (lf 1613893) (lf 1613893)) (lf 9224480056519836713138) (lf 131951865233436)) (node (node (lf 1564827) (lf 1098986069003329604) (lf 1564827) (lf 1564827)) (node (lf 8929206034056095482002) (lf 945863679390810160) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1153060609204125884) (lf 8043744272225569259548)) (node (node (lf 33538124898341) (lf 945830694041813000) (lf 33538124898341) (lf 33538124898341)) (node (lf 1810525) (lf 990910678565617734) (lf 1810525) (lf 1810525)) (lf 3359023) (lf 136353669709908))) (node (node (node (lf 92368641532038) (lf 122605479493652) (lf 92368641532038) (lf 92368641532038)) (node (lf 103916399648923) (lf 118757188304916) (lf 103916399648923) (lf 103916399648923)) (lf 1621357445551800420) (lf 1597536)) (node (node (lf 14429642899) (lf 122609640030256) (lf 14429642899) (lf 14429642899)) (node (lf 1663051) (lf 103361072824356) (lf 1663051) (lf 1663051)) (lf 16712130803) (lf 119858310889516)) (node (node (lf 303139) (lf 990902975072010314) (lf 303139) (lf 303139)) (node (lf 134705007206611) (lf 115455700910128) (lf 134705007206611) (lf 134705007206611)) (lf 2023615) (lf 819750801236148268)) (node (node (lf 12617883818) (lf 882786895388639244) (lf 12617883818) (lf 12617883818)) (node (lf 139103053766869) (lf 134148204101736) (lf 139103053766869) (lf 139103053766869)) (lf 3260741) (lf 882780300131205128)))) (node (node (node (node (lf 1335429) (lf 103360468844556) (lf 1335429) (lf 1335429)) (node (lf 7583703087) (lf 93465736462348) (lf 7583703087) (lf 7583703087)) (lf 12987084341976450695200) (lf 3318163)) (node (node (lf 5301985295) (lf 122609103093796) (lf 5301985295) (lf 5301985295)) (node (lf 8389107741) (lf 972885281584218132) (lf 8389107741) (lf 8389107741)) (lf 16175194343) (lf 16644177936)) (node (node (lf 33537050976269) (lf 122610043469874) (lf 33537050976269) (lf 33537050976269)) (node (lf 16040714443) (lf 134148204068900) (lf 16040714443) (lf 16040714443)) (lf 8255135803) (lf 14227865684)) (node (node (lf 8486322024707295297670) (lf 120953527591004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761367) (lf 118759202029618) (lf 1761367) (lf 1761367)) (lf 3318163) (lf 1080958476085887020))) (node (node (node (lf 4630585349) (lf 14966161420) (lf 4630585349) (lf 4630585349)) (node (lf 417813) (lf 107759119400972) (lf 417813) (lf 417813)) (lf 1990891) (lf 3457393)) (node (node (lf 9731956873) (lf 134148203995172) (lf 9731956873) (lf 9731956873)) (node (lf 499761) (lf 81371109064724) (lf 499761) (lf 499761)) (lf 7852679251) (lf 8855274904083629555728)) (node (node (lf 990895282853224596) (lf 1004413780731969604) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 102158438002440724053245970) (lf 118759201587248) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 114852675792889672121417788) (lf 8855220867485170778140)) (node (node (lf 129205167055019) (lf 666607514862911496) (lf 129205167055019) (lf 129205167055019)) (node (lf 1794139) (lf 972892981386952772) (lf 1794139) (lf 1794139)) (lf 3227941) (lf 954876377143345230))) (node (node (node (lf 13355786375) (lf 1004411578487455764) (lf 13355786375) (lf 13355786375)) (node (lf 7852040213) (lf 118757188206612) (lf 7852040213) (lf 7852040213)) (lf 16376438980) (lf 3441023)) (node (node (lf 5704491029) (lf 122606955855914) (lf 5704491029) (lf 5704491029)) (node (lf 5839118407) (lf 6979715108) (lf 5839118407) (lf 5839118407)) (lf 139104933028083) (lf 11678318638)) (node (node (lf 1826967) (lf 122610043633734) (lf 1826967) (lf 1826967)) (node (lf 51132995624981) (lf 107759387836464) (lf 51132995624981) (lf 51132995624981)) (lf 909407) (lf 9298140883638609985564)) (node (node (lf 59927477723179) (lf 74774038839304) (lf 59927477723179) (lf 59927477723179)) (node (lf 68725718605909) (lf 1098987168515063878) (lf 68725718605909) (lf 68725718605909)) (lf 3359035) (lf 1135024762163822678))) (node (node (node (lf 5033271307) (lf 105014769303588) (lf 5033271307) (lf 5033271307)) (node (lf 102816351084699) (lf 1098959680723877908) (lf 102816351084699) (lf 102816351084699)) (lf 16040943819) (lf 954848888546943004)) (node (node (lf 963870385950048390) (lf 122610311200816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12175328519691862294538) (lf 118760409694244) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16577880279) (lf 138550008840236)) (node (node (lf 1400995) (lf 1098989367538212938) (lf 1400995) (lf 1400995)) (node (lf 134704470319253) (lf 14496399408) (lf 134704470319253) (lf 134704470319253)) (lf 2105473) (lf 9297942734051098345516)) (node (node (lf 1540269) (lf 1098959680723648524) (lf 1540269) (lf 1540269)) (lf 139103053766813) (lf 3293511) (lf 990866691188293640)))) (node (node (node (node (lf 1335431) (lf 122608834625548) (lf 1335431) (lf 1335431)) (node (lf 7583703057) (lf 108856349163532) (lf 7583703057) (lf 7583703057)) (lf 876647) (lf 3490145)) (node (node (lf 13892722831) (lf 14496292900) (lf 13892722831) (lf 13892722831)) (node (lf 103916399599773) (lf 891794097328144404) (lf 103916399599773) (lf 103916399599773)) (lf 16040943791) (lf 8855139796094808195088)) (node (node (lf 85837127663781805736280084) (lf 122607492726834) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8781650092016033906830) (lf 882798990016774186) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980598971) (lf 14630518874)) (node (node (lf 11342758024) (lf 7248609375) (lf 11342758024) (lf 11342758024)) (node (lf 119311441649815) (lf 1098976173398786098) (lf 119311441649815) (lf 119311441649815)) (lf 3293453) (lf 9297996778346138517550))) (node (node (node (lf 2483200005) (lf 81370236092436) (lf 2483200005) (lf 2483200005)) (node (lf 7852236851) (lf 108858899480588) (lf 7852236851) (lf 7852236851)) (lf 8929278100447367282850) (lf 3277173)) (node (node (lf 5570207763) (lf 1004410480183771174) (lf 5570207763) (lf 5570207763)) (node (lf 565315) (lf 846770192460890148) (lf 565315) (lf 565315)) (lf 16846332147) (lf 981863890047156240)) (node (node (lf 10551960966120767406094) (lf 122610043617348) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 133605092925651) (lf 882808885621522480) (lf 133605092925651) (lf 133605092925651)) (lf 141304224719037) (lf 7822257242551085383708)) (node (node (lf 8633859947400709554314) (lf 765686706262540296) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510733439131) (lf 118760409989188) (lf 121510733439131) (lf 121510733439131)) (lf 3162407) (lf 1135020364117311566))) (node (node (node (lf 13355901063) (lf 1004418175557320724) (lf 13355901063) (lf 13355901063)) (node (lf 1107989974220161190) (lf 1098959680723779604) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7047274567) (lf 11544059948)) (node (node (lf 954848892909928580) (lf 122608163455024) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 963883583311200390) (lf 882803388063301668) (lf 963883583311200390) (lf 963883583311200390)) (lf 139104933028053) (lf 14631108698)) (node (node (lf 2214830097) (lf 122608834936902) (lf 2214830097) (lf 2214830097)) (node (lf 64327672045637) (lf 108858631045168) (lf 64327672045637) (lf 64327672045637)) (lf 2105583) (lf 783720904437121068)) (node (node (lf 59926672416805) (lf 972886380290555912) (lf 59926672416805) (lf 59926672416805)) (node (lf 53332555767837) (lf 9003002015344788996178) (lf 53332555767837) (lf 53332555767837)) (lf 3408193) (lf 9298239996915272777818))) (node (node (node (lf 13624369291) (lf 14965669924) (lf 13624369291) (lf 13624369291)) (node (lf 9224227824150619963546) (lf 801722104512135188) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15772246187) (lf 1080980466318344227)) (node (node (lf 10537361555) (lf 14966161456) (lf 10537361555) (lf 10537361555)) (node (lf 15772377291) (lf 118760543928356) (lf 15772377291) (lf 15772377291)) (lf 16577650871) (lf 11677728814)) (node (node (lf 10847144907794593103878) (lf 1004423677276291154) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 134704738771141) (lf 1098999263142838320) (lf 134704738771141) (lf 134704738771141)) (lf 1056881) (lf 7822257251347178405932)) (node (node (lf 11142328842871013457934) (lf 103358119837708) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 16980353181) (lf 3293515) (lf 1099000913752653832))))) (node (node (node (node (node (lf 548869) (lf 14965571596) (lf 548869) (lf 548869)) (node (lf 855780147877691534) (lf 6979616780) (lf 855780147877691534) (lf 855780147877691534)) (lf 778327) (lf 3227987)) (node (node (lf 9887580933094851559428) (lf 107758515421220) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4094124061) (lf 7748479269057321205780) (lf 4094124061) (lf 4094124061)) (lf 13429788191944845590572) (lf 94567664025616)) (node (node (lf 14698111123) (lf 882810542271004722) (lf 14698111123) (lf 14698111123)) (node (lf 1810635) (lf 120960775323684) (lf 1810635) (lf 1810635)) (lf 1153058410315284696) (lf 16107618416)) (node (node (lf 100616656707719) (lf 14497079404) (lf 100616656707719) (lf 100616656707719)) (node (lf 134704470204565) (lf 972880885550907442) (lf 134704470204565) (lf 134704470204565)) (lf 141304157634800) (lf 9298086849239174463532))) (node (node (node (lf 1335443) (lf 14496292876) (lf 1335443) (lf 1335443)) (node (lf 837769598262853778) (lf 7248150540) (lf 837769598262853778) (lf 837769598262853778)) (lf 1990885) (lf 3211625)) (node (node (lf 7600842263877932630150) (lf 12818645028) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138551150198956) (lf 945837292856688660) (lf 138551150198956) (lf 138551150198956)) (lf 1974385) (lf 8855211853688846254096)) (node (node (lf 121506840682645) (lf 990895278490615868) (lf 121506840682645) (lf 121506840682645)) (node (lf 16107815056) (lf 891806191956049962) (lf 16107815056) (lf 16107815056)) (lf 2072701) (lf 774711505353801756)) (node (node (lf 90068884532266470469812234) (lf 134148204101727) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9076798001593970114710) (lf 118759873118268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391773) (lf 9298140893534214635566))) (node (node (node (lf 13221666949) (lf 81370236190740) (lf 13221666949) (lf 13221666949)) (node (lf 499733) (lf 134148204101644) (lf 499733) (lf 499733)) (lf 7852630117) (lf 3375485)) (node (node (lf 14161191059) (lf 105014769352746) (lf 14161191059) (lf 14161191059)) (node (lf 1630403) (lf 97859890708516) (lf 1630403) (lf 1630403)) (lf 16846315731) (lf 113260167282716)) (node (node (lf 1826977) (lf 107764958199876) (lf 1826977) (lf 1826977)) (node (lf 8043744303020015894674) (lf 1098981670956531760) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9445872513900345000124) (lf 954848889352650780)) (node (node (lf 33538393350187) (lf 882780298319101960) (lf 33538393350187) (lf 33538393350187)) (node (lf 9224371956933029675162) (lf 9003002007648207601732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244331) (lf 1117012568583127124))) (node (node (node (lf 92918464454789) (lf 105013293416468) (lf 92918464454789) (lf 92918464454789)) (node (lf 11585104750433446281242) (lf 882786895388868628) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 16577781927) (lf 13826023502)) (node (node (lf 1237015) (lf 122608834625584) (lf 1237015) (lf 1237015)) (node (lf 4765294601) (lf 1098976173398310948) (lf 4765294601) (lf 4765294601)) (lf 1117027414004498644) (lf 95669054717996)) (node (node (lf 794657) (lf 118760813355082) (lf 794657) (lf 794657)) (node (lf 119311307530437) (lf 1098989367538040880) (lf 119311307530437) (lf 119311307530437)) (lf 2056415) (lf 1080959579355742254)) (node (node (lf 59927477723173) (lf 81367081844748) (lf 59927477723173) (lf 59927477723173)) (node (lf 12839492374438441861148) (lf 134154915053676) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3178821) (lf 74773166325768)))) (node (node (node (node (lf 1106053) (lf 14965669900) (lf 1106053) (lf 1106053)) (node (lf 8781505959233624260750) (lf 846770192460890124) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1827023) (lf 3244381)) (node (node (lf 9887652997286160605188) (lf 122608834625572) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 499741) (lf 846758101054357524) (lf 499741) (lf 499741)) (lf 7584210991) (lf 119856431841296)) (node (node (lf 8043618171440365453450) (lf 909832140035276850) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12322920488879339945998) (lf 120953527566372) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 2056315) (lf 16644522042)) (node (node (lf 6715398561535624495238) (lf 134154915053663) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9002984002601856041108) (lf 9002902918560800620594) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3252619) (lf 8855401020266358947884))) (node (node (node (lf 872488965) (lf 6980100108) (lf 872488965) (lf 872488965)) (node (lf 8929061901273685835922) (lf 103361341259788) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1990887) (lf 3309933)) (node (node (lf 10035172900632860393480) (lf 7248535588) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1564859) (lf 118757188796436) (lf 1564859) (lf 1564859)) (lf 13577380161132323209264) (lf 8855220860888101011472)) (node (node (lf 990879889489084564) (lf 1004411581708681284) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 63228026216531) (lf 882803388063301680) (lf 63228026216531) (lf 63228026216531)) (lf 68727329366077) (lf 7600842270470639566876)) (node (node (lf 102815948431499) (lf 74770012012552) (lf 102815948431499) (lf 102815948431499)) (node (lf 136354006221012) (lf 1098981670956892220) (lf 136354006221012) (lf 136354006221012)) (lf 3522847) (lf 16644489312))) (node (node (node (lf 9597689991) (lf 1004406080929234964) (lf 9597689991) (lf 9597689991)) (node (lf 958485) (lf 882786895388770324) (lf 958485) (lf 958485)) (lf 7852564517) (lf 3506557)) (node (node (lf 14161240211) (lf 122610043404330) (lf 14161240211) (lf 14161240211)) (node (lf 11953940565910645915652) (lf 115454224236580) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2007157) (lf 16644276252)) (node (node (lf 1826971) (lf 1099000917779185732) (lf 1826971) (lf 1826971)) (node (lf 1744981) (lf 118760409694256) (lf 1744981) (lf 1744981)) (lf 1056863) (lf 963856088607408156)) (node (node (lf 24741897609229) (lf 118756382998536) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332555817045) (lf 118760544206918) (lf 53332555817045) (lf 53332555817045)) (lf 3506479) (lf 1135023662652194900))) (node (node (node (lf 92368641532036) (lf 1099000914557960212) (lf 92368641532036) (lf 92368641532036)) (node (lf 138001394393267) (lf 990873288056373268) (lf 138001394393267) (lf 138001394393267)) (lf 7315742795) (lf 16107724912)) (node (node (lf 12282159239) (lf 14497079344) (lf 12282159239) (lf 12282159239)) (node (lf 12175328519692063694914) (lf 103361341259812) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16712130791) (lf 11543511084)) (node (node (lf 319523) (lf 1004423676739420234) (lf 319523) (lf 319523)) (node (lf 121510330785941) (lf 1098993765584617520) (lf 121510330785941) (lf 121510330785941)) (lf 1958111) (lf 7822203208151649861676)) (node (node (lf 12617883818) (lf 945837291111350284) (lf 12617883818) (lf 12617883818)) (lf 121510733455517) (lf 3293509) (lf 891817738707189768)))) (node (node (node (node (lf 1597573) (lf 107764957872140) (lf 1597573) (lf 1597573)) (node (lf 62125695688721) (lf 97859890708492) (lf 62125695688721) (lf 62125695688721)) (lf 1585337444088922144) (lf 3375457)) (node (node (lf 9731956875) (lf 115455096930340) (lf 9731956875) (lf 9731956875)) (node (lf 8389107757) (lf 8117450179329202356244) (lf 8389107757) (lf 8389107757)) (lf 16175194319) (lf 138548129792016)) (node (node (lf 51129237020685) (lf 990889780932476978) (lf 51129237020685) (lf 51129237020685)) (node (lf 16040714439) (lf 134148204101668) (lf 16040714439) (lf 16040714439)) (lf 16980599027) (lf 131955623329876)) (node (node (lf 11342758024) (lf 122610311331932) (lf 11342758024) (lf 11342758024)) (node (lf 12618104422856248573974) (lf 118759202062386) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3293449) (lf 837765194645454894))) (node (node (node (lf 1409392645) (lf 134148203995148) (lf 1409392645) (lf 1409392645)) (node (lf 958515) (lf 107759387836428) (lf 958515) (lf 958515)) (lf 1925315) (lf 3482023)) (node (node (lf 10805715081) (lf 134155384815652) (lf 10805715081) (lf 10805715081)) (node (lf 401441) (lf 1098959680724336660) (lf 401441) (lf 401441)) (lf 7852679219) (lf 927820694518611984)) (node (node (lf 778273) (lf 945863680263340100) (lf 778273) (lf 778273)) (node (lf 102158438020455122562727954) (lf 97863514603568) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 139105067245789) (lf 9297942725255005323292)) (node (node (lf 129205167022219) (lf 6936642379230459625480) (lf 129205167022219) (lf 129205167022219)) (node (lf 51133398278219) (lf 8117513256112264724548) (lf 51133398278219) (lf 51133398278219)) (lf 3260709) (lf 8855392031758801862734))) (node (node (node (lf 11208351879) (lf 909808494965243924) (lf 11208351879) (lf 11208351879)) (node (lf 100617327796375) (lf 990873288056274964) (lf 100617327796375) (lf 100617327796375)) (lf 1892455) (lf 13087408144)) (node (node (lf 117108525670547) (lf 105014769844266) (lf 117108525670547) (lf 117108525670547)) (node (lf 98531217821735768159698950) (lf 7248150564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 136905641320661) (lf 1491112)) (node (node (lf 1564815) (lf 990900776048754758) (lf 1564815) (lf 1564815)) (node (lf 64327135158341) (lf 1098986069003108400) (lf 64327135158341) (lf 64327135158341)) (lf 14093889000144529899614) (lf 1080949679992864796)) (node (node (lf 59926403964941) (lf 1098953083654111240) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133398294557) (lf 1098989367538319434) (lf 51133398294557) (lf 51133398294557)) (lf 3522875) (lf 9298239994716249522262))) (node (node (node (lf 11476787339) (lf 122606955348004) (lf 11476787339) (lf 11476787339)) (node (lf 138001260044443) (lf 7231925398996240449556) (lf 138001260044443) (lf 138001260044443)) (lf 16040943787) (lf 94569275613228)) (node (node (lf 3959660571) (lf 12818645040) (lf 3959660571) (lf 3959660571)) (node (lf 14698537163) (lf 107759119400996) (lf 14698537163) (lf 14698537163)) (lf 16577880247) (lf 113261375242286)) (node (node (lf 1466531) (lf 1099000918181838922) (lf 1466531) (lf 1466531)) (node (lf 121510599237829) (lf 134154915053616) (lf 121510599237829) (lf 121510599237829)) (lf 8658067553) (lf 954863188104085548)) (node (node (lf 1433647) (lf 93461307228172) (lf 1433647) (lf 1433647)) (lf 16980353237) (lf 3162443) (lf 1004423672310235144)))) (node (node (node (node (lf 1597575) (lf 111057050353676) (lf 1597575) (lf 1597575)) (node (lf 11216124826914795126800) (lf 115454224236556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 942187) (lf 3514795)) (node (node (lf 11745222795) (lf 14967046180) (lf 11745222795) (lf 11745222795)) (node (lf 139100906021037) (lf 9002902902068126203924) (lf 139100906021037) (lf 139100906021037)) (lf 16040911055) (lf 774711504548495376)) (node (node (lf 103914386186389) (lf 105015306715186) (lf 103914386186389) (lf 103914386186389)) (node (lf 1974479) (lf 118758664699946) (lf 1974479) (lf 1974479)) (lf 16846315739) (lf 138553095848026)) (node (node (lf 11342758024) (lf 14966161512) (lf 11342758024) (lf 11342758024)) (node (lf 9076798002144061571270) (lf 972885284268572732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326221) (lf 9298086850338686091310))) (node (node (node (lf 4630683653) (lf 122605478903828) (lf 4630683653) (lf 4630683653)) (node (lf 3422855189) (lf 1098993765584617484) (lf 3422855189) (lf 3422855189)) (lf 7315726437) (lf 3252619)) (node (node (lf 5570453523) (lf 909818390569893926) (lf 5570453523) (lf 5570453523)) (node (lf 581699) (lf 891806189405683748) (lf 581699) (lf 581699)) (lf 16443662547) (lf 9298239956233342550032)) (node (node (lf 1319067) (lf 990899676537126980) (lf 1319067) (lf 1319067)) (node (lf 118211795902611) (lf 118759872757808) (lf 118211795902611) (lf 118211795902611)) (lf 141304224522429) (lf 9297996768450533867548)) (node (node (lf 8633913990596238000266) (lf 74770012209160) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 138003407855819) (lf 118760410021956) (lf 138003407855819) (lf 138003407855819)) (lf 3211559) (lf 9298239990318203011150))) (node (node (node (lf 13356032135) (lf 118760074805268) (lf 13356032135) (lf 13356032135)) (node (lf 1107989974220161174) (lf 9002758786880050085908) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7047274535) (lf 13087637548)) (node (node (lf 116558702747794) (lf 107764957872176) (lf 116558702747794) (lf 116558702747794)) (node (lf 1035941177349128326) (lf 891810587452260388) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 136905641205973) (lf 1376352)) (node (node (lf 270365) (lf 1098987168514957382) (lf 270365) (lf 270365)) (node (lf 51132995510293) (lf 108858899480624) (lf 51132995510293) (lf 51132995510293)) (lf 2105567) (lf 837764099965665324)) (node (node (lf 33538393350157) (lf 118756383457288) (lf 33538393350157) (lf 33538393350157)) (node (lf 68725987057693) (lf 1098993765584830546) (lf 68725987057693) (lf 68725987057693)) (lf 3473729) (lf 1135039055815114848))) (node (node (node (lf 13624500363) (lf 105015306240036) (lf 13624500363) (lf 13624500363)) (node (lf 9224227823600260169882) (lf 801722104780570644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1126030764498567338) (lf 1080981565829988387)) (node (node (lf 10537361547) (lf 134153237332016) (lf 10537361547) (lf 10537361547)) (node (lf 14698504331) (lf 108858899480612) (lf 14698504331) (lf 14698504331)) (lf 136905775554777) (lf 131953073193006)) (node (node (lf 1324114368157466630) (lf 115455969452114) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 119311307415701) (lf 7248609328) (lf 119311307415701) (lf 119311307415701)) (lf 1056865) (lf 8043618180232095678508)) (node (node (lf 11142328842871013425166) (lf 107756703219724) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 1135028616763703452) (lf 3342667) (lf 81370235961356))))) (node (node (node (node (node (lf 90119) (lf 122606686879756) (lf 90119) (lf 90119)) (node (lf 1071961176664260774) (lf 7248052236) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 778319) (lf 3277139)) (node (node (lf 9887652990688889487364) (lf 122608700391460) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8389107771) (lf 972880883537641492) (lf 8389107771) (lf 8389107771)) (lf 13429788193594314358828) (lf 95667175669776)) (node (node (lf 12550627467) (lf 882803389875388466) (lf 12550627467) (lf 12550627467)) (node (lf 1810629) (lf 14496366628) (lf 1810629) (lf 1810629)) (lf 136905708437720) (lf 2031798)) (node (node (lf 127005875314855) (lf 14496399455) (lf 127005875314855) (lf 127005875314855)) (node (lf 9003002018649834406084) (lf 846774593728774194) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162371) (lf 954857685445673004))) (node (node (node (lf 1597587) (lf 14967046156) (lf 1597587) (lf 1597587)) (node (lf 1089973376620322978) (lf 134148203610124) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1876163) (lf 3178861)) (node (node (lf 1187857) (lf 6980100132) (lf 1187857) (lf 1187857)) (node (lf 138551150198940) (lf 9002956945263654748180) (lf 138551150198940) (lf 138551150198940)) (lf 62129722695729) (lf 6862972500923845558288)) (node (node (lf 121508719763613) (lf 122608163815484) (lf 121508719763613) (lf 121508719763613)) (node (lf 1728595) (lf 118758665191466) (lf 1728595) (lf 1728595)) (lf 68727732084829) (lf 837761900137103388)) (node (node (lf 102816082665643) (lf 666607512983797768) (lf 102816082665643) (lf 102816082665643)) (node (lf 136903762043093) (lf 1098997068951617596) (lf 136903762043093) (lf 136903762043093)) (lf 3473693) (lf 9298239972726016966702))) (node (node (node (lf 2617319431) (lf 122605479002132) (lf 2617319431) (lf 2617319431)) (node (lf 958525) (lf 81367081975828) (lf 958525) (lf 958525)) (lf 7315693637) (lf 3391869)) (node (node (lf 12013723795) (lf 882798991828877354) (lf 12013723795) (lf 12013723795)) (node (lf 1663171) (lf 103358119936036) (lf 1663171) (lf 1663171)) (lf 16846315699) (lf 119857237147676)) (node (node (lf 1269911) (lf 107759388057668) (lf 1269911) (lf 1269911)) (node (lf 8929188018558074372242) (lf 891820483057057840) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1153060609606779068) (lf 1117009266290098204)) (node (node (lf 26941055131661) (lf 891787497708060680) (lf 26941055131661) (lf 26941055131661)) (node (lf 9224371956933029609626) (lf 107759388131396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309867) (lf 9298140914424935563348))) (node (node (node (lf 79174032212100) (lf 122605479460884) (lf 79174032212100) (lf 79174032212100)) (node (lf 11585104750433446215706) (lf 891794094777827348) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 15503777959) (lf 14362632278)) (node (node (lf 5838659603) (lf 111057050353712) (lf 5838659603) (lf 5838659603)) (node (lf 7047012361) (lf 118759872757796) (lf 7047012361) (lf 7047012361)) (lf 1135041812513980628) (lf 12215222316)) (node (node (lf 10805813393) (lf 118760812568650) (lf 10805813393) (lf 10805813393)) (node (lf 134704738771155) (lf 118761349333040) (lf 134704738771155) (lf 134704738771155)) (lf 2023663) (lf 131953610522736)) (node (node (lf 59926403915789) (lf 801722100888010764) (lf 59926403915789) (lf 59926403915789)) (node (lf 12839492372788973043740) (lf 120953527664732) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3195205) (lf 122604673597448)))) (node (node (node (node (lf 1138821) (lf 105015306240012) (lf 1138821) (lf 1138821)) (node (lf 3288719405) (lf 891806189405683724) (lf 3288719405) (lf 3288719405)) (lf 1585337444088922204) (lf 3277149)) (node (node (lf 3154255887) (lf 111063492804644) (lf 3154255887) (lf 3154255887)) (node (lf 1024061) (lf 9002857866071852417044) (lf 1024061) (lf 1024061)) (lf 7449731119) (lf 9664462864)) (node (node (lf 1286173) (lf 1004418177570586674) (lf 1286173) (lf 1286173)) (node (lf 12322920488879339913230) (lf 1098999263142838308) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8389615707) (lf 13825212494)) (node (node (lf 8486285992611741450374) (lf 134155385634932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9003002017000365523092) (lf 9002920932959310135346) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3285391) (lf 981879283209945132))) (node (node (node (lf 1409359877) (lf 14966128652) (lf 1409359877) (lf 1409359877)) (node (lf 499763) (lf 945863679390810124) (lf 499763) (lf 499763)) (lf 1892547) (lf 3342701)) (node (node (lf 10035244966473436872716) (lf 14966161444) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1564855) (lf 1098997066267262996) (lf 1564855) (lf 1564855)) (lf 17181843694) (lf 1116988374763552784)) (node (node (lf 990895282853224602) (lf 909834889686761540) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 102158438020456222141603906) (lf 891810587452260400) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 68726792364093) (lf 7895990175650529263644)) (node (node (lf 129205167038635) (lf 74774038544392) (lf 129205167038635) (lf 129205167038635)) (node (lf 16644776150) (lf 1098981670956924988) (lf 16644776150) (lf 16644776150)) (lf 3178789) (lf 136355549462640))) (node (node (node (lf 10134560903) (lf 882786897200971796) (lf 10134560903) (lf 10134560903)) (node (lf 7852236837) (lf 891794094777729044) (lf 7852236837) (lf 7852236837)) (lf 6778560549) (lf 3539325)) (node (node (lf 14161436819) (lf 990885382885965866) (lf 14161436819) (lf 14161436819)) (node (lf 15369674949) (lf 14495907876) (lf 15369674949) (lf 15369674949)) (lf 8389566549) (lf 138548935098396)) (node (node (lf 1237135) (lf 909835982755938374) (lf 1237135) (lf 1237135)) (node (lf 51132995625029) (lf 990899676335603760) (lf 51132995625029) (lf 51132995625029)) (lf 1007727) (lf 981870487116922908)) (node (node (lf 59926403964965) (lf 990866690986606600) (lf 59926403964965) (lf 59926403964965)) (node (lf 68725987057755) (lf 118760544239686) (lf 68725987057755) (lf 68725987057755)) (lf 3211569) (lf 1135043459767304276))) (node (node (node (lf 1138699) (lf 105014500835364) (lf 1138699) (lf 1138699)) (node (lf 103916399583387) (lf 81370840170516) (lf 103916399583387) (lf 103916399583387)) (lf 7315742763) (lf 2031811)) (node (node (lf 14429642887) (lf 14967046192) (lf 14429642887) (lf 14429642887)) (node (lf 12175256455500754599946) (lf 1098981670956531748) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712130775) (lf 131952938975276)) (node (node (lf 352291) (lf 111057654505546) (lf 352291) (lf 352291)) (node (lf 134704470319301) (lf 120960775323696) (lf 134704470319301) (lf 134704470319301)) (lf 1958079) (lf 8043564137036567134252)) (node (node (lf 1417386) (lf 118757188075532) (lf 1417386) (lf 1417386)) (lf 16980353243) (lf 3342661) (lf 909801897895477256)))) (node (node (node (node (lf 1138823) (lf 107758515421196) (lf 1138823) (lf 1138823)) (node (lf 3288702993) (lf 103358119936012) (lf 3288702993) (lf 3288702993)) (lf 843877) (lf 3408225)) (node (node (lf 9731956871) (lf 122609640030244) (lf 9731956871) (lf 9731956871)) (node (lf 8389107741) (lf 9002893894868871446548) (lf 8389107741) (lf 8389107741)) (lf 16175194287) (lf 6420169578360718196752)) (node (node (lf 51131384569877) (lf 1004423675128807474) (lf 51131384569877) (lf 51131384569877)) (node (lf 13893165199) (lf 882796790993518630) (lf 13893165199) (lf 13893165199)) (lf 16980599019) (lf 16644735060)) (node (node (lf 1384614) (lf 1098999263142862940) (lf 1384614) (lf 1384614)) (node (lf 119311441748167) (lf 1098997068280528946) (lf 119311441748167) (lf 119311441748167)) (lf 3178765) (lf 8855274920576303972398))) (node (node (node (lf 2483134469) (lf 134155384815628) (lf 2483134469) (lf 2483134469)) (node (lf 4094058533) (lf 1098986069003108364) (lf 4094058533) (lf 4094058533)) (lf 1925283) (lf 3506545)) (node (node (lf 87970662170760) (lf 860285396503117862) (lf 87970662170760) (lf 87970662170760)) (node (lf 1056817) (lf 1098959680724369428) (lf 1056817) (lf 1056817)) (lf 7718199347) (lf 954842292282884112)) (node (node (lf 778267) (lf 1004418178778546244) (lf 778267) (lf 778267)) (node (lf 102158438020456222074355730) (lf 97863783039024) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 139105067245757) (lf 837769596718497820)) (node (node (lf 6862972516324592599178) (lf 666607518889443336) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033349713947) (lf 9002956971651933814852) (lf 50033349713947) (lf 50033349713947)) (lf 3309861) (lf 963883576398102606))) (node (node (node (lf 13355835527) (lf 1004413777510744084) (lf 13355835527) (lf 13355835527)) (node (lf 135801968418983) (lf 81370840072212) (lf 135801968418983) (lf 135801968418983)) (lf 7449944167) (lf 13087506460)) (node (node (lf 117108525670533) (lf 1098971775352168490) (lf 117108525670533) (lf 117108525670533)) (node (lf 127008023109831) (lf 134148203610148) (lf 127008023109831) (lf 127008023109831)) (lf 139104664576213) (lf 12483625018)) (node (node (lf 1826959) (lf 1004423676470984774) (lf 1826959) (lf 1826959)) (node (lf 46734814781461) (lf 118760543928368) (lf 46734814781461) (lf 46734814781461)) (lf 2105595) (lf 1134992876326617116)) (node (node (lf 33538393350181) (lf 972880882732335112) (lf 33538393350181) (lf 33538393350181)) (node (lf 68725718605853) (lf 118761349546066) (lf 68725718605853) (lf 68725718605853)) (lf 3350935) (lf 1080983764853325914))) (node (node (node (lf 13624270987) (lf 12818186276) (lf 13624270987) (lf 13624270987)) (node (lf 9224227824150620029098) (lf 7305712375291212873748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16846250187) (lf 95668787241006)) (node (node (lf 6107144219) (lf 12818677808) (lf 6107144219) (lf 6107144219)) (node (lf 15772278987) (lf 107759387836452) (lf 15772278987) (lf 15772278987)) (lf 16577781975) (lf 116559910174766)) (node (node (lf 10773348923200854310916) (lf 122610043732050) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 134705007239381) (lf 120953259130928) (lf 134705007239381) (lf 134705007239381)) (lf 1056893) (lf 1080963977670688812)) (node (node (lf 26941189349415) (lf 3221520396) (lf 26941189349415) (lf 26941189349415)) (lf 14832803997) (lf 3244363) (lf 74774039224328)))) (node (node (node (node (lf 1204363) (lf 115455096930316) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 14495907852) (lf 1466419) (lf 1466419)) (lf 106994141370981130044981282) (lf 3539297)) (node (node (lf 13892706443) (lf 120959097602084) (lf 13892706443) (lf 13892706443)) (node (lf 139100906021021) (lf 9002920916466635718676) (lf 139100906021021) (lf 139100906021021)) (lf 16040911023) (lf 783718703803252752)) (node (node (lf 121506572230805) (lf 1099000916571226162) (lf 121506572230805) (lf 121506572230805)) (node (lf 1695889) (lf 93465468076074) (lf 1695889) (lf 1695889)) (lf 16846250203) (lf 2031712)) (node (node (lf 1384584) (lf 134153237332072) (lf 1384584) (lf 1384584)) (node (lf 8191327264458147414166) (lf 882808888305942588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375377) (lf 954858784957300782))) (node (node (node (lf 4630814725) (lf 860278798225293332) (lf 4630814725) (lf 4630814725)) (node (lf 7852154917) (lf 14496366604) (lf 7852154917) (lf 7852154917)) (lf 7852597349) (lf 3449251)) (node (node (lf 10134659219) (lf 1004423674323501094) (lf 10134659219) (lf 10134659219)) (node (lf 614467) (lf 118758664650788) (lf 614467) (lf 614467)) (lf 16443662515) (lf 11275567132)) (node (node (lf 1319063) (lf 1004423676336767044) (lf 1319063) (lf 1319063)) (node (lf 120410819158163) (lf 990895278289027120) (lf 120410819158163) (lf 120410819158163)) (lf 139104664395965) (lf 8043708243428550230044)) (node (node (lf 8633913991695749628042) (lf 118756382900232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410684874907) (lf 1098997069488488516) (lf 120410684874907) (lf 120410684874907)) (lf 3227943) (lf 963886874932985940))) (node (node (node (lf 1122313) (lf 122610043224084) (lf 1122313) (lf 1122313)) (node (lf 1107989974220062870) (lf 765693303735009300) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16040911047) (lf 11678277678)) (node (node (lf 116558232961156) (lf 107758515421232) (lf 116558232961156) (lf 116558232961156)) (node (lf 1035945575395639430) (lf 118759201587236) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104664461525) (lf 16107503728)) (node (node (lf 6509830173) (lf 1099000917913403462) (lf 6509830173) (lf 6509830173)) (node (lf 64327672045589) (lf 1098987168514752560) (lf 64327672045589) (lf 64327672045589)) (lf 2105535) (lf 981879288041783340)) (node (node (lf 59927477755949) (lf 118756383490056) (lf 59927477755949) (lf 59927477755949)) (node (lf 68725718556701) (lf 120960775422044) (lf 68725718556701) (lf 68725718556701)) (lf 3506497) (lf 74773166129160))) (node (node (node (lf 909820593553129611) (lf 122607492284452) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1548349) (lf 7231970434992514236436) (lf 1548349) (lf 1548349)) (lf 68727060930605) (lf 136354072313891)) (node (node (lf 12550643867) (lf 134148203995184) (lf 12550643867) (lf 12550643867)) (node (lf 15772246155) (lf 1098987168514752548) (lf 15772246155) (lf 15772246155)) (lf 141303956283609) (lf 16644423726)) (node (node (lf 100617059377319) (lf 120960775348316) (lf 100617059377319) (lf 100617059377319)) (node (lf 134704738771093) (lf 134148204068912) (lf 134704738771093) (lf 134704738771093)) (lf 17249050873) (lf 837764095133827116)) (node (node (lf 96218744414351) (lf 108856349065228) (lf 96218744414351) (lf 96218744414351)) (lf 1826911) (lf 3457359) (lf 122605478772748))))))
set_option maxRecDepth 524288 in
private def p19354 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb3615d82cc86670b0419942d5857a0b52197c2c1065d0cde160833686630b04198430d880e0c3209dc5e3027517862f185e08bab178c2ea45d78c3a18022d1c61d0b4516e62eb85b88b3b175c2ce400b8c26002a308c6130c21166e309859a8c4318d431945ff8c6a17fa304c63f0c11183e32486468b2319442c845d38ca2174a306c6310c75180e318860e8bef18f430645d18c7a17da2e7c63d0ba1166631e85988b5b190c2e7441f8c82107a2c3c6410b0d16ae32086028aab194c2aa441f8c42107a2d2c623083d04ee2d6813a8b2316ac09d400b8b22002a2c3c5870015104e0af84010826185c32485a501ea046c32385110a62185432885d304820992638c31106010e562028394861f101c18742ef857e0bba179c2bf05e50bb615f82ec866b0b0419a441188021042207c401081d0b4616182d081c710240714c5982e23162630c17318c131461568c5098bf0b2462f4c4782c6311a620c4c91881306615d8c189857014c6154c1782ea305a243c2b1090d2ff61f98bfc840f0ac4103420d8562083218dc40d063506de0b981b6837705cc0dd41b982e606e21e0c40907810c06163830084b70abc12d425f855e097a130c2af04c10d0e164834284fb0ab413e4277855a09da0c8c1710321064e0b88192837b05cc0de422582ea0892114c17504510d2e164834a868b0b241a2418d82e2063216fc2c505bd0e9620583a48747102c1d143a188160e8212cc2af04b10976157825c845b05d4116422782ea089a115c175045506fe0b981be85bb0b1416e42d9858a0b6216dc2c505b50d261648348873b102c1ce439f88160e7a1e4c40907910f1620483c4878710241e143c788120f1a170c2c505c1315e1648c56941705cc5054c1588163052619c175186530861578c20841306340c88461041131be06280e098db10b42704c6b892e12ba634c0ff02550b8602e846705c12ece050809d00512cfe5368b3f02262882550caa106b20d545494aa195420d845d9434785920d1a5dac3591769319e0af861f023616a62f185a898cb059430d441588021052168c04305a12f6e249849108752f165588bc506ae2f6a631c5590ac215021a3c4c9068d2db65aa8a7306ae2db21a3c0cf068d186e200857d0822186c15c4c61858e11ec21d4279855a09e22e4c5d70b91317e062834898bb119462c4c5b88160eb262cc0510321315e204840b0685119623284610ae131560ef81e913ed314e16480c5068d314628d8278986f160461b4c4f85920d1a2cac6130b29313612f80ed00d109ee156827a94270ab428d827a941711ec03e81bc84170ac4105408380e211bc0418c4d0349074e0e981c5141a072451641c597da071450941d39416285c0e98a24979b081c5ddc49f093610ea0d2c16f00e206925d8cbcd17760b9c5d845c183aa17025e6c2e905ca2f32189c313060131363038596989715842ab8508989300e42f6c44705991706223846f057605bc0388039034a170416645cb8c2617b22e2c53f06ee138a2d0c42b085a148a0fdc423084a148a057c1630af2123404782630c2a186432886350b96168431981fb03fa02bc05884ab095a1174023807108de06942e2863d0b7e05f20fdc48d042a023c0fd42918aea059414882b8988f10042bc84128a5b111429645158a2a15fc2b84c45889a11245e44c4395ee111457c4c41819e0d2a61fc40b01de00a407d8158987b19442e545158a2e145421d4c3b88e6128a0c7c171031d30e628c83f30a8d186e2ef85138c3a186a07cc51301f2099261bc4910ae130d620482ad0a4215c2619c4c9019e08a2099c4b9087613b42724131826204f4099450b80f210c4217842b037e040c01445078a1615642834c318b021502617cc1f0b6518a629584848b1b16343148480985b070c0bb4c2b884e108416e4c29894e1202613c46d0901309623781d50901308e2f48c1f8c7a18a22e0cc1f0b81308627d80f104b917d62fa8c1f8c82179260ec017001e019a60dc5f50c8216ba60cc44b007a0d841664c17898e14841154c1589f603c41d04c138bea19042cb4c1186fe03720a0c141027e082c2b3825e890f125c10540e38a320f1206ec0e300220372036c06d03b607644d7406d935207844e0406b80da00340354483890e10642414c0f81820362606c46d0909030606080bf02b12fd615882088a971034250831a8a9315242ab854a8c4b05d45fa45f38c2617ca2f8c6410be916262c485f08c0f19042e0452d8a5a12122c7c58f0c0d162e2c58624981712142fdc5f50c82189a102c2b10409164e2c985fa8b7b16f432185c298130df460345bb8c8216ea603c2c305a13016062836901c1300e30c8c018c6a1682077c0eb01de00a25ffc0ed01d200a25fec51902020f12274c06300ca00a2271c4e9084a138a5fdcbf91416079c5904bf983b607640e18a12957327dc56a81d515712fde5848acf03c228023bfcb1515ae0784504477d83ce076c513477b85160a043be877f079a1dea5fac0c3097e08a25f7c141029204ba4edc2e305d2276a0bbc16b02ed2e265f98bef15de08c45c44bf3848e08bc1218ae497e3091c1218ad697df08d41258ad893632b1c11f8b2a80b3084c10d86a680ab015402c8158934f2fbc4d3802d0062278a4d3cbef136200dc4d34bef805e00d401d89a897db074c0ef81e51571) (ReplayFast.packedGroup 6 0x33ce2c1850899df07344e14ce584d2282a606c2690379183e3078176981701cc043491d876213bc1d5490d84d208aa178c07308da0bc2485c46f03aa0692482c2e7179d05b622e816c91ef13ec36748e380e611b460582f08b7f05ec10e85cf0b7d235605e84b706692316306862a916316ec0bd48ab859a227e6118480911f0d541664801900205da41fc2ad055e3372407c2ad055e32c2404c3570599200667285b68fc7079c0bb460188de1802116c83f19fa08b22c6c073076a0bca116c8010fc620fc679890b045a0b8c482422d901e200446c822d0fc6110c404830302ee247448685b3094e11b42c6480f900208b401b880e90fb30bc240487381160f5c6064809901220fc0e08cef045a07640e688c490730b8c4714809907e0704677822d1012073c46a4801846208b23f6c3670a111f8e41f822d0462342a116c8a5115608b4237846d1a1908b641f888f055e0ac40288193085a1f8c4008035107208b443e803911061084455887700be1fb421e8005000621cc313841f096a0b441c288b0911f20fc6798d0290e710f441f84a7090207040e481e119de20223f1c56f0abe0ac44528801115610f43f1887308de07540f784af10ee129c3b884810422222667d862c8fc7229467f88f71106229441f8cf3111233bc0e08cf7111e11b4183889f00e610f4240862d0b36021c04580a7022a0b9c41c87e31a23014465a4cfb8b3633ea681c8a511120b9c3f145c78b8e166c66d48f7907e33cc68148d591ee20fc0e08cef03862352687c4bd189d34364398cf7111d342e67e891899df0ab415782b1037233bc0db4d0984221d6a116c2ad055e030c1164d0786fe1422682c43309c1340e45282e311113406006801901bd33fe253887699fb0ab415782b1044e08942168019032533ee03880868fdb33cc15782b108aa116c0c980510fd933e6215819299ef0ab41588cf588f601f40df4cf3855e0ac4678c46700ba064a677c42b002e064a671c07319c533b61cb8ceb80a60b7a674c0730115339e1cb83aa99cb172c1664ce38b6e166c0454ce18b32021a66fc43d1851337625f822699b701c40454cd9803e037a2ccc5990b65317e0228c5e99af01046674cd58b62162c2d98c1f0886076c2538481083611aa669c39718a50cce25b80bd066533460208373199f031406f4c9388a20dec1684c5f88a2324a460c045180d22de22882d090df12f462f483f90de20fc11888b6907f0ab41578227196212fc41f88c104a621ba666c2af05620636028818c840f05cc0b88206898f160c25744c3898e130a651c0291766328a665cbf5041606ac0c1843a9803123410a84ac861b024c18646198ab2159c257450f879e143c2ba815f0c760a5c30b461582ce04ba2c8c10b0a420f12088c095012e00a2056c15b0c2a18642c88c01022202b2664c16308292d6e5ad82e516a1331e1eb83d50f99331666281e703c22b4a662ca2303b62812661cb1116fa07645214bf797ee330c0f381db143d330e5b981d914811b3e07883a4819b0f3c36740c9819a03240ac4cc1808601a2586c1e1161932fe007801700d132f615680ff02b10be607f827a81f70fdc63f80fb0051027e07e809f05f12c665638a17039a2c6265dc1230181322e14f8c8a8ca705943294c8187de320265cc2a103e5314607f8c50831302840c4820a996f32dc082822482db011c0b64ca9894232a265bcc33044e131c1e24cb58082019a12cc0e904b117fe2ff861881f703ec06a812c9967001c0454cb181860892657c0f10745185e30b8530995b0d2c1c74cab9766082a654c0a30415329e0208067194b006406c45a78162169c08d4ca18ab2156c6504c2d87d230b2209c3dd0825328e0d48bf4993f05fc10382050ace327a650c17f0416327e0a7825e993b119c02e82de8c8f028c3234c9b810e32662ce85ee992f12841924c95808218f40144c93870a301a648c0c301bd323e211843309c9323607d80fd09d10a2607a82888aef03ec07e802885130a242bb4c8b81fe284a644c5590ac2151a643c59d0c5d32162798570861b123c18644c3898615c2641c57918f5183e2c585b08c13014c03340af842a02ba2edc56304f515de28882668aab114460345338aee0ae4299860f0bb5121e0bf825f029e121a1cac5550c120e52640c519188f04046234c7f81ae04b263ec2050416126c0de4c7b8ca6144e2ef8513082931e6049830e98ef14841e4461b8436186a63ac091061e0b9c256464f8132069c5fa45a98b52193a508ca1103ce2c9a639c1bf03dd31760d081ee98ab01440c74c4d82020f1a623c2f5078d30de617848485f30be403f4c2d85ea300e0858521078d2f362bd82b8963f02645fa46538afa0ae2328c2eb0611192604c86488c73122c169830e8bc3178431c46378a2618da324c49717e9191e2508bf48b4f30042d346438b1e17aa30bc60f0c2d19066238c03016118fe1bc80dc8c7b013402781588c7715d41ee84108c6b0d54532463394462df40ea8b1e8c63125c10345d58baa187a314c0cf099208aa189c00d00320382163c2c7062508260b882088c470abc626461d85622f32309c17118b9020e0ea8082838b07740e24601888a18a22f6c517186d178e0f28c5483470aec2f64141828605020bec443185905be0b781a282db05b40be417b82da05ea178c2bf05e1)) (q (ReplayFast.packedGroup 6 0x16dc2e581d9006e110c1a68d1f059a039c1be8989065710242538c2909061e4c3c8846f079e2342073c949119200262378c2880071c8400480e70006110c01b832b000a0cd4196838193222622196c72102d6110c01b81d9000a0cd4196858c866b16dc2e5845907020e0c1bc8334865700240738003006e1c84221816b11d223ec0f3832b065b11b403984590b920d341c083830bcd0cae01b84430fc5056e06180d8800b00dc22181d902ed000e00480e702b61c842b6855d095e00e422c88af00060c1c49b4003860e10f401c80050002000c205893311c20e5423684a703c230a431385f1083e0bcc259832d065625341c187c0876f0de44c842c1859a3264045415b915e039c00487210ada1574257815b05820d341c0838312ea24044a684a703c233ea160c45911260edc16084a7132223ba1dbc46d087a103447581e1185218b42cd8c0b068b029c19242c18816102443d88b503c2149c0f987890f1a0ca43c8415b8012039c0ad82c111261c8421e8459068a0c1c2368073057e13342b6855d095e1c8421e840b08aa24dc1ca88e10966129c61486270be2107c179867b065219f21a2c46d00e610242f785e90b3a1692160c15b01ce00240f081e911b604a4238415b8012039c1bc82c102b6078447742c188da25a20adc00901ce0e041a68721087a11640ad896311d224cc16084a7113e31220adc569099a157400480e706f214041c0834d0ada12bc39084590796055c0a2840d1276056c02f8d1a82b701cc266843d068a33ec2f285ef0bd2129c2f8859d183e23ac17882f31816022c29683b70122056c2d345e7857e16bc2db85cb059a24dc4a683950966107a2e4c4090b6e16cc2cd85a5983e022c242810f0b2714941fe458d932225a2294c44302ed149e09484090706268a238c0dd01cd11661b68d0c88ab15742058569068a0eac28043ff90e20b844464345859a0d3462d83359276263c447897681cf0024073830710a20b8c39040e781ce00220bec4a50649039e39088531a4e1f8418382e910a10026390817d01ce218c42b800910a20cd44298d2705d21f8219ac2e310a10a5614a87c4801321b4390800910bd0a563e583d10e8d002621f829510b612cc1a8833510a6116c00443358816103416c845500130024236886a852b102c20483650689039e0be8295066a116422b8d250e4215742b4850107fe10244c78977076a19fc073846d131111664b4845786fa264219ac17d0b9211c2004c3b5057e16342fc85930b1e16940048334872b102c206845d08b622ec170892c81cf0d441da84b3087e0afc2c685f90b2618342c785a509a20cbc19a845708b2116c293852901ce0e522e4c55d0ad2140c4664471927615a40be855d0a020a5423887208a8b102c20688c305c2257a238c98f007211042b2855d08120d6c16685eb0c1a11c41c387c50f960f3c1e884d10f9e1d1c25884b50966151414f8801121d11c620584090592310444e823f12250a560be84710e42266442385c9127e10fc1a682cd0bce162c2f7859d12da01cc2068295094a0c94053808711e607644514295852a11aa466c40b075d211e01c893f0b930df44c042958816103422e845b034b22fc170895682fb05f40d28295061111c64c8898087cf0d3c4c8893a852b114446041a59322217a0bec17d10c6215c4358073069a1c8421e846d034a216c1b7885100720b342f285ef0bd217c42ce8c1f05e60a541f341a588da1c842c685f10c4e069414ac1e710790696236843d1852211a0bec37f13021c841a6838506e60dfc14a88cd12d211c40be8937076a16342fe85f90b92163c46a890910e6098c0d281cd110d05f6238844100720b342f285ef0be216e42c6889702fa23aa439c4bf1003030c11543e780e621ca14ac373070a0d343908801110e228c44b8893088200e416683b500e617942f785eb0b56167430188d510fe12fc061822b04d2220408c808b052a0f9a400c37f070a0d343908443006e336c400893a99b70764477490d897e24323a5c1d519b632640d1473f876a1cfc169874a9a5f0da46864d2d86f2316a62bc5f503450d161a28c57002210946034d2b86de344a694c45106f62302693c40b081a340a692c3711a1934861b282d08c030754300474988121d243e383d10f99347e204840d1a3b01f423d8300934714fc1fe499d897e08aa390cd1d0e41264620583aa930705140a6812c924f09a4152491b8816102468548d38816102420682d905b610ac00b8300915309a41514867807e2002417c04506fa037a390c82f1a3e268a066c0cd0e421c6c1ee871c8e430f441eb8720905f2644204899d130622a412182490462249c433891b097e030c417822b053609a446981cd0dda1bac1e786f2933b26744c1c8a90492219c6088982933b26744938243115126764c8840905422674690882f1152079c37686eb079a1ba2690c29f02a615a426d84d70e0e348412e80d50455348669088669a3b34742ae840b0ad2260c1bb8d238a060eba690c2491151347e12588a89a3b102c1d589829a3702dc1924d198c6e12b268bc1a31932302a68ac05100d1343620584091a19344e25e8c569a1b03141a24d0b85923102403c81b05c2201a681c05305b533fe3a48cfd879e1d0a67dc46d1157111c45546c782e2065a066c6c7019a1b2267bc36f05a1) (ReplayFast.packedGroup 6 0x23aa374c6e901a61b025fcc53f09c516a603a81ba87930f240a383a4823714c42d4811a979f0ebc5fc83b081072f3c191808297f30ce447b494997f225225e7cbcf01061a1424b8c23841e1a1a5e7c2170106125c372c2110dc92ec613481b88d3b2ec434e820f0d3d2ec610b8d08958303c41304a9998ce10423b8c17f032d19a63348771162609041298ae092770b8c55a409b82ce026a474ca9315320b8c55548c38af2103a3b8c66914ad19ee33d8ac08d5b2ec449d46a58d5a23a43b886a48ec71b9410986ee8b33086410786fc8107020c46185990ec62f3c0cb4c1b818203ca5fec27302b12f3e1008bf89187230c3774b8d81960562461c599032e256c0bf86e68ec7108c21088c30ec50e4e1c983ae95bb042c08183488ec70c9425086ad0ec61a94250877184221dc2561c0f104bd258e1bc80e68ec71d8c4b145e78086179a458c8b10b5d2ace3c98a9b8032019a521cbbd05c62f3a4faca43135e0b9c51d49a38ac6156c47dc29f0a8d1d8e64b86ac84d7032c135475b93b21d6c3b145998da2086436f4001806e00042cc817691df2a6c1738ab29193306c179475f81f21d7a44fc1d703b607645164767913e23ec3b144138aea104a159c2dd01420812046c98900ba2322041c083056602343b388ef00c6252421184210ab6159c0cb820110de064c1348c2105be27d42288d2317ed23be0418767129223bc356497587620ebc1b183a490e3040c2744767811a020c1598567113e276404c894910e202d44ba8069001e31f4134825b0ecd0236041819f113e02344ec894910e205043b3c2190ecd1ab610c86ac9127224c58849499292268a560caff149e090456e49f593ea214c17185bd14ef07844fe49f593fe078457e489f8432227a4eec3ef0a81276610c89d893b7042c13e49d9841e1d924c4c05d031d257e58384a7161107264c4895f03922b041738abc93472b0c0e38a06931327040e489ba929307840e489f4927727744ed89d891cb052449d820484d709ac11546ad842e083c356489f842e1a82041c6ef01060aca2decb1111ca2bf2041c6d10b7a065c48780830e0e05fc4ad4083894e281405381970ab6159c28184d908a20a941558af504c6043c4a480390106080456045bd833e227c2ad856716222bf41718af708a2140c378417b8b7a05ea4bac56f0ada005c31e897511d50c5618a805d05b925d61378c7c92c7325c474495f9622077c4e0495b84261b924a4c4230842128c18f88e8927709bc03c8c7c925b09bc0de490f84361a123adc2130eb502360468909829e02da474c21304361a8a159c8e905662baa046c423084215bc46d80b701360264251408986ee0ec2000c08d00020222481c0391a2d23ee10d869c91d7026410248e991d2077447548ef8402065a475c4a70ddd23a61598aec91cb0b8c57b48e18402128a3c0c28f05021e0246dc13d029202da46ac0c70451233602982dc9193128433f48c3863e128a45dc3150cfd077e1738afc83bb22ec0ef81dd140d22ee4fd81e115d9227e18a8c2a90e3108c210887091272bdc17489c0911f059c05b48718402063c00b81ba90df08040dc486b840e328a42bcbbb19950b1e23982c6866b111419a4809807a2022429ccc51985104e14384128c27333430947e3806e1f8a428c0390599211e1e88cc690830fdc63f461b82c6186a3e5c1d50f95061607681848c5b13ec3164031806214a2403c45119ed20061b48cd28c77057c31d47ff87e2311a15dc2bb18910dce1b9886e8fc310245fe47db854a1f3e15580ff04f91f2e038846f02dd1f1663e81b68f83030407047938082037a3c8c4fb195d0c3e20885ff061d1e3602180668e8f016c16d473f828e04fc09646cf87ee0fc41a4467f88be0b7233ec05702b106160c2825e812f059c04b81588cf719ec11f823d153919ee53b8253171919a63348b9904a629ea334c23f047a2ad2333c4c30455026e206809b02b118b636780f106ce0e8a2f9c6670cd210ea2efc5f70c09177624580910bbe17742d185d70c4231d40584481893210ea0bec2f108da0c2c0be84808a03156c2b1854088e315fc280439587f204b2195c395028a0534238832b1a56209c4bb800301a20c1c0968003130204542058409081a0c0c39f8968865711c41958394869712f41a545e780a2019a2c6c4bf09c111c623885a5110e09242c645c991820cb22d3ccff0e8916961bd89908b1b0cb41bf899088e30b8c1ca44598be616da1ffc35312ed0e561ca840b081a0ffa1cac2490729115e06180e088ab15b42ae84ae872b000c1ca441f89b60aaa1dbc34d07550e56205840d100d0e06118824312050cb600187fe86570b8c49d40e782520372004c0e70eb1000e00180091079022e1b58d1280070cac0048003113a1c8468f88750702228c0458457110d022e23781d500e210f415d8039065a22d444e8d2f112e0d3c62485c10bca17bc2f482630b56167460f88730116121443f83d711a90e061db889c866b14ac268432d85760d6c3008c2318910cae390800310d6234c4ad82e31312115c4a4400980060024390832b11a62392195c30305c62382073c7db07a21f72004c721000a16cc60f81d90886000c68f80e71082002443540e79a3e07bc2b6855d095e1c8400285b3183e0764221830501ce0cac1c040e79a3e07bc00285b3183e))) (q (q (ReplayFast.packedGroup 6 0x25b468f88d103ee01c20d2c073057e02ac0bd8037017605ac04385970b0e02e4001417b881610340238049034905be1748720817726540ed88f2817302ec05c8917123625ea038c0711162106420b817b02dd22c60bb88b10b5e106c303816e916322c40bb4d4f9312028c30b4d4d89de0e726a5c4dd09aa10ea63bc2b1093e15c23dcc3ef0f7104260848c7690972494490835d109535264be8357128d1ffe29087fe8fef251c64987f698ef0414014410b821631da6a3c51d0a3e10ea6a2c403080a10043e84d43880e101420082f50f6d3506203840308021ee2304c0430c1125fe1ad897e9a7f01043044d1b85de04542fc860307c533b61cb894e8c17207c68d88190fbe10b430548f9800a23e2305cced104914b6176860b19dd07960f2852c9a7b133c47142ef880e100c1774d1b903e1ff440c8801104933be201840119dd177e201840509660cba1f0c403080a12cc1a883e10bbe0cba1f0c403080214ac1a883e08c87100c20283550966190c0d14cef8a560f82321c643065d0bb6203840308da0bb25fdcbfb10690bbe03982ee9997045419885df07c5332608a83e28663100c20280bb06613146177860b8be2182a5fdc00511fd2f361fd8bcc97db11b41794adb889e05da0fec3dd0526186a049c09303f929d626984d9090128fe15784f10ae1185e02e8616947313bc281405580aa064a260c4c104a608fc53a4a31946228e41718a3e8c2f119c16e44c1949a090456d44bb898a13042b844b9897612e42b845118a3609f2207c57507b2133c2888617081d2ece27684eb08752dc66058c1305e127e62bc8cc88ecb15fc2a046b993c609044fc447189a611c21d1c4ef07451a864e68b7105d22d322e6c5cd0eca084435046a98d721aa234fc2d91996177623185708b9b086c109869e8697081c0148bb300a2082a106c17104190c361c8834b07110ae60b0857b0bba0ae20fec48f061a17340fe4b69885a13925adcb5b1699015e216805691eb0d745a5483991ba20e447a4a6d969e2da41ab8a6c979b0a842a44b6d87ea15222ebc5630aae12ba2e6c5d70b990cae195872096b3045408c8a629613080458447dd8fae1f741eb875496af2ddc5ac82e3169d28364a48a0c91c311d44704b11889e2c42437c47510dd1f8e22487e2958713ec561498988ce2622593c29f18a10236230808c95730e941d74a41802200640344a2d937628b2506cab914822fec0e68a2493772fb44dd89fb039e28324ddc1e71375043603c827301960432587c013003601a218cc45f06322332584c0511a3528be2b18567074a051c1e245e98bee17a21acc359145d28465088cef14b528461aa836114a118d65ab863516d9178650885e0957f026405b4abb8dbe084c36948e188c22382520cab9039e2fea4ddc1d503d22aea4d4c9bb135128465088abf03aa28024ddc1d503ce26ea2f0cb271482073458444ab979a17842554b01960229541ac8b0e9a77110c5f54b11888e11045884bc7888611242278bc69a3711840c74cef86ae2c0a5adcb7506c229aa5abcb6d06b20d845a54af195e229341ac8af8938f2d5c4e682e716e126ae4d589d1138e0b8c4e249ab96b60b9c1748b46935326ac0e789a8938326bc67789c09423073c5084b2384020722590c1e7186d2c662648d1a8397072c58c4aa392921a120e5cbed1642072c56a41d183a22fb45904a2d945a2c8c0e68aec952b2a8c1aa8a949a732d5c5b882e3169912ae2bd84aa8c6b18d45344d3782ca31ee2be8c7a8c7706a40f7415d82ca057436445d587620cf41d742898c76175414447a184361e8269ac3eb0a8134ce14d81f29a6330740cf4d2b80ce06620f5c17303d5349631488f68f4f331c348c6910d251e7e10a879e8d73086c35c47a184221e9a35cc2110f411aa635c82130d51348e10986969a37033c1a44d1780ae0e9235ec6b104261af2348c2110dfd1a1e348821b04261a1a348c69104221bf2684c12f06f204aa1e4c5630ace0f224f7ca53006e27ba663c323198d33fe0d6807e90e3041c43844a383de11d42518461032d33ee52c824115c533de25f8228972708fc53e495f92be2aac11e8b92972b0cf41d049d7974a2e7417489d697272e4c2538b9499a711d40df4ccb88be0b62484c13f1211331e6638722965310845944cc784261bfa39ec281051a0a3c39e4cc383de07cc14d81be995f05cc0f74ca383e209e40df4b298846128a4adc28d051e1cd22b6c56f0ac615b42ad895a93870b1c184405780ae0b720e4c4750375070e0e481c303b62ca459282e71385325e05b80990eb5230e03c81588c6f18dc461495b88ca064a10bc68512b6085c2cc4c7f81a61b2263ec3871847031406c42178646256c342821718451abe10782170d5d31e6314825c98eb0fa42c841b988ea06e2050c017014231f2615c04f01e527c60ed81d913e1256e24b868504321c8a342c95b064630ac342495b92b61bba18ac45f0629319e16984150bfe31e262dc42d0866128a394c3fb0a011b9614682810e5103b612e825b01da063a342c6e50d09046e1ef811a92b730ac4ad4c4985ba23da623c17102ea096a3b6c2130ed9120624e848095572ab42538aaa98571b4404186f10936127c2ad85670cb61b9c0bf8c2b04b531060bf81408cb7196c32e843a985712fc2814adf84822b7a614c17302e2) (ReplayFast.packedGroup 6 0x22c64fb8a15047e289a00dc173003632bc4cc44ad8af212b2438ca7314c208fc523486b84fe34da33ec3f10202190202dc05b0cf9196e32d812c90af059c1fb87cb8aee04b20ddc07d08f606ea320c167025916b60b1864089e70e743c884f30451071e0e385ad0f9520ae411861715851dfe2b3855b0a05177602280c506e2037a22fc45f0bb9005600a88f28d7300545c64675802a32aa338c0151a9519be00a8d46857b005415e4109802a042215fc015057d0d2e00a834a8aef00542bb466d802a2eca335c01514e9199600a88708cc700546464481802a1202330c01510d5044600a81108cbf005442b40fb802a03ea32ec0151775196e00a8c948cb300545ed461d802a187228ac0150a29195e00a8c3e826700540994655802a2ffa077c01501dd13a600a84e880530054014443b802a10ea262c4c50efd17ce35c8a088a2308040f78aa289d707640ed8a34898b07640ed8a44891f20ac56244718966180446283348573086c15c4439845a22c221ac5191a6907ae19d81ea885f00fc56d4427874e248a1a1c4c50685059622588be8173059405c420f89d611c20f5c42d1891006e00d8171002634aa0e5c1eb0146083c0b981ca83d71b1c0f586748147197c0b8817311d6028a1eaca5904662b8a051c65f01460c940b881730c610c8628882a2841b0f7463240a38146128410642c989fa13fc2b842c589da11a2161c14902590ade4d88b44856b0f541ef83db0fb101c60388b3e804f03c427d89750f21008e00a84d509ba215a00ec1671a11005615b82c3056a00740118435002a0b14033866b02ca31ec13f81f1004e0a3414781bf0cae2f7c33842c5856a2f1a161c439084e10d4217865b0cd60ad40b2828b18f50ade15a801d05860054162806913550ad615a82b70caa086c33642b7856e2ef433742b78cc20ad41088654856b196415a865d04320c8c33642b5856e0ad421c8427086a10bc16282c9004e1984331821311ee19b42f983210cca123c33540278cde10e4013866302fe2ff412d49a99352270255fc4f104bd22661fa83088aeb059c55f451381322262148c1650aea144c148448f891e319a549ca9315e5096e278825a97432e841718ba495272bec1718b06866f1014201833690cf2a4c1248af2889f113c4334c17982e0f025fec22b034e327a5ecc38d0a7e0e225dfc38306112a865508bbf155e0d5c5ec4bdf82ce009c0118435002a322c5ef81bb07f2037c4ea4bdf853e03fc30a4bd7898219ec171866897970eac48e83a4978f0b0c16289aa977b160c6354bb981a6133c08d4baf97962ee41718bde8a97028c2a54b95933a18a406580e2971b108421682bc96b3353c5fa4b11863a185a576caf904922a5a560caed04a62eba556c3f5071d2a66654867f041529e652b824d16252896512806b063e185a512ca2500a632a433f820b013201aa512c98500d527e667a830893ab0a6c6344999941a19d24cac10719fd262e0af83d1153126161918aba930315fc281850909b60eaa4bdc31f1199232e23c8271037d19e61538b888983130446546778cf2084c33b496d955e294c11f8a7892cb09545fe495781a61b2a4a2c557099525062bf85088e67108c682469b8d360844399493f87de038a497c68304361b7a491c4ef1729245e2b3855b0a1124465e38b1115ee10f457a48f389a6136421d4639857600e464d45ff87ea0e422f1c4ef0741078e24b87a683a718a461041d18132082a048c0910c7217fc4fc41c584fe074c0e281d083af09fc0f181d703b9078e2f18ad503c62892476c685095d237627d8ac091a32ce411e8a729197113457c45c78b8e242a2e1c3110e8d16b62e185ad0439230e1888616913305fc10548239a4a3082237c4230866139a128c00f18e508e641188ed130a22640f38037047208b415682b10fc616bc2db86070b3611bc4658cf519d2259211cc9851046226422482ad0472248c08782a704a20a8c0e08525090a18bc42ec5b90fc511be0fb87ca84a30ab4158846f08da232c67a896484730944461885d047220fc488425191862174128898a9187226415682af196208dc48848bf86b62142458c32b0971228e2058c8491070ce463a487d892e0cfe2c084ae820b041419f83c290c7030406f482b84822b5a40ac9d516fe0ba45aa47f5884210b4273448d836e01d446143b9842a12342bc8d1913f10d0e1dc83428eef2c6447b476b983605622c3cc99010911362608b8b047a2a5a20cc4470882112c5f5420d82e6083220bc79113122b0a074c2af01d22e34170c4f104b90afe2bb812a857b2f6c257417b857a07bc0bd42bd9106237440a82b1055a33d4497894508da05ec0e081a5094e25020d2c44910fa1f8a0bdc17b11ba084c1578945102a07842b7855f095e1dda0bdc2b111ba251440a81e1055e1daa0b5c01f001e036208bc0c10f2502ee5568bbd06ae2f5a05cc1610d1d01c65ac89e5022e285a005c8a302f624fc005830312d9002e03887f502f624fc005844d1332324c4c0400b905601cc03887f5006e02ec0b581770006002c1298998801716dc6938957057a000c05c800b00960caa0bdc82b006e02ec22781770b6e172c166834d02f62664689897b06ae000a0bdc36106aa26044318d2f12f501c641588f300e2255c173872080e305ec01b80bb0816103417088bf034a)) (q (ReplayFast.packedGroup 6 0x8660cb8219092e05fc3fd489393fe0b8c502488d876228e41d5488784e20a9219dc3af17ed03ce26580c9067603ca440c465071d126e0fa80a3042e126c43fc0150efd21ee1d5857f147121d61ab8361147921b60648c4e90c727ac4f9835513d9217e29e816e90b7117c16e44f589f213d421d484d82120f1a1b1c2ab0a0218fc1b182d117ad11de23b816e8433065c0bf82188387191c30b81c289d7214c03682e909d629dc449483d93e2278c0f08a58906f28c40ec8a92906726fc58382e915e5209e00f80f2904309bc0ac481b99421c1a285c2db119a0e6c2858158822313a4088807e8abf157c2b784ae901b072c332827a8bab175455c48058efe131a3fdc219098e1c1a3f6c581095e020c10b865909a61dfa10cc2190e0919560bc822d02b2195402a47e78afe150a3eac5610aae140a3e7c0530c2e2a623e0c0f302b1077644f81dc8f7b0e6c16d478f86fe138a390c24d15dd1a2e0618028891f1c84247412d8d16034c34040ff82ce03fc096478b8492093456b477d95ae1df45c0477594062c34568476b80f605621e2c10907891d66124824d16151d2e5ba8acf047e2cca3a4c1ef04de07ca390c25311a110260e08a0d0812282a38ecaaf0496294a38cc03718151c46523824b14e51bae0f3846d03491b6e23688c88bdb33d4204c5911a39073e2048228839b17b40e78a3b039a2c920e7c1cf03ce283a34fc477060119be33783c68ccf2b3c535823d16650bf608482fd00fd196e4b68253047a2e5a31ec245148d184e1218231165517b64ff8afd03aa2af22edc107020600a22e4c7cf04ed16960d881070bb62fd22b8c2690c5102360468b5913110a5602082948ad315a42b88aa706b62a422b8c34f06a22a5a2b4ca951561159607780d70e7d157603c81588a8b0804669405b82b215dc14a40038006016a22fc00308bd149e001865a8593000c164451580062592282c0030ed5130e0018862891b000c24644bb800631da08bc003022d03a600180e88973000c3334465800612ea22ac003097110fe001869e80ab000c02a440d800628fa205c0030f81025e00180968813000c26143ff800632ea1c5c0031979032600180c88703000c31e4345800617b2196c00308c90cae001861285a7000c28a42958006303a060c003018105be001857082b3000c0ac41578006016c16e4153985e309a0a2c03719c103de07b898a81c306f4219822a81170034652400b86f21e4a001c003001605140b7808b116a091c44081290c7e05142b2408b828a05bc0a980c30116092c121854512521594001800b02520de43c980e10ff60114172894c82a70ffc206891e828b0cac045c1530ad205e412f81450116055c2b4815302f2097c0a2889d011710fc001800b02de14fc045840906ee0ff4196810f049208cc402889710fe00d425f84e7044e11444578269110e21d41ab874a82df05bc45a824d107905be1248454828b15a40a9817904be15740a285030006002c696856902a605e412f81450aba14142b4815302f2097c38341458006002c3128527070221fc1178880800715a40a98145065605e412f8003052a05bc196837f05a505be1248003868a05bc3f38887071622d4402824d00050e2e649889c868b1c840b787e71a4e0b8c446416f82de0cb41c5840b075e05bc19683450acb2274125898e868b0a540a9856906560dfc0bc825f06890e2e14a855d0ad2341c281416f852a15742b480d10aca05bc1c587ed0a050e2e068856502de246c20583af0466244a0b7c295071605bc49b837b12ed159602f80d10e420a542ae8569064e0e2c2b283b50b4a172428482e906f6092444345c98e42102c1d788d305ce254a2d2c29502de24cc1bd89228acb0cac0bc8409033a1b6a1c5c2950796157420585690a060ebc1c54455849621b221fc43f0492090c426443f907a0914440440d849621fa1ffc235046222d21f3c1f303de06bc1534345913a0b4e31282311225055e124885e829b010406c4145868a051443d83e71019051622a8721079605140a6815700060454068812d07ce0f2c2b2855d0a8222bc253852b0eb1055e1e5856502ae15742058145081a0c942a08833016e129c2958d270faa1ef4169881a87cf094c00143458e4210fc2068901116a115441b8003022a07641a280008653110401e82cc852b264414a855d0ad2142214ac3e70652102414a43e78dd60f9c22883ff06a617221f3c3e707ff1bac689832907fe24dc1ae80dd10b50ffe3758d1308a20ffc460885a87ff1bac68985a507fd1bae2ae85650796150419487110dd61d22388c409056a1c441e683d30ead1c4620482b50ea60f643a746eb865210243758cfd0e891bae20483dd07ae1f0a194c3291322209c66d889c86530ca41e5898286531bac3c580d11a1a1c4415083290e391c4668680d10e221c641e986eb12d21c7600188208e331bac204871a8dd71c441e6878b0e320a8420486ea8e331c441e683d908121c72388c71908121c4238cc78f0e320f2c0a2814d025a1e2c150829f0eea0f2c2b281530aba15a412e88730a811e3e1e787128f170f2c0a2814d025d0ca620584090f161e3c194878692d3102c20487d30fb20ca43e6492392d20ed44bb443f887e110c45a48f387ea136c63148c599f6094c5c944f3832e01aa1cfc4f301d60e7a45fc51913b9) (q (ReplayFast.packedGroup 6 0x193c20782550c521a743fd838e881f188c05a825d028e210433c40e1912e103c070489784ba051c42082ab17110fb608083ec8827104c35f47fb87ee1fea2b2c22917ad0fb61f68640874735341d1836b0ac9104e36b84130dc5062e0c582c4904307bc44b81f2879332fc1e48069808201a468a88209193324c38843c98792010c68a8cc11043013c33ec6e1157e1b521e4c06b0cfa1c4452083c90756023467b882100d61c4433e83c90dc20eac27e84ff063e02cc02988bb07361f3c466842b119207bc50686d0910314d428c869f061120e629b84e684e729941a78a68811b0abc0788ac318421a744ce87bd04e6023447b47258f7a23da0c6c18d11d519f6370806b07920e9c388837706ce136c27f84fd063e0c2468184090cfa0b1c34f883902dd19f633e8591054e07cc03887249043220441082e314ce08cc597491f980618a21e4c06b063e247c0598d3914820f2248fc5070dc10f261e48cf70ccd13d667b84bf0197032c06384f5044d246e506826903ad244e2bf8502920307bc0f9829d19e923b6124823315892396338801507f911de2738c5b08a911ce239847691bb045465948af838222ba469c51b09cd227644e803d00722792388c78b0e2123460b389d483230144584840d0321225e0d382a6829b03140a648718f8208aa2b7c7c11339123e24788708a9f00fc46845338a9e14ca0d9c2af0365152e6278aa084df06ac44b40a1816602d434e815504de028447244178c8e282c2a54209807e08221e4c0530f9e105c16d41c580fa07121ddc56f060a0ff41dd83c88a1300e428448d1806e00ec4f548c9837e0ab40b782750d390eee1cc83bb0d3922d602988ba915f06ec50648a388f60c2233bc5c70ced082e32e820a913b286401a8a64841300e44fb418d999a01440c680990411188e68a8622912f062c21d4889864601aa440ca6f15a608f459a477d93de00d450046e5827e04aa262c4c50ef9008e2e38022857f072c15f463380da18ca33ac28b0dc916661458598840f081c33a485f80da23b232fc06d19bd18762e3865e8b4b171c30e421d80da087204ec09d0b49109e036842e81d703ac21345c79852006a196c179065916fe14b8bb88a2b01b42df440f855e14520eac1d50b8d06960f381a4850f0a1c207468580da1a1241bcac916a6079c50c482780da291c53881e713c920865328ac9047a2cb22e0cb73169a2c742e08a1e8ff707cc3a482a68f8b0d4c44e8bb68f8307bc13481f28f7b132456e862883d70ebc0f583b08ea70a743148bd88ea306b413e472b819605620fbcc0b190e309a0e3c1f7038d1b3e07783a08d73019427480ef01920e92357cbc5112e2ed42b443898712032418643458d8e16042af86190d7220141a280148d3b02d405981588c931fec0b746318b061ae2247c0d1091d17261d783b106d223da138cbf104e11666147828d0e5514e64448c2486430c84155452185fe10ea196c22d065903fe07f82a48787072c0978131008215da13dc109078509de5438b85047a2b9a0e7c01f00f60aa2081c27b0206073c13b42a987021f020e1c1c30551142601e89e289ef13dc23444f5855a05621e6c3cd0ea5126e2818c930a11009e01383ae88fb01ec08483008007000c3de8158838b0714516438d944628641718a1a86c726f456582e515910d2e5698acb05c62b22138cac7168a094c53141d780da075c5638a1703ce2d0a137c0791259085e22a8880841f1154232838c832b08040ca400980120f741e7875083c315840f0415590421232036c217041e055403681c112920984263806d042e1aba130cc1d039108665218be2842f0c8c107c06d0b31078623e84f483bf14844ed41dd82060564063827c82ab01b40aa81c1033e1a720edc017104d06266108c9c82ab0c8c0c441438286055405b41d992ae1c520e9c1d31829070e33e8522831301b40cf89d8810714e442f406d843201b40e180830c9201aa041c219038601b40fa80a303ba07043b38b1f11d6156c2b18083065619741a5818883870764036821903821d9c0e188ea83b301b431881c380da070a0d9c4f502dd062615282230b9102862158c5880db086403681d900d501b60508497036606240ee81c1063a01b430b82dd05b6082c21588dd013a30320d9c219014231ac2c1876880db214c0d9806c83b30c8c05041b383b20b9c4fa81db13fd028613781c104321d9c04c81dd03660a7c1fd8a0b111e0c246608051014106ce0e081dd03660a8a0ecc1d903c2214c0ef806c8367070410c876704de07d405181dd04d206cc138849b063e1b3c2b38083042e080424f865d04c2237400a820f12121d1c1b184ca8d9f13ac19dcc21067513ae2bf840c893708640ee826f04e207043b380990696082c24d821903820d2c15884eb0ed20c1c2bf8bf70592150224dc32b0afe1da21a5c49f093509be0e082190ece02640ee826f14160aa44478a25197e29040de87c50a8a0d2c21584330086316441b830907ee1b3c44fc8f7075520f60228c0884df077413781b104d2070410c8767013207d405182b1113e059c44781590702289403480fb1982214c0208837107a0eac0788705049208cc2538ae2913f07740e082aa83230cb40c84893912627f21cfcc33073d22761ae8568912f15a41b08bc48ff7228c27b843a8cb725b432d8adf1615) (ReplayFast.packedGroup 6 0xdf41688421123a0eac020897b017d0b0620c882e82ab00e4160414b828e052c0aa45ff98fa17fa3b5c109069109d60b8808d0ed609d41d1476b82e2023412a876b0051176e2ed8a1283b7076c03a498992c60c224c1c36918a51bae022837d1921109e3758b3882a711240368153084d25de0208c048dd72e64572897717160c0c5cd8a29171e129c375497795ca109c66a8b9a92db13c448945818b021d9a099c16f0592323c099496992da25a24bac65d19a525b662f8bcc92d30a84496496589a60af247dc51b11f5257e28482cc8bd317a41664587832e01a223ac58710a106de0de81b7085611d415882d28a831f542a0495784be23da499c03719c624ca4a9c0cb091d253633180689293010455949459866164465b494181ba29aa21bc369199d0c0621b80210601127e24f86e08a13153c28441ad83de07cc0d682a6926f0aac1384933806e05da496c3fb0261029602680a489ef0e5c27b448d921202dc04c848c92530fec2a449238ab22512482c37906fa0c2210ec4a7043921b61cc886c8c6718cc532476380da0c8c3b1469f8d3e226245fc39713551db6036876c8d3f22fc34f85409203112459087e291eb14fc45548eb8a0e250427348d388be0b7a462cb4f1782129c5e148ab92020c223c4c07317d91dde3bb8c208edb1db43c44897918a2e6c58a823d156d22265e882e717cd15a62a085690a9121fe2108b688f0f34dc3c347258e4a308243ac56b074918ce53782e91365073631989a905ce073228fc591141606f428f83c090c70c8c64b484185560a8c1fa851b0ec9199e4af8666867b007c19e86ce873f1e441cf483782fe32a2120c9e5144e090450a47b78802101420387b68977005433684ba8f030cb40c940bf81be333c05f468b80da20da32ac28b0f0118c62188630840711d410145a782ea1a2a079c14f01e5142e029850a8223019408843d382e21952195c5a706560f4a20ac24716e9056e390815b1711057e0af84148e57051c0a7872a8b5315dc09740d581ae035401440bf817e0e92101c2030b5108ee11d8ac48e4320e4420872114952106123824514b515ae2ac856a90730924121824b151d03f607e807e8ff706043fd4661830219823d0c66103251af65d08b9c8c9f2d7c1718b7e8c93048c08e83808833004454d412b8c9210646214117822e04aa11cc64f1431015e02b8cf0841f08e410742b38f421af202bc64700ae185c21082b28ff7080433047c594da0d4c47a4727993a305467845a585021c9a02bc6470c2e169402b82048f7b05e4116475b824a047c0ac4747801e3362395c07f01dd192620c8c4487a71d5c1e9874e8ad715842b3856b0c91032e06582288dcb2ba4525811513f51b5e3a280810d6d0d66431887506b228da2aec0ab16e103de2be80f680eb01d42ae467780da1bc2291c19d0cee160c191801b0c62186425785230a06124433886d515860eaa369c3ab10b60e92357c5370591124e191801b0922124c43f42d785ae0eaa341cd370dd919e61748a8a842f0e9c10b8cac8cef06743b48ac3075e148a327ca2305d226b2311c039115515a628d82a28acb34dc3b0415f82c6057c34045238c3233cc370443b89ae137c21d449f84b61b5221cc4390d0511e60d7843a88730844369425f8c2e097a1e4c385177d0b665f883c91689097e56182d90e8e118c12f441397c624144ef440f937e0b9c57d43ed93a626f40f389ac85231b8448b8c4b0da21b7414886e309d61b52148c06d05210f3611a8ac48793092c56343a3811a08aa195c2b507b20f320c5c4f103150c365c88aa9047a2c120c5c65d03150a1e5088af084eb2654014418b83160b4a12cc1470dc90486093812102b1082e157808d04b107862b381e0831b108463641018456316c25c40e194c62d141208b2a811b031c395406980d202340708c9300d622241e480431a2a1b843bf840e81c3023403588890792010c68a86e1122e103a050c6af0ad20d7c3e2408d8792222455d80a101c20ec4035820b0756290404684ff197e2c3c1e4818d04ea069c0d5810103a2127c43f86d90dba1b8c14386d6820304040f94275831a0ac427f868508aa07441648c5908f2108446981bc84171fec05080e10762290403583c9144a082c3bf81d118b210b42b2420b8562028407083ab00d60f2451280f111ee1a743de8bd6820305e462c8461087231641958421107103861e48a250cf102861e48889157602840708a410dc2136c26a84dd11120f240358677016a02cc158818d0416197462c842b061a0e9c16482a904ea148c1f68100861b22241e486e100d619dc05084dd09aa197415880e1148232fc26d80b5016628940c8864f03e60a9c1f683a305520484186419180da1b42080c4130db9028652080e111120f2451280a10eb62f5c3e08224814303843708a410a0e0e9c615877f0faa01ac05a80b3056206340e882a9032231642bf842d045202843278b89054e04840808cac814302845c440e18dc203840358889079202cc3118aba8ff7222455d83c88cf323a41248a928c470f2426a84dd111219dc036820b0cba2fd413786d081c322241e4806b0dc21dfc070840f83a22aea070c06b11120f241578a2501c21d6c62a8bd7085a095434e826b03e50386370877f09e201ac05980b501d232fc28383a71302188c1578bf501c2))))) (q (q (q (ReplayFast.packedGroup 6 0x20d642a85f583ce238a2bbc407008a2304212842913060e642bb889111c601b443c4577880e00dc0f388e312de012c45e857705ce1fba2bbc97700a234442bb8614876f01cc203840318a217d20b2c165128e0c0c4b8899b115a23e42d785f105dd05964c3806108961fcc4ac816512fa0e5c3fc8971076e15723fcc39706221eda0b2c06108960d542ae85df12e2163c18285eb02ca264a3f9c2e313351fa6182893c8063079c01847938f261fca2fdc06d101517d620184011991173e20184010fde346c3f9455d85de17d442844f386b60d84430406180c22692156c06d0ab9087617685fb055901864598061043a252c17489a0843b1fa441a4061880e20d40f3803709e6029c5b8897300c20c0c4a540618ff213cc4d088ff094e01a40538835006e079c22481770b66173c10e81f5016602d4032887700c2257446b898d063e142a279c7f9134220d4279894b0fd30c1c1818997029625ca279c835006e079c20387e9132e0c1427989728fd320d45fd85b70b960aec3f482e31a7e2572025c45b080e1014025817708b20b5243bc2e3134121d636a82e10dc1096612c82e08eef0fdc1f887770755081636c86f70e0605fc102411782ce198c08b486d851a0a2c36045c7923a141a102c09903a2171c102486580da1c4242dcaab14d51f762248c3702ed179e5678b73143e2dbc0a58b608bb7179c0cb4265936e176c4d740f981f2099407a87428287050c3ee409b8286026a0edc14303b5073e0a181ce84eb050c13a46498286192203ac14300e904ce0a18132908f050c469448d82861232421c14310d9045e0a181168eb7050c3ad46af82861aba10bc143042d0abe0a182ae8747050c1d1408d82860232090c143024104060a1810088e7050c239438982860e2235cc1430d710aa60a182a88007050c00140838286020a3e3c14310b5142e0a1850a80b7050c02d429582860a520abc14302ad117e0a1845e8a4f050c29342c982860b22282c1430a09130e0a184c28973050c25c44558286115221fc143087d01560a180548817050c20540978286025a1ffc14307fd03260a180c88703050c1c042d382860b4a32bc1430cad03060a180c082df050c0b7415982860562195c21b1a6d0ad61958847056a1f1c1ee87c28fd30d743f444658286316c232483f8462092453d480f86f6155233cc24b00590a1614281528c1f053c68b446b8c1e11aa330c00f003e19822e3c3230942082e4708196832b02642e38c9f02fe082c0d481d109d20652330c661040d184e1d3877688ef050c23b407183ae01c443a44e1897e138427bc659098d054e525815314fe2a34181830713d22a0c0a58a8882a7292c5318a8b02a619e44da8a8d00da129c171842f150216cc23385b1183e0ab454141538cf226d45468a6300da2a2c25382e31502292c0a98a8306322a1c18885b1060a340c27b86128fd30d6c016422f848608bc1228a488abf296452384a714ad0ac61d38d4c84c3034c35f422d83820984506417b918210944004143845a05e40cb82b102f6050c2af85cc828701a40a1417b907e21dc40788d902f6317c11f88fc82f708b40bc8587108621940bd82e90fd1210e11681790b0e08b40bc82b1033a148c0a185cc8b270ecc2c9483f9086229441f88fd04a621da452c8d9047a21da06dc04106f2036a432c865101e246411888a490cb22944328975133e20fc11e891892eb2294129886481b7106406d4785897a20023a8c0a7010d1b4e1cb8d0e8c272a24542834f089d176e08a89e08a130c2418e8d1c87f300d40fb40938f0a024c3b943f385b22b1c309824910e6298a17ec3f907e62c62010c02105f90f5e0e585da829711241eb41498292052a1ddc17312e90ab62238c2683bb0ab40ee433d80220cf21c8c2cb0a11041e0838750855f24743694217842e0e420a8c8b5077503ce0a880f283170abc0c54103855a040a17ec01705f916a60e585a884df05cc1374015802a1d924dfc4db0ec926e612f87909367198c46d428998ba0a224d4c1f30b312666022837118dd2646580899114b60d4c581499186a20d7c528498f8d0a34e24c5c617135515ae2b5866d075d24ee0b9859119ea09ea480c73d0d791b6e0ce86e08a97185c2c3453981321872279c58b05e10c2e1a6854a807f13cc0ce402d955e00fc01641a583ce113a01fc9f314b6165454b8ab7088e00fc55883d7153e00fc55b8a5b03ce2ad42ca8a97089e0b8c0508a9d072e0c44681403f8a722adc52d81e70b2a2a5c01f8ab5088e06942c582f106160c9405386db03ed16c618888cc8b2b27cc2ca85b08db7129c539459594b62adc3f185af0be2079c55a844313150f5e03987e30db611b40f3893307ae24022c5c5fd0b7214a229cc305153d01862238538805b26e453989f3015600b40368ab714b61f8c2db85950b36021c0038060834b162c54e893b156e296c252898f034a27ca4c7cab708da16c61818a9e8b1727cc52d8ab514e600142d8858b16222ad452d8443094a297422e846a927724ec54b472783ea1c9a4c5c46d00e624cc48082f3060e0f5c558497b8462109a005c419001521d609886c08fbb12f443640ef81de21d2004c0090fb91e7e3cf87c88f7b2d341a78b668d3b33e40df46158c2a1a723bac06d0eea28840f38b788c2b1ef42c342c1860e253430a40bf8582) (ReplayFast.packedGroup 6 0xf2401940ab8806100438d404b880e100405e87a90156012c61040bd815600cc201840106220bd41b988f70f5502ae6a18d44809700cc18288730c4a100c2028401009616446a0831111ee1f42025c03306e60bd401ec40708021c3a018c2e3000f00bc003803318be0c1c181803d006222dc403834d017a02ac0258868817b100c200896b10aa332c4b040ab85de11b42fc85f10b1e189c32f8845076e0cc44bc40318066317c018804790aa21a405e883a80630c1c02385cf009600c445083b71121012e4c983b712e100c62018401017a00c44b585b7022a18441f14047806611441a68c070022011c4b588a1017a264a023c34d00660d4c02380ab097a313c062839700960b9c3fb80bd0fdd03164b380bd130d02ae4b080bd12f9012e4ac80bd129d011e01987e51136225417384bd189e0e5c445403d92de266c05e88a6800f250c4a38007069a031449e802f0066100c200803d0c060f8c08a884f06fe24e201ec03d005d001e4a3802f000e00f62da8124800f034449889471272031401788df094e001c3f582e7015624ac18888c30ff222e4023845d038e145446381f50bd9001e3018947018a24f4017803d1256221422d88df00da101c2028037000a16bc2db85890b360b54003875108b610f42038405006e079c294804b0b5e16dc45c85890b36344416a88dd109d03460628650807b031449e802f0066251c01e892102ca16c406885370a76117a0b2c0c50611034601987f50b6103164a3802f060a221449880bd880e0bc442e85fc80c30bbc6098ce8807b100c20081190a5e0f92017c033005e1ff401e8c5f102d012625b80bd066d00f641682e3104a00f43ef880b00da20c4019802f0ffa0dfc41684a7043a20741828829080e2064305805306220d3c65a83230f6900f6174882c805f20c40248817007a00bc1a68033034617942d58331103e0d9c4124049805e0d34019836f103e0cc430285d1060620741768830805f20b4017881900920b8c40b4049806622dc17387de805f01243ef802f05d2205c181881d100620c417685fb0b1501264128049105200cc2028401116e205c1ae83290bca16ac198881f072e1efa024c049060e205a024c04906ae207c412882d00660ba417187df103222d41cb834305920ea2024c307102e00f4182881d01b620c2019c04900660184183882880c3012406287fd106200cc030835f0a5a0c0c40e40c58092031440f88310066018418383e1105103160248803009200cc1b8804510620184201840106060c1c40e882905da14ac2fc8603047e0f94408810f08ad00ce06280d1006605940f28049106220b403083e105c6182a0f2c049105100ce0628049102e0124030803306b620a2019c03303c9034606880c500c20594279803d03cb01842258049106220a42f48cee82cb012440b40db98ae0bb2062c04900c20c144188817103a11b417685f10bca189c60c87fd009220944018049106201840f28963102501260308165088a031402480390c860b342ae85eb0c0633bc06d8961060a25e206dc0c5009201840b284450aba100c202840101b60ab4182885506da259c3e187bf07e20e5c4bb85f4855b00e422282cd0bd6180c67785e50c0e2284127823f124a2454314857104c6242c46740db80c2059406280490072111416682530bd6180c67780db060a228206dc44504a61574448404980c2036c1568303009203441c0404981b60ab4183830312d60ce442a83710092259a1c0c89104a6215219cc2ad01b603140b28061067225842ef86050bee33bc183896a86730c0c15642e5880e10043db83390f650ab606d8931018a05940308885055a24d41f087e8855b0c1449e8cef0c0618ac1278601047e24844638571120d036e062806102ca101c17885fd0b72036c092c7e31109036e183840705e217e43018cef0b1e177c4bc88a1080e0bc42fe859d006e079c1298ce910c2043c4cc40c582ca0184203841b018a036c4bf893d06062284092896a81b703140b2806101b60c1c156830512610ab62038885024b11140f38d3c81b7101c06d830512ce0bc42fe85b9085e226a06dc1e7113503160308165088a116426780c501b6101c182893111c601b446f40db899e0314156834d00c2059422284070072190c1b083810736036c182812510ed036e156895110b2036c1fd840708061004182831f07de258435d874f0102238a06dc2ad080610043ec82e507e20c7c06d87f087370e5c18b839b10b21d6c06e43818806101420087d307de1f42092c4cf018a0ab41a683ab072e0e642bb89770082049408f809b0702019a2bbc165060a018422284070aee01b447185f58fde0b944a74577880e239c2fa8878855b101c20184010f721eea062c45908360d340308165127a13cc01c864312f203143c98039080e0b944aa88f10ff20ab44b544cf899e018222cc061099e059403084450836101c1838303114217d44b5441b869a01840b28445080e14ac1ad835106be106c0248935060622542fa896088370d6c2958445080e24e4181889b0bea259a024c16500c214ac1e58445080e012420d845910760c0c41a4459880e0c0c46084251002222c2fa894e883724ac3fc8308809314ac2228577109e2214295803703ce335c3f587e308b2101c202804905aa106c3ee45778606101c2bb88779076)) (q (ReplayFast.packedGroup 6 0xa7434286a081a3020425f879109f6027c0ba84df0902097a056c3af137e0eaa040c5370a76036c056853b0a7e020419180db0a6e12fc0ba80d10902197406f89bf0756097c4118ac30c260cb461d8c0281bf0ebc1d8825f0c5902b620680ac81b733741348a0d01b6136c66e829d0ef1036e25f8229003230cc46a853b0a6e020418f82ae81030204068c4df09b20ec2040c0c50a7e0c2429d8537097e05d4068808101b6037c20640db82ea12fc29b853b0a7e031418480d10102036c06fc6590649036e05680d1818a14fc18484bf0a6e08a44a2801f058e0b2438340c5897e031411380d1013e095c29d8537081a1b6c25f80c5044e034404f82570b0d034606884bf08a214ec0ba82bc818b03140088451180e0314110829d04d2136c506877881a312fc228817501b5031606884bf08a205d406280db89020c92062c4bf045209a422881750189034625f822904d211440ba8659018b027c18181e0817b271422789bc81470cb40c7408189020bdc0d9404f8646006c32c404b83ea028c32e4033809e32e4148804f009600cc00d8081017a0c94370866b0d5d02f619f84930dc102060278cb90066006c04087ed0ecd020602786e10afe02041fd88fa8103012c2bf8c3909b632e41f9877b07f6090c5684057832e067c0288780809f020402b804f0096136c5fb81d70e0e02b61d784fb013d001e00380ac8157001c09d409f8a7614dc0b740818096015c26d8cb90de1015e027833f1972027c378805707f6012c0408537026102061fd857f11f6013c0b7840d09da13bc0cb819f00a2064c65c803319d6020204fc0331a62283404f804f1972012c0de8517191e0b245fb409f92362c9a02bc0331a020342027c04b0066006c027849d093210ec02b874707f6027c3f08c5f1385027e0258033003612f424084a1197202ac59381b908a2027c64089c281570bf44d1862880af00cc65c8057017a067c0558c1d164502f602780570932128465c819901562ec449640ab809612fc0198c8b083208aa02bc04b0066006c027866b094232e459381b9141a1bc2027ccb90ac6156c02580330036065c0cf832d00a20fec4d1886f141a1e3437884d3068a136432e8c3b0611012e5e683fb009602ac0198501067e1a94388404b80ae1524091811d0066012c0cf801b009e1064293404f813e013c03a40578066015c19240ab87f602ac2eb8c30815732e41fd804b006624a414f83250c8e105c50583090c12067a040c417064901862bf854080af1ca419f404f809e32d2025c929009604a463189130dc1012e4328cb90066012c3b3858110bd012e2478cb9125209fc14f821f0c521f8402b85d90ba6012a02bc6530ec1012e3af875c808f18a431a403d8f8a09cc536403387f6011c14f827f007a25a40b38033091a28340cf88630ac900ce03486c7016601a40318065007a25a40238167129a1f2c02d80330bba0ffc631882f063e01a403185870c2e0e74282877104aa1d8c3a5404782ce072c1fd8046807b0fec0b3803d0396011e5f7812f129a223a01ec03d05420a7c1848a0b0d0a2c7c3b1403d82ce00f44478bef05420a7c246827f141a1a0a01ec03d02ce01a403183c301660ffc150806501be011c378804991e6136c489404780d2018c0b383c3053e0a841848a0b141900f61fd864111b601a4363894c8067317c1ca88b68063160c26c832300362592017c18900ad001e0558007005e00cc2668551080e04dc09a81390a9a100402483cb060a0fa41f78031021600f402387b30f9a03143d8831f063a044c35b87c90a621934322864b0b46174c31082670342191c37b879f18020ba4058404780920c14025802f008e034c01ec03100920fbc1f48305007a00bc0038039080e1014200874d0e821d143ab80bd063a1d5423f816500c20d5c4b0403180920fbc1f48305007a101c2028401064e02043a687410e8a1d5c05e831d0eaa00c40924081806601241f783e9060a0f2c01e802f000e00e426685530aa21534200808105ca1f3418f831d0dae1f2422780c5022614c432586211122036c2ae844109510316025802f000e00e442a80db10d102060248305009600bc06980468093031419184a5007a012c003802f080e100c2028401063a1d0435a8081038e079402482bb0c46179420e85ab065e216408a8978809307942038401007a031418e8741005e0c8c35a8081038e0464252804b000e00cc2668551026e04d42a680490f76046c1ef835712f101262c880330a4a120c5ca862701a621242d5804910b1079600382cb018a101c18e8401007a1d0401783230d6a02043c181190f6e012c172884b03ca1eec14e862918421ea20f2c407080200f43a08551026e04d42a685be818b03142038401063e1c3a08cc04b005e044c08c8860838f012c0e3802e818b031417a8324838f21a408a8992818b001c1658308807b00f418e810f000e0b2c20184050802031418283f107f60fdc3e887d70fb21f0c0b28357024a00c44cd8d4905c60e5c4ac4031805e001c01c847f00c225bc4b0803119d9049601780070072261c092896682cb012c017800700722154434812588fe0182062c00705960c2401e82f5015502f60258007059600cc4348d490682261c36987f312b1012e055804b000e0b2c05e80c501b9034665a819e818b0fc418440bd8096) (q (ReplayFast.packedGroup 6 0x2ac30f418180520604103406780ce26c2116c2a10459093e30987908043003c01041b38722093a0bdc4db036505261b2817a82870d9c0a1413d827a0522150c2270ec50096012833c84eb0fd42ff413f84ea032a079c13f01e5073e20f8840836f0b2c4af414f82e606da03bc077039d050e0a78142846b08d41268a48853f00b411984268527115427342738a6612aa12dc28f1a6d087615280330545063e126824b14b10626020819f008a013402080110246063c020804d008a26ac10e8189093d08763b4804d0082011400889ab043a1b5411dc18904b50876091818f90e212fc1258814824f049c1e68ad682472b244de82e915a5013611d821d009a010413984f1031e048c06e8293060a0a7c4df84db0fa90a7e0f98821023a1734484825c852724141e48506831f08ec020800d0a4618c45de818e84e708ec3704257919607ca10fc57f0a6e136425d4123843a087c12b804d008a048c41b8324843f01340208045043d095e0268041008a24bc10fc5750245087611d86d4809b08ec0c8403784fe26a201ac421085a13b4475402b81ba059c26140158722093c183802b134e0e441278037006a079418182d10852324c3ea8423084200543bf8587063e02d4059806900c60b743e5891d0756213430986b90326198411382ab043900d61c8824f134e00dc649802b074e0d943ea80ad04ae0f04034804d0646161c05a806302e21f2c13381ef006a043605980b50b0e0234086861504aa0aa2026cc930efe087c18f804d0f19095e1c88303049d00de12b877c806b00d41c8824f0b2a0a4c01b82728527157c0048a5484e7278c11f89e6806b00ec01a85f284db15a4155426b83e6099a134c0c910861dac0ac42678b320aac0e5425988a212fc0274257807627ba127c54f13fa00d4526424788ca0d2211dc041033d08b6036890f0ddd08a606084e9016d089e34281910a2601b43734221937a0b9c565421f898e0c9210ec30700e1072e0e581e58bb601aa0e5c1e5043a0d941ba837d1926010c0e580690606018c138827b03ca08741ba837d02620c8c05381531926152410f80091582129c1268bac843f01b45d58ba91456087c5d1421d83ca08841c2821c8443054c1248ae6843f10f425383f8843b2b9c1258ba680e307cc038421b82a6092437241e183c22d02106c917058907e60eb86e883cb07940a983070262075c0f986e883cb03740e582c100862aca0f0c1f30321074e0a9824904662b62026c053009904160828c16822f12fc04084e6803b198c059801d022d071e1238245005904b6096821b03b106f62538af6837303740a94195988206520d9c57f086903fe07f8130828b05143f141a18dc225b436a418582de09b425c411982322f741af8aa482f3059c3e54127849625ea092c44308d502c6149820c812711240f3893280cf093c11d4017802e067c09280b10126005c1918419032e01440f98cb500ce0a6c38380431056208c0e98c2101e20e5c18b83b10ade04841c74125802e05e404983af0342271c00b8619024e061424381248343024c00b81e3095e206c04983230d2104961918419183a024c1d7801702f202c40198cb500ce330c02184330e662a4c185812510cd05e664e803e824f024c38340b181261c1c00b8197033e1dc40bc86ff06461a4c047805f0de201b405c80b10b3e30f40fc81a11419028e68881968127160c191801b0c62201463584af092219c404980a30e8e330a051c619002e028c0c280930c622014191801b0b0612bc248867119e612542eb88bb0eee04c439f829b05c218a415740a38b0631ac2eb8057002d024e2c18c6b0bae005c02b8631100a0c8c00d8583095e1244338861919e600cc04984e118420eaa049c619002e061431888050646006c2c184af092219c424a8c6b0bae00cc2128451032e067c20c8cb5183a08b40528b2301261f6c12c4093895e2c8c18a817910be125463585d700660954115838b05f2049c13f878706120bac0498b5707b21bb200bc0690dc2160c30c85d70c62201463584af0daa124407684bf0a46028c00b8019198608ac48d86d082eb04a41ac40d782ce04c406b85a882cb0c7c2a5413b8a221e9a09cc637095904de1cc83aa826b1afc06986d8825f0ad45d7404d809a0c6a01fc323007d04961248827089d048e0f981ef053604a44fc411d854e1f04155411b8102163208cc35106a600b2089c041196a192406c410b874a0c5c30740e3849219e206fc06d07d9036e10d8d2281a30a342d240c582ea185405980b50cca0e8a040c0c509b214ec29b80d1081a037c04085e1010214fc06284d90a7614dc068840d01be00cc4df80da81bf12fc134890d003e0eea06dc1ef0d0a1ba44a040d1818a1364019853f0a6e26fc04084bf0a76189446a8cdd045230cc2f1829d04d2004400c8847180e1784067c6e911d1031638380c5013e095c2c386da818b033c040853b0a6e12fc0ba80d1018a037c272848101b610fc4c740df818a020425f826b0a7e137c1a380e301be12fc115801f1385037e14e82690d0a098c1a38b6f0f7a170206dc081053a21cc3a940d18dc2067c03280cf010214fc25f81750ee21e9c068848109be11441a38c91007a1c5a068c32309461bc42f082690371033e27d809f01021e4460a86290a7e12fc06780d10692300c18c84e508a2) (ReplayFast.packedGroup 6 0x5c415582a7035a208433283d2803b01a403280c70006138c1c180b500c60afc1bb8037018e000c0c6831f119a002435e4003818e01a403280b3016a008427f84fd0d8e008c3fa84c308de01ec1d58003003a23940a88c3508aa0e8c39e81d28007008403d80230756031c237806900ca02cc05a84c30fea1b1c27e84ff00c60c8c18f80030d72007c0a3890d1842065c4708193059211543d081b1038501ee0638009061201ec0348065016602d401184c300421b1c0318179018e1fd427e85b101760a9c33286150286164418f8d1d03dd02ee03480b3016a07c403e86b9075501ee0348065016602d401184c300421b1c031817909fa031c00482ab0b32000c184815307561ba40e286b8804701a401086c709fa13fc063800906ee0d9c18f830908e619c401181970812061c3734023818e0024010837706120c7c1b3806900c601940598023056a07ba010c06900ca02cc05a807b0986031c3fa802102e6002403180a701d603a4274806f00ea03c468782df146234e4036813f0176051454940eb818e01ec3fa80690012018c053831f119a28c469c806d12222a4c000810f006e1af4155882103bd01ee26a84dd004205cc03480c70012018c032807b18c219c418f83c9119a215c08384e9036a03aa083c06900ca00840b9807b09ba1354630867100c60f2442b831f119a312c0638009016602d404680eb0cca06bc0e7827881d70a9c480407b80f60c7c010817300d202cc05a8d03023613d40ed822905a901ee0108173018e002403480eb09d201f42c38467020e0ac2010c0690d8e031c03d87f5063e2334237806900ca02cc05a84c30012018c48b8bf503f203a42748147004205e409741f9818e01a43fa806303bf064c2c34147860a008407e88e4827f08141918715018e1fd4004831f119a084c69c407b83de01ea06bca19019f28cc2538a3480f701a406780eb09d213bc09f807b0c2a03c40a380d7016602d427a80c718961f6a0ddcb531592051450c40d780d2018c1fb80d6828f031c00481bb02ca051a0ddc1ef083d051e0f885990d7904fe03480c70012019439583a1020f0dac18440cf80d2018c05980b5019e198c083807f01f5041e03486630c2a018c03280b3016a170c08386710236141442b411b830e0832083c2ff00d2198c03180b501f5033e26a84dd00d2031c0318065016602d406780e909e2245c62584e902360a9c20f8665020e265430a813f0b8611a4290411b816602d414a80c700d207c440685990746074a067c0b3016a0a5406384f503de00dc1558276818f01a403280c709b6155426984d9016602d40198295019e046c134853703f2054a08dc0b5016601a4032806300660a5406384db09b2134c2aa80cf063e15fc19187c7023614fc0eb86e902a619d447483d704160b2208dc31f00d2019406384db0aaa15fc01983090a8e020410e811b02e606ec23d821e82370c840ef83010cc9033e30e88f503e5031e06384df09ae02cc0348323063e0fd4067861d03e607bc0cb88ab11c2324c13f809e819f031c26f86f1019e046c0eb40cf8e0e0cec37840c78066031c0f9831f0066031c6578c8f00d201942aa8063016602d429f830908fa22ac0f7863b1a3a00a4064893e818f21fc03480650aaa02cc05a829500c60c7c1d882dd17ee0ec40674003863e01a403180b3016a0b740a3800280130024183806900ca018c3638266801301a40328063060e02d462f86c70f9609ac403830304f6324c034806500c602d43e5830301660c8c1538665132a185401480c70cce002418642d58646199c3824267816a317c3e58266828f0c7c6818463028e0b54649880707410b56231831f1a06051c21880691366014c032810905aa10ac23e830885ab0ff41b5837707410b4628d829d0fcd0b2e0c48cce858b09241188a7c8583134c02582d2857b291c2278a64856b24ec68e42af95420812151cc03189a0a8a156c2e914310a7e029884684d319d428d859884470254661421185c62bfa06dc0db0d35016602c879704221aca0dfc0270e0d04662198223037d044e649819e805b10640894019894e01b43774005962a0a7c0028303000a2f941838be9148a00645ea82af196a0df40598bd5000a010c1838be904d22f741da8a4500320af4168842904f600b408782ac805b102c0168119022a1d0a134cbe50032001415e80431a420d942128429056a09a215ec0b50f190ad65228005060e2fa400c80b3196a0abe0168115055b1314499403b82b203243b54005979200640028cb5005a291409584c5085e16dc2e5803b17a60abc5e4403b97ca2144404834d19ce2f72002ca45179200645f280a717d601a405980b500ca2e0426280050b6e166c1718bd3007616c4188842b086211f4001403b855a291200cc019005a291415a8bc9057a045401d8beb1702131400285b70b360c0c6748bd4857b0c1c5f442b580a62f4c157c2e317d500665f2805317a600645f582e3105e2f22156c71917a90a7e2248d3a84ff156414f85610a8609fc19187230e0e159c37085130dfe1c7c019815d0426320a14fc29f00660c8c38386e10e460fd427c84df0d8e10ec644819f055a02cc05a8309052a0bec1c442ad8236317c333429f89f61c1a11ac29f049608d20f1c1e3067d0aa629a83fc854b04dc30a420793ca289c1b08a188157)))) (q (q (ReplayFast.packedGroup 6 0xdc228837b022e21d201bc01103e600041838037046a068408e401180ca004411386d102261c42008c6d1060e0044390802b00c21bc2008c065060e0c0c18f800106461144407837b001a004400983b10756066c27f861708ee00cc360806f030e093c392866e80df33dc2b6822f0d5e086a032c0390daa00040cf80010522018c2838c5f09e20c7c4dc8981060e242401b81f3023a0b82031c0390dc100ee18f80010076018c383825f0825018e01d831f075e0ec41b289570e0d00ee000803b0a0e317c48b8c4b060e0c0c46d83c70c822f8406684eb00b7067c36a403b860e0c0c18f80010076114416787d50756236c0cf83c70daa097c127403b907a00040cf83070002236c320831f0d7e00ec12f86d4807727d41328889022a23ba01cc001033d00de0b382c3111d00ae07f82aa8053103c583402784de0742011c19f0dc100863068334803b046423c822a802b0a3c3714009811e08542d640039626084457c4001802a000c283806900ca02cc05a800909860e9c03186c700b60a5400080d501fa170c037810f069a10dc1bc80c1105e029c095801d054200845a78b5316aa2c6c50c8471169500861c6803908e9007600081ee8013005400180690d8e018c03280b5003a0c1c3e580610606002200ec0690d8e018c032802110ae005401080490006141c1d380690d8e02cc05a801d011a13a40048077060a0e3c0118628801301a400187d50d8e0024153872080430054001850700d21b1c000806300ca02cc05a888d0afe008401383fd060a0074084808d0221009e1d5800100d2018c03280b3016a198c32b830500fd008600a80030a0e22342bf83ab00d21b1c0318065016602d43e5801d00520284013802080530e64264803a8043008449b402783e601a403280630d8e02d43e580150006141c446857f054e1c0c011c0690d8e000c3ea80010cca09f430a82550b0d00760018234802b0c7c000800300d20c8c38f87230e0e327c00a86ff075e084c20a8d36802b097c03480630f22308407881eb018900260008069016602d433281dd0221000600482a102e6000400a802300d202d405980c909d20c0c4ca8075003a053431480030cb5008e183806900c6019405a85dd0f95005600a80030a0e01a40048023044e06543834023802a000c2838cc7001100560348065016a02cc18f8029002a0ebc47b8706802b00041818015120a0c1c0b9806900c601940bc827b00060e9c0868234802b02d4059806900ca0c7c014800900020c1c6038425075623dc03483b100da000c03280b3016a0c8c26180cb002a225c33d866908b6129c38a812513210026000831f000601a403280b3016a008c0048029004e301c212889f0986254a013c00100120c0c48288c8804701a40008303060e05cc05980b5019213a403a85e7003b0d9409b400980020c0c18385e68003000c034806300ca02cc05a80a700120c1400e800100462d24039868b0375008611383230ed9000600082a1003a00840138b73034a2b3a013c0b5016601a4032831f004e00a63e7850a804f02d4059806900ca018c001800900560de41fb80010052009c0e78270805302d4059806900ca018c001800900560de41fb8305113200043838173074e076c014808d0b32073c070402b803a00e4001812b00420b342f5860d0bde167405a80b300d20194031800907960c7c0b98323014e081438a83ab123a00dc0fa850b0d7223dc0378087010a043c0ae864f005611fc14c82728057134425884b3096a032c5984021816601a40328003069a008401b802b0c6900de0b98069016602d406482a500f213a2010c34d016601a4032800300562d6a00ec0b5016601a403280630006002400e802300422862011c001054100861a6800300d2019405980b5040e289c205811f06aa287c1528a1c803b00040b9800300d2018c03280b3016a0c8c00e806f005208a404680210dde00dc22780d6804301b4120401d800202d4059806900ca0c7c00e80210f9e142c5fb40218646029c03d86ee803b0074036838c803b0c8c0538893089e06ec51980191469000605a80b300d20194031800300120074010806f00f205940f980230382000c0958323014e043c1fb812901760004063871502aa06ec0de8af4818f000c14382a5152502ee00180bb02ea0a9451840bb8646029c38a807b806e113c06781ba80470c140598995003e01bc0e0800302560c7c05a8323014e0a540d981ad07ea0fbc29e82470202008c04383590e2a00dc227844c806f281450384a713ed008e0d9859d0b3617bc2db8177050e06dc2604021803a095c05a80b302e601a403280630052032400e831f00421564011850b0d9e340a011c0b5016605cc034806500c600a4046822900062f5a010c0b5016601a40328063000605cc014808d04520c7c3e38bd6803b01a4001845302e6018c03280b3016a07d40d581a90a7200a4114808d0192248c00e84cb0ace15ac10782ae803b000c03485610ac6144c281870680130c7c0b98309004601f468e851d077a147c49d84530a71000e034806300ca02cc05a80c70012000c271818d0e6600742c3817100420c7c184802300fa347423e83bd01f60f4c410851e80470c7c184807d1a3a00a406483c48043000c50681ef0de100762c380c70006138c1fb801d031a01a403280b3016a) (ReplayFast.packedGroup 6 0xa2c3a280af082100ae206816f020606bc03d40138a36136c01980b709b600cc29b81b909b600cc05c85d30bb2004c32986d90056026a05cc03309b6146428d85370a1a02dc06e81530e1608cc07c40b785020a3439d40b58d7a0a7c4eb40b38eb21c72056c87b0761028e0718aed049a2932044c4d30112028c025846903061b52055c91f020902a604186e081170134611408381062ef404540a7916e0c2201ac1ff0c39006e00d84f68003000401a40a580020792051c01b0581007600d801c81430004344400b8002002a016c0010059027e00d81808137000409640998002252204bc01b01dd02560008418811b0004159408b800210e2044c01b0315021e0008ca6810b00043524083800224ba03fc01b0ce101ee00d866c80f3006c335407780021aa203ac0010d0d01ce00d848080e3000460e406f80360b4a035c00106490196000816880c70004353406180021aaa02fc0010d2d016e00086a280b30004358405780021a52029c0010d31010e000868e807f0004349403d80021a0201dc0010d19006e000801a80730b141ea403780860104000801b007a01c415e86e904a2087c410403581b61aa402c80d3050900ae1a281e2804f32740cb402580a6000465a401f8492054a003c007033d003622385fd0c5e0032007c01f001e054a00fc1e1002f067c008c0690002028a007c24915d5001e1918619000e33cc00d88050c62131c24886710756307418e8bbd014a2334008802506120b1c5178399077e056400b8168800f0c8c035819716220c8c0f28007001e007c0134007864601ac0f2819700a232d430c805f002e1c1c38f8771061222bc37881ef03e622ac284811d0afa2f3c003825c803f06fc191801f00d5009e33b8d38804b0c8c03586190bae30742c18cf3063a2ef42638805014a22d41bb83ab00ae1ddc0b48036801f0c8c03586190bae1064007858319e62ef440283770756015c2b78c20801f0c8c035800f003f2c4401f400f864601ac20c819703ca07bc02881f3003e003c43e81a703fe009409087ad0e721c341448708804b31ac2b981ef034e003c1e586190bae039401283230172005c34987ad0e721c3469c8a31082203d405480aa804b07bc0cb81ff034e0ec404484530c3a0894079401f864607940df87a71a71001e5188d39002e039419188e90d9a1c7c349800702bd00462c1849a801f328463540078152001a006c17d0003018c000819f0076000446d8909001e025c04d8575004e007c006832307ee00442ad8c5b165219fc273888d0d59004600f8323002200942c2800f004e059c00083f711b6242404d802b006a055a015c001001a1ab2012c011001e00ac0b78d33001e009c00083f111b6242404b809b003e00342d082dd0d590046007802700020fc41fb88db1212026c0158575003e0c8c1d8801102de009446881fb08ee140a012c00f004e00ac09481f28023003c013800107ee0eac015888f012a236c48480970aea155c00881890b4e04a41658ca30856042a008c00f004e00041fb83ab11b6242404d802b11a220ac000805a801f009c182801f0056208400780391309003e0128027003e00ac0e0800d014e2274007801100c22d2450c8b5300e611b460585970be20bcc1d983fd06ee2d541298ac880c300940078011001a00ac0e08001014e0194030834d06ae0eac45f89ca80cb009c1e580250022003444e802b0382000405382e916c608e45be8073088e2dc431c81f7091604e463f400f804a29ac012800d113a009c1e5802b038200040538b61143e2dcc5a689cd00e62dc4223863903ee31fc174800e80c326b44e989031391009601380dd0056062406c863f004a022c000800d063e0b6c3564027804e00ac0008061111e15d411140618002067c00f802b03e60474000890910e9009e015800d114607ba00fc0390dc2007c26984d9004e012c2b380390056000419186d5008e311c040866b121207b4470867c808f1b542b380ed08c2127a013c039004e00ee27886d4804f00ac65c801f09b6134c26c857f0072003404f816f03da146428d82a913f2009c36a401f800200ac00f86e100c224240238033001a0fd45b6803b18c60e3c14e8c78803f011c019801e80c3011c019801f0e0d011e02381f30055011e030802b0e0e1b840ca86ff0002242438b83230e460a7401980dd001a011c27d83ad04262d6a023c25d0f4e011a030c0610efe171c041403b800200ac48483f518c6003444c801f0312036413a85d51186067200fc17b0afe003418f83f50d3e140400f816b042d00ae18f82a1001a000401586d504be26aa015c31f05420034000898b0339004e63f8712802300340008632801f122c09c400d80ca00340228437000224240328303001a24141d5891d107a108418f8bcb0c1e0b744478312801b0044506801100560034032837b076213fc407800f08a20a4c0e0831f00020c8c10181c911c2067c05b81410da90036032837b076213fc48e880f0026003c0068451038200ec18f800109a601bc0a7851b0266012c0e4406f9376073433f809e805700443908a0d000201bc04c888f00220704183802b00ea155c1364075860e0004032831f0eca02b41d8836512ae067c3b4406f80220704183813d0c8222a411a40118072004201bc25f01e21c940ac401180220194000890903e6)) (q (ReplayFast.packedGroup 6 0x7c66a883e803f08c41248a60802b025400a8cf7121a26741318081005a06cc2b78007193e0aac0398025021e092452f81d513c9005601680e28027090c1188b828013090c00f40078dc21b74004800700260054195402f8dfe01a437d803d005e0a3c30d8008805f00f437d800b006a00cc01783cf00761dbc3ff804880771bec01e83d90dee0f3c1e58035006600bc14d803f0076018201fc03d051e1bec1e78035006600bc03482b90df21ffc37a403d806a00cc38040358df600f4021803f008e00d41e783d10e6900d637d803d008600fc023804b00d2013c39a873107b21bdc6168883006a0244397404f8df600f4021803f008e012c03481fd07b61e9437b8c2d110600d404887a2809701641ee805e808f002402186fb00d200f401f895b0c35010e37d80690016016c360801303fa1dca01fc00105a100f637d8013005d00ee2c8813106e200c201ac0690e5a07f43ce402f805e0a0401a80771a6d00d60048069005e0a0c195402f8f32004c3cd806700c61e54147832a802f07d467a400d802e02a40064011805e0174233823b006a064a006c011001a00ec0118122807734a4091402580e60092018c3e900f100860718a78803700b404a8031133a00e2004c043008e00f400d803b0012015c146850f049a03da004c03f0012028200dc0430036015c0108047007a01bc05840218042015c00dc519003600fa010c043008e00f405880210151011e02380430066096c02b4047815201bc010c7710141002e036800b008e0084247400b97ee013c005878f104e01b4029868b0412009402384e300f60d341b381a30bca16ac11e8acd07260cca010c1d700a60082023ca0d03ae013c0e0892680432fdc02589888017002c0008bf70382075c5068887124e0b24010819f032e01c45914021893e0804023400b809e2fdc2628a0d03ae01b401281c1124e01ec029800b096a1a2c24788b112c60aec3ba80210bd501ee036807a80972fdc025806d141a01f423d802d18e200341b1400b8d16020c262834d06b61dd404280870016037a043c2e910a502160368a1f03d2039c59e4083898a209c1b0868a80f72b140f38a1480a702940368025009e067c003847f0dc5013e029804f00da1e2a029c04f00da08cc1228249158e0204562404f8066070403d804f00a501ee0368865148e08c41218a610102054a027c0331822013c06e407980960c22003c0070dbd0066003801880ef001c0464075800e1c12039c007010901be003807480d7001c3d74069800e1bf2033c0070f2d008e05280670046003438840238a0e008a033cacf15a6019c5668711029200441104067860e2b4456b83510e22005c1be86d8809b075c0f98067009a09c4360829701ba013c379404d82b601340e34067800e07cc01982d903221a145f981c7010a1954061804d013a027a027c067009e1c440c880a5033d019e027803306fa014e1488087033d013e0198b6d039e013c55683f5070e2414003806b06221724383404f809e0114388404f9132013c0298d0b008a049a029c3690066019c045805280cf001c188806a80a70e7c093404f87d61524022821d04c6019c1a6804f00a601a41b485c080cf0fac033406987d61774033c5910439014e1f585490a320fac151804f07d6339403e851f06d21d2a027c3eb091e02ac025c2f50093001c0354045800e08b201bc44f069a0262015c067056e08dc213400d84960094022800d102a0c0c1838b6502962dea006cc5f004a1f8c2dc8037009227144e880bd13561e144e5834f139e0c14006802a8093001c01287e30b72067c36f80370092069417489ab0f0a2dac1a78b77060a00345b14049804a1f8c2d98c1f0b5e17c41bf844900922d24236809302961e24242810f0b262312024cb510b760b9c5a388c302da2c5a022c045144d00de01281e7006e1314022cd29047100de2668025198a037c0f388b10dd60ab2012cb7d008a274c01b8b73004a2d7405f82e316a5011601b804916a6317c5c0804515aa2dcc1be823f19222cda024c2e916f900de538824915a900c6071818f1629001e01880070dc100c62c184af000e01a4003831d010600c44d586170a4500c60038497100a0964023402b96920ba44e4401b800215fc4ee40138092004c00080ac80270004283400992da0006000801b033e002426984d90afe004c2a382c90102012c02340138002067c0298013006614dc28d80d104c2054a00dc001033e020c029803109b600cc00d813510b5006e0ec8a6a8003006c649802b0592000418e807111010006035801b0066021c01582c90a2e146428d84d909fa01bc357800909a6136c04a807105ae26041a48089012e075c00080368057134c26c8073009e01aa00dc03109b2134c26d88eb00f6002403582f7014d002626984d90036002429a853f0afe0c1c035807902de0b2427780b4801300cc004828d0079002626984d90056013c025807309120f2c019828d0d921b2c36186c502c615e400483b9011e0b9c18740538066136c06e402b89b214d42bf840d0a7e00cc4368281051a00ac39b4013802615fc02984db081a1c0a029c4d909a6004c2bf80530796151c26d804b009e01dc435871280a7136c26984d90096013c03b805318ca1c4a029c4db09a61364027871500961bdc019828d00a619cc0b080b70af6) (q (ReplayFast.packedGroup 4 0x3e0898022800307cc017819f012a00b40f78001001e004c03a82250036012c01588ec8003067c0f7802d005e014403880a5012a000401881ef0076067c028829b008e1514024842b084610cc00e8011046a0b2401e4001853a00044b68048806301940f7803b005e0a9c1f3811d0e9208d401887f5006e08ec61083ab007900c6018807f009e119c01e401585c60052027c2c906ee270a015c04b094e08cc015401f91da007a017c197000d0026004802e800b001431e4029800a00a2001c005000500760fa801c809b00141a5404b800a157a024c1f50d39011e0fa8cc280871dc4017404183ea1e9a01fc005106500f60028a92807707d4465403783ea015201ac0050b7900ce650802e805700145704025800a2b3a00fc005148d00660028ac6802b00145274013834e00ba007c17f005d00160038005033d00260f781ff0ff60ffc03280c0800b00540048005003e002c62f80370025001600f8015005607cc026800f0032001411f8b86803f005400f8243001d007e004800d002a07cc00f8cd10c4a30540208c91070a00940c88019004e0862012c009001a00541218b3c80130054004401f802a007c02681ca803f007c0208c91069a005400581f3009a113c5cf8b3b0032003a00fc839002b02940168015001600e422481b302ee) (ReplayFast.packedGroup 3 0x1c0008045004a000400586f1001a065c388819f001e001400f84fd09fe014404a8019009a22ec0c2400180021b840f9800900060034016802880130044001802d001a062401f85dd0e4e0022008c003005a0662001c19f014a065c008800103e607bc001803d004e230c18480b317f20dac3938c150026337400a8038800707cc0f781970022000400185c50612230c01a80170082004a00bc00103de004400b804319ba0056015806a8007065c0088001027607bc0cf8453046a1f0400d80030042028c1268014803701c423380950972089400e803280231c440cf801f012a15ba000c001000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19354 : (runProg 6 (evenMask 217) (s19354,get4 s19354 0) p19354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h32 h36 h44 h70 h76 h82 h88 h90 h96 h100 h102 h104 h112 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u92 := (R u28 Z1394 28)
  have u27 := (R u32 (R u28 (R u26 Z1395 26) 28) 32)
  have u20 := (R u32 (R u28 (R u26 Z1405 26) 28) 32)
  have u12 := (R u32 (R u28 (R u26 Z1406 26) 28) 32)
  have u60 := (R u32 (R u28 (R u26 Z1407 26) 28) 32)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s19354 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6034 u70 70) u82 82),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1168,(R (R (R Z6912 u44 44) u70 70) u82 82),Z1168,Z1168⟩,(R u63 (R u15 Z2411 15) 63),Z3686⟩,⟨⟨Z261,(R Z6192 u82 82),Z261,Z261⟩,⟨(R u32 (R u26 Z1501 26) 32),Z7119,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,(R Z2776 u38 38),(R (R Z4733 u12 12) u76 76)⟩,⟨⟨(R u79 Z648 79),(R Z6400 u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1923,(R Z7279 u82 82),Z1923,Z1923⟩,(R Z3118 u116 116),(R (R Z4965 u12 12) u76 76)⟩,⟨⟨Z949,(R Z6676 u44 44),Z949,Z949⟩,⟨Z2180,(R (R Z7566 u88 88) u118 118),Z2180,Z2180⟩,(R u127 Z3292 127),Z5362⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z6080 u70 70),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1273,(R (R Z6955 u70 70) u88 88),Z1273,Z1273⟩,(R u113 Z2525 113),Z3765⟩,⟨⟨(R u79 Z343 79),(R Z6219 u82 82),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1546,(R Z7158 u44 44),Z1546,Z1546⟩,(R u127 Z2852 127),(R Z4781 u20 20)⟩,⟨⟨Z707,Z6495,Z707,Z707⟩,⟨(R u104 Z2066 104),(R (R Z7409 u88 88) u118 118),(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u127 Z3166 127),(R (R (R Z5053 u12 12) u76 76) u112 112)⟩,⟨⟨Z1023,(R Z6707 u116 116),Z1023,Z1023⟩,⟨Z2238,(R Z7700 u44 44),Z2238,Z2238⟩,Z3395,Z5491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6112,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1298 26),(R (R (R Z7029 u44 44) u70 70) u118 118),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u49 Z2544 49),Z3866⟩,⟨⟨(R u65 Z437 65),Z6290,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7199 u82 82) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2952 113),(R (R Z4905 u12 12) u76 76)⟩,⟨⟨(R u79 Z744 79),(R Z6558 u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2122,(R (R Z7519 u88 88) u116 116),Z2122,Z2122⟩,(R Z3224 u118 118),(R Z5168 u112 112)⟩,⟨⟨Z1076,(R (R Z6762 u82 82) u118 118),Z1076,Z1076⟩,⟨Z2342,(R Z7763 u116 116),Z2342,Z2342⟩,Z3517,Z5840⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z6155,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1393,(R Z7082 u88 88),Z1393,Z1393⟩,(R u113 Z2633 113),(R (R Z4064 u12 12) u76 76)⟩,⟨⟨(R Z510 u90 90),(R Z6364 u88 88),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1817,(R (R Z7224 u82 82) u116 116),Z1817,Z1817⟩,(R Z3013 u90 90),(R (R (R (R Z4935 u12 12) u20 20) u60 60) u76 76)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z6607,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2156,(R (R Z7541 u44 44) u88 88),Z2156,Z2156⟩,(R u127 Z3253 127),(R (R Z5204 u20 20) u112 112)⟩,⟨⟨Z1092,(R Z6879 u118 118),Z1092,Z1092⟩,⟨(R Z2369 u38 38),(R (R Z7844 u44 44) u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3619,Z5960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6042 u70 70),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1179 u88 88),(R (R Z6916 u70 70) u82 82),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u127 (R u79 Z2443 79) 127),Z3719⟩,⟨⟨(R Z271 u38 38),(R Z6198 u82 82),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1510,Z7124,Z1510,Z1510⟩,Z2806,(R (R (R Z4738 u12 12) u27 27) u76 76)⟩,⟨⟨(R u79 Z659 79),Z6412,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R (R Z7285 u44 44) u82 82) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,(R (R Z3122 u92 92) u116 116),(R (R (R Z4990 u12 12) u27 27) u76 76)⟩,⟨⟨Z960,(R (R Z6684 u44 44) u118 118),Z960,Z960⟩,⟨Z2184,Z7587,Z2184,Z2184⟩,Z3318,Z5400⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6087 u70 70),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1285 u90 90),(R Z6970 u70 70),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u113 Z2529 113),Z3813⟩,⟨⟨Z356,(R (R Z6224 u82 82) u116 116),Z356,Z356⟩,⟨(R Z1550 u96 96),(R Z7163 u44 44),(R Z1550 u96 96),(R Z1550 u96 96)⟩,(R Z2880 u40 40),Z4806⟩,⟨⟨Z716,Z6532,Z716,Z716⟩,⟨Z2084,(R (R Z7486 u116 116) u118 118),Z2084,Z2084⟩,Z3189,Z5076⟩,⟨⟨Z1052,(R (R Z6714 u70 70) u82 82),Z1052,Z1052⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z7727 u116 116),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3458,(R (R Z5628 u27 27) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6119,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z7040 u82 82),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,(R u49 Z2548 49),Z3875⟩,⟨⟨(R u65 Z447 65),Z6312,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7205 u82 82) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2958 113),(R (R (R Z4917 u12 12) u76 76) u112 112)⟩,⟨⟨(R u79 Z748 79),(R Z6564 u118 118),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2134,(R Z7523 u88 88),Z2134,Z2134⟩,(R Z3228 u118 118),Z5177⟩,⟨⟨Z1080,(R Z6798 u88 88),Z1080,Z1080⟩,⟨Z2347,(R Z7768 u118 118),Z2347,Z2347⟩,Z3525,(R Z5847 u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z6163 u118 118),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1478,(R Z7089 u88 88),Z1478,Z1478⟩,(R Z2645 u116 116),(R (R Z4100 u12 12) u76 76)⟩,⟨⟨(R u79 Z550 79),(R Z6372 u88 88),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u36 Z1834 36),(R Z7244 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R Z3017 u90 90),(R (R Z4945 u12 12) u76 76)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z6612 u44 44),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z2166,(R Z7553 u88 88),Z2166,Z2166⟩,(R u127 Z3258 127),(R (R (R Z5245 u20 20) u27 27) u60 60)⟩,⟨⟨Z1096,(R Z6890 u70 70),Z1096,Z1096⟩,⟨(R u102 Z2379 102),(R Z7851 u118 118),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3635,(R Z5974 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6051 u70 70),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1190 32),(R (R Z6941 u44 44) u70 70),(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R Z2477 u44 44),Z3747⟩,⟨⟨(R u15 Z309 15),(R Z6203 u82 82),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u32 Z1515 32),Z7131,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u127 Z2834 127),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z676,(R Z6430 u44 44),Z676,Z676⟩,⟨(R u104 Z2004 104),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u63 Z3128 63),(R (R Z5037 u12 12) u76 76)⟩,⟨⟨Z967,(R Z6692 u116 116),Z967,Z967⟩,⟨Z2188,(R Z7623 u44 44),Z2188,Z2188⟩,Z3325,Z5409⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6095 u70 70) u118 118),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 (R u26 Z1290 26) 28),(R (R Z6996 u44 44) u70 70),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,(R u113 Z2533 113),Z3823⟩,⟨⟨(R Z378 u40 40),(R Z6230 u82 82),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7169,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2912,Z4812⟩,⟨⟨(R Z722 u70 70),Z6539,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z2105,(R Z7495 u88 88),Z2105,Z2105⟩,Z3200,Z5097⟩,⟨⟨Z1063,(R Z6731 u82 82),Z1063,Z1063⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z7736 u44 44),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3489,(R Z5689 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6132,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1307 26),(R Z7047 u82 82),(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R u113 Z2575 113),Z3881⟩,⟨⟨Z459,Z6336,Z459,Z459⟩,⟨(R Z1762 u100 100),(R (R Z7211 u82 82) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2986 u60 60),(R (R (R Z4921 u12 12) u20 20) u76 76)⟩,⟨⟨(R u79 Z752 79),Z6579,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2142,(R (R Z7528 u88 88) u116 116),Z2142,Z2142⟩,(R u63 Z3239 63),Z5184⟩,⟨⟨Z1084,(R (R Z6803 u88 88) u116 116),Z1084,Z1084⟩,⟨Z2352,(R Z7792 u118 118),Z2352,Z2352⟩,Z3547,(R Z5853 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6172 u82 82),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1482,(R (R Z7093 u88 88) u118 118),Z1482,Z1482⟩,(R u49 Z2719 49),(R (R Z4120 u12 12) u76 76)⟩,⟨⟨(R u79 Z557 79),(R Z6387 u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1894 u38 38),(R Z7251 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3051 127),(R (R (R Z4950 u12 12) u60 60) u76 76)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6623 u118 118),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2171,(R (R (R Z7558 u44 44) u88 88) u116 116),Z2171,Z2171⟩,(R u127 Z3263 127),Z5324⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R Z6899 u70 70) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,(R u102 Z2383 102),Z3642,Z6007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6067 u70 70),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1197 32),(R (R Z6949 u70 70) u88 88),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u49 Z2510 49),Z3761⟩,⟨⟨(R u79 Z334 79),(R (R Z6214 u44 44) u82 82),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1520,(R Z7140 u44 44),Z1520,Z1520⟩,(R u127 Z2846 127),Z4761⟩,⟨⟨Z691,(R Z6438 u116 116),Z691,Z691⟩,⟨Z2015,(R Z7400 u88 88),Z2015,Z2015⟩,(R u127 Z3153 127),(R (R Z5041 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z6700,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2219,(R Z7631 u116 116),Z2219,Z2219⟩,Z3375,(R Z5452 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6102 u82 82),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1294 26),(R (R Z7004 u44 44) u70 70),(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R u113 Z2537 113),Z3832⟩,⟨⟨(R u1 Z414 1),Z6255,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R (R Z7188 u82 82) u88 88),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,(R u113 Z2940 113),Z4886⟩,⟨⟨(R u15 Z739 15),(R Z6551 u44 44),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2110,(R Z7500 u88 88),Z2110,Z2110⟩,Z3213,(R (R Z5125 u27 27) u60 60)⟩,⟨⟨Z1071,Z6747,Z1071,Z1071⟩,⟨Z2327,(R Z7759 u44 44),Z2327,Z2327⟩,Z3496,(R Z5828 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6147,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1388 u92 92),(R (R Z7051 u82 82) u118 118),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u49 Z2596 49),(R (R (R Z4056 u12 12) u20 20) u76 76)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z6350 u88 88),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1812 u100 100),(R Z7216 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z3002,(R (R (R Z4930 u12 12) u20 20) u76 76)⟩,⟨⟨(R u79 Z757 79),(R Z6595 u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2146,(R Z7535 u88 88),Z2146,Z2146⟩,(R u127 Z3249 127),Z5191⟩,⟨⟨Z1088,(R Z6843 u44 44),Z1088,Z1088⟩,⟨Z2360,(R Z7836 u44 44),Z2360,Z2360⟩,Z3614,(R Z5865 u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6179 u82 82) u88 88),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1496,(R Z7102 u44 44),Z1496,Z1496⟩,(R u113 Z2744 113),(R Z4242 u20 20)⟩,⟨⟨(R u15 Z634 15),(R (R Z6395 u88 88) u118 118),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1901 102),(R Z7256 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z3062 127),(R (R Z4961 u12 12) u76 76)⟩,⟨⟨Z917,Z6659,Z917,Z917⟩,⟨Z2175,(R (R Z7562 u88 88) u118 118),Z2175,Z2175⟩,(R u63 Z3272 63),(R (R Z5350 u27 27) u60 60)⟩,⟨⟨(R Z1150 u31 31),(R (R Z6904 u70 70) u82 82),(R Z1150 u31 31),(R Z1150 u31 31)⟩,Z2393,Z3666,Z6027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6035 u70 70) u82 82),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1171,(R (R Z6913 u70 70) u82 82),Z1171,Z1171⟩,(R u63 (R u15 Z2417 15) 63),Z3697⟩,⟨⟨Z268,(R Z6194 u82 82),Z268,Z268⟩,⟨(R u32 Z1504 32),Z7120,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R Z2777 u38 38),(R (R (R Z4734 u12 12) u20 20) u76 76)⟩,⟨⟨(R u79 Z656 79),Z6408,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z7282 u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R (R Z3119 u92 92) u116 116),(R (R (R Z4984 u12 12) u27 27) u76 76)⟩,⟨⟨Z950,(R (R Z6680 u44 44) u116 116),Z950,Z950⟩,⟨Z2181,Z7578,Z2181,Z2181⟩,(R u127 Z3295 127),(R Z5393 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z6082 u44 44) u70 70),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1274,(R (R (R Z6956 u70 70) u88 88) u116 116),Z1274,Z1274⟩,(R u113 Z2526 113),Z3773⟩,⟨⟨(R u79 Z346 79),(R Z6220 u82 82),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z7159,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,Z2855,Z4784⟩,⟨⟨Z709,(R Z6514 u44 44),Z709,Z709⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z7442 u118 118),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,Z3175,(R (R (R Z5054 u12 12) u60 60) u76 76)⟩,⟨⟨Z1046,(R Z6708 u116 116),Z1046,Z1046⟩,⟨Z2240,Z7708,Z2240,Z2240⟩,Z3397,Z5498⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6114 u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 (R u26 Z1299 26) 28),(R (R (R Z7034 u70 70) u116 116) u118 118),(R u28 (R u26 Z1299 26) 28),(R u28 (R u26 Z1299 26) 28)⟩,(R u49 Z2545 49),Z3868⟩,⟨⟨(R u65 Z440 65),Z6292,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7200 u82 82) u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2953 113),(R (R Z4906 u12 12) u76 76)⟩,⟨⟨(R u79 Z745 79),(R Z6559 u116 116),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2130,(R (R Z7520 u88 88) u118 118),Z2130,Z2130⟩,(R Z3225 u118 118),Z5173⟩,⟨⟨Z1077,(R Z6791 u118 118),Z1077,Z1077⟩,⟨Z2343,(R Z7764 u118 118),Z2343,Z2343⟩,Z3519,(R Z5843 u112 112)⟩⟩,⟨⟨⟨Z173,Z6156,Z173,Z173⟩,⟨Z1447,(R Z7084 u88 88),Z1447,Z1447⟩,(R u113 Z2634 113),(R (R (R Z4072 u12 12) u27 27) u76 76)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z6366 u88 88),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u36 Z1821 36),(R (R Z7225 u82 82) u118 118),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R Z3014 u90 90),(R (R (R Z4936 u12 12) u20 20) u76 76)⟩,⟨⟨(R u15 Z767 15),Z6608,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2163,(R (R Z7543 u88 88) u116 116),Z2163,Z2163⟩,(R u127 Z3254 127),(R Z5205 u20 20)⟩,⟨⟨Z1093,(R (R Z6884 u70 70) u82 82),Z1093,Z1093⟩,⟨(R Z2370 u38 38),(R (R (R Z7846 u44 44) u116 116) u118 118),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3620,(R Z5962 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6047 u70 70) u88 88),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1180 u88 88),(R (R Z6932 u70 70) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u127 (R u79 Z2446 79) 127),Z3742⟩,⟨⟨(R Z272 u38 38),(R Z6199 u82 82),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z7125 u116 116),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,(R u63 Z2814 63),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u79 Z660 79),Z6414,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1977,(R (R Z7286 u44 44) u82 82),Z1977,Z1977⟩,(R (R Z3123 u92 92) u116 116),(R (R Z4995 u12 12) u76 76)⟩,⟨⟨Z961,(R Z6686 u44 44),Z961,Z961⟩,⟨Z2185,Z7596,Z2185,Z2185⟩,Z3320,(R Z5404 u112 112)⟩⟩,⟨⟨⟨Z35,(R Z6088 u70 70),Z35,Z35⟩,⟨(R Z1286 u90 90),(R Z6988 u70 70),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 Z2530 113),Z3814⟩,⟨⟨Z365,(R (R Z6226 u82 82) u118 118),Z365,Z365⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z7164 u44 44) u116 116),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R Z2883 u40 40),Z4808⟩,⟨⟨(R Z718 u70 70),Z6535,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z2089,(R Z7490 u88 88),Z2089,Z2089⟩,Z3194,Z5087⟩,⟨⟨Z1053,(R Z6716 u70 70),Z1053,Z1053⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z7728 u118 118),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3460,(R (R Z5643 u27 27) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6127,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u28 (R u26 Z1303 26) 28),(R Z7042 u82 82),(R u28 (R u26 Z1303 26) 28),(R u28 (R u26 Z1303 26) 28)⟩,(R u49 Z2549 49),Z3877⟩,⟨⟨(R u65 Z449 65),(R Z6330 u44 44),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1712,(R (R Z7206 u82 82) u88 88),Z1712,Z1712⟩,Z2961,(R (R Z4918 u12 12) u76 76)⟩,⟨⟨(R u79 Z749 79),Z6567,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2135,(R Z7525 u88 88),Z2135,Z2135⟩,(R Z3229 u118 118),Z5178⟩,⟨⟨Z1081,(R Z6800 u88 88),Z1081,Z1081⟩,⟨Z2348,(R Z7787 u44 44),Z2348,Z2348⟩,Z3536,(R (R Z5848 u60 60) u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z6164 u118 118),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1479,(R (R Z7090 u44 44) u88 88),Z1479,Z1479⟩,(R (R Z2669 u20 20) u60 60),(R (R (R Z4108 u12 12) u76 76) u112 112)⟩,⟨⟨(R u79 Z551 79),(R Z6380 u88 88),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1871,(R (R Z7245 u82 82) u116 116),Z1871,Z1871⟩,(R u127 Z3045 127),(R (R Z4947 u12 12) u76 76)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6615,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2168,(R (R Z7554 u88 88) u116 116),Z2168,Z2168⟩,(R u127 Z3259 127),(R Z5314 u27 27)⟩,⟨⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z6891 u70 70),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2380,(R (R Z7852 u116 116) u118 118),Z2380,Z2380⟩,Z3637,Z5991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6059 u70 70),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1191 32),(R (R Z6944 u70 70) u118 118),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R Z2478 u40 40),Z3756⟩,⟨⟨(R u15 Z320 15),(R Z6204 u82 82),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 Z1516 32),(R Z7132 u44 44),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u127 Z2837 127),(R (R (R Z4749 u12 12) u60 60) u76 76)⟩,⟨⟨Z688,(R Z6432 u44 44),Z688,Z688⟩,⟨(R u104 Z2006 104),(R (R Z7291 u82 82) u116 116),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u63 Z3140 63),(R (R (R Z5038 u12 12) u76 76) u112 112)⟩,⟨⟨Z969,(R Z6695 u118 118),Z969,Z969⟩,⟨Z2189,(R (R Z7624 u44 44) u116 116),Z2189,Z2189⟩,Z3326,(R Z5412 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6096 u70 70) u118 118),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R (R Z6998 u70 70) u116 116),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,(R u113 Z2534 113),Z3829⟩,⟨⟨(R u104 Z386 104),(R Z6231 u82 82),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R (R Z7170 u116 116) u118 118),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,(R u49 Z2920 49),Z4846⟩,⟨⟨(R Z723 u70 70),Z6540,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z2107,(R (R Z7496 u44 44) u88 88),Z2107,Z2107⟩,Z3201,Z5099⟩,⟨⟨Z1064,(R Z6734 u88 88),Z1064,Z1064⟩,⟨Z2295,(R Z7754 u44 44),Z2295,Z2295⟩,Z3491,(R Z5819 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6136,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1308 26),(R (R Z7048 u44 44) u82 82),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R (R (R Z2593 u82 82) u116 116) u118 118),Z3883⟩,⟨⟨(R u26 Z478 26),(R Z6340 u116 116),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u36 Z1770 36),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u36 Z1770 36),(R u36 Z1770 36)⟩,Z2992,(R (R (R Z4922 u12 12) u20 20) u76 76)⟩,⟨⟨(R u79 Z753 79),(R Z6584 u44 44),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2143,(R (R Z7529 u88 88) u118 118),Z2143,Z2143⟩,(R u63 Z3244 63),Z5186⟩,⟨⟨Z1085,(R (R Z6804 u88 88) u118 118),Z1085,Z1085⟩,⟨Z2354,(R Z7796 u118 118),Z2354,Z2354⟩,Z3589,(R Z5859 u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6174 u82 82),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1490,(R Z7094 u88 88),Z1490,Z1490⟩,(R u113 Z2738 113),Z4161⟩,⟨⟨(R Z562 u76 76),(R Z6388 u88 88),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1896 u38 38),(R (R Z7252 u44 44) u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3056 127),(R (R Z4951 u12 12) u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6627,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2172,(R (R (R Z7559 u44 44) u88 88) u118 118),Z2172,Z2172⟩,Z3264,Z5326⟩,⟨⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R Z6900 u70 70),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,Z2384,Z3649,Z6015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6068 u70 70),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u32 Z1202 32),(R (R Z6950 u70 70) u88 88),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u49 Z2514 49),Z3762⟩,⟨⟨(R u79 Z335 79),(R (R Z6215 u44 44) u82 82),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1534,(R Z7143 u118 118),Z1534,Z1534⟩,(R u127 Z2847 127),Z4765⟩,⟨⟨Z694,(R Z6440 u116 116),Z694,Z694⟩,⟨Z2029,(R Z7401 u88 88),Z2029,Z2029⟩,(R u127 Z3154 127),(R (R (R Z5047 u12 12) u76 76) u112 112)⟩,⟨⟨(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R Z6703 u116 116) u118 118),(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨Z2224,(R Z7632 u118 118),Z2224,Z2224⟩,Z3378,Z5453⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6103 u82 82),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1295 26),(R (R Z7007 u70 70) u118 118),(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u113 Z2540 113),Z3847⟩,⟨⟨(R u1 Z415 1),Z6256,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7191 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2943 113),(R Z4894 u112 112)⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z6552 u44 44),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z2112,(R Z7512 u88 88),Z2112,Z2112⟩,Z3216,Z5131⟩,⟨⟨Z1072,(R Z6749 u82 82),Z1072,Z1072⟩,⟨Z2328,(R (R Z7760 u44 44) u116 116),Z2328,Z2328⟩,Z3498,(R Z5834 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6148,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1389 u92 92),(R Z7052 u82 82),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u49 Z2597 49),(R (R Z4058 u12 12) u76 76)⟩,⟨⟨(R Z507 u76 76),(R Z6360 u88 88),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1813 u100 100),(R Z7217 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z3003,(R (R (R Z4932 u12 12) u20 20) u76 76)⟩,⟨⟨(R u15 Z760 15),(R Z6596 u118 118),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2153,(R (R Z7536 u88 88) u116 116),Z2153,Z2153⟩,(R u127 Z3250 127),(R Z5193 u20 20)⟩,⟨⟨Z1089,(R Z6851 u44 44),Z1089,Z1089⟩,⟨Z2361,Z7839,Z2361,Z2361⟩,Z3615,Z5867⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z6180 u82 82) u88 88),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1497,(R Z7104 u116 116),Z1497,Z1497⟩,(R u113 Z2745 113),Z4661⟩,⟨⟨(R u79 Z645 79),(R (R Z6396 u88 88) u118 118),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1905 102),(R (R Z7260 u44 44) u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3063 127),(R (R (R Z4962 u12 12) u76 76) u112 112)⟩,⟨⟨(R Z940 u20 20),Z6660,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2176,(R Z7563 u88 88),Z2176,Z2176⟩,(R u63 (R u32 Z3273 32) 63),Z5356⟩,⟨⟨(R Z1153 u31 31),(R (R Z6906 u70 70) u82 82),(R Z1153 u31 31),(R Z1153 u31 31)⟩,(R u102 Z2394 102),Z3668,Z6028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6036 u70 70) u82 82),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1176 u88 88),(R (R (R Z6914 u70 70) u82 82) u116 116),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u63 (R u15 Z2420 15) 63),Z3701⟩,⟨⟨(R Z269 u38 38),(R Z6195 u82 82),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1506 26),Z7122,(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R Z2778 u38 38),(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R u79 Z657 79),Z6410,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z7283 u44 44) u82 82),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R Z3120 u92 92),(R (R (R Z4988 u12 12) u27 27) u76 76)⟩,⟨⟨Z951,(R (R Z6682 u44 44) u118 118),Z951,Z951⟩,⟨Z2182,(R Z7583 u44 44),Z2182,Z2182⟩,(R (R Z3316 u96 96) u112 112),Z5396⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z6083 u44 44) u70 70),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1282 u90 90),(R (R (R Z6957 u70 70) u88 88) u118 118),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u113 Z2527 113),Z3794⟩,⟨⟨Z349,(R (R Z6222 u82 82) u116 116),Z349,Z349⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z7161 u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,Z2859,Z4796⟩,⟨⟨Z710,Z6519,Z710,Z710⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z7459 u118 118),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,Z3177,(R Z5057 u20 20)⟩,⟨⟨Z1048,(R Z6711 u118 118),Z1048,Z1048⟩,⟨Z2241,(R (R Z7724 u44 44) u116 116),Z2241,Z2241⟩,Z3452,Z5502⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6115 u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 (R u26 Z1300 26) 28),(R (R Z7036 u70 70) u118 118),(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,(R u49 Z2546 49),Z3873⟩,⟨⟨(R u65 Z441 65),(R Z6294 u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7202 u82 82) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2955 113),(R (R Z4913 u12 12) u76 76)⟩,⟨⟨(R u79 Z746 79),(R Z6562 u118 118),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2131,(R Z7521 u88 88),Z2131,Z2131⟩,Z3226,(R Z5174 u112 112)⟩,⟨⟨Z1078,(R Z6796 u88 88),Z1078,Z1078⟩,⟨Z2344,Z7765,Z2344,Z2344⟩,Z3521,(R Z5845 u60 60)⟩⟩,⟨⟨⟨Z179,(R Z6158 u116 116),Z179,Z179⟩,⟨(R Z1470 u31 31),(R Z7085 u88 88),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u113 Z2635 113),(R (R Z4092 u12 12) u76 76)⟩,⟨⟨Z512,(R Z6368 u88 88),Z512,Z512⟩,⟨(R u36 Z1822 36),(R Z7226 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z3015 u90 90),(R (R Z4937 u12 12) u76 76)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z6610 u44 44),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2164,(R Z7545 u88 88),Z2164,Z2164⟩,(R u127 Z3255 127),(R Z5219 u20 20)⟩,⟨⟨Z1094,(R (R Z6887 u70 70) u88 88),Z1094,Z1094⟩,⟨(R Z2372 u38 38),(R (R Z7848 u44 44) u118 118),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3632,(R Z5963 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6048 u70 70) u88 88),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1181,(R Z6935 u70 70),Z1181,Z1181⟩,(R u127 (R u79 Z2447 79) 127),Z3745⟩,⟨⟨(R Z273 u38 38),(R Z6200 u82 82),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z7126 u118 118),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,(R u63 Z2815 63),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z669,Z6418,Z669,Z669⟩,⟨(R Z2001 u40 40),(R (R Z7288 u82 82) u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3124,(R (R (R Z5000 u12 12) u60 60) u76 76)⟩,⟨⟨Z964,(R Z6687 u44 44),Z964,Z964⟩,⟨Z2186,Z7604,Z2186,Z2186⟩,Z3322,Z5405⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6091 u70 70) u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1287,(R (R Z6990 u70 70) u118 118),Z1287,Z1287⟩,(R u113 Z2531 113),Z3816⟩,⟨⟨(R Z375 u40 40),(R (R Z6227 u82 82) u118 118),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7165 u44 44) u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2884 u40 40),Z4810⟩,⟨⟨(R Z719 u70 70),Z6536,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2095,(R Z7491 u88 88),Z2095,Z2095⟩,Z3195,Z5094⟩,⟨⟨Z1057,(R (R Z6717 u70 70) u88 88),Z1057,Z1057⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7731 u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3467,(R (R (R Z5648 u27 27) u60 60) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6128,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 (R u26 Z1304 26) 28),(R Z7043 u82 82),(R u28 (R u26 Z1304 26) 28),(R u28 (R u26 Z1304 26) 28)⟩,(R u49 Z2550 49),Z3878⟩,⟨⟨(R u65 Z450 65),(R Z6332 u44 44),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1737 u38 38),(R (R Z7209 u82 82) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2965,(R (R (R Z4919 u12 12) u60 60) u76 76)⟩,⟨⟨(R u79 Z750 79),Z6568,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2136,(R (R Z7526 u44 44) u88 88),Z2136,Z2136⟩,(R u63 Z3235 63),(R Z5179 u112 112)⟩,⟨⟨Z1082,(R (R Z6801 u44 44) u88 88),Z1082,Z1082⟩,⟨Z2349,(R (R Z7788 u44 44) u116 116),Z2349,Z2349⟩,Z3542,(R Z5849 u112 112)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z6168,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1480,(R Z7091 u88 88),Z1480,Z1480⟩,(R u49 Z2706 49),(R (R Z4112 u12 12) u76 76)⟩,⟨⟨(R u79 Z555 79),(R (R Z6382 u44 44) u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1892 u38 38),(R (R Z7246 u82 82) u118 118),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3049 127),(R (R (R Z4948 u12 12) u76 76) u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6616,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2169,(R Z7556 u88 88),Z2169,Z2169⟩,(R u127 Z3260 127),Z5320⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z6895 u70 70),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,Z2381,Z3639,Z5994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6062 u70 70),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1192,(R (R Z6946 u70 70) u88 88),Z1192,Z1192⟩,(R (R Z2479 u40 40) u44 44),Z3758⟩,⟨⟨(R u79 Z328 79),(R Z6211 u82 82),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1518 26),Z7133,(R u26 Z1518 26),(R u26 Z1518 26)⟩,(R u127 Z2840 127),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z689,Z6435,Z689,Z689⟩,⟨(R u104 Z2009 104),(R (R Z7292 u82 82) u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u127 Z3151 127),(R (R Z5039 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z6696 u118 118),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R Z2214 u44 44),(R (R Z7625 u44 44) u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3357,(R Z5450 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6099 u70 70),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 (R u26 Z1292 26) 28),(R (R Z6999 u70 70) u118 118),(R u28 (R u26 Z1292 26) 28),(R u28 (R u26 Z1292 26) 28)⟩,(R u113 Z2535 113),Z3830⟩,⟨⟨(R u104 Z397 104),(R Z6232 u82 82),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z7171 u116 116),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u49 Z2921 49),(R Z4879 u112 112)⟩,⟨⟨(R u15 Z730 15),Z6547,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2108,(R (R Z7498 u88 88) u116 116),Z2108,Z2108⟩,Z3209,Z5101⟩,⟨⟨Z1069,Z6737,Z1069,Z1069⟩,⟨Z2300,Z7755,Z2300,Z2300⟩,Z3493,Z5820⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6139,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1381,(R Z7049 u82 82),Z1381,Z1381⟩,Z2594,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z492,(R Z6342 u118 118),Z492,Z492⟩,⟨Z1791,(R (R (R Z7213 u82 82) u88 88) u118 118),Z1791,Z1791⟩,Z2994,(R (R (R (R Z4924 u12 12) u20 20) u27 27) u76 76)⟩,⟨⟨(R u79 Z754 79),Z6587,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2144,(R Z7530 u88 88),Z2144,Z2144⟩,(R u63 (R Z3247 u31 31) 63),(R Z5187 u112 112)⟩,⟨⟨Z1086,(R Z6805 u88 88),Z1086,Z1086⟩,⟨Z2355,(R Z7817 u118 118),Z2355,Z2355⟩,Z3596,Z5861⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6176 u82 82),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1493,Z7097,Z1493,Z1493⟩,(R u113 Z2739 113),(R Z4190 u20 20)⟩,⟨⟨(R u15 Z621 15),(R (R Z6390 u88 88) u116 116),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1899 102),(R (R Z7254 u82 82) u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3057 127),(R (R Z4958 u12 12) u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6628,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2173,(R (R Z7560 u44 44) u88 88),Z2173,Z2173⟩,(R u63 Z3267 63),(R Z5345 u27 27)⟩,⟨⟨Z1129,(R (R Z6902 u70 70) u82 82),Z1129,Z1129⟩,(R u102 Z2391 102),Z3661,Z6016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6071 u70 70),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1205 u20 20),(R (R Z6953 u70 70) u88 88),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u49 Z2518 49),Z3763⟩,⟨⟨(R u79 Z340 79),(R (R Z6216 u44 44) u82 82),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1535,Z7144,Z1535,Z1535⟩,(R u127 Z2849 127),(R Z4768 u20 20)⟩,⟨⟨Z703,(R Z6442 u118 118),Z703,Z703⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z7406 u44 44) u88 88),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u127 Z3162 127),(R (R Z5050 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R Z6704 u116 116) u118 118),(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z2236,(R Z7692 u44 44),Z2236,Z2236⟩,Z3380,Z5487⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6104 u82 82),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1296 26),(R Z7026 u70 70),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u49 Z2542 49),Z3854⟩,⟨⟨(R u1 Z426 1),Z6263,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7193 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2946 113),Z4902⟩,⟨⟨(R u79 Z742 79),Z6555,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2113,(R (R Z7517 u44 44) u88 88),Z2113,Z2113⟩,Z3219,Z5137⟩,⟨⟨Z1074,(R (R Z6750 u82 82) u88 88),Z1074,Z1074⟩,⟨Z2338,(R (R Z7761 u44 44) u118 118),Z2338,Z2338⟩,Z3500,Z5836⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6150 u44 44),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1390 u92 92),Z7067,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u49 Z2598 49),(R (R Z4060 u12 12) u76 76)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z6362 u88 88),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1814 u100 100),(R Z7218 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3005,(R (R (R (R Z4933 u12 12) u20 20) u76 76) u112 112)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z6599,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2154,(R (R Z7537 u88 88) u118 118),Z2154,Z2154⟩,(R u127 Z3251 127),(R Z5196 u20 20)⟩,⟨⟨Z1090,(R (R Z6875 u44 44) u116 116),Z1090,Z1090⟩,⟨Z2364,(R Z7842 u118 118),Z2364,Z2364⟩,Z3617,(R Z5870 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6182 u82 82),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1499,(R Z7105 u118 118),Z1499,Z1499⟩,(R Z2750 u118 118),Z4681⟩,⟨⟨(R u79 Z646 79),(R Z6398 u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1906 102),(R (R Z7263 u82 82) u118 118),(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3100,(R (R Z4963 u12 12) u76 76)⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R Z6667 u118 118),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z2177,(R (R (R Z7564 u88 88) u116 116) u118 118),Z2177,Z2177⟩,(R u63 (R u32 Z3274 32) 63),Z5358⟩,⟨⟨(R Z1154 u31 31),(R (R Z6907 u70 70) u82 82),(R Z1154 u31 31),(R Z1154 u31 31)⟩,(R Z2397 u112 112),Z3670,(R Z6031 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6040 u70 70),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1177 u88 88),(R (R (R Z6915 u70 70) u82 82) u118 118),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u63 (R u15 Z2421 15) 63),Z3703⟩,⟨⟨(R Z270 u38 38),(R Z6196 u82 82),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u26 Z1507 26),(R Z7123 u44 44),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R Z2779 u38 38),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u79 Z658 79),Z6411,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R (R Z3121 u92 92) u116 116),(R (R (R (R Z4989 u12 12) u27 27) u60 60) u76 76)⟩,⟨⟨Z952,(R (R Z6683 u44 44) u118 118),Z952,Z952⟩,⟨Z2183,(R Z7586 u118 118),Z2183,Z2183⟩,Z3317,(R Z5399 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6084 u44 44) u70 70),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1283 u90 90),(R (R Z6958 u70 70) u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u113 Z2528 113),Z3810⟩,⟨⟨Z353,(R (R Z6223 u82 82) u116 116),Z353,Z353⟩,⟨(R (R Z1549 u90 90) u96 96),Z7162,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,Z2872,Z4801⟩,⟨⟨Z713,(R Z6524 u116 116),Z713,Z713⟩,⟨Z2083,(R (R Z7481 u44 44) u118 118),Z2083,Z2083⟩,Z3183,(R Z5061 u20 20)⟩,⟨⟨Z1051,(R Z6713 u70 70),Z1051,Z1051⟩,⟨Z2271,(R Z7726 u44 44),Z2271,Z2271⟩,Z3455,Z5507⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6116 u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 (R u26 Z1301 26) 28),(R (R Z7039 u82 82) u88 88),(R u28 (R u26 Z1301 26) 28),(R u28 (R u26 Z1301 26) 28)⟩,(R u49 Z2547 49),Z3874⟩,⟨⟨(R u65 Z446 65),Z6311,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7204 u82 82) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2956 113),(R (R Z4916 u12 12) u76 76)⟩,⟨⟨(R u79 Z747 79),(R Z6563 u118 118),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2133,(R Z7522 u88 88),Z2133,Z2133⟩,(R Z3227 u118 118),(R Z5176 u60 60)⟩,⟨⟨Z1079,(R Z6797 u88 88),Z1079,Z1079⟩,⟨Z2345,(R (R Z7766 u116 116) u118 118),Z2345,Z2345⟩,Z3524,Z5846⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z6160 u116 116),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1471 u31 31),(R Z7086 u88 88),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u113 Z2636 113),(R (R Z4098 u12 12) u76 76)⟩,⟨⟨(R u15 Z525 15),(R Z6371 u88 88),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u36 Z1828 36),(R (R Z7243 u44 44) u82 82),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R Z3016 u90 90),(R (R (R Z4939 u12 12) u27 27) u76 76)⟩,⟨⟨(R u79 Z786 79),(R Z6611 u44 44),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2165,(R (R Z7552 u44 44) u88 88),Z2165,Z2165⟩,(R u127 Z3257 127),(R (R Z5244 u20 20) u27 27)⟩,⟨⟨Z1095,(R Z6888 u70 70),Z1095,Z1095⟩,⟨(R Z2373 u38 38),(R (R Z7849 u116 116) u118 118),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3633,(R Z5964 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6050 u70 70),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1184 32),(R Z6937 u70 70),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R (R Z2475 u40 40) u44 44),Z3746⟩,⟨⟨(R u15 Z308 15),(R Z6202 u82 82),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z7127,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,(R u63 Z2826 63),(R (R (R Z4747 u12 12) u76 76) u112 112)⟩,⟨⟨Z671,Z6428,Z671,Z671⟩,⟨(R Z2002 u40 40),(R Z7289 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3127 63),(R (R (R Z5032 u12 12) u76 76) u112 112)⟩,⟨⟨Z966,(R Z6688 u44 44),Z966,Z966⟩,⟨Z2187,Z7611,Z2187,Z2187⟩,Z3324,(R Z5408 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6092 u70 70) u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 (R u26 Z1289 26) 28),(R Z6995 u70 70),(R u28 (R u26 Z1289 26) 28),(R u28 (R u26 Z1289 26) 28)⟩,(R u113 Z2532 113),Z3817⟩,⟨⟨(R Z377 u40 40),(R (R Z6228 u82 82) u118 118),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7166 u44 44),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z4811 u60 60)⟩,⟨⟨(R Z721 u70 70),Z6538,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z2104,(R Z7492 u88 88),Z2104,Z2104⟩,Z3197,Z5096⟩,⟨⟨Z1058,(R (R Z6729 u70 70) u118 118),Z1058,Z1058⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z7732 u118 118),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3488,(R (R Z5650 u27 27) u60 60)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6131,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1306 26),(R Z7044 u82 82),(R u26 Z1306 26),(R u26 Z1306 26)⟩,(R u49 Z2551 49),Z3879⟩,⟨⟨(R u65 Z452 65),Z6335,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u102 Z1755 102),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u26 Z2984 26),(R (R Z4920 u12 12) u76 76)⟩,⟨⟨(R u79 Z751 79),Z6571,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2141,(R Z7527 u88 88),Z2141,Z2141⟩,(R u63 Z3238 63),(R Z5183 u112 112)⟩,⟨⟨Z1083,(R Z6802 u88 88),Z1083,Z1083⟩,⟨Z2351,(R (R Z7789 u44 44) u118 118),Z2351,Z2351⟩,Z3546,(R Z5852 u60 60)⟩⟩,⟨⟨⟨Z194,(R Z6170 u82 82),Z194,Z194⟩,⟨Z1481,(R (R Z7092 u88 88) u116 116),Z1481,Z1481⟩,(R u49 Z2707 49),(R (R (R Z4116 u12 12) u60 60) u76 76)⟩,⟨⟨(R u79 Z556 79),(R (R Z6384 u44 44) u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1893 u38 38),(R Z7247 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3050 127),(R (R Z4949 u12 12) u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6619 u116 116),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2170,(R (R Z7557 u44 44) u88 88),Z2170,Z2170⟩,(R u127 Z3261 127),Z5322⟩,⟨⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R Z6896 u44 44) u70 70),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,(R u102 Z2382 102),Z3641,Z5999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6063 u70 70),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1196 32),(R (R Z6948 u70 70) u88 88),(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u49 Z2509 49),Z3759⟩,⟨⟨(R u79 Z331 79),(R Z6212 u82 82),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1519 26),Z7136,(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u127 Z2841 127),Z4753⟩,⟨⟨Z690,Z6436,Z690,Z690⟩,⟨(R u104 Z2010 104),(R Z7310 u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u127 Z3152 127),(R (R (R Z5040 u12 12) u60 60) u76 76)⟩,⟨⟨(R (R (R (R Z1018 u82 82) u88 88) u92 92) u116 116),Z6699,(R (R (R (R Z1018 u82 82) u88 88) u92 92) u116 116),(R (R (R (R Z1018 u82 82) u88 88) u92 92) u116 116)⟩,⟨Z2217,(R Z7626 u44 44),Z2217,Z2217⟩,Z3372,Z5451⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6100 u70 70),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1293 26),(R Z7000 u70 70),(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R u113 Z2536 113),Z3831⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z6242,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u32 (R u28 Z1624 28) 32),(R Z7172 u118 118),(R u32 (R u28 Z1624 28) 32),(R u32 (R u28 Z1624 28) 32)⟩,(R u49 Z2932 49),(R Z4885 u112 112)⟩,⟨⟨(R u15 Z734 15),Z6548,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2109,(R (R Z7499 u88 88) u118 118),Z2109,Z2109⟩,Z3210,(R Z5115 u27 27)⟩,⟨⟨Z1070,(R Z6746 u118 118),Z1070,Z1070⟩,⟨Z2313,Z7758,Z2313,Z2313⟩,Z3495,(R Z5824 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6140,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1382,(R (R Z7050 u82 82) u116 116),Z1382,Z1382⟩,(R u49 Z2595 49),(R (R Z4052 u12 12) u76 76)⟩,⟨⟨Z503,Z6347,Z503,Z503⟩,⟨Z1808,(R (R Z7214 u82 82) u88 88),Z1808,Z1808⟩,Z2997,(R (R (R Z4925 u12 12) u20 20) u76 76)⟩,⟨⟨(R u79 Z755 79),Z6588,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2145,(R (R Z7534 u44 44) u88 88),Z2145,Z2145⟩,(R u127 Z3248 127),(R Z5189 u112 112)⟩,⟨⟨Z1087,(R Z6834 u44 44),Z1087,Z1087⟩,⟨Z2358,(R (R Z7835 u44 44) u118 118),Z2358,Z2358⟩,Z3613,(R Z5863 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6178 u82 82) u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1495,Z7098,Z1495,Z1495⟩,(R u113 Z2743 113),(R Z4194 u20 20)⟩,⟨⟨(R u15 Z622 15),(R (R Z6394 u88 88) u118 118),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1900 102),(R (R Z7255 u82 82) u118 118),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3061 127),(R (R Z4959 u12 12) u76 76)⟩,⟨⟨(R Z887 u20 20),(R Z6656 u44 44),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2174,(R (R Z7561 u88 88) u116 116),Z2174,Z2174⟩,(R u63 (R u32 Z3268 32) 63),(R Z5349 u27 27)⟩,⟨⟨Z1130,(R (R (R Z6903 u70 70) u82 82) u88 88),Z1130,Z1130⟩,(R u102 Z2392 102),Z3665,(R Z6023 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6079 u70 70),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,(R (R (R Z6954 u44 44) u70 70) u88 88),Z1235,Z1235⟩,(R u49 Z2524 49),Z3764⟩,⟨⟨(R u79 Z341 79),(R Z6218 u82 82),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1536,Z7151,Z1536,Z1536⟩,(R u127 Z2850 127),(R Z4769 u20 20)⟩,⟨⟨Z704,Z6448,Z704,Z704⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z7408 u88 88) u116 116),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u127 Z3164 127),(R (R (R (R Z5052 u12 12) u60 60) u76 76) u112 112)⟩,⟨⟨(R (R (R (R Z1022 u82 82) u88 88) u92 92) u116 116),(R Z6706 u116 116),(R (R (R (R Z1022 u82 82) u88 88) u92 92) u116 116),(R (R (R (R Z1022 u82 82) u88 88) u92 92) u116 116)⟩,⟨Z2237,(R Z7695 u118 118),Z2237,Z2237⟩,Z3392,(R Z5490 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6106,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1297 26),(R (R (R Z7028 u44 44) u70 70) u116 116),(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u49 Z2543 49),Z3861⟩,⟨⟨(R u65 Z434 65),Z6280,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7197 u44 44) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2947 113),(R (R (R Z4904 u12 12) u20 20) u76 76)⟩,⟨⟨(R u79 Z743 79),Z6556,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2116,(R Z7518 u88 88),Z2116,Z2116⟩,Z3222,Z5167⟩,⟨⟨Z1075,(R (R Z6759 u44 44) u82 82),Z1075,Z1075⟩,⟨Z2339,(R Z7762 u44 44),Z2339,Z2339⟩,Z3501,(R Z5839 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z6152 u44 44),Z141,Z141⟩,⟨(R Z1392 u92 92),(R Z7068 u88 88),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u113 Z2632 113),(R (R Z4062 u12 12) u76 76)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6363 u88 88),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1815 u100 100),(R (R Z7222 u44 44) u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3008,(R (R (R Z4934 u12 12) u20 20) u76 76)⟩,⟨⟨(R u15 Z762 15),Z6600,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2155,(R Z7538 u88 88),Z2155,Z2155⟩,(R u127 Z3252 127),(R Z5203 u20 20)⟩,⟨⟨Z1091,(R (R Z6876 u44 44) u118 118),Z1091,Z1091⟩,⟨Z2367,(R (R Z7843 u44 44) u116 116),Z2367,Z2367⟩,Z3618,(R Z5955 u70 70)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z6184 u82 82),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1500,Z7118,Z1500,Z1500⟩,Z2768,(R Z4701 u60 60)⟩,⟨⟨(R u79 Z647 79),(R Z6399 u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1907 102),(R Z7264 u82 82),(R u102 Z1907 102),(R u102 Z1907 102)⟩,Z3109,(R (R (R Z4964 u12 12) u60 60) u76 76)⟩,⟨⟨Z948,(R Z6675 u44 44),Z948,Z948⟩,⟨Z2178,(R (R Z7565 u88 88) u116 116),Z2178,Z2178⟩,(R u127 Z3291 127),(R Z5359 u112 112)⟩,⟨⟨Z1167,(R (R Z6908 u70 70) u82 82),Z1167,Z1167⟩,Z2401,Z3684,(R Z6032 u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19354 ok19354)
