import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s26675 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 878301994170105896) (lf 90117) (lf 90117)) (node (lf 6862972516324592599178) (lf 8855256902879259574312) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 104576584825608357357961242) (lf 945863680263340100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 8707746001783609655338) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7453250302387237781643) (lf 138551552344160) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825655833) (lf 837765194645454894) (lf 3825655833) (lf 3825655833)) (node (lf 1597603) (lf 945837295004172300) (lf 1597603) (lf 1597603)) (node (lf 3375377) (lf 9003002007648207601732) (lf 3375377) (lf 3375377))) (node (node (lf 116558232961156) (lf 85768349646872) (lf 116558232961156) (lf 116558232961156)) (node (lf 47834057990151) (lf 9298276023513268551766) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980484331) (lf 93468420866090) (lf 16980484331) (lf 16980484331)) (lf 3342661)) (node (node (lf 86441664369572614215221262) (lf 9297915703657241051164) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 133605361361107) (lf 122607492284452) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028069) (lf 801731996492808228) (lf 139104933028069) (lf 139104933028069)) (lf 3375481))) (node (node (node (lf 1335431) (lf 11543511107) (lf 1335431) (lf 1335431)) (node (lf 131403384938639) (lf 837765199745728558) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718605853) (lf 122610043633734) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 1062957271447273520) (lf 1056891) (lf 1056891))) (node (node (lf 10537246853) (lf 7822122127965194256400) (lf 10537246853) (lf 10537246853)) (node (lf 11585104751532957843482) (lf 8855274924974350483510) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 134156258156740) (lf 828739301008605196) (lf 134156258156740) (lf 134156258156740)) (node (lf 3522845) (lf 1062970472834891868) (lf 3522845) (lf 3522845))) (node (node (lf 153933775577110) (lf 11543511064) (lf 153933775577110) (lf 153933775577110)) (node (lf 12175328519691862294538) (lf 76972189679628) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194347) (lf 134150351650864) (lf 16175194347) (lf 16175194347)) (lf 3440975)) (node (node (lf 6509830169) (lf 8043564128240474112028) (lf 6509830169) (lf 6509830169)) (node (lf 121510599237843) (lf 882796792805621798) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712130791) (lf 882806686598234148) (lf 16712130791) (lf 16712130791)) (lf 3441023))) (node (node (node (lf 13221666949) (lf 878304194132918326) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 1135007173199233078) (lf 3959873587) (lf 3959873587)) (node (lf 14832803997) (lf 1062972121162809418) (lf 14832803997) (lf 14832803997)) (node (lf 2056431) (lf 9002839868166017318962) (lf 2056431) (lf 2056431))) (node (node (lf 13892706439) (lf 1135001673762045968) (lf 13892706439) (lf 13892706439)) (node (lf 1417373) (lf 963872581281824826) (lf 1417373) (lf 1417373)) (node (lf 7584161893) (lf 8707745985290935238668) (lf 7584161893) (lf 7584161893)) (lf 3309867)) (node (node (lf 12550627467) (lf 927843783054671896) (lf 12550627467) (lf 12550627467)) (node (lf 1810573) (lf 122604942589964) (lf 1810573) (lf 1810573)) (node (lf 13577312605488510992432) (lf 1062950677062189112) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3391835)) (node (node (lf 88859811120682653817520134) (lf 8043735265026314502172) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510330671253) (lf 107758515421232) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710125199416) (lf 118761349333028) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 107214597963800))) (node (node (node (lf 9664774276) (lf 963886881576763476) (lf 9664774276) (lf 9664774276)) (node (lf 93696104730989123407855654) (lf 117659287683158) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 876647) (lf 122610311299164) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 118759604682808) (lf 17249018097) (lf 17249018097))) (node (node (lf 5570256915) (lf 9150566924451595370512) (lf 5570256915) (lf 5570256915)) (node (lf 680003) (lf 9298276019115222040654) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 101165002326052) (lf 15906726091) (lf 15906726091)) (lf 3408183)) (node (node (lf 10805813389) (lf 1135024762163740696) (lf 10805813389) (lf 10805813389)) (node (lf 16174932113) (lf 111060607295562) (lf 16174932113) (lf 16174932113)) (node (lf 16577880243) (lf 1098989369685868618) (lf 16577880243) (lf 16577880243)) (lf 3211625)) (node (node (lf 57727649128487) (lf 9298275991627431346204) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311441649815) (lf 122610043469874) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615707) (lf 882796793409601574) (lf 8389615707) (lf 8389615707)) (lf 94568469520412)))) (node (node (node (node (lf 90119) (lf 107214062059566) (lf 90119) (lf 90119)) (node (lf 8633913991695749628042) (lf 9150422822457658785832) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138003407790235) (lf 990899676537126980) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025499227553884) (lf 909820590197129258) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 9887580933094851559428) (lf 702640708586242064) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3825541145) (lf 9150512897748741242926) (lf 3825541145) (lf 3825541145)) (node (lf 7852597349) (lf 1062930885316018188) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 8117477228414757322822) (lf 3522833) (lf 3522833))) (node (node (lf 3691192343) (lf 94569274605592) (lf 3691192343) (lf 3691192343)) (node (lf 963883583311200390) (lf 9298239996915272777818) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132507057823917) (lf 909820593149919274) (lf 132507057823917) (lf 132507057823917)) (lf 3293511)) (node (node (lf 1826977) (lf 927836091707932700) (lf 1826977) (lf 1826977)) (node (lf 8929206034056162730178) (lf 111057050353700) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040563618513108) (lf 118758396182564) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3473785))) (node (node (node (lf 1597579) (lf 136350985904248) (lf 1597579) (lf 1597579)) (node (lf 130853629116558) (lf 981880387821846574) (lf 130853629116558) (lf 130853629116558)) (node (lf 68725718556701) (lf 1062958370959122502) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 118760812396592) (lf 1007735) (lf 1007735))) (node (node (lf 1171471) (lf 9297861653864642740240) (lf 1171471) (lf 1171471)) (node (lf 12550758555) (lf 9298113876334496874550) (lf 12550758555) (lf 12550758555)) (node (lf 7047274567) (lf 118756651433996) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 1099008065946943596) (lf 3490079) (lf 3490079))) (node (node (lf 153935386247193) (lf 819750793317302296) (lf 153935386247193) (lf 153935386247193)) (node (lf 15772377291) (lf 882782499154460684) (lf 15772377291) (lf 15772377291)) (node (lf 16040943823) (lf 945853788215459890) (lf 16040943823) (lf 16040943823)) (lf 3227987)) (node (node (lf 1319057) (lf 9297942725255005323292) (lf 1319057) (lf 1319057)) (node (lf 134705007206611) (lf 1004423674323501094) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880247) (lf 101162049536036) (lf 16577880247) (lf 16577880247)) (lf 94567663951888))) (node (node (node (lf 1171591) (lf 1080971125167358006) (lf 1171591) (lf 1171591)) (node (lf 1089971177395601554) (lf 102266124894266) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778331) (lf 990907373118521426) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 9002902918560800620594) (lf 1958111) (lf 1958111))) (node (node (lf 1224996691971784716) (lf 9150404794865009737744) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 138550948757660) (lf 1135009369001033786) (lf 138550948757660) (lf 138550948757660)) (node (lf 66528037642281) (lf 972892977628856332) (lf 66528037642281) (lf 66528037642281)) (lf 3457327)) (node (node (lf 1286173) (lf 102261024309272) (lf 1286173) (lf 1286173)) (node (lf 1695823) (lf 1099000914021089292) (lf 1695823) (lf 1695823)) (node (lf 17248952557) (lf 118760410349636) (lf 17248952557) (lf 17248952557)) (lf 3318163)) (node (node (lf 100616656707719) (lf 9298113862040845713436) (lf 100616656707719) (lf 100616656707719)) (node (lf 8117540287063797563540) (lf 122609640030256) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303956283609) (lf 129749620686884) (lf 141303956283609) (lf 141303956283609)) (lf 117660831105048))) (node (node (node (lf 11275468932) (lf 1117009268907638868) (lf 11275468932) (lf 11275468932)) (node (lf 101717107957911) (lf 1080983768879988826) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892581) (lf 129749620686943) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 1062950674377801784) (lf 3219847) (lf 3219847))) (node (node (lf 12013707411) (lf 1134986279256850448) (lf 12013707411) (lf 12013707411)) (node (lf 1728707) (lf 981901273442500692) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 115458653700132) (lf 16846250187) (lf 16846250187)) (lf 3359035)) (node (node (lf 14832345229) (lf 136347495694360) (lf 14832345229) (lf 14832345229)) (node (lf 50033618231379) (lf 14967046292) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 1098993767732379730) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3260781)) (node (node (lf 57728185999397) (lf 927836092513239080) (lf 57728185999397) (lf 57728185999397)) (node (lf 9076798002144061571222) (lf 1098976173398679602) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599019) (lf 1098969576328986662) (lf 16980599019) (lf 16980599019)) (lf 878304192388087836)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113262785298510) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 8855401018067335692328) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029609626) (lf 1062957271447494724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180253) (lf 828760191729549360) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1206980094371930116) (lf 79171279847440) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 16711622839) (lf 9298122879135705120814) (lf 16711622839) (lf 16711622839)) (node (lf 7315693637) (lf 828739301008506892) (lf 7315693637) (lf 7315693637)) (node (lf 3473689) (lf 990910678834053194) (lf 3473689) (lf 3473689))) (node (node (lf 5838921751) (lf 1134999473395925016) (lf 5838921751) (lf 5838921751)) (node (lf 7047012421) (lf 1135043453861691488) (lf 7047012421) (lf 7047012421)) (node (lf 15906676909) (lf 101165002326064) (lf 15906676909) (lf 15906676909)) (lf 3490121)) (node (node (lf 1237135) (lf 94568469757980) (lf 1237135) (lf 1237135)) (node (lf 8929206034056095482002) (lf 14967046180) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135041812513980628) (lf 97859890708516) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 3375485))) (node (node (node (lf 1089541) (lf 837765199141748782) (lf 1089541) (lf 1089541)) (node (lf 62125695688721) (lf 1135002775152721966) (lf 62125695688721) (lf 62125695688721)) (node (lf 12839492372788973043740) (lf 1004418179181199434) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974943) (lf 120960775323696) (lf 974943) (lf 974943))) (node (node (lf 5301985295) (lf 837764098355052560) (lf 5301985295) (lf 5301985295)) (node (lf 138001260109979) (lf 1116992771199860790) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 801717706465624076) (lf 16040911047) (lf 16040911047)) (lf 3227941)) (node (node (lf 3959644171) (lf 95663954444312) (lf 3959644171) (lf 3959644171)) (node (lf 1810635) (lf 909804096918732812) (lf 1810635) (lf 1810635)) (node (lf 16040714415) (lf 1098976175546335282) (lf 16040714415) (lf 16040714415)) (lf 3391829)) (node (node (lf 1368227) (lf 9150404801462079504412) (lf 1368227) (lf 1368227)) (node (lf 134704470319253) (lf 882798991828877354) (lf 134704470319253) (lf 134704470319253)) (node (lf 2039929) (lf 107759119400996) (lf 2039929) (lf 2039929)) (lf 107212048171024))) (node (node (node (lf 11208351879) (lf 981891933633462330) (lf 11208351879) (lf 11208351879)) (node (lf 7852204083) (lf 1080977171810222158) (lf 7852204083) (lf 7852204083)) (node (lf 1827031) (lf 1098993765584724050) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 9003074055346641010738) (lf 8658067569) (lf 8658067569))) (node (node (lf 9731956877) (lf 9150422809263519252496) (lf 9731956877) (lf 9731956877)) (node (lf 1515681) (lf 954876377143345230) (lf 1515681) (lf 1515681)) (node (lf 7449976939) (lf 1098997065730392076) (lf 7449976939) (lf 7449976939)) (lf 3244337)) (node (node (lf 86322065875085) (lf 113256140750872) (lf 86322065875085) (lf 86322065875085)) (node (lf 13893198023) (lf 14966489136) (lf 13893198023) (lf 13893198023)) (node (lf 7852679251) (lf 1098986071150985284) (lf 7852679251) (lf 7852679251)) (lf 3473761)) (node (node (lf 8486285992611741450374) (lf 8855419025868775440412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9003002018649834291348) (lf 129749620613168) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153058410315284696) (lf 828753594659766310) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 131948912074776))) (node (node (node (lf 5033271307) (lf 1117010368419266646) (lf 5033271307) (lf 5033271307)) (node (lf 100617327796375) (lf 136350985551968) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876131) (lf 1099008059235991647) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 909834883848290372) (lf 3285391) (lf 3285391))) (node (node (lf 12013756563) (lf 94568469200920) (lf 12013756563) (lf 12013756563)) (node (lf 15369674949) (lf 1135023662652194900) (lf 15369674949) (lf 15369674949)) (node (lf 68727060930667) (lf 129752305074212) (lf 68727060930667) (lf 68727060930667)) (lf 3522875)) (node (node (lf 778273) (lf 1135043453861691416) (lf 778273) (lf 778273)) (node (lf 102158438020456222141603906) (lf 14966489192) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389599349) (lf 134154915315828) (lf 8389599349) (lf 8389599349)) (lf 3441009)) (node (node (lf 1400875) (lf 94569275064360) (lf 1400875) (lf 1400875)) (node (lf 14564376788) (lf 1004413779926663224) (lf 14564376788) (lf 14564376788)) (node (lf 16846315707) (lf 118758664699946) (lf 16846315707) (lf 16846315707)) (lf 107212853477404)))) (node (node (node (node (lf 1335429) (lf 117660831809622) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122137102) (lf 9150666016837537234984) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 68725987057755) (lf 909835982755938374) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050861) (lf 1098979471933243440) (lf 17249050861) (lf 17249050861))) (node (node (lf 9731940485) (lf 774704907478597648) (lf 9731940485) (lf 9731940485)) (node (lf 1531963) (lf 1116988373153349678) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 747674510937079820) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 1062960569982451786) (lf 3391773) (lf 3391773))) (node (node (lf 14429642887) (lf 113261241024536) (lf 14429642887) (lf 14429642887)) (node (lf 1663051) (lf 81373256474636) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 115458653700144) (lf 7584211051) (lf 7584211051)) (lf 3260747)) (node (node (lf 2214830105) (lf 6715398554930970476572) (lf 2214830105) (lf 2214830105)) (node (lf 64327135158341) (lf 129749620613156) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 14495907876) (lf 8121147447) (lf 8121147447)) (lf 3539325))) (node (node (node (lf 1155205) (lf 107214061436974) (lf 1155205) (lf 1155205)) (node (lf 11216124826914795094032) (lf 981884785868357686) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16980353243) (lf 1004423676739420234) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 1098999263142838320) (lf 2105591) (lf 2105591))) (node (node (lf 13892722831) (lf 981879286431170576) (lf 13892722831) (lf 13892722831)) (node (lf 2072763) (lf 9298276005921082507318) (lf 2072763) (lf 2072763)) (node (lf 15503777959) (lf 9002839847275296391180) (lf 15503777959) (lf 15503777959)) (lf 3211559)) (node (node (lf 12550643867) (lf 837769590141796376) (lf 12550643867) (lf 12550643867)) (node (lf 1810629) (lf 122610043158540) (lf 1810629) (lf 1810629)) (node (lf 62129856913457) (lf 945857086750343224) (lf 62129856913457) (lf 62129856913457)) (lf 3424599)) (node (node (lf 10773348921001831055364) (lf 9150422815860589019164) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 134704738771141) (lf 1004423674591936554) (lf 134704738771141) (lf 134704738771141)) (node (lf 13872528070710259515496) (lf 108858631045156) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 11543273496))) (node (node (node (lf 13356032135) (lf 113260637192270) (lf 13356032135) (lf 13356032135)) (node (lf 169332575764530) (lf 116559776055380) (lf 169332575764530) (lf 169332575764530)) (node (lf 12987084341976450695200) (lf 129756868477023) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 972886383511781432) (lf 8657969249) (lf 8657969249))) (node (node (lf 10805715085) (lf 9150539902853831098384) (lf 10805715085) (lf 10805715085)) (node (lf 1597507) (lf 1080977167783559246) (lf 1597507) (lf 1597507)) (node (lf 8255266891) (lf 91269397528612) (lf 8255266891) (lf 8255266891)) (lf 3391797)) (node (node (lf 14832345243) (lf 1080980466318344216) (lf 14832345243) (lf 14832345243)) (node (lf 16040714383) (lf 107762072412228) (lf 16040714383) (lf 16040714383)) (node (lf 16846332147) (lf 1098987170662613062) (lf 16846332147) (lf 16846332147)) (lf 3162467)) (node (node (lf 26940786663461) (lf 1116978477548699676) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311441748167) (lf 882803389875388466) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315055288) (lf 8707664934791293583398) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 138546787147800))) (node (node (node (lf 13624254603) (lf 1117012562409111587) (lf 13624254603) (lf 13624254603)) (node (lf 1107986675685277846) (lf 1135043457082949752) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1892515) (lf 801722106928054284) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 118760409989188) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670533) (lf 927827290380009496) (lf 117108525670533) (lf 117108525670533)) (node (lf 6912860231) (lf 981902372954128470) (lf 6912860231) (lf 6912860231)) (node (lf 1639378441600868452) (lf 118758397083686) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3195205)) (node (node (lf 188431) (lf 6862945485923151052828) (lf 188431) (lf 188431)) (node (lf 102158438020456222074355730) (lf 134155385077876) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187077582389332) (lf 129752305074280) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3539313)) (node (node (lf 129204361732267) (lf 6862972514117985091624) (lf 129204361732267) (lf 129204361732267)) (node (lf 1794139) (lf 891820484734795844) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 7453313361573549899818) (lf 2072701) (lf 2072701)) (lf 1135014318951071772))))) (node (node (node (node (node (lf 155653) (lf 963877533915988008) (lf 155653) (lf 155653)) (node (lf 8633913991695816810658) (lf 9297978760649094119464) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 104576584825608357357895706) (lf 1004418178778546244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419804) (lf 7453376411968333201450) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1155085) (lf 1117024662070427760) (lf 1155085) (lf 1155085)) (node (lf 8120639543) (lf 9150422825756193669166) (lf 8120639543) (lf 8120639543)) (node (lf 8929278100447367282850) (lf 118757189058572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 1062957271447568452) (lf 3440913) (lf 3440913))) (node (node (lf 954848892909928580) (lf 1080949679992307736) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 98531217821735768159698950) (lf 1080983764853325914) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726061) (lf 801734202092830762) (lf 15906726061) (lf 15906726061)) (lf 3162439)) (node (node (lf 1319067) (lf 783720903631814684) (lf 1319067) (lf 1319067)) (node (lf 120410819158163) (lf 107758515421220) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028053) (lf 828753594659684388) (lf 139104933028053) (lf 139104933028053)) (lf 3408249))) (node (node (node (lf 1597575) (lf 13087637600) (lf 1597575) (lf 1597575)) (node (lf 96218677297294) (lf 927837192293302318) (lf 96218677297294) (lf 96218677297294)) (node (lf 68725987057749) (lf 1004423676470984774) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056887) (lf 118760543928368) (lf 1056887) (lf 1056887))) (node (node (lf 11610988677) (lf 8043483056850111528976) (lf 11610988677) (lf 11610988677)) (node (lf 12550824107) (lf 927841585239539766) (lf 12550824107) (lf 12550824107)) (node (lf 1892455) (lf 882782497342357516) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 1098999269853921372) (lf 3359007) (lf 3359007))) (node (node (lf 1261038684137005078) (lf 131952938975256) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 14698537163) (lf 122604942131212) (lf 14698537163) (lf 14698537163)) (node (lf 16175194343) (lf 828760197903614002) (lf 16175194343) (lf 16175194343)) (lf 3457359)) (node (node (lf 6509830161) (lf 783712103512260636) (lf 6509830161) (lf 6509830161)) (node (lf 119311307530437) (lf 1004410480183771174) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130775) (lf 891813885987192868) (lf 16712130775) (lf 16712130775)) (lf 3473791))) (node (node (node (lf 1105927) (lf 954870335600754742) (lf 1105927) (lf 1105927)) (node (lf 133603213631667) (lf 927843789363068986) (lf 133603213631667) (lf 133603213631667)) (node (lf 1135028616763703452) (lf 1098989367538212938) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056415) (lf 972885283597484082) (lf 2056415) (lf 2056415))) (node (node (lf 13892968591) (lf 9150368766067990708240) (lf 13892968591) (lf 13892968591)) (node (lf 2072749) (lf 981886979791339578) (lf 2072749) (lf 2072749)) (node (lf 8121032805) (lf 972886380558991372) (lf 8121032805) (lf 8121032805)) (lf 3326251)) (node (node (lf 14698111115) (lf 954865381221548056) (lf 14698111115) (lf 14698111115)) (node (lf 1941645) (lf 1062926485121916940) (lf 1941645) (lf 1941645)) (node (lf 13577380161132323209264) (lf 1098979474081218616) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3178845)) (node (node (lf 100617059377319) (lf 954848889352650780) (lf 100617059377319) (lf 100617059377319)) (node (lf 134705007206549) (lf 122608700391472) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775554777) (lf 120960775323684) (lf 136905775554777) (lf 136905775554777)) (lf 107214866432024))) (node (node (node (lf 92368641507460) (lf 981901273039798307) (lf 92368641507460) (lf 92368641507460)) (node (lf 93696104730989123407855638) (lf 1080981569856733270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942183) (lf 1062970465587028060) (lf 942183) (lf 942183)) (node (lf 2105593) (lf 1062968271664152632) (lf 2105593) (lf 2105593))) (node (node (lf 5570453523) (lf 9298140877041540218896) (lf 5570453523) (lf 5570453523)) (node (lf 1614019) (lf 8043744303011894837332) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 107762072191012) (lf 15906726059) (lf 15906726059)) (lf 3424567)) (node (node (lf 10537312397) (lf 119853210615832) (lf 10537312397) (lf 10537312397)) (node (lf 1974417) (lf 122609103700042) (lf 1974417) (lf 1974417)) (node (lf 16846315731) (lf 118761349873746) (lf 16846315731) (lf 16846315731)) (lf 3342697)) (node (node (lf 57728185999399) (lf 783720904437121064) (lf 57728185999399) (lf 57728185999399)) (node (lf 118211661586583) (lf 990889780932476978) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 909818391173873702) (lf 8389615675) (lf 8389615675)) (lf 107213927710748)))) (node (node (node (node (lf 155655) (lf 107214598930486) (lf 155655) (lf 155655)) (node (lf 11611234445) (lf 927833888658145320) (lf 11611234445) (lf 11611234445)) (node (lf 9224371956933029675210) (lf 1004423676336767044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025498824900700) (lf 9002920928561263624234) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1206973497100812292) (lf 94567663861776) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8120639513) (lf 954858784957300782) (lf 8120639513) (lf 8120639513)) (node (lf 7047258181) (lf 1098959682335047692) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 990910678565617734) (lf 3375385) (lf 3375385))) (node (node (lf 5838675991) (lf 837761893560287256) (lf 5838675991) (lf 5838675991)) (node (lf 1035941177349128326) (lf 9298276025712291807322) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980517101) (lf 118758665519146) (lf 16980517101) (lf 16980517101)) (lf 3375433)) (node (node (lf 1269911) (lf 954857689472204828) (lf 1269911) (lf 1269911)) (node (lf 8043744303020015894674) (lf 122609103093796) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135043461982863588) (lf 91266444738596) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3506553))) (node (node (node (lf 1335443) (lf 136352529481848) (lf 1335443) (lf 1335443)) (node (lf 1071952929991475342) (lf 95669055127598) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12839492374438441861204) (lf 1062972120894373958) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007727) (lf 1098989367538040880) (lf 1007727) (lf 1007727))) (node (node (lf 1140973579) (lf 774711504548462608) (lf 1140973579) (lf 1140973579)) (node (lf 16845856939) (lf 963870382258569270) (lf 16845856939) (lf 16845856939)) (node (lf 7047274535) (lf 76972793659404) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 1062970465587101788) (lf 3522847) (lf 3522847))) (node (node (lf 1269787) (lf 837765192095219736) (lf 1269787) (lf 1269787)) (node (lf 14698504331) (lf 1004410478438940684) (lf 14698504331) (lf 14698504331)) (node (lf 16040943791) (lf 118759202390066) (lf 16040943791) (lf 16040943791)) (lf 3277139)) (node (node (lf 303139) (lf 7822239228152575868956) (lf 303139) (lf 303139)) (node (lf 121510330785941) (lf 91266445205542) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 909834881834975268) (lf 16577781975) (lf 16577781975)) (lf 94568939913232))) (node (node (node (lf 1237127) (lf 1116999922186387510) (lf 1237127) (lf 1237127)) (node (lf 1089973376418857106) (lf 1080966176693944378) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778327) (lf 1004423677276291154) (lf 778327) (lf 778327)) (node (lf 1153058960071049438) (lf 9002920932959310135346) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1225005489071464462) (lf 9297978747454954586128) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 516155) (lf 9150666026733141884986) (lf 516155) (lf 516155)) (node (lf 7584161833) (lf 990910674673303564) (lf 7584161833) (lf 7584161833)) (lf 3506479)) (node (node (lf 1279039888305635340) (lf 1080966172666970136) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 43435743043599) (lf 9932890148) (lf 43435743043599) (lf 43435743043599)) (node (lf 140753663541484) (lf 990899680093896772) (lf 140753663541484) (lf 140753663541484)) (lf 3375457)) (node (node (lf 127005875314855) (lf 963856088607408156) (lf 127005875314855) (lf 127005875314855)) (node (lf 9003002018649834406036) (lf 14967046192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303956283577) (lf 134148204068900) (lf 141303956283577) (lf 141303956283577)) (lf 119859854393368))) (node (node (node (lf 1138699) (lf 1135023667417153620) (lf 1138699) (lf 1138699)) (node (lf 135802102669491) (lf 1117012565899018330) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925349) (lf 129757338239080) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 8117459212916736180292) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 9298239956233342550032) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 9298140914424935563348) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 14496727076) (lf 16846250155) (lf 16846250155)) (lf 3391803)) (node (node (lf 8117288054694580748428) (lf 138546787385368) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 63228026200147) (lf 120956211945564) (lf 63228026200147) (lf 63228026200147)) (node (lf 2007157) (lf 120960775782492) (lf 2007157) (lf 2007157)) (lf 3309933)) (node (node (lf 57728186064937) (lf 954857690277511208) (lf 57728186064937) (lf 57728186064937)) (node (lf 9076798002144061472918) (lf 882806688410271800) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599003) (lf 9003074048749571244070) (lf 16980599003) (lf 16980599003)) (lf 954870333855924252)))) (node (node (node (node (lf 1106053) (lf 116559776604244) (lf 1106053) (lf 1106053)) (node (lf 26941189349415) (lf 1080956277062631464) (lf 26941189349415) (lf 26941189349415)) (node (lf 9224371956382669815962) (lf 1062972120760156228) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599021) (lf 1098976173398310960) (lf 16980599021) (lf 16980599021))) (node (node (lf 9731940491) (lf 1080943082922508304) (lf 9731940491) (lf 9731940491)) (node (lf 136901614297257) (lf 981880382721572910) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315693605) (lf 118756651335692) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 118760812642378) (lf 3490073) (lf 3490073))) (node (node (lf 12282159251) (lf 95669054717976) (lf 12282159251) (lf 12282159251)) (node (lf 22012280900) (lf 9298276037806919712880) (lf 22012280900) (lf 22012280900)) (node (lf 16980484269) (lf 107762072191024) (lf 16980484269) (lf 16980484269)) (lf 3162443)) (node (node (lf 1826959) (lf 1080958479038808092) (lf 1826959) (lf 1826959)) (node (lf 1744981) (lf 120952655151140) (lf 1744981) (lf 1744981)) (node (lf 1135043461982748884) (lf 101158828245028) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 3391869))) (node (node (node (lf 2483134469) (lf 963865988708352046) (lf 2483134469) (lf 2483134469)) (node (lf 62125695639569) (lf 837769597792239670) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832853205) (lf 118760812568650) (lf 14832853205) (lf 14832853205)) (node (lf 909407) (lf 14496366640) (lf 909407) (lf 909407))) (node (node (lf 9731956875) (lf 927836090902626320) (lf 9731956875) (lf 9731956875)) (node (lf 1126002723126591642) (lf 1135007169977778230) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16040911015) (lf 8707664920497642422284) (lf 16040911015) (lf 16040911015)) (lf 3309861)) (node (node (lf 6107389979) (lf 1080959575597105176) (lf 6107389979) (lf 6107389979)) (node (lf 1941707) (lf 945832893937762316) (lf 1941707) (lf 1941707)) (node (lf 8855513644349823500462) (lf 882806691967041592) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3424597)) (node (node (lf 1400995) (lf 9297978754052024352796) (lf 1400995) (lf 1400995)) (node (lf 121510599237829) (lf 1004410480452206634) (lf 121510599237829) (lf 121510599237829)) (node (lf 66528440295481) (lf 1062957271447273508) (lf 66528440295481) (lf 66528440295481)) (lf 107212852920344))) (node (node (node (lf 13355835527) (lf 107214866743354) (lf 13355835527) (lf 13355835527)) (node (lf 7852154917) (lf 1117005968829251662) (lf 7852154917) (lf 7852154917)) (node (lf 1827023) (lf 120960775348316) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 972885284000137272) (lf 8658067553) (lf 8658067553))) (node (node (lf 1187983) (lf 9297996761853464100880) (lf 1187983) (lf 1187983)) (node (lf 2105529) (lf 8855392031758801862734) (lf 2105529) (lf 2105529)) (node (lf 8255283307) (lf 1062926485121990668) (lf 8255283307) (lf 8255283307)) (lf 3309873)) (node (node (lf 10537361557) (lf 1080977167783411736) (lf 10537361557) (lf 10537361557)) (node (lf 16040714443) (lf 97866467762226) (lf 16040714443) (lf 16040714443)) (node (lf 7852679219) (lf 118760544567366) (lf 7852679219) (lf 7852679219)) (lf 3490145)) (node (node (lf 8486322021408760414342) (lf 9150566931048665137180) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1761367) (lf 129757338239024) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 118758396264486) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 131954482479128))) (node (node (node (lf 5033517067) (lf 1135024766928781398) (lf 5033517067) (lf 5033517067)) (node (lf 135801968418983) (lf 138550008840288) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 81373255991308) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 972892981386952772) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 783712100156669976) (lf 14161240211) (lf 14161240211)) (node (lf 1026937276495052932) (lf 9150666041026793046100) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1639371844329750628) (lf 134150351650852) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3350935)) (node (node (lf 221207) (lf 774711505353768988) (lf 221207) (lf 221207)) (node (lf 102157552558725185994768402) (lf 129752305074271) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121131109) (lf 120956212019292) (lf 8121131109) (lf 8121131109)) (lf 3457393)) (node (node (lf 10994736874783047434250) (lf 1080958479844114472) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 136354006221012) (lf 122610043519032) (lf 136354006221012) (lf 136354006221012)) (node (lf 16846250203) (lf 93465468076074) (lf 16846250203) (lf 16846250203)) (lf 1080971123422527516)))) (node (node (node (node (lf 1597573) (lf 119859855065178) (lf 1597573) (lf 1597573)) (node (lf 91277957943849737030778894) (lf 9298239969427482083368) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332555816989) (lf 1004413780866187334) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980549869) (lf 909834881834975280) (lf 16980549869) (lf 16980549869))) (node (node (lf 95118293082253) (lf 6420169578360718196752) (lf 95118293082253) (lf 95118293082253)) (node (lf 11584834533905444192282) (lf 1135002771931267118) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16443613413) (lf 7453250294686092181516) (lf 16443613413) (lf 16443613413)) (node (lf 3440925) (lf 1098989367538286666) (lf 3440925) (lf 3440925))) (node (node (lf 14429905047) (lf 116559775957016) (lf 14429905047) (lf 14429905047)) (node (lf 12175328519692063694914) (lf 122605479755788) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211023) (lf 14496727088) (lf 7584211023) (lf 7584211023)) (lf 3293515)) (node (node (lf 2214830097) (lf 6862972507520915324956) (lf 2214830097) (lf 2214830097)) (node (lf 64327672045637) (lf 129757338239012) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896983) (lf 6979715108) (lf 7986896983) (lf 7986896983)) (lf 3359103))) (node (node (node (lf 1220741) (lf 1116988376039227438) (lf 1220741) (lf 1220741)) (node (lf 1369155862660497424) (lf 100067101638710) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14832853149) (lf 111057654505546) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 129749620686896) (lf 2105583) (lf 2105583))) (node (node (lf 11745222795) (lf 94567664451600) (lf 11745222795) (lf 11745222795)) (node (lf 12550774941) (lf 927843784262795322) (lf 12550774941) (lf 12550774941)) (node (lf 1108016365720617126) (lf 972885281047347212) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3227943)) (node (node (lf 14698127515) (lf 100062001020952) (lf 14698127515) (lf 14698127515)) (node (lf 1941701) (lf 990868890211549196) (lf 1941701) (lf 1941701)) (node (lf 62129722695729) (lf 118759605043256) (lf 62129722695729) (lf 62129722695729)) (lf 3473751)) (node (node (lf 1368103) (lf 9297996768450533867548) (lf 1368103) (lf 1368103)) (node (lf 119311307415701) (lf 122606955855914) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872528070710259515448) (lf 1062958370958917668) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 13087637528))) (node (node (node (lf 11342585991) (lf 113262784675918) (lf 11342585991) (lf 11342585991)) (node (lf 169332575764516) (lf 1080980470345105492) (lf 169332575764516) (lf 169332575764516)) (node (lf 12987084341976450695200) (lf 129757339123820) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050873) (lf 972888582535069752) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319057) (lf 9298113855443775946768) (lf 1319057) (lf 1319057)) (node (lf 565315) (lf 1117005965339394126) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 93468420816932) (lf 7181262891) (lf 7181262891)) (lf 3424565)) (node (node (lf 88521223348365) (lf 1135023662652096536) (lf 88521223348365) (lf 88521223348365)) (node (lf 8781650092016033906830) (lf 122608701046852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 118760813002826) (lf 16443662547) (lf 16443662547)) (lf 3260771)) (node (node (lf 31338833174565) (lf 1134992876326617116) (lf 31338833174565) (lf 31338833174565)) (node (lf 135804250415315) (lf 1004410480989077554) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410180837560) (lf 9002812839971183280166) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 138551552344088))) (node (node (node (lf 11476787339) (lf 1117012567442522202) (lf 11476787339) (lf 11476787339)) (node (lf 1107986675685179542) (lf 819750796135940142) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1990891) (lf 828743704692326412) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 1062968272469459012) (lf 3244301) (lf 3244301))) (node (node (lf 85771907383428) (lf 954848888546885656) (lf 85771907383428) (lf 85771907383428)) (node (lf 5302181895) (lf 1117010363385905238) (lf 5302181895) (lf 5302181895)) (node (lf 139104396091627) (lf 91269398069286) (lf 139104396091627) (lf 139104396091627)) (lf 3227973)) (node (node (lf 778263) (lf 756690505747988508) (lf 778263) (lf 778263)) (node (lf 120410953392339) (lf 91265840758820) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028083) (lf 134150351650920) (lf 139104933028083) (lf 139104933028083)) (lf 3277173)) (node (node (lf 102815948431499) (lf 783718700582027304) (lf 102815948431499) (lf 102815948431499)) (node (lf 51133398278219) (lf 1004411581708681284) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084845) (lf 972878685990748202) (lf 68727732084845) (lf 68727732084845)) (lf 94569275613224))))) (node (node (node (node (node (lf 286725) (lf 95669054717987) (lf 286725) (lf 286725)) (node (lf 8633859947400709554314) (lf 837761896110571560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 138003407855819) (lf 118760409915460) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619436) (lf 8707755008982864412714) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 15944059559947) (lf 1135039060579942512) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339772715033) (lf 9297996778346138517550) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876069) (lf 990873291277959180) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 9003074065242245660740) (lf 3457297) (lf 3457297))) (node (node (lf 116558702747780) (lf 1116978477548142616) (lf 116558702747780) (lf 116558702747780)) (node (lf 127008023109831) (lf 1117012562409160794) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104396091621) (lf 828755799857102890) (lf 139104396091621) (lf 139104396091621)) (lf 3211591)) (node (node (lf 1319063) (lf 819749700650844188) (lf 1319063) (lf 1319063)) (node (lf 133605361377491) (lf 122608700391460) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641205973) (lf 882796790993436708) (lf 136905641205973) (lf 136905641205973)) (lf 3424633))) (node (node (node (lf 1204363) (lf 131952939393136) (lf 1204363) (lf 1204363)) (node (lf 130853629149350) (lf 954858790057574446) (lf 130853629149350) (lf 130853629149350)) (node (lf 53332555767837) (lf 108858631249990) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056879) (lf 990900775847247920) (lf 1056879) (lf 1056879))) (node (node (lf 11611119757) (lf 702640713149677584) (lf 11611119757) (lf 11611119757)) (node (lf 12550824091) (lf 7896161326730020814902) (lf 12550824091) (lf 12550824091)) (node (lf 7449944167) (lf 891789696731316236) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 129756868477032) (lf 3440927) (lf 3440927))) (node (node (lf 153935386189846) (lf 136350985551896) (lf 153935386189846) (lf 153935386189846)) (node (lf 15772278987) (lf 801717705861644300) (lf 15772278987) (lf 15772278987)) (node (lf 16175194319) (lf 882803393432158258) (lf 16175194319) (lf 16175194319)) (lf 3490127)) (node (node (lf 10805813393) (lf 8855220867485170778140) (lf 10805813393) (lf 10805813393)) (node (lf 134704738771155) (lf 909818390569893926) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130743) (lf 118759604289572) (lf 16712130743) (lf 16712130743)) (lf 3539327))) (node (node (node (lf 2617368583) (lf 981891933365026870) (lf 2617368583) (lf 2617368583)) (node (lf 837769598262853778) (lf 954865387127341114) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1826911) (lf 1099000918181838922) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 8117450195821876772914) (lf 2023663) (lf 2023663))) (node (node (lf 1187857) (lf 9297942718657935556624) (lf 1187857) (lf 1187857)) (node (lf 2072733) (lf 1080966172667281466) (lf 2072733) (lf 2072733)) (node (lf 7047258153) (lf 8707754992490189996044) (lf 7047258153) (lf 7047258153)) (lf 3359023)) (node (node (lf 14698373275) (lf 963872580610506776) (lf 14698373275) (lf 14698373275)) (node (lf 15906611397) (lf 1062972117002059788) (lf 15906611397) (lf 15906611397)) (node (lf 13577380161132188991536) (lf 909834886801080388) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3244381)) (node (node (lf 96218610196615) (lf 8855392004271011168284) (lf 96218610196615) (lf 96218610196615)) (node (lf 134704470204565) (lf 122608834625584) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775554745) (lf 14496366628) (lf 136905775554745) (lf 136905775554745)) (lf 113262784528408))) (node (node (node (lf 11275387012) (lf 981901280086278228) (lf 11275387012) (lf 11275387012)) (node (lf 93696104730989123407757334) (lf 1117010366875762774) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942187) (lf 1098999263142862940) (lf 942187) (lf 942187)) (node (lf 2105585) (lf 1098997068683182136) (lf 2105585) (lf 2105585))) (node (node (lf 10134659219) (lf 1080943082923098128) (lf 10134659219) (lf 10134659219)) (node (lf 1630403) (lf 963886874932985940) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 108861583835172) (lf 16040943819) (lf 16040943819)) (lf 3506487)) (node (node (lf 121506572181645) (lf 1135026961187029016) (lf 121506572181645) (lf 121506572181645)) (node (lf 16107815056) (lf 115458653806674) (lf 16107815056) (lf 16107815056)) (node (lf 16846315699) (lf 990907376675291218) (lf 16846315699) (lf 16846315699)) (lf 3178861)) (node (node (lf 31339370061861) (lf 819749701456150568) (lf 31339370061861) (lf 31339370061861)) (node (lf 9076798002144061571270) (lf 122607492726834) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255135803) (lf 118758396723238) (lf 8255135803) (lf 8255135803)) (lf 783715955829489692)))) (node (node (node (node (lf 155659) (lf 107214867365946) (lf 155659) (lf 155659)) (node (lf 15906218155) (lf 7896161319033439420456) (lf 15906218155) (lf 15906218155)) (node (lf 8191345281055680184474) (lf 107759119622212) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245805) (lf 118758665158698) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1206980094371930122) (lf 819734300642705424) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 66524279021593) (lf 9150539919346505515054) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047258149) (lf 747674506507878412) (lf 7047258149) (lf 7047258149)) (node (lf 3408153) (lf 118760544206918) (lf 3408153) (lf 3408153))) (node (node (lf 3691175955) (lf 92365419511832) (lf 3691175955) (lf 3691175955)) (node (lf 1035945575395639430) (lf 1117024657037197408) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177901) (lf 1098971777499824170) (lf 16175177901) (lf 16175177901)) (lf 3424585)) (node (node (lf 1269903) (lf 963864888726962204) (lf 1269903) (lf 1269903)) (node (lf 8929188018558074372242) (lf 122609640030244) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982863572) (lf 909820588183601188) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3187075))) (node (node (node (lf 1597587) (lf 819750800632234030) (lf 1597587) (lf 1597587)) (node (lf 26941189333009) (lf 1080959579624177710) (lf 26941189333009) (lf 26941189333009)) (node (lf 12839366271999406669852) (lf 1098987168514957382) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007711) (lf 118761349333040) (lf 1007711) (lf 1007711))) (node (node (lf 3154255887) (lf 783720902826508304) (lf 3154255887) (lf 3154255887)) (node (lf 16845856923) (lf 981884780768084022) (lf 16845856923) (lf 16845856923)) (node (lf 7986798631) (lf 1098955282677366796) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 1098999263142936668) (lf 3178789) (lf 3178789))) (node (node (lf 3959660571) (lf 954858784151683096) (lf 3959660571) (lf 3959660571)) (node (lf 8634058124478159274122) (lf 891789698409218060) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 97866467835954) (lf 16040911055) (lf 16040911055)) (lf 3293523)) (node (node (lf 319523) (lf 819740900531290140) (lf 319523) (lf 319523)) (node (lf 134704470319301) (lf 122606687420454) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 118760409694244) (lf 16577781943) (lf 16577781943)) (lf 94567664214032))) (node (node (node (lf 1368199) (lf 1135014320695902262) (lf 1368199) (lf 1368199)) (node (lf 8929061901273685835922) (lf 1116994973712973882) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778319) (lf 122609640210514) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 1098997068280528946) (lf 2105473) (lf 2105473))) (node (node (lf 1225005489071464460) (lf 7822257235954015617040) (lf 1225005489071464460) (lf 1225005489071464460)) (node (lf 516151) (lf 9298276008120105762874) (lf 516151) (lf 516151)) (node (lf 8121032745) (lf 118756651892748) (lf 8121032745) (lf 8121032745)) (lf 3178801)) (node (node (lf 1279072873855819802) (lf 1116994970222805016) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 12322920488879339945998) (lf 14966489124) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 107762072485956) (lf 1990771) (lf 1990771)) (lf 3408225)) (node (node (lf 127005875364007) (lf 9150548916650155622428) (lf 127005875364007) (lf 127005875364007)) (node (lf 9002984002601856041108) (lf 120952655151152) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641107641) (lf 1099008059235991588) (lf 136905641107641) (lf 136905641107641)) (lf 13087014936))) (node (node (node (lf 1006739467) (lf 981902379597906006) (lf 1006739467) (lf 1006739467)) (node (lf 101717107859607) (lf 1135026964408533082) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990885) (lf 134148204068959) (lf 1990885) (lf 1990885)) (node (lf 3252619) (lf 972888583340376132) (lf 3252619) (lf 3252619))) (node (node (lf 12013723795) (lf 9298275985030361579536) (lf 12013723795) (lf 12013723795)) (node (lf 6778691653) (lf 1080980466318442580) (lf 6778691653) (lf 6778691653)) (node (lf 15772246187) (lf 120956211920932) (lf 15772246187) (lf 15772246187)) (lf 3440955)) (node (node (lf 270359) (lf 1117024657037197336) (lf 270359) (lf 270359)) (node (lf 63228026216531) (lf 122610311659612) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121131123) (lf 14496727144) (lf 8121131123) (lf 8121131123)) (lf 3342701)) (node (node (lf 12416524455) (lf 963864889532268584) (lf 12416524455) (lf 12416524455)) (node (lf 9076798001593970114710) (lf 891813887665029176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 882798990016774186) (lf 16980598971) (lf 16980598971)) (lf 963877533110681628)))) (node (node (node (node (lf 1138821) (lf 116561320181844) (lf 1138821) (lf 1138821)) (node (lf 61026184060971) (lf 1116985074618466344) (lf 61026184060971) (lf 61026184060971)) (node (lf 1810525) (lf 1098986069003329604) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 118759604289584) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537246859) (lf 1116971880478343184) (lf 10537246859) (lf 10537246859)) (node (lf 16711622825) (lf 9298140893534214635566) (lf 16711622825) (lf 16711622825)) (node (lf 7852564549) (lf 76972793561100) (lf 7852564549) (lf 7852564549)) (node (lf 3522841) (lf 1098997069891141706) (lf 3522841) (lf 3522841))) (node (node (lf 14429642899) (lf 100067101294616) (lf 14429642899) (lf 14429642899)) (node (lf 22012559430) (lf 122607492390962) (lf 22012559430) (lf 22012559430)) (node (lf 9298240007368016167084) (lf 108861583835184) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3195211)) (node (node (lf 999887088542466190) (lf 1116987276057837596) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 51132995625029) (lf 122610311200804) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147507) (lf 107756703318052) (lf 8121147507) (lf 8121147507)) (lf 3416479))) (node (node (node (lf 4630618117) (lf 963877534318641198) (lf 4630618117) (lf 4630618117)) (node (lf 1369121227842846736) (lf 954863188104085558) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 139103053766869) (lf 122610043666506) (lf 139103053766869) (lf 139103053766869)) (node (lf 115457138689183988937637950) (lf 129756868476976) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9731956871) (lf 954857688666898448) (lf 9731956871) (lf 9731956871)) (node (lf 1532077) (lf 9150666024534118629430) (lf 1532077) (lf 1532077)) (node (lf 16577781959) (lf 9002812825677532119052) (lf 16577781959) (lf 16577781959)) (lf 3326245)) (node (node (lf 10537361555) (lf 1116988373152940056) (lf 10537361555) (lf 10537361555)) (node (lf 1663117) (lf 1004418175020449804) (lf 1663117) (lf 1663117)) (node (lf 1974385) (lf 891813891221798968) (lf 1974385) (lf 1974385)) (lf 3539285)) (node (node (lf 1466531) (lf 7822257242551085383708) (lf 1466531) (lf 1466531)) (node (lf 134705007239381) (lf 122610043404330) (lf 134705007239381) (lf 134705007239381)) (node (lf 66528306077753) (lf 1098986069003108388) (lf 66528306077753) (lf 66528306077753)) (lf 11543011352))) (node (node (node (lf 11208417415) (lf 1116999922454822970) (lf 11208417415) (lf 11208417415)) (node (lf 7852204069) (lf 1135020367338766414) (lf 7852204069) (lf 7852204069)) (node (lf 1585337444088922204) (lf 122610312216668) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658034801) (lf 8117450199120411656248) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805715085) (lf 954842292282884112) (lf 10805715085) (lf 10805715085)) (node (lf 2105505) (lf 963883576398102606) (lf 2105505) (lf 2105505)) (node (lf 7315742795) (lf 1098955282677825548) (lf 7315742795) (lf 7315742795)) (lf 3326257)) (node (node (lf 121506572230805) (lf 1135020364117164056) (lf 121506572230805) (lf 121506572230805)) (node (lf 16040714439) (lf 122607493087282) (lf 16040714439) (lf 16040714439)) (node (lf 7718199347) (lf 990900779605524550) (lf 7718199347) (lf 7718199347)) (lf 3514795)) (node (node (lf 8486322024707295297670) (lf 9298140883638609985564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12618104422856248672278) (lf 134148203995184) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445854497302812229816) (lf 91266444820518) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 136352529055768))) (node (node (node (lf 10403029131) (lf 119857706958938) (lf 10403029131) (lf 10403029131)) (node (lf 828762948696850582) (lf 1117024660526923888) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1990887) (lf 747678911399510028) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 8117513256112264724548) (lf 3318163) (lf 3318163))) (node (node (lf 14161436819) (lf 819740897712504856) (lf 14161436819) (lf 14161436819)) (node (lf 1630279) (lf 9298239993616737894484) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868458) (lf 801732003069575206) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3547567)) (node (node (lf 221199) (lf 6420223628153316507676) (lf 221199) (lf 221199)) (node (lf 102158438002440724053245970) (lf 129757338566764) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121131093) (lf 1062970468271489116) (lf 8121131093) (lf 8121131093)) (lf 3482023)) (node (node (lf 10994736881380117200906) (lf 1116987276863143976) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16644776150) (lf 101162049855544) (lf 16644776150) (lf 16644776150)) (node (lf 16846119099) (lf 7453286339975785627690) (lf 16846119099) (lf 16846119099)) (lf 1116982328255512604)))) (node (node (node (node (lf 1138823) (lf 11543511075) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 9298275998224501112872) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718605909) (lf 1004418178912763974) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549853) (lf 118760409694256) (lf 16980549853) (lf 16980549853))) (node (node (lf 10537279629) (lf 6715317483540607893520) (lf 10537279629) (lf 10537279629)) (node (lf 11585104751532957909034) (lf 9298239972726016966702) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15906676933) (lf 765688909446594572) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 1062964968028962898) (lf 3473693) (lf 3473693))) (node (node (lf 963870385950048390) (lf 117659287601176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12175256455500754599946) (lf 76972189581324) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584210991) (lf 120956211920944) (lf 7584210991) (lf 7584210991)) (lf 3342667)) (node (node (lf 6509830173) (lf 7822203199355556839452) (lf 6509830173) (lf 6509830173)) (node (lf 1531287651155091538) (lf 134148203995172) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 7986667575) (lf 134148203610148) (lf 7986667575) (lf 7986667575)) (lf 3383707))) (node (node (node (lf 1613957) (lf 1116999921649516590) (lf 1613957) (lf 1613957)) (node (lf 1369155862660448272) (lf 1080963977670688822) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 139103053766813) (lf 122609103339594) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 1099008059235991600) (lf 2105567) (lf 2105567))) (node (node (lf 13892706443) (lf 1080958478233501712) (lf 13892706443) (lf 13892706443)) (node (lf 16980074669) (lf 8855392020763685584954) (lf 16980074669) (lf 16980074669)) (node (lf 7584161895) (lf 8117450174931155845132) (lf 7584161895) (lf 7584161895)) (lf 3162411)) (node (node (lf 12550627475) (lf 1080963973643681816) (lf 12550627475) (lf 12550627475)) (node (lf 1613965) (lf 1004423672578670604) (lf 1613965) (lf 1613965)) (node (lf 70926084153393) (lf 990893083024130104) (lf 70926084153393) (lf 70926084153393)) (lf 3539287)) (node (node (lf 30239724216359) (lf 927827291588378652) (lf 30239724216359) (lf 30239724216359)) (node (lf 134704738771093) (lf 1098971775352168490) (lf 134704738771093) (lf 134704738771093)) (node (lf 13872496543863466164280) (lf 118760812396580) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 95668450738200))) (node (node (node (lf 11342585989) (lf 1117005970372755534) (lf 11342585989) (lf 11342585989)) (node (lf 1499191) (lf 1117009267364134996) (lf 1499191) (lf 1499191)) (node (lf 1585337444088922144) (lf 134154915053663) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050865) (lf 972892980581646392) (lf 17249050865) (lf 17249050865))) (node (node (lf 1204243) (lf 963849491537641488) (lf 1204243) (lf 1204243)) (node (lf 581699) (lf 1135020364117311566) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 9932505124) (lf 16040960235) (lf 16040960235)) (lf 3506485)) (node (node (lf 10805813397) (lf 117654187327512) (lf 10805813397) (lf 10805813397)) (node (lf 1974479) (lf 108861584040006) (lf 1974479) (lf 1974479)) (node (lf 16443662515) (lf 111060607369290) (lf 16443662515) (lf 16443662515)) (lf 3309923)) (node (node (lf 57727112241189) (lf 9150666010240467468316) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311441748119) (lf 909824987639660594) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 972878685722312742) (lf 2056315) (lf 2056315)) (lf 94568469258268))) (node (node (node (lf 11476885643) (lf 131954482479200) (lf 11476885643) (lf 11476885643)) (node (lf 1107986125593821334) (lf 9150404811357684154414) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925315) (lf 882786900220870668) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 1098997069488488516) (lf 3293453) (lf 3293453))) (node (node (lf 954848892909928580) (lf 963856087935844376) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 6912925767) (lf 1135024762163822678) (lf 6912925767) (lf 6912925767)) (node (lf 16175177963) (lf 1062940781457539110) (lf 16175177963) (lf 16175177963)) (lf 3260741)) (node (node (lf 516111) (lf 8855193845887406506012) (lf 516111) (lf 516111)) (node (lf 133605092925651) (lf 122606955348004) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641320661) (lf 1099008061383540844) (lf 136905641320661) (lf 136905641320661)) (lf 3309941)) (node (node (lf 129205167038635) (lf 9297942731852075089960) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033349713947) (lf 909834883244310596) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084829) (lf 7453367404769078444074) (lf 68727732084829) (lf 68727732084829)) (lf 107213927809064))))) (node (node (node (node (node (lf 548869) (lf 95669055676462) (lf 548869) (lf 548869)) (node (lf 8633913990596238000266) (lf 8855274917277769089064) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 138003407855771) (lf 122610043617348) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227619420) (lf 972888581595545642) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 15944059559941) (lf 1135043458626453624) (lf 15944059559941) (lf 15944059559941)) (node (lf 66524279136281) (lf 927837187193028654) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315726437) (lf 81373256548364) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 972888583474593862) (lf 3490065) (lf 3490065))) (node (node (lf 1237015) (lf 1134992876326060056) (lf 1237015) (lf 1237015)) (node (lf 1035945575865442498) (lf 1135026961187078234) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175177957) (lf 882798995385647146) (lf 16175177957) (lf 16175177957)) (lf 3227975)) (node (node (lf 1319055) (lf 837764099160358940) (lf 1319055) (lf 1319055)) (node (lf 133605092909203) (lf 108858027065380) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664461525) (lf 909818389160312868) (lf 139104664461525) (lf 139104664461525)) (lf 3449251))) (node (node (node (lf 1335435) (lf 131954482970736) (lf 1335435) (lf 1335435)) (node (lf 130853629149326) (lf 963865989312331822) (lf 130853629149326) (lf 130853629149326)) (node (lf 68725987057693) (lf 122608834904134) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 1062958370958917680) (lf 1056863) (lf 1056863))) (node (node (lf 6346382602072256233604) (lf 9150287701274697891856) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16845856947) (lf 954863183003811894) (lf 16845856947) (lf 16845856947)) (node (lf 7986815079) (lf 945832893065068556) (lf 7986815079) (lf 7986815079)) (node (lf 3473695) (lf 134154915053672) (lf 3473695) (lf 3473695))) (node (node (lf 1261038684137005078) (lf 138550008840216) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 13893197963) (lf 828739303625916428) (lf 13893197963) (lf 13893197963)) (node (lf 16175194287) (lf 891810592686915634) (lf 16175194287) (lf 16175194287)) (lf 3162451)) (node (node (lf 1319069) (lf 9150368772665060474908) (lf 1319069) (lf 1319069)) (node (lf 119311307530389) (lf 1004413778718703654) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880279) (lf 990893079265738788) (lf 16577880279) (lf 16577880279)) (lf 107212047581200))) (node (node (node (lf 4765048839) (lf 107214598307894) (lf 4765048839) (lf 4765048839)) (node (lf 1089973376620322978) (lf 963872586382098490) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 794719) (lf 122610043732050) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 9002893911361545863218) (lf 2023647) (lf 2023647))) (node (node (lf 26939175854093) (lf 819734303461523472) (lf 26939175854093) (lf 26939175854093)) (node (lf 16979959965) (lf 1116994970223116346) (lf 16979959965) (lf 16979959965)) (node (lf 8121098345) (lf 909804097522712588) (lf 8121098345) (lf 8121098345)) (lf 3440943)) (node (node (lf 8043618171440365453450) (lf 981886979388424216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1062970471896088716) (lf 1098955282677751820) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194349) (lf 945863683820109892) (lf 16175194349) (lf 16175194349)) (lf 3277149)) (node (node (lf 127005338443943) (lf 9150539909450900865052) (lf 127005338443943) (lf 127005338443943)) (node (lf 9003002018649834406084) (lf 122609103093808) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775325369) (lf 129756868476964) (lf 136905775325369) (lf 136905775325369)) (lf 117658683621400))) (node (node (node (lf 11275468934) (lf 116561319559252) (lf 11275468934) (lf 11275468934)) (node (lf 101717107957927) (lf 119858310938714) (lf 101717107957927) (lf 101717107957927)) (node (lf 106994141370981130044981282) (lf 1099000919389798492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 9003002001051137835064) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 1116971880478933008) (lf 10403094675) (lf 10403094675)) (node (lf 1663171) (lf 8855401042256591503444) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 111060607123492) (lf 16040943787) (lf 16040943787)) (lf 3522871)) (node (node (lf 14832345237) (lf 131948912312344) (lf 14832345237) (lf 14832345237)) (node (lf 1728595) (lf 122609640570962) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 1062964970713350226) (lf 16309182643) (lf 16309182643)) (lf 3244397)) (node (node (lf 57727649128485) (lf 837764099965665320) (lf 57727649128485) (lf 57727649128485)) (node (lf 8191327264458147414166) (lf 1098976173398417458) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599027) (lf 1062940778773151782) (lf 16980599027) (lf 16980599027)) (lf 878301993364799516)))) (node (node (node (node (lf 286739) (lf 113261241720910) (lf 286739) (lf 286739)) (node (lf 129753983303820) (lf 954855486422417448) (lf 129753983303820) (lf 129753983303820)) (node (lf 9224371956933029675162) (lf 122608700686404) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599029) (lf 1062942977796407338) (lf 16980599029) (lf 16980599029))) (node (node (lf 1206980094170578948) (lf 837748699420622864) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12416639145) (lf 9298113871936450363438) (lf 12416639145) (lf 12416639145)) (node (lf 7852630117) (lf 76969035464716) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 9003002008747719229510) (lf 3424537) (lf 3424537))) (node (node (lf 5838659603) (lf 1080956277062172696) (lf 5838659603) (lf 5838659603)) (node (lf 8486466157489704943750) (lf 1135039055815114848) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 97866467393584) (lf 16980484325) (lf 16980484325)) (lf 3457353)) (node (node (lf 1826971) (lf 981879287236476956) (lf 1826971) (lf 1826971)) (node (lf 8929206032956583854226) (lf 14496292900) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1117027414004498644) (lf 93465468026916) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 878301994572759086) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62125695688745) (lf 1116988376643207214) (lf 62125695688745) (lf 62125695688745)) (node (lf 12839492374438441861148) (lf 945866978798223434) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974959) (lf 1098993765584617520) (lf 974959) (lf 974959))) (node (node (lf 5301739535) (lf 819749699845537808) (lf 5301739535) (lf 5301739535)) (node (lf 102816351084699) (lf 1080963973644025910) (lf 102816351084699) (lf 102816351084699)) (node (lf 6912794663) (lf 6789203536828359393292) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 1099008059235991656) (lf 3195173) (lf 3195173))) (node (node (lf 6107144219) (lf 981880382318559256) (lf 6107144219) (lf 6107144219)) (node (lf 1663173) (lf 1004411577950584844) (lf 1663173) (lf 1663173)) (node (lf 16040911023) (lf 1062947378527305778) (lf 16040911023) (lf 16040911023)) (lf 3342675)) (node (node (lf 352291) (lf 8855256896282189807644) (lf 352291) (lf 352291)) (node (lf 117112149942421) (lf 1098969576328912934) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 990899676335603748) (lf 16577650871) (lf 16577650871)) (lf 107213927612432))) (node (node (node (lf 1630343) (lf 963877535123947578) (lf 1630343) (lf 1630343)) (node (lf 3825623077) (lf 113261241172046) (lf 3825623077) (lf 3825623077)) (node (lf 1827035) (lf 1062964968028889170) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 1098976173398753330) (lf 8658067577) (lf 8658067577))) (node (node (lf 9731956877) (lf 837748701971038224) (lf 9731956877) (lf 9731956877)) (node (lf 516143) (lf 8043735292514105196622) (lf 516143) (lf 516143)) (node (lf 108807751488355205487820840) (lf 1062968268711362572) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211569)) (node (node (lf 10478164982626875817996) (lf 1135009369000722456) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12322920488879339913230) (lf 122606956216362) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255348851) (lf 1062957274131955780) (lf 8255348851) (lf 8255348851)) (lf 3440993)) (node (node (lf 6715398561535624495238) (lf 981870487116922908) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9003002017000365523092) (lf 14966128688) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303956054201) (lf 7453250308979743342630) (lf 141303956054201) (lf 141303956054201)) (lf 131948911812632))) (node (node (node (lf 2885787659) (lf 117660831187030) (lf 2885787659) (lf 2885787659)) (node (lf 135802102669479) (lf 131952938975328) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876163) (lf 134155384815720) (lf 1876163) (lf 1876163)) (node (lf 3260675) (lf 8117477227315245695044) (lf 3260675) (lf 3260675))) (node (node (lf 14161207443) (lf 756690501989793816) (lf 14161207443) (lf 14161207443)) (node (lf 11953940565910645915652) (lf 1117009263874277460) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 9932963876) (lf 1941613) (lf 1941613)) (lf 3506491)) (node (node (lf 270351) (lf 1135039055815114776) (lf 270351) (lf 270351)) (node (lf 50033618214931) (lf 9932963935) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867093) (lf 129756868804716) (lf 68727597867093) (lf 68727597867093)) (lf 3285391)) (node (node (lf 12349415590) (lf 981879288041783336) (lf 12349415590) (lf 12349415590)) (node (lf 136903762043093) (lf 909828286174543928) (lf 136903762043093) (lf 136903762043093)) (node (lf 16846315739) (lf 909820588183650346) (lf 16846315739) (lf 16846315739)) (lf 85768349704220)))) (node (node (node (node (lf 1204357) (lf 117659288232022) (lf 1204357) (lf 1204357)) (node (lf 61026049810471) (lf 1134999473396383784) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332555817045) (lf 1099000917779185732) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050869) (lf 101162049536048) (lf 17249050869) (lf 17249050869))) (node (node (lf 86321394720901) (lf 1134986279256260624) (lf 86321394720901) (lf 86321394720901)) (node (lf 136351858475176) (lf 1080959575597514798) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852564517) (lf 1062926485121433612) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 990902975675990090) (lf 3375389) (lf 3375389))) (node (node (lf 12282159239) (lf 102266124582936) (lf 12282159239) (lf 12282159239)) (node (lf 22012559428) (lf 14967046207) (lf 22012559428) (lf 22012559428)) (node (lf 1957999) (lf 111060607123504) (lf 1957999) (lf 1957999)) (lf 3244363)) (node (node (lf 1318945) (lf 1135001674567352348) (lf 1318945) (lf 1318945)) (node (lf 64327672045651) (lf 14966128676) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 108856349163556) (lf 8121147479) (lf 8121147479)) (lf 3506557))) (node (node (node (lf 4630814725) (lf 95668451147822) (lf 4630814725) (lf 4630814725)) (node (lf 1369155862660497448) (lf 963870387358842934) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 121510733455517) (lf 990902975072010314) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105595) (lf 120953259130928) (lf 2105595) (lf 2105595))) (node (node (lf 11745239183) (lf 963864887921655824) (lf 11745239183) (lf 11745239183)) (node (lf 1532061) (lf 9298239977124063477814) (lf 1532061) (lf 1532061)) (node (lf 16577781927) (lf 972878683977482252) (lf 16577781927) (lf 16577781927)) (lf 3162407)) (node (node (lf 10537361547) (lf 1135002771930857496) (lf 10537361547) (lf 10537361547)) (node (lf 15906463885) (lf 118756651819020) (lf 15906463885) (lf 15906463885)) (node (lf 62129856946225) (lf 909828289731313720) (lf 62129856946225) (lf 62129856946225)) (lf 3359063)) (node (node (lf 6778331173) (lf 8855274910680699322396) (lf 6778331173) (lf 6778331173)) (node (lf 121510599237781) (lf 990885382885965866) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926621024313) (lf 118760543928356) (lf 70926621024313) (lf 70926621024313)) (lf 11544059928))) (node (node (node (lf 13355901063) (lf 1135014320964337722) (lf 13355901063) (lf 13355901063)) (node (lf 1387172460663029796) (lf 981901278542774356) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1585320401457348640) (lf 14967046248) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658034785) (lf 882806689014251576) (lf 8658034785) (lf 8658034785))) (node (node (lf 1187981) (lf 8855391997673941401616) (lf 1187981) (lf 1187981)) (node (lf 17181376672) (lf 981897974907617358) (lf 17181376672) (lf 17181376672)) (node (lf 7315742763) (lf 9003074034455920082956) (lf 7315742763) (lf 7315742763)) (lf 3375413)) (node (node (lf 10537361549) (lf 116554675683352) (lf 10537361549) (lf 10537361549)) (node (lf 13893165199) (lf 122607895740472) (lf 13893165199) (lf 13893165199)) (node (lf 16577896691) (lf 1062958373643583558) (lf 16577896691) (lf 16577896691)) (lf 3539297)) (node (node (lf 1384489) (lf 1080949679992864796) (lf 1384489) (lf 1384489)) (node (lf 12618104422856248573974) (lf 134155384815664) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1121531563521802424) (lf 1098969576328527910) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 138546786885656))) (node (node (node (lf 11476770955) (lf 119859854442586) (lf 11476770955) (lf 11476770955)) (node (lf 1107986675685277862) (lf 1135039059036438640) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1892547) (lf 81373256089612) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 990910678431400004) (lf 3326211) (lf 3326211))) (node (node (lf 117108525670547) (lf 837755296490422296) (lf 117108525670547) (lf 117108525670547)) (node (lf 5839118407) (lf 9298276022413756923988) (lf 5839118407) (lf 5839118407)) (node (lf 1639378441399517284) (lf 828753600833847334) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178821)) (node (node (lf 778267) (lf 6715371533333206204444) (lf 778267) (lf 778267)) (node (lf 102158438020455122562727954) (lf 134150351650911) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389566549) (lf 1098999265290518620) (lf 8389566549) (lf 8389566549)) (lf 3506545)) (node (node (lf 96218878664843) (lf 1135001675372658728) (lf 96218878664843) (lf 96218878664843)) (node (lf 16644776148) (lf 122607895380024) (lf 16644776148) (lf 16644776148)) (node (lf 9298289549712696230074) (lf 9002812842170206535722) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1116999920441557020)))) (node (node (node (node (lf 1204359) (lf 11544060000) (lf 1204359) (lf 1204359)) (node (lf 131403384971407) (lf 819750801236213806) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398294557) (lf 118760544133190) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131228) (lf 990899676335603760) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11611021453) (lf 6862891436130552741904) (lf 11611021453) (lf 11611021453)) (node (lf 11585104751532957909018) (lf 9298276001523035996206) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443547845) (lf 801717702841729036) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 120960775422044) (lf 3490077) (lf 3490077))) (node (node (lf 1261038684137005078) (lf 119858310889496) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12175328513094792527882) (lf 122604942032908) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449731119) (lf 9932963888) (lf 7449731119) (lf 7449731119)) (lf 3359055)) (node (node (lf 2214797329) (lf 7895990175650529263644) (lf 2214797329) (lf 2214797329)) (node (lf 1531287651155091524) (lf 134155384815652) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 16712130803) (lf 1098976173398310948) (lf 16712130803) (lf 16712130803)) (lf 3408255))) (node (node (node (lf 10000375941) (lf 1135002774548742190) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 1116992774689718326) (lf 1466419) (lf 1466419)) (node (lf 16980353237) (lf 1062960569982378058) (lf 16980353237) (lf 16980353237)) (node (lf 2056439) (lf 972878686527619122) (lf 2056439) (lf 2056439))) (node (node (lf 11745222791) (lf 1116987275252531216) (lf 11745222791) (lf 11745222791)) (node (lf 16980074653) (lf 9298113878533520130106) (lf 16980074653) (lf 16980074653)) (node (lf 8121032807) (lf 882782499758440460) (lf 8121032807) (lf 8121032807)) (lf 3195179)) (node (node (lf 14698111123) (lf 1135007169977434136) (lf 14698111123) (lf 14698111123)) (node (lf 1941725) (lf 76972794044428) (lf 1941725) (lf 1941725)) (node (lf 13577380161132323242088) (lf 101165002719288) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3359067)) (node (node (lf 88859811084653856798556166) (lf 9150512887853136592924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 134705007206597) (lf 101161445556272) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710259417144) (lf 111057654333476) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 107214061027352))) (node (node (node (lf 92368641507460) (lf 1135020368882270286) (lf 92368641507460) (lf 92368641507460)) (node (lf 93694038668630720082395158) (lf 1135023665873649748) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 876645) (lf 134155385634932) (lf 876645) (lf 876645)) (node (lf 2105597) (lf 990910677626093624) (lf 2105597) (lf 2105597))) (node (node (lf 5570224147) (lf 981863890047156240) (lf 5570224147) (lf 5570224147)) (node (lf 614467) (lf 9298239990318203011150) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 97866467393572) (lf 16846266603) (lf 16846266603)) (lf 3359031)) (node (node (lf 121506840682645) (lf 1080981565829988376) (lf 121506840682645) (lf 121506840682645)) (node (lf 1695889) (lf 122608835264582) (lf 1695889) (lf 1695889)) (node (lf 16577880275) (lf 1062960572666839114) (lf 16577880275) (lf 16577880275)) (lf 3342691)) (node (node (lf 31339370061863) (lf 9298239962830412316700) (lf 31339370061863) (lf 31339370061863)) (node (lf 135804250415303) (lf 1004413779524010034) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615731) (lf 828753597881057318) (lf 8389615731) (lf 8389615731)) (lf 94568940011548))) (node (node (node (lf 13624500363) (lf 136352529055840) (lf 13624500363) (lf 13624500363)) (node (lf 1515577) (lf 9297978763947629002798) (lf 1515577) (lf 1515577)) (node (lf 1990851) (lf 909808497985142796) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 990899677141106756) (lf 3326221) (lf 3326221))) (node (node (lf 116558702747794) (lf 981870486713761816) (lf 116558702747794) (lf 116558702747794)) (node (lf 56630687948871) (lf 9298239994716249522262) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507057873069) (lf 1098969578476568614) (lf 132507057873069) (lf 132507057873069)) (lf 3293509)) (node (node (lf 778255) (lf 9150341751067296202780) (lf 778255) (lf 778255)) (node (lf 118211795902611) (lf 6375735332) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664576213) (lf 91262686642212) (lf 139104664576213) (lf 139104664576213)) (lf 3252619)) (node (node (lf 102816082649227) (lf 819747497601056808) (lf 102816082649227) (lf 102816082649227)) (node (lf 67626072629275) (lf 1004413780731969604) (lf 67626072629275) (lf 67626072629275)) (node (lf 70926889558109) (lf 8117450191423830261802) (lf 70926889558109) (lf 70926889558109)) (lf 783718705078321192))))))
set_option maxRecDepth 524288 in
private def p26675 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb94184438f85d20e3a1f2c45107c90f9e22883e68827113c209440f889e103a206c44f0819104622784109ea30b947a8438985d20e22790c1b31e413ce62408f389dcf11447734f5d82463d6e3a7868f8f0e1a3a7acc1cf03a612cc1134f5781d6040a02fc223017e02dc02f4f5588ea162a371c7870dc53d4e293854a8443192c11081949ea3016425c830e817702fc05d802e9e9f11dc01181d09e9b358c1cc8d48871b0ba41c64f4b816e3b627a4c12d02993d1e05981949e8b195c2128f3d033a3d0e3ab814d0d431bd4350445d888e1172179c03d05e53d06291852109053cfe3a787858f0e1e1279ec447033a109422c4f3b8c7218fc30f438d8ace03d41c64f3988ee008c0e94f3789ae01bc23381f30ebe1b0e37986c29e6b03ac1c74f33896e3cb2798cdc1072a36b2797c45107e53cb602681d28713113c2288388896f12dc259864a9e570ba4075838c9bf719746fd4f2985d20e32793c03b00c93c9613d811700c93c8e05682189e4313b403f82069e3f193c2b886069e3b089478dc52f0a56120a0fac1af00de07d2765c06f1d953c661a9832c9e2f3b3433c4f158ab215741594ecb85be136c7658f109e2700d47864f11835e01cc0fa4f0f8b1a156c1e44f0d89220bba72ec49109ae0b6c0d7806f006a07d472e82ee8dff1d2437f4f0b8b9a3c261de8069058a1632783c49b0c36162a782c61d076a1632781c47308ea17da780c4470cb2116a2f3c5e70cb6192a77fc2e508a611441874e8580e607ca6dacdb5092e124c7424db59b66123c6da4efd81ea0e42131c2cd04c53bee172805301860c3a362c79d0d893bde3a68ef18f2a1a622f3c5e90bce120a777c4e50a6507460d881d09d8b198c14882d69ccb14741178542870317bc1c0840e8ea71d543a94e3f8bca04cc14f4dfb8a42192a6eec44f0bea192a333c4670cce13da2edc07d08f211dc2398209027a00ba03bc0771cc1175e2ed86390bad06e635b86b080f3180427b407780f2398c24e8e5300ee06e2389c1e71d6501e603c8da48d7b11bc234830a80f313bc0dc871309423bbc03c467589e6119c333c7650f1a1d6203cc4ef0e2612840dc8e651cb601e465b80331bba1af433386ad0cea094c71f4ddd8372396c03f8dfb09ae13bc38984a1035601ac0fa82991de12fce29d84f28ec3135427941b9837200ec69d41b99b4a06e43898e6508e211bc01782531a7603a471f455389ae13ca0dcc1b908e211ac5f98da5006632dc2a98dfb04163bdc1034553837236940268ddd03ba154c73181ad009e396425480431c2a084c76287608aa712746d280371ca506e60268ddd0aa606e277cc3111ca53bde025804900260584779c2a903291d9e37d86b78efe1d9a0b0c16101aa029a0dcc1ad090a36940ee81b88aa73694021804f1cb21ab433386b7009a37740d684a903ba06fc2a98dfb042638522a9c04f1cb212a40268ddd0d5a199c35b8043035a07740df821108e211ac10285530a22398a2a9c04f1cb212a40268ddd0d5a199c35b8043035a07740e0825d0eb20b74389848509de12842a9846709aa0cbc72d4553803e3994238846d0aa6092471f4e5d9de61af2389c713093e01dc72947139a76127c7298e6108e211bc2348bf306223964027830b00760d5c0178ed301b6018233ace61090a11c4237846d08d22fcc7598d3b03ae077402080e91bba092c124804d04e20744152802f017606540ae80fa8cdb16bc08d827880ef01dc77b8e5a80ef398477c8e5d0dee199c38982db08d201ac014801d062239641858349063e136c6fd8077196e1bec336867b090a01ac33a808a9df300dc6d24e5d85b61214234806b0052007472e8e650936398c7308da509aa0c4472c830b06920c7c38986670d5a1d9475984cb09e5397616d848505de0e4c1cd83991a76397c72e8ef9005211b4012838f02860e34234801d002a2fcc18583e3017a06540af81029def3bdc77cce590622398277bc469005200741a8830a9deb1c4c779c78d0ded19d637f86750d663694062801d002a3acc0eb80629de311b40138025093e39946d28253049638fa777c49d1cc6135416f849f1cca1214236806b0052009469d8eef0672397c3008ed50eca199c389832107f20fec1c78e5c9ddf127473184d505be127c732848507820ebc72f8e5d0c020fec76a8ec706413bb600e801500c13bae389878d0d593ba606b80609dcf16bc08d83e89dcb06740c084590d461e743a54ee38e261e3433c4ee18216165c0938edf8b7e3b7634987550f153b6e1de80689db3149c11444f9859a04242cc82650b7e041636f879d0f0103fe2f5840e80d3041400b80fe80cf01a4009806689eb13e422f84f49daf3b4c07d4ed589aa13da769c0e701ca0652768c4530a620d6a75ac1b51d691c263a487089d9f1e3438947038cce1c0a766c78d0d791d86002800109ae07ca395c0a7004a03ea338c6710e5519a633487608e0b19a43824ecb863e1b0638d86c09d9313dc763c7130f1a1d92762c6bf037d1ae63c786b88e3719d438d46bf8d721e3c35f4ec38f1a1ada760c2e305e53afe07583a702053af63a886858eea1a1204bc1a5012e05aa75dc115023200ba089c117022600ba75cc6e90f3a1e4275bc0e90491164e02d805d005d16362c9846d0b193ad6074855d04913ace0d581b89d6306c423a824303a9) (q (ReplayFast.packedGroup 6 0x41162cb85baa0870bdc74650418212042c51b503f821240ca079c0f301de065281ec10b206540ee2658314a07300f4032503786f60f9281ac015003a0192819c657206306847c7502f82e604827b9c137017a3dca7f7c1111fdd40b60ae8ed2a057138c10250298aba163a7bec1a31ef9409e01c80a68f470dec1f4414b888e042c3d1845c818f04b4165819b204e052c06386999f0a1a62813cf850d35409624d858a9fe714c47f9502389d6081a810c14d02e6047a80fc1990299407611889a6a0371bac34650198076018280bc79f00c140561a690138e461d42808c1bb03dd403e09a80f702d540361208e3ea017090414f5009884606848004ffd82223ff2803c0e90489401608d83eaa00708c451750019ebe3ffe78686069ffb112c165859d04823fee1318ff98dce1d7a544c0af015a2a227fbc391079d182632986089fdb3fb41bd863f081d3fd617482e708193fce06182289fe3049c0bc80ca9fdf16741314fed86f610341f4832b1d753fae195814308213fa601d80611fcf007c07d4fe58aee35da7b3cf6702953e5e7cb87209fc71bbc34f814c8d3b032c34e814c9fb718e431d8fda9fc31a3c34c4fdf807e029a22dc42708b53f7616586e90cee0a7c0838fd9847e09e2112c1c3044a088c3228fd89f5b0d3c1a684a91f5a0c827edc1c304523f660c8827a9faf12e402c830c9f9f04247e74f3781863cda7eac08b1fa719fc3804fd18a620d927e7c2811f213f3601d879f005d3f2e25a830c9f7306747dc8f3c9f930f147604fc781d204023a0c7410e993f163a5845c9f8704d409b85929f8304d409b802e9f7f04240934fbd837609ea799c4cb1e653eee22e8fb99eb604a27dbc4f71f6b19fc3b64fb38b4e192a7d8c51f069915862b0864a9f5f19a43574fad8e361a9a7d5c04f00c13ea627582089f4f1c3418a4fa58ca63d7a7d1c7510d0a08cc6fd4fa1825a178c1504f9f89c6080a7cec49f1d813e6e38787509f331d6c7cbc73907ad3e5608381209f2713bc1a34f9183463e3e7ae845c8143028407c816a9ef7088c114852b040d1a0e3478682819b3dec06646818d8a1a027c6c0b1069d3e2e2fa84129f1314242414f8785ee167408883d69f0b1a3c09147998d421e627c1c209041d3e060f8820e9eff01340e84f7d81963dee342875108b93de608581269eef04ec2084f75837213da7b6cf6d06993dce19380809ee305142fa84108a8b19141f545418a8a18942a04f6f816e089a7b6c319068d3dae28785870c3d3d6605b8f589ed3146c17b834e9ecf3bc43464f659ec211727b1c2f706293d863a987768d131a240654f598a4e089a79bc531044d3cce06586890a851a76342869c9e4719c437e4f198bc21002304cf5f0c123c363bd874c9dcb02740b54e858d861aa26fdc0ad01951e961db80688f4719dc3a547a1834e0b5a3cfc049009606523bcc6730d4d1a2634487788f3b194c2138f5e8f370e6468947958a4e0892378c6f10ead1e4e07a878f8ace092a3c6c1af1e6d1e1e1738f188eff111c772477583623d623aac1b11e65116632b845880f3123c03c44f9850e13e22f4c5e91bf51d261678f228e4b0b6c786471389b63a120b0c03902c11bd6246871283e706bc0f94265859a09920e0c1ad038106fe0d681be84330b3c10c431f85be0c7a130c2cd04c1097e166825e853b0b2c14e421b859e086a177c2db05dd0dd6170837486070b74181437185c20dc21bcc2e106f10dce170837288071124201434d889a0d32351c6f50d451bc637a86f08dcf1bd437346958dea1a52344c6f50d1106063aa81808d3f1d5434f47118eaa1c92343c7550d0d1bce3aa87108d271d5434940118de6004236ac6f30da91ad637986b48cff1bcc33f46738e9219ca33ec7490cf91cb63a4872c8ee71dd43b947238eea1c8a387c7750e1d1b263ba86c88e671e1c39946db8f0e1b6a39cc7870e711c363c3870c8ef71e543c947418f2a1d02398c7950e611bae3ca86ea8db31e5436c47598f3a1d6233bc79d0ced1cfe3ce873e8e6f1e7439b471f8f3a1c7a374c79d0dd11b7e3ce86de8edf1dbc3bd47478ede1d1a3a2c77f0e891c5e3bf87168da31dfc368467b8efe19ea367c78f0d9d1aae3c686aa8e4f1e3439346358f4618d23afc7a50c691d763cf86348eb71e8431a47598f3618d2233c75b08cd1aae3ac84668d531d7c23346a78eba119a0c0c6a903011a9635381808d471aac0c046998d4a060233bc6a30301004633b80108ce719cc008466f8cde0042335c66b0021116e0ce844708b61d343ca86991e910a6e165829a853f0b2c14f42a185960a82200c44908010f5622583d487af112c1eb434f889a0d3a18ec2df06390c8616f832086370b7c18d437785c20dda7afc44708b11156223845488af111c22b42f385c60bca07fc44f01fd3cb60d88f2c9e6b0ba479a4f1189b63c4277ec5671df91af602786bc9c7f0b2c71f4381889e0e021adc45306b508060d98200840b06cc10242038366080a205c44f08150cb6173832c9d6f06d475b41d38362074a0eac1b103a9081e0d98206848b06d41224249836a09221c8c2e907210e2e174838a839f06c40e7430d85ca0c321f6c45107d90fae22883ea87d311441f4424d836a0932123c1b5048d092e0da824a841306cc104430f85ca0c3a185c2e506150c1e17283068613) (ReplayFast.packedGroup 6 0x257c5c28b95171a2e2c245803505de0fec37b872721ae2e042ae80e921c5257e1de83c50726064c2468033180e0bbc38086b51d66079c5e5419392be064c7868b7096831574871466f80723ba20c9c193181e315c33583bb16e1099e338866e832731bc0c9839304cd064e0c98037172d0cde79f85be83273d845b88c6f184e15440c9849505de1bf43b787010cfe15e419b8c6102ce1e9462b4337889e114c1fd84210c0230f4635833709c20cb45a0806b011d064e0c98c27989a315c5b88961874e440a0c9cc6f092a0bbc37e876f0dee1c9c2a8837116e22584630910f032615e42d88c26a21f18f4323827f0ba6309e62b83b71e5d064e6308b7118de064c31e8647089e309c57483b70ae217445824c27821606843298f5d1ebd25860c98c6f092a0bbc37e85510dee1c9c1b8837716e2037408587470076258407d8149086210b42ff903097ef3bd439242678732099c5b8438b8c022baa1c4c38b0712005c2368ec097cb114422990fe979f0ebc8814bbb889e2724575841b15e12eb62278453128b01fc276832c925f1874221477d8aba092a0c9c19318ae257c1db8b708cd711441f84267a20631320c9c66b04ce1df4630896b089e259420b895b1e1a064a335c77d04ce318422788ff0312063c0b580a5124d099e630844f0efa23fc160892e832731843be8c6f16e219ac3008c6b172e094c5f2844f11fe2fdc49782bb041a401c1338192925f113c48f84191241064e5dd864903262eb4115892f08322514498492f889e24bc4a2c213179d19ae5b88c61089e1df447f8163168231bc0a4894508a625943eb87d912aa25ac20b895b01ee2e5c129803317ca4274626836f07f630f4887824b08ea11ec196806b003a01fc77f8bbb184e4234180866aa21f31843be844f11fe0aec493477d8efa2dc27b0c4510b623d8284ec451089e3bf2806c451089e114c183830908e60074196477d85861df463088f1201a106c490500d889e247a3c7c03721391df65cb877d17ca0b1c630844f04a631bc3c78921082e247a3c7c2c71e1a246a3bec16316820afc2fc8c610c7a191c074824b0f1e15342ae8c4d18de0e5c5cb8497006640342d885d10af21df437f82ef181e443602083bb020140362288f609e1b0ef462b4bf79e1a31bc4b08bf691ff23fc8068963084e2592806c41b084225aa7b0c3f518ad3c365fb8c61089e3d847868b97049e2dc45f2855d01d2092c15d8921123e10644934f61858a3c365b88edb18ad258612a8b9692bf11441f88c568cf73d842a1466b8cf619aa4aec5e51e1a40324a2c6490c7a11444a2854b0a1a24724a2c45112ba257c32c891d056a0b04161894511fa116c4b0510b818a0d92880d101168144260268064a20f084c0df510388a2113c88151058ab60e22881c0eb07153bf61748efca20311442298311165e43fe02783089383272420c89c0a1fb1354869c49121a543ee79f8f5ea1f306c40f750f7888e108c2b7845920973cfc2dd48ff91fe412c48050f5875a0bca879c6610bb143c602381be9ff716647fd50ef8dd60a7a876c46506ed43ae26d806f06421c74361867f0d6a07cc045822d1d6543a62f5840a9f5f3ebc75950e780e2022a872c3f70b460fc2871c2a304950c7e03884d5063d438626b81f4a1bf16bc8264ec980e21354764831e8d771b4435d50dd83b23aca35cc6b90d5d436e01b849905dd43662e68f04a1af038c2aa8376a1ab126c2c8509b8072426a869c2ef21a31d9c27950cf87320bba84ed09d1d6543360128244a13b4274359407989ae01e2865c07107f60c82863c1b909e53b5604784211da9431686386ac8ed743143b550c9809a4062863cecf063d431633e90b29e23136c7428f10a18719a426750c181ae406285fc10b208a42f676e8122a17701340ea50b988f6162a794c55b01d60ec479450b78026007c08050b5848e091423a801f03a942ce037808aa16311cc0ea50af89da01fc10450ad89b60c7a855c44d01620602854c4b900b20752853c5b107ed42660389098a14b0f64851c04f0619428603984db0641427e038808ea13b1bfc177509b809e3ba284cc6b30cfa023a84bc55b0b114256845808aa1270d0c2a55091890e2fca847c55d048d4236037808ea11719ec3584fc980823f22844c03b2105421e35786690d621adc246853b09e61184267508587b23caa1bac55501c60dd2841c0eb0201420624f83b905e53f2624f8fc8a0ff0104760507d893e0bca79ac55b1e69073e02681cea0f70b2c2f18758870f11d4185838707d941e6330854a8ac315942b042618b3209041418260a0ef089c11481f9038e120a7d8c0b11f61119e3388466a0eb18e4322854aa0e710642f090718ca606747ff879ca02b068c057901508b91896057873b0e6e1c8c3a5834f0c4a419a2fac1450bea103a800c65b0b0617527ddc653200102d60d08fba816702cc05a802ea0df04b4836c5e3053d41ae2d6827ca0d3194c20c8f5ea0cf068c22e50658352418e14a905ea0c30adc7bd4f0d8dd61d72354c6b50d51182e786860aa0bf198c16b505d8e9e1d443c287730b7e18bc29f505b874a0fb282cc421083e2bc282bc287207d415614381090b320992829c92114de28ec26384f8a0a3413c536841b132d413e20c8427131d413608d83eca097106448350498bc21822823c1a1024d))) (q (q (ReplayFast.packedGroup 6 0x1e43b38f12868b15d457a42df832600145ba900d18560c4462d80dd1825043e5f2831116bd003e002800f0326043c8068bc4821f0cbc1888bc281c3096436d86ec81132c2420d8b0e801f00141998193000e1ac435b848d000a2eb40448b4f001e2dd2044cbad0106083c324863d0a96064c00386b10d6e1234198808901c20d12044cbad0106083c00386b10d6e1acc37f8033091a0e4c5d682ef01120eec62d80e1889e14ec5f984f514de29a426b8419177102266098bb3001f135c5f940058326003c0448005091a00cc19f810f000e038416f83458cd6316a16fc19303561234019800701c20b7c25340e18d661bfc1c483c107860edc070410f801e0224002833f00662f1c5e984d502ce11145eb810f00d10b7e26a8071071212fc1c983c107860b7a0d6c0e901f5001e01986f4800b003c04483ad006a0d140c986490c7a152c01a83891736001419c8c02800b0ce42438035000e0004002845117fe2f0c0d684d50a762fcc3b28ecf0d560c842a8836d06d6305c1e18ae68bfb0edc335457985de0ff67e9808e875b003c1d6833f17350d161a28b84875b022400783ad088a2e7a1d6c3fd0112003c0b383ac87fb003c04483b7021e135461a410f801e02241e083930326121c1c4810f18622f1c5ff82e10a764344789410f8c8e15ac31e800f01120edc2e883c10726064c1c48415180e01c42b58487021e43f437b87010a763b3c33f8bc9063e0c84873808f07fa02bc0cd869c85bf0b7c35686b30dfe0bbc6018c17035a154435544bf889e1acc358867d0d6e023c27b81490bf2110a253c66b186912962468eb2888b059c22783c3125d0eb603480888717138c10343898756440a087c2ef07263cbc070cc0718be433c6234089801e043c19c8b5b0622064a008c53506c9003e0c9801101122db45b1800f01c2043e5f28b5e81c30c445ad400f96f2064c5b4848901c22d9c2a88397021e2d7c254800e821f114422983070946003e007833b09aa2dd2070c451089e0e8c1c440898022038404483ad071603745e781930c7a191c2e88445089e2c5c62f8c4707f621e4253810e871703840088089075a2f3c0c984a50716317c2448c470aa20e4c0c984bf001e129e26a833b18b50e2e62f86430c7a113c623839707f60cec30f838b18b512962d883bb1e5d0eb661a80dd877619aa044c0e10022064c1d6896101120b6c245803501ba12946188c45072a154417786f7094e1aac0d58b8a894f114422984ab09522e9c7a88c1a894b064c24584a5006a0e548658ef505dd12960c98961094903760708011075a02240c9896101ba12965f283111839037600880dd01c20eb4044819317ca0c4460d43779fc2048206ec465002203841d68089072a00d40c9848b05de1bdc39383fb06ee0374380867f00e200ec07d8149011d099e0578f7c811302245ff400f87f60b7c86587190e3619c4353800f06ed06b62288453095612a45d18f5117f5043e1cb83fb0aa2122416f90cb0e321c6c3b786710d4e15e41b88377094a129c25485fd0bfe043c7cc4089982e258460183970aa2064c24480710c7a191c36185d317ca2fec25481f5174606b4023808917b61cbc133408983ea2e8c0d6803b00e203a407d81490df20914044872f80662e1237cc2df0df1022612e829300ce03145c2808903ba19e476181c08df30a641518f111765099e16f895f01c6099a1d6c01118be00ec5c8825317c2427407483c7020107d601d818183da4422070c0e11896258462a40e1802203840c98c67075a07d4605848907260bbc37c86690e0219fc39785b11872302c0388453030214d41b28863818a022a0c0c181099e0c440eb8c23009e3c9a397c01101c207d41b383c70d8711441fa443197ca308a1d6c035181607d61dd8c548303114422984ab09522ea47a88c22802307d40c983ad0d860044070c66b18a9004600880e1072a19ac60340e1a20a11441f88c468023020c1a38b5100e2441400883fb1806122c01a82ef0e0219fc047814908422dc206fc4e30a2900465a88071220a0044601848b006a0bbc380867f1776023a008c083068e2d4406f844f08a22b8c4318453159e126c03882df0c362e142c8803308ea15745ed895f01c61cbc008804306023bfc5fd40df88a6113c5678ae901060d1c24d84ef16a201c42b58445091600d417786f70e021bf476787270cfe1d1c865895f08ca13641bb80df01c22eec21880890bf2194c05781a30c0a16443cb855d162a06025ddc44f15d2020c1a38149084e2dc630d8bba96a32d445b84bb58c3616425b8cc410936186c5c585910b1a15745ef824f17e2173461a4b5181063e4a361c49f20fd0eb63358b6883eb064c1c981f516da2d8c3618b7516e20eb45ad848b006a0bbc38086b516a21bd45a64b7196da020c0c4818f02d62d9c1fd8b71169a1234019820d169e43ac5a84b71889e299c827861b14d9257e1fd90d68d8701c41c98193090e13543618b67075a2d6c01a82ef0dee1c0437d8ecf0cfe1adc5b883208d8713540c990cb1d9e1d9426a848717e62d420fac3bd18aa064c1c983c507620ef44af8bb5186a136c6078c0307f6432c38e87190d8619c486b8bdb17960a640fa4c0f89b6122c01a82ef0dee1c0476786b521962e3437a8bc8979715745cbc0e904952dc60388ed492bf0ec41e283930326) (ReplayFast.packedGroup 6 0xbc4145828312790bc655a828112d9074e02a81d2814f0bc4250407580ea029a825c79304f9405e7768039014e3bb4324803902c2405a824c04b07d9409e25083f70f920fd2806c1a1178940263e482969f3702dc16891091f35401621c861e9fcb01640e84f9380aa3e4a7f0cdc50a76371a76fc5991dbe2eea7efc6d90dc13c362ba8d709df715c4825845c868b15c41a24c57831a3c341114b1b8ae2193c0cf8b15a17a16ea36dc1450d7f04ec1644257854a092a0dfc1bf04ae14c4324830f1df6007458d41bf8a6206fa12bc5310c920f8459c801d017e1afa11dcd4d162a35ea02fc05f04763f7c31d864505ae31345378185034e22f44918fe114ea195c82b9067147a1d3c0e482790db6018401e84a118ae095a7f0c63b0c8a174c2ec849f1db633bc67183110d7a339212bc23f0ad6095a7efc63b13e6313445e822d1fa228b211dc05f04fe08ec14782951f33248c770ca3d14ea0424770904714dd3b862cc868b0d261b7c3c582630482292c15c8a771b13193c2b885ba98df29d432b827f124606847708a6316ea0a5a11dc05f00ce31bc53a89f308d611a4266823b145a3dfc6c582131b1e2f6e81a82048477372406282d1042202dc11d86cd1d9a2f6c7cd803d1f312f6e5ed91091b1e00e45c08c9498df190431d864905221d5416889f300ce3f7c6374d819b8a07846c44c6f947a11b423584690c9214cc51680b9037a31bc6c0824114960adc66c803b1dad3f7e320863b0c920a443aa82d1016e3e6c01e803b094217346754ecb8b9a12826ddc65702af068422e405f80be055a60ecc4b05163d820abc46d08d611a431d864502ae07bc35e804d05ae31341b28185034e3bb403083490a620d4c8138205002e00f40ea827904960a6460e853b1b7e32547658d8e983b372460e8dba82af18ec6268066814f055c0534181830208bc11988ac8e5700fc3954fd3922608bc4844ef39b7208bc50f8bfb145536e64f289f117f704248184b1b80ae1afe7bd8ef3044506fe59c8307003a02fc58d8f7b0552088a02fc46b08d2017c0eb81ed0d7a3f4c29d8db91b16011c25781bf018a2fec7d341bf80be075c0f68fd30d7a14ec6dc8d8b095e011c23584691dda3f44299820506a6363c6df82130e261afc0df4fd380be0a54147827f1b9214f42638925147e04248188a709f4f06fc35dc6bb0469017e168846b08d2017c29d806701a63e6401e910918063e6e0328649003a3d8c3cf4f99894237147858cee9ec73d8c613405f88d611a4033805f18053e4e13681d2830322ac11889e280bf11ac3248dc90d7a036c6dd83111b6600f40c0805e9ed70d5402c830a9ec70aa47bd4f6191163cd611889129e5f287c11888ae9e273e9c390470b85ee3d8c1eb87370e153ba677489e89e233e6c22e4c318caa30c2387c3170b7e1c3c3c44f0d855201f47bd405f80ca017c00e879f1dff0aa41034ee985ee27b276ac657066d37ae4458233121131be3248249048e0a94076819498d7067419b4c6785ee0f5a630c2b90495316e26689f298af0a2c4914c5582c601a2626c1a905ad312e80188be988f28c411888c0988b297c2b88a5c8e57058c3954c41804a029a19bc33708b930f6119889898730e4c048c5cd07ed02362cc85be80030244000808c986b01ac0454c318b3230ae29f85bf0f0a1dc2613c0b70445308e3a887730a7d30761888db2983715dc2ba8a789827042c8184c0f809e0c2a603c5311671300e1af853297ff0d5459c4bfb86be084429946bd86aa1af25edc46b08d22f6a5f9c19d17892fc63ac8bdf8f0216ea5edc21d03a22f4e00e8204979f3c6c83b414b8342052a066c19f01991e1e27287869793193c87b4bc783ce421a5e2c41920912f0e32990089777067c7df4bb988523f924e0c0f113812ece0198eb2975b00d41774ba9859e42aa5d3c41b20b1028622080a0974710fc7b54459888e11625cdc66505ad072608b81c88f9316bc3e44b95893e43d25c8c3a721091e760ce879c971b0b6c7894713835e1c4a5c5c3b11e692e1611687fa970301bc26b81f282073b4c0814b7d807604025bac5af20092db621b8b6c96e316641314b6d86f62d9e09d840e96c700f40304b5f850a411a5a7c5ef169d2d6e02b830896a3062c0c2816a969f04ec1c2843b081d0e1e00f8115070d2ce6258830a96371914228811907d62c5e02981948393072413d4b15873635ca584cdeb1d5e2b9e25581be95c7349c1298d58959f34b41298d7a9383063c4b0c561049521e622980b903291f26826811b074a0faa3e3c7c70f92120a3b7c7450e511d9e12082588e5f14a42414011863e13541a4801109e51c6e31d86410c3d1c260ce841b1e863d7a37cc19d02991bd60d19068829f06740a746c38cae411234ec005167119ae02680608c8f1e142dd45ff8466032a2fec55d0b1513de4e089c2897f0fec87690ca894f1c2435943c181d2040a1d6c1631fbd060601e818086d70e4c1f842df83da3cb2087d101165503760c980051636043c19e8b5a811f0c44603408982ce01a2007c08913bd00160028333011e003c5a6408f85be003c0028b9103262eb45be8389172a023c06e8b84811f135c037848705b600d41b58b9f172225845c683951e26397437b87010df60a64393867f0d6e2f2c04784f71702108486b43898bfa2e421b5c2db0736)) (q (ReplayFast.packedGroup 6 0x195c2b8860a80871dc449180430936095c88c863b0ee213bc28b89250eee313413f828f186224523bbc2570ee2010c24d9119124a19544458231122614c488d89150b32246422684ef12421ddc28789268eef145c2b8860b11e20adc86889168c17109c305879c84af010c28780430c7637ac6268771093613bc2368517121224844938fd30996196429f8f9b0eee005c01d8753159e1e7419f8257012e23c26f5c7711bd53e160848f84a23f29c41438a3a9ff33fe45b84aa18cae068481f845d15422adc88f874ca1a3178c83d90d0a23f1dec2b885e30c092576166895ca2370a3c867c1c303dd403614885d29bb328d481f8a58829f3bdc0a74c078ae2193c34686930ef61e2c30286290b7506fe60381be99f304b467c477180861dc4277864106660cfc287910f14de29a48068a769863131c61847718ee237648674f63816e18ec62686410c923e6c3aa80151ef51dc623584691806010c24d86450c761dc42e88c4d052237640d4827f0c82192405b8f9b0eaa004c00a801700763d8c8308f7b032a0cfc15c8107023a353c1f7899114e62ee452c4771808637643b884ef0a2e27d453884cb00bd1dc631d8c4d04fe010c27785170a1e1954263805f0a7e1dc43c285c1222b15c45394dd98086126c6ec91152232446a88ec3111aa1446e7e88c4aa23318ec32282950ba5445602184ef1bb2145c263805f1fa2421645d82311455376631d8c4d20ca4214147827f1bb143d658486eca18b355c51f50858c763134147827f008613bc28b84c700be30c451d4f979f2e0d3a80bc3111af53da60d2887880bf068402f4c2b80d23c3239ec65518551cee08482f70b3a0f5c39d873d0e461a547b4816f024d354e6a48d53062235b27b3c1a119a53b860848b709d6f0bdc5714e0f8cb21172700c65908a92b3e5678cee9bcf196422d4ae395c6339267cc1991ece048a27cc4c709f1335e01b82ee813302640894cd3898e017a611c599050e16fa02fc65918461172021c04319f2017c4918cd704fe41941478ee08e1f18ec626412581e2065202fccf919ae0a540218cd719f20a3c13f80c503ae017c2428cd3042208d436781250d5e248449289151d6619642638599006e1c3a092c1251bb328fc5388d578212353e32c9030824b195426380b51476166408485bf0f161a4c0924cd78c7631340214cd587ee0dec1fa4cd388d611a46018042998f0f4c1fa4cc5895e0c0a659c2130e2532c60a2813d071d327632b8b148087017c67c901706ca010c45e85310c76327416b81a71326248c5378185033e075c24284690c8a32c40f7804d03aa018413c8017006200f475984a10d6215ac3be86b7057229dc2138fbb09a613ca658c355193a07bc0268061007600f46bc8d570622353a64ec92304fe0a3c14a8ee09703046c13d4b098d1e04a235ec3b70111010e0eb846b090a3bb4021853b0d7a00cc5d986ad0d663b34767867d06ca0d242988353063e0814704806f170208c404546bd8a763bb40eb846d08d612141b283490a620d4c1028cc7193a01cc35e849f007a3354030801f009a07bc147824904a632c235ec4d5218a4452021ceed03ae11ac242804319a600cc75986ad1d9a3b3c35e8365069214c41a982051d322c24707803d0e260184109804d1bcd2c2603890ad1c01010e0eb846d196600cc00386ad0d663b34761867d098e331424f803d00c2010c00f804d03de0a3c14a8249117e08c45738b0904a63762662c4c708d6128435e908506ca38042988353211a312c85981490b0a08c403487131abd32ce2368cc5093e00f4030804d03de0a3c65944f98caa13e2659ccd704a632cc75b90f48cd700f433551159d662ecc01b8cbea20b2df4702c01f00c1331635e8cc49c03383c70083111c0933166698cc5198143c612088b09d9716640848b1a9d7b068c22e8ebd019136e625790f099f3017c86791051b7207640f3846b08d23b2c67c8c02a04f09fc1488a3d124604245af90310d16188c36f826499f31af431d8c4d1f3600ec01e8a6f19f231bc813829699f31904324863b19f13b2e1af8db903b2079c31d8c4d08d611a42998f9b007600f488a89191242196413f86410c9218ec28b8f6d0f16446467cc2911d961d5467c5119924a12842b585c09edb1d4c388845508ba10540b78f6ca22b445432086490c7633ec3aa911905221954538511984fe1904324863b0eaa0a4453884a10ad6440288ac27f1de7196405a4db993e618ec626846d08d6121423491150a663dfc4f886591de627d448489f104fe06a432290331b72041c13e8879222f03c412b4ef393e2196413f82911de6242288ac63b189a03141088f9b046a00c4889c6cf0d5e3aca845c033211642ca888c0330002422e8458eb2a20b11a4867846b220a300a887c6db08214416867863b01323e6c6264eeb9dd60c82880c5c10f161a4c094c12902da0492662c311198943de0968f44a1eb321c29d8c88a1db066c213879d20431d3c3a6868f1de24082875c3ed06ce0e72871c6410c9218ec3228f93044143463c88604a19f3f440c050ab8cae02d261ecc3d12e506060c089f3117a08b4516509d8ca6116a843c30b017e088a603cfe500b2301a842ceed06ca14c4102507787ee0fd41d083eca0b304f42c941df83d6077c6c5504da09a0a2c141888ca09b2324140889485e3) (ReplayFast.packedGroup 6 0x1edc3dd8482902320a44158482901f203c40884829027207c41184828ff7204c40a84828eab15742e9473b80720192385c59d0222190432287390dc6438a0dfce6103ce36920dbc63b0f1a313413f91410a4e14c40db8291037e1c2c4918a5113e629bc51e81a10212049c70090310d160fbc311873718ce298a385c0430a6218ec322875509961cec3dd8919122a3c6c2be85d107de24742ce81110e151cee2988e0107de41046a78a4f14c21cec51d47558a6218ec322890913e227a43fd89e5034215f470785d10e9e0fbc39c8f8713d906fe0db878d0a4e06fc4918a6f226a296a0dfc63b0f1a31340db8291037e38043c6863b189a06dc14881bf0996010c8a085310c82192432285cd07e2315c3dd875498af0fc40df84cb0c76450429886410c92191489f88230eab3c6c1c38f630eaa2df461382a3159d06fe48489f113ca19640849138836f14bc31d878d035206fc8a08c4d0a4e010c14b8c5b1de60fd40db8a6f14ea1cf463741b780861e348a0852f0c7606a40df8c4d052e316c77983f504fe315c0db84cb07ea14c489f8e8d2242293a779d0df05d20df478d4c5b8f1a149c62d8a6f227a296a62dc52f0c761e340d481bf189a0a5c1fb804304fe3bcc62bc52713e624244f887fb13ea131c32c81a1066e165c4f68b7521be1ee61be83f68f1b149c7e8473d898e316a0dbc04322821eec78d854d0a6224643dc827f016e084428b8297124a315c264891d0b2e36046e2873d043a3d440db8e0d1d1a0bfc06b878d199945060d981b1184d380632086490c761d546c0ce011b01315e324811b16ea3b9c0ca82e506fa315c0d88f1aa27f196431d8c4d04fe02d289ac5270c7644d4626513d8a4e248c31d8c4d04fe29d42b786571f721eba89dcebb07d538060f38e00a273068431d8c4d04fe3e3a871c3d51fde0d9c11f85689de718ec626827f21c624947798a70a1c718ec0d48c4d0a5e13246e281d91bca438c6b6815300d138060ec8de48b83195426485750b7a1e2c3a986930b8204a449045c19c1e380479e81a1084623c416289268b7b170431185bca26f18742c65135834209fc1488a3d02123d742ef84250f5f29dc16289928f571ebc3d584828ff71fec3fe8f1aa25f15c432b912ea26710e420846478e9e15d432351318b32023412083370f0205b436f8b708d2b166434a4deb9bd627c2635c65718d544be89684548ee31dc44b9512d8e9e1d343c2877b0b7618a478f5129916a08b44f5460b8c1627da0a7c14f08ad44961b38412a2430bdc53050eba07e2612817c4131f2f062c1f64f7782122d7a5efc1091eb92f2677886f8904302c43dac1110f69191e2cc8646903b181c3cc814c8f6b0bdc2ce8f968f5b1b8c13147a98212177a36cc10b0bbf194c818425b87460fb2021c25b06c6010a2b7c1a1179215bc3148bc2887b10f47bb425b808614d4292806704b6177c36c47358f9212822efc8b3111622ec0d085df117e418c89281a71182434444c45df911622ec0d080b10f521eb424286410c76145c2d8828b0cea40fc3a5874d115e1c7c3bd828f1f620d3c16b807705f2069c1fb88991746177c46046d98086149c12d88ac8d53301c09446a194f6090454046758cae117212dc0670086149431d851704b624642268675056e0b140d38917124e0b5c831827f051e249448a85990c9e15c434ad07b17bd19d6021852504b6448405680670a6a248447884690c76191433a892522320a5483185d9224a15ac2c2818507e2249c48d8c0f07da1e74213912c8ceb23c448c85170c8a195c80a90670e9e1d2c3a687330e3e1dec1a782f505f20bdc48e86750f721ed424286410c762e8c2ef89268ceb16c448d83f7084a15d41ce836707c9177e12b84271e3e13542ef867484b7448403390eb04b61a540d3906314e10a7636f829c8d2b067c021852508d218ec322899114e2446414a90630bb244942b58585030a0fc45398a59181e10a41f68367073a1cd43508695205e053212dc2cf0086149431d851704b60adc16281a705ae0a3c348c28b2251096e14585b1033e02b40218525090a190431d8517149e208440e81290d161a4438f86851f620d3c06482f904b629cc5d18a5900d20fdc7868d6d093e0c446a4425b851604a4349878b0d1a1b6432785712202096c60385bb000e13542ca86a8a1d7019c31d90eb058a069c16b906304fe0a3c8558a79147e194c7e750eba242010c033819f015a1494320863b225643ac8978ba3224a265415c8f4394ba2934212812d1e86115a897c4690c7619144cb8a7922320a5483185d90ad616140c283f114be303c21283ed08ae44b61b3874f0e660e72875c19f0c76145c322865321a2419c4c489950e9e1d2c88c829520c61764399871f0ad616140c283f1069e262c17a842321d544ae14590aaa25329cc7fdc64f149e292451d844d0bc609040848ffa853b1ba412f821305393d767ae8456a24f0a2c32b8fb8a243019c02185271226067c293863b145644844c181a705ae418c13f828f145e40fc50f5121a24243441458a31145e44962c09118a247046c13e51218332190431d90d1025228c43478ba30e9e28942128456a1a31e742138f9b8e9e1d343478ef1024205cc37c4deb917608b45154c31911608b4489477793ea22fc1168a2e8ee3226411689828c1723041168a3084af)))) (q (q (ReplayFast.packedGroup 6 0xb1415b90430e5e248448a891b124e249448b84470cb20b342cc85750bc62fc27fcc16d036e170431d8c4d201e3fe415c8921123623c449290f7122d410e0b685c11fa5403e8328fd29ff309fc49088f1124e24947e2c6591eff06748204f5b8616437a625cf5b1ebd17060b685c1036e419462585c102da06dc83286590c76313413f829117f63fe2601c57f0c3d17060db816d0b8211d429a847b18053bbe26385be8b8318ec0db8c4d04fe17040b680430c82145c7bf8eef058a0adc2c582471f8a28bc5388a3f14f2293432c81a10212178c1208ffd053a29943a58b6d20d229aa7e2c63b036e0adc1628c4d04fe05b428b86551f8a195431d81b7056e0b14626827f0c8228de0d0845d207e1d3c520900f0f0a15c45b686c3146d403e5208a33147215c42f184191f753bbe2e08eef14e2380451f4ff9943e08bc4f24eef9efe18ec0db8c4d04fe17047778991147606640848ff905722924372c24116e21b94349811e9ff317047bf863b036e313477789911476166408481990caa09fc88a8b14807f00fc07d4f9b89ba1452777c63b036e313413f90eb1ff218ec0db81a10caa313413f853502da19043229021082a106c7cd856b217e403c51c8a3706f6103c205818b06463bbc25883ec9f3718ec0db8c4d04fe195481084150342190428b8f9b0c3d403e32a8c6e9ff343ac32a8ff918de29027fcc1a10caa41027bfc63b036e313413f85c102da010c28b8f7f058a0adc2c482471ff240265388a5d14f229345e1c5770bc62f0a7fcc6550d2a3f165158a49147629cc88a82cf0482178c084859917d23fe234ac1a10d2a297c3da8a408d2b111c2b8856f146a1a545224f7f8c7606dc626827f1efe29c452e89950cb23ee27bfc6550c7606dc626827f0b823d440d08f7f13161ed44c24f7f8c7606dc32a8c4d04fe3ee46ec4f5194b226447a88a3a8f6b04243da4c1d836206d413b49f79e7e16f22e0c5c1036e05b431d81a90e5e27dc7e282b702da06dc2208c1d0316045c0508064983b1904324863b0c8a0274807824b04fa12dc7bf49f782da18ec0db872f183a1954626804304fe1704322819913ee15ac2c590bf0572410c08d900905ca12c47f2827d036a092c241801f0a522ce24fbc16d0c7606dc3978c4d183a09fc62581990caa05b428b904113ee408420a8f9b0e35410e513822f13d940860cc90211ebd410621390318ae23f8e8968f5e9f8b25cc11789829ebb06840a681731eb93e6e2778cd293ef27dc1178a308b8306dc0b6863b0e5e17046254f61a0de04b47f14f2f9672437a625c9f1045e28aa623c4c70b7930ae1fb8f0c8e5f0a3c62645c18cb2313413f872f1f72170460eca2f045e27d22e0c56f0b8227dc16289728e5f289411789ea836f05b429a81811ec206dc60e810b0e5e418c0cb90850cb23e3c22e41b782da18ec29a81810e5e42140db829520c6069c61581850c8a0fbc2ea83e920020ec41d48c47084e35aa60eca27046222da397c16d189619547b09085183a02d2385c52d0e5d06de0b6853503023d840db870b20c6065c0d390850cb230ac2128f9b1e7930ae4c1823111311c2e0b68c4b036e18ec29a81810c8a421438590311e5e0a3c7e282d707e606140d382790aba30aa818cf61034219548184fc582360a3c13c85670f1b0fdc773470b82da3d8484281a1036e312c32a878d0e1641047e28f2e8e1705b431d853503023d840218645051e0b5c0c2870a8f1b05b462581b7210a19540d0878d1e5e40c60848fc5850e1ed62cc8ef28f1b05b429a81810086191408d828f0e1709e460e8c4b036e15bc6238c6101d2163c2ba8d42836f289411888b482db010c0db816d0f1a41942938a6f0a4e248c2938a750cae20944138f1b03421ed4531911b147a0a1c385874f0ce91ed62938a750a6214ac29786450f6a189682b8a3c87af042c05782f70c4a0d3c1eb871f0c463f127e8c4251f4f115c7c7cf5b02410e1608d838521bd3d8e6b7853b1ad93d46084859903323bca385c7850e1615ac8224ef38aea2c521c2c56704f904ae320851702ea04ac097834d123e0c641c284128de70fbc3794e018cb231be08481a105023e3a3dac1c30236303c13e816f21bd1bce1be811987d20f9408c830a89f30ba417283e482df06d41748567090505b60db81d70a5614bc29880430a2e191488d816d1242293c51d8813089a0b34084816f20ca418c45d8197030a069c0578c0f132213e43da8a6089f30fb41c28a67025e0dda0b7c92114760844538911f098e195427c808d0f161a4c3798bbb046a1b347618db9062905b60db85270a6205b4832836482db18ec0db85270a5e14c40b6830707ea05bc48c8925123a131c821416fa23641040b783ff989a0d920b7c27f1a9d05b6293852f008619640db911b0c76075c29585310422190428b864518de09fc1ff8919124a24542638599011a0cdc3c5878102de05b40d187110dbe0d3c13282fb05f23e9a637c2d721f2061460783ed07d60ba41fb837d09050ffe0d0865908ba1d3c3c2911b04fe442c1ff914118de04247c74c6f901628fc24184c7070e16f42b585750ae228d4520837d0572316e122856887ff22fc81f88ae8223111c320851712322454445891d059a04442cc81a3015e117480a874f0e960c6439c87590cee0f541ff812b06ce315e209891e902b) (q (ReplayFast.packedGroup 6 0xfb478a8bd3061506de40a87ab0906207c3f14117822e0d8c0c0412b9032205c7a0411782da37ac0c0812b02da2fc429185250222145c3228117045a04240db8fc50de61bd43da859d16be0a1434586df0e6e09947c381bd144506de0b6822d0212068431d81b71fa209fc3d08770836f06842ef8fd10c160b143b8411782da06040958523022218ec32282910eaa045a0c0c111030241940c081b702da28b4088863b13e631341488a3d037a409c5374181836e188c4918827104a05b45168111008618ec3228181117a067c0569063052a06140d38a6f1326111c1b2852d0a52120c2be85d507de298c0858377147a111c0cf828121a2031c53b88238572292a1bbca2d059e072413d82791d62292c09683768c4706dc4918a5b0c46208a3fec4b11ed51dde17b87fd08b9188e0b681b7145a044431d8c4d20ca09fc14889f3147a06f453781090342048c345868f0dbe1d3c132825f0c46090479e8776904706dc52d8923022205b40c088bd20c6069c5378993103f10940cf84571fa21d340b98bc88ffb404c7c647b780420c2a3dac9e3104227a2082c105011908b650f89e5045a22ba3ccc6410c7610543da477793260adc525457f88ea11ec299412b8086148429187ab02da15fc09546f5916e27b41168a268d2b05343cc8f1e8d232ce41f641d18212166458a412b8a4614840b680430f5604ac7a0414b85d20b9486f8818822f09e413b811703a104460a581b712460d8c088414b829604440db836314e9191e3298427204115be0858698870333cc0ec8cfe829704440a581b706c629ba0a5c111029606dc31d8c4d06c628f413f903e829718ec0888c4d04fe0d8c0a542618f720faa0a5c1a10cea1d2c38f8657036e05b428b8a2d1826298c0a590df05ea3e341aa8a508297068433a874d1de209844c982c514ee15bc8978a5b0832052a130cf5d084a106c52d814b86f629a2088c1b702da010c31d86450c8e04443bb8a2f14ea20a441588bf124a29c405685210a4a148c7a081a307020b5c0c281a7132a052c51f8925050209820a5ca53059e072413c823f02de090c526812d1eb62994085814b17521884377829e870329c4492816d145e190428b827f051e28fc0848261058a0adc53c8a4d0ca6178c1208ffd053a29943a58b6d0dea29aa130c925147e04245388447132a031c52682b921da29e2088c16d022222ec4908deb070218ec16b81a7132206140db8a6f0a4a293c226819f05161a4451d81090b320982348c1b714de1494527844d0086207c4118f410a46148432281c904f205bc1218a49018e042c7ad8a60870305b451582cf036e29bc29289210a2e0a3c1c082c5056e1a421c0c28f14761664490810904fe06dc5378525149e11340cf899104c3031c52482b914e644543278b148223044431d82d7030a060c0cb8657036e010c32085170c8a44ac491888b0f6e1eec29085250a463d0448c901508ba098418c874b05061ba448a8279047e05bc1218413122e38fc48f4261836e248c292891902da244c05685230a4218ec16b81a711e206140c181970cae111c02186410a2e191480a845d07020c643a589270572245c0968261122a09e47ee816f0bca315a1c0c6570c82145c2fc85c1131240548978319082a443c82741118c8e044415b82c504fe195c223816d0c82145c1c08bf1124e245c14785e3122a3ff42cc891d12ba2db448f4381856e0b1413f86570c821a541c0828f146d0e062b881a102da010c0c085210a461ff445887ab0bc611047dd8419117204ec1c047fd82da0604021812b0afe3d042b881a10cea44bc3a784190f0a1b0c3fe822d13de2d3c4f647fd94522d3c51341118c8e30c4088457f901208b43fe412b970a201a088c657088e06dc0b680430c8218ec491888b12261edc3dd88f117e214940d180ad1e820a3c48c811106fa04ac3a5879d1ebe249c20a857e82570b3c28b86450e3e3e3409582f50cee041c1f6457f8afe1ed6285861e8d2b09fc0b6860b051e40fc52046478c8e0b1415b86952012249234ac63b0c8e069c16b827f056e0b140db816d0a2e1a545378a2b124237ac5398525059e0a3c7fd46958d2a222c48d8927122e068c21185e30aea3eea34ac65704fe1a541478fc50ade182a323c63b0c8e0b5c0cb87b5124a29c44ca8f430572434453c47b58c8e2f7c3da8920903b10a440e4bdf8c76191c16b81830cae06dc32085170f6a248c445891b11e2149421285751e7a3d1448c874f025e4054399891f063244941ce47b580d20a2c1fb8d3a8c8f3dfc147827f0c8e22fc4928a5d14e2265451f81a3084a2f7a323cf7f051e09fc0b68647117628ac49089911476067c05682cf1ea20424313864f024629cc3458677025a0ae4524464784fe195c32388f1131626140d087b48c8f195c13f8dd9123624543238f3c9bb309fc8938dd89f8b44a45124f7f82da2fc43bb8deb186309fc8554bf1986224222e0c64f1efd06de5f8816d036e170431d8c4d201e09fc32085171f8a0b1415b90430e5e248448a8925124e245c22386590b32178c4ae8ffd123e2db448e4fc582da06dc2e0863b189a403c13f90430e5e248448a891311e2249432c819d1f8a249c15c8917025a098422e4ff9831603fa130c2410e9e1d2c37186e904c2084c14d4bf182da06dc2e0863b189a403c13f85171ff2) (ReplayFast.packedGroup 6 0x437c1eb8b008a5b27842928ae10342145c094868b0d1e1c7c3a7834f08ae0bdc212841b16022bdc585837b03810a76895829c8a131e4c86f429d834218ec08880b90c8a229c47687d10a5a09fc82682d7056a06147ec829c8383145c1a7834d05ea0c642a74197808e07020bdc5090d29038608882c101720444320863b0c8a05ec14782d7056a0b0c0cb8183030a09e411f87930d42038449a89670cae2ea4481894b08b625ba070c0e10dc61b9411889df136e275c2b885e31f76105420c840f13a11b964d189a90516099420a8419081e2682371d01d13b9038637180e122562b145878f6106ee105420787ce81c308c414586e515362a042b880e120dd1b96145865501691b8e4b686e31596205458946e384621964541845b153d1a8635089351112223c44b89670ae2178c2138fba8d431b8c14e86a111d6175447246e3914e22a4452828b04ca105420c840f11451a8614e865505161a8420a840f0dc623a41bb88de8dc7191c20d88e28dc3234c2ea88ce8d4340844748f61119d0a764688c3111d905ee05c81110a2e0ad4161829d0dca1a8449482cd0b320a0c3708903129625bc12085e30c9e05ea370c6551752259a350c6a10dc226bc55b85d5155d1b86118899914fe175453d46a18a2e0b3414385990d421d9c4ef89b70c9e09042f18ee10dc21b8c375875b02ee0a7a3b3c2870ece40fc562476782120a1c3d646a1850e08c4350903f13451a861188287111a40fc2b8828715021a843b38fdf1dc122360848287150a1eb6120812d018e3b8431690ef0dc11b9649a86e514fa2ad2372c19f0dca08c44ee8acb1626090440a46e582120a0454189a7153e090483780c70dda18c43d6429d8a2e4134464829d11262234444888f112e195416685990482178c0bdd06f0dda1bac371875d02f62dc214ec8c9209a0a7444e88cb118d0a7608488c90b324134372889b1152227c6c4824105391b96294819902121b9446948c9926a232445388d111da06641208c318fa23d82615c2870a512a1e05780ad150d304e08490bd0119300e1188a8a9197068432b9041207e232a5f8c77b0c052f7e16089050ca62f2622d82b512992ea611888f31256116c49b4815902a3d8253ec23114f92e162b885bc8bf71d642fd85b896bf011c6624aa180720182526c5710aea236a4f7c1a31da925b654c8231161924f64748891118e14a44524929927a08c4494493592da24d4118889492cf24c44b38231112127a607583c692a70b5c0c2827a9057190431d8c02902b2c34589842713b91f4647388ed084e229a3e7c8df160608c4549454f8c821914817414f825a053a261c2411ec10cde4d68ab316be2ab2092cceb0066320a08fce591df2398205cc36302220b0431d872f024a047c26e80c503ae145c1af85330946205405c890312da1f4449987cf127a259c4a982cf0b32111c32b819d01620cdc22e84c30e9e1d2c3c2871f0eb216ec1a6854f09b21aac366823c902b18ec13f8c4c817304941af857f023e017408881a905860ad478380b91792034c2638815159d049608882c113d2047c27781110c7620ac626872f05860ad413f8aa1175102e612382450afe02e4092482b93d2044431d8c4d058609fc41549e98c763134088827f0582047c27781110c76145c4f4872f05863d9c32a84c713de04a214ec5e3053a1e024f7c693180e1e2c0468ab293d31cbc15a82c313d227645588ac71622090487a906e93d319644f48622824b19240768124823f0174088863b13de0b040d4872f056a083c526880f0322009440a8245023e044415a82c305822e14481896d12de252c4b38bd38c9e116a5c2c111056a0b0c1608b85179325a448289711bce253208fc1a9022218ec15a820f149a041c626827f05860b0408f882b20662ea64eb8b0f0a522aba08fc1110c760ad4107880f004a09140d48a4d020e07c4626827f05860b0408f8b8586be15fc3d5858b14512d7e0cc8376823f353c4ec8ac7162206647d0901b023d2d3e0fd8080949b19244078a4d1e8d2c560a0905884fb09e40f6827c949b01f44074a379e220c52514c4c7159d289e0d08c9c93df027c08849e998de191c55c495d8aba0922415cb0d12da27743238b12904f094c69748199cc614ec730481786fe0fa240ac6491dad203e27382088ff712c418347ab88d21eaa0b6c64507da05b4174870a89f313e489d469587ee0fd4322816d0d2a0fb41d184a11e811ed60d9820e8f5711ac299471b8b0e1c6a3bfce811d5a0c44747477181e20a94122405380a60c2a3aac4e704091cde1208fee8deb01f40ca46f387920f442ad858a8d2b416c1fa462393c226c43d489d88c1710cc20545d585161702296c653204114ae3458bba8a530664327857103a10dde2f08421025e1a52142cc2b154d09962b886571fc5098620d812f0efd08b621985f4837b139c10141818216165c0b7c28b1de505b613083ec825730f44c941178c8a046c08b90df05ca3c6c0d881b504f9045e295852f0c8a0ba40b78f1b036209f2088c1110302045c0b68043025506de32281c90cda046c59c816f07d904ae29185250a4218ec28b864520ca418c14a9119032e17640db857d07de20543d58813101e0f5c09541b7852a18ec32285d921f2418c0d381850306446483283f1037a1fec0db8812837b19142bd855b0592))) (q (q (ReplayFast.packedGroup 6 0x111c47f45518892112c2a883708edf11242258551072e24043b78370920311242238601072e10aa47ec44908960e642a888fd0e4923fe300842a91fb3c8c1b848f9889a112426a831a91cb23945a348eb80e20c72474cecf0e8523960038bd48c47126486e41af835e188a471c5a50c9513fe27f8f88919f016446748dd8b46174a469cce304a63492468ccbb19860c4466648cf89720c2a361cd810d85232e155902290d3158412345638ac621ac2ba88868ac715dc2b888688abf158c2af864a9193444c11b48c78c9e178c7d08eb90c0d22a62ac85570c95180e2f0841d0c05229e07b80f90175228e32984230aee178c7ff84548b3f16842cf8482913f168c1f785d0913b439c771831e912b198c62648939eca3992446c19f024d1bbe32c906687d7196c30f43d789260f5a0f1c5a307d5076e37781db03d2078c6bf47fb860e1fec40ac4b50c951fd67eb82290a621fea3ecc1d903ca377a115c1b104550a7632a829c8faf14541a347b788f21eda029c47500a519ce3398d1c8fa311a423985148ddf385c3778d928f9f137c28a42fb8caa0bea3d6c11b16ea3b9c37d904a8f37190431b854a8f23135484846eb85ca1baa3b3cb03161e10844eb475d9c6e38941888e1e8eb7132c2a044d9893213623acc2871dc10e162d783848b4f147c7c643878b4e0e1a390c493176510f62f5843c8e2316bc5c046fb89723f9237ccff51fd91bc6027904886ef0ddc70741db9baa076c6cd46ef83ba3742375c4b109051b960d08f8e8dc7005c00f80648dc301f415780f1028d1b7600c802100c91b5e0278b388d87366471981dd1ba51a861888d968d2b1d1437d469199e60e64674409981323482339cd210736344a311c4db1d0a1c4a2b9c9e513e2242482b89f48adb12c41aa85328a9f01cc8564543891a3aba26cc4910916372222dc48d0926126474143d789ae01bc7db808a86ef196433d414f833a053a1a7d0131f61096e1fb825b07e90cde14381d085f7383c263867a853b131c2a142859aca0e646a542619c4638cc1888e1c84b304bc20d86f8838332a47198d991be2123484541b7995616d465640998f363462049c093013105ee1db83f6821b1e743788fa081c3126c2fe40b98cae3bea046cb7102e60a7a042c111058204441618084810f1ba47c082a0810b038429280b9022202140438969112224044a88931150e066c22682cf056a25ac48086410c76145c3228949025a178c046893b051e0b5c7ee8183030a1e4413c8f1f0f26105420788fe811b178c327859904821d74375906e810f0384042808d0a4a2a1c086817b0c7604443228087036e26b414781c905ae0ad40c282790f26070434889ca83830a2c2cb810b163506de1458eca810f0384042808d0a4a2a1c086817b05160384042808d021a1494543817b0c9e067c31d81110a2e19140438571217e06dc14782d7056a061413c823f0f26096436e86d70e221ba41a7906f05ea437c56041b781c20214046810d0a4a2a1c0bd864f0222067c0438571217e14a419b8aab036e07045848720836f0dec034858d0509021e327819f0c7619042b890bf06ee2b5456b852915460a3c16b866d056a060c11f8793010e2aea0bdc19f13b205ec08886410c76191413f828105ae2ac415a8183030a2b1c13c823f0f263d8420a8421081e2c120bdc52515b6113431d8111033e19140bd828f05ae0ad40c28ac704f204b42f180c7047e1e4c14f810b1ec21bbc57d84210e220704582417b8a4a2b6c22681111562042406382b5158d043608885251622276c56e828b089a04341458ab30212031c15a8ac8821b2b7422689db0c76191414781c905ae0ad40c28ac904f2031c3c9810b1e5e2bf2046c085022202e447388e9114a193c145857103320ddc85f88df11ba24f40cc863b0c820a3c16b866d056a060c11f87930dc2021e7b08415081d0216070811102f60a7404280870ca618ec29286410a2e191404688f90ae2419c80a810d0e9a0c6413f82830ef60b5c47a82b50306061447b82790bc61e4c303841311fd04362b880af0ca6145c833874f0e961e1438f86c31b120d3c47e859905ea23d414790df036e19b2046c6530c76190428b86450f3a1d2c38f857108b641cc04680af069a0c642e0827f05060b5c15a8183030a251c49c82790f26104a046c2b51281021e329811117922412042c29d0c76044407085250c82145c322890712e224dc4aa8657059e02b48339015010a1d2c18c827f05061ba416b8087127d021632b87d70fb218ec32085170c8a419c80a874b06321ba4042893f051e0b5c043c2b5030606144a78279047e1e4c71f841312c9021632b90670e961c7c1a7874f0f0a40542238599011a1d642dd84a909b215b42b986a705f63af404380850ce63eb40868260853b044405c8889112a225c32b845b056a223a0bdd12b02f506de15a879282f70a740d0863b0222038429286410a2e19141eb86530a5a269c4df845d202a05ec3a5831904fe0a0437482d713620ad40c18185137209e411f87931c7e104c4e9417b8a4a044429689bf0ca6068428b845d0e961c7c7c682f50fee14944df87f50342148c29085171f221ddc3118107139a0a3c0db817b16e914b60d090d087af1494544863b02221914296827f05020b5c55c82b5030a072413c87930a4a2b840d085171672) (ReplayFast.packedGroup 6 0x355e3f584230fe1353e0b183ce99f719847a94c8d8aee20724e5c2e705d217ac4e54c578a620b9417380c306b52f46011801b00c12d3e7458e7706223a7a56cc13b1fe929260618ed0946f1df43c980f101fd282e14885a504f206147624a0388d211d45804a0186ba233a4bcc43f079d24367f98b3904511cee3258405045d1a961af88ce898b06a47624097812e233c1af8066812f025c0278ff3167208a405b8066812f025c033422f8abe0e3a04bc35f045e25e40278065007a00c4371873b012e031437d8be505ea43fc1858b3908e611d44868a030d4a32346c283331b0e01c404586790cfe3b343808a01041a1312500c39307ee1b0a352c2c3056a0b041258cc30d4a2802501c2b518ad26061ec83ce845f04441178981096a1f62117c979012e08bc08882f5156a27cc4fa890903421c8a117c097022225e417a8a03156a282c7e9822f0cb206842048a2e94170bd453a89230cae06842044a03812e1bec0ef8111130212d46ec90a293032f94501898108d21f62501c4730fb126064c083630a29260632f8bd092f3025c17a897914060d7c5158a711302293a501c9f112f325e404b86fb14060d7c50a86e317ca013c17a90ff1672282c51b8a13121b19944868c4c946f131c2d34a038df6025c4bc804f0dc62f9417a81df045e0d7c87f8b39121a2c3456c8981899a169e78985a6921b199415a890c92f3013c04b86fb13f60d7c54c84cd05860c2c23a846915362a642c585711b9607646f4490d852e2584661414182822d3a391c659098e28da352c6a512fe282484e8a1c8d4b19642638a37033a25e44c0808d12ed1826524808d147510262668a36812f0f8c1b180d701b6013c5ff8be505ea025c44a827f0cc63b1432584090bba0d7c30489f1121a27ec4ff8a0b056a0b041678109089a169c0588a0512f61c8c09681990d49182667d82c30582083c2778d4f0c12286c4888e011405353e47789770212353c4be4609884e06743044cfb93e624246ab89e49933196c2e985d90b060fc23ecc35f181d102681a83e3009e2ffc5f2830f0c950f8e25a85a321450c3e27582ab0411025e37d804f19f6326404b8d8683bf1f640ef8d7e812f035c06980db009e2ffc5f28351061e43fc185847300ca40d401d832d06660cc404b820f18ae0aa41f185f4812f198c3258ddd0bd6102404b82c899f700c40324c998df632cc64c8d849967013c81c4c9981ae323403880d301b6013c0628be5011619fc3808c991966076424c82ef07262b2c67d4cb3809e32647938cee993307840f38f2719b113165d684c50932363c6598d8a991b32340ec8d82991b32640f38c8c8df310cc37c44df89ba137c3254deb82120a1c8234de78936156c2c84d2b9ae233ac1298d2a9bc7144428184828ad318dc2b446118c1a18441e84de18b4a40026efc65b0bb1232e23590b8902f232c169864a89b3168c40b445b88b613646d984871b612e062bd858109052b163318b80943302345624a019436281c50c808d140137662d7829699a333241cc8cd0861f12d42d1830e95cf084c26b8ae7001207ca6eacb8d006a3f526e9c6b709e9374621f83d0808708a476c80431f3502261e180889a97138c6a54d859ba236140f08db09ba3079c0ec8de09b0f361c0f381d91bc5361e6df81e11b0d360e0f08c949aff1f646c181e11b511f660f387d89acb149c0424d4b8716080c03d82289a5307ac0f28dc499d302dc1144401825e1002662ce0f0e9e1c3481d4893899619644494675834619d22a5c1110a95330e2d791228e63131c3984c9d86a2233a3a0c1c304511426284866c8803067420d8f010e82100262bc01500723e0a61ece9f0a763a82618cf0f0b152f7e1cd8bac97a711447d9422d86f608b2126c56104992ea64b48ba912e22f7c4924ba98586249214dc12d0535256e32e854a92af3b4c080494389322eb2398c65922610e7e7af839f0e621d3247dc2c312b623ec15a894291f72ea447d8bd312ad14be5d488fb12360b0c297895a9817233c5ba4bd18c26192a297c2b5128642744ab41d3816e309c11381950a5e074a5e4c46908ea16425d4c2c112351bd6100807b0de91a06056851d0e921a040654b81852216942ec4b7d8462147432c867b0ddd234e4698d5096e312642468e56967b124424584951d5d0f8e1f18194845706cc1154b1b8cc20a4c2ec4b0b8b4a09e2580cf410a952bee24990c70e412b86012801501f52b2e7698b7c85630ac44e048218a3e2082560c3cf07e110c65608431067a302a218c193062210c2560c00516792ae6324863d0676152a55bcd31073234a2046c283048216642f1808d0f02362255ac6650a95023636f86e901192aae21390709513061416b4a878b460f9253ec5850afa120a0a1c43915ad04fe0a1813e927b069c0b5460b85ce126c49e413f827e00ba194c3290c15274e1438ede939b05147c549cb8872102a4dfc5ef0be6120a4d6c4490896111c57c49a1889a112c223832315a925b62268449088e2b5a4b3c03d1f5524a65fe88eb0e3a1ad44948b8292cb2e4423a90a492ab0e6c629494b80763eaa49ec4e1090524065998901165a11d449e49478a6a133a4a0c00717a124f68528b3691d323e447488fe926b168c2e84929800e2f02481c5771d9123ae226844911d524065998b19165a2e4459b48ff8892)) (q (ReplayFast.packedGroup 6 0xa6014821502b21f543e6814b1b121e2c3a9864f0b821ecc41787cb083211520acc029042a11fc237858b02b2085c3278571070206841e9882f03a210647af8b090e9d0f4e327802d05c6006c17480fb0fd60f3c6c4841521f50e060ac87f1058200a210bc2c10fed056623f846f0b16006c016814901f600a410a864702b2084410b8f4f10fe15c46a1801b005a052407d8199052e097432785711a4242fc1c087ec842f191c10b828f10fe14a442342179a8615c443f421585ce0ba410a87d5058221fc3fb86530342109c7af874d1de209647a4856e842b15c414587cd05821ecc55585e30bc220020acc21502b21efc145883c842b08540ac883c842b056441c81590f7e02241fa83d3207e1fca0a5c47f08de11f423b82e505d2165c2cc87c721be1f02014c47f08de11f423b80290f7620443f185d5102500a60a5846f034e20bc23f858b0eee11f40ac846f08fe11dc16b864d0cca145401487bb1022206c0d08419051640c20a5c46f08fa0564417847f0b1611dc13f82b70fae2044404881b101a193c2b88449011a04cc405828f02963d3c2cb90450f021ba483d82a1042a085c6eb477785c60ba40b48d4e8e8302dc3a0451f8a3e1dda119c2331e6520be21b8ad890070b9417485970b32361a339c0af015a19ca400c2e705d2362a3fcc4c710911fce17282e9105e437c41a47ed85ca0ba440190df10011fae17282e90b2e16643f641d185ca0ba485f81d110da437c42247e997e21d323ebc5e30bc221423e9c2cf02b220e2014c47f08de11f423b8813005211f43e2c20f056a08223e1c51b0a3a19ce42d8c57107115be42a89cd10f5117e0c7864a87f7334465d437986f236b21e4c5a504ed022600d802300ca075c03080c501120b8c17282e706f2126401b8eb30d6619f41fd831107923a4a1fdc08905ca0de401b80c505c60b9c74383c981ae439c46843799b6e0c446e2409b889611241bc408985c6026c1e48e7d011235221e4c2e30792094c6d643c985c6026c6a481670ce5026e011801b0136018207ec4990f1d026e3e182e305ce0ba4062809b1b5a36f46e08f3101ae324c01a8071011619e433f8ecf0e0215bc5d6409b818a1f0c016802305c6006c17382e900ca075c07e8e6d1ce60fec3e287d3079203ec0a48ad91036026c65d91110002117c33c8ecf21951f4e4328d5715b2219c43547c585c600b400d83930202352207ec01b004601940eb80c5005a0ba424c80371d661acc37f82ef07260e546b180fd0292035c8888cc88f8700b4171801b05ce370c73b8e91093200dc5e880c501ae332c038808b0cfe1c041778393020235aa346c02300360192339c2e30036390c0d68d488adf117c8658dc309220cfc6e34563879a18741e444af8b4a2c6a1a5c3c3068d0b6624c8eb2832f12bc0cb42cb9e9a35c20edc1df03b506be09685e3191905663398bd102b2006c0d48023035e418c03241af803600b407d847f0fa60ad41258c5708de0b8c17282e90b1606bc42e87f7110e21543ea82cb025a06641a5884b0482130c14081091a4e10541e782d88697315c42e847f08de162c17282e921be3adc43842d9889a11fc237858b05ce158c6b0834b0d3106be23f846f0b16006c01680fb0fa60ad417282e90d1a06bc3f587d71e1a437c1f941af8ac611fc237858b056a0b9417481af10ae1f0c327828b033242fc42090df109d06be23f802d056a092c0d782d91b061f6a16cc12d033234c41208843109a178c3278c8c835f04b4165847f005a0ad41258c5704220b9417382e921be2b8c0d7828b033235845bb82d910be21cc1a5856e85b30664145812d0bc6193c64690bf10c106be17188d305ca2b8c23f846f08fa0b6423b82e705d21f6c3e288fb0f8e10a455b8cf305fe231c6b48d610aaa12640d7468d8fa60ad434687b30fb61f0c2f1857115561f32346c47f08de162c00d802d01f60b8c17483cf082a1f4c15a80230516019488d87d7108204a4096868d0fcf3bc480f47d78fd21fe404687e68fa706a46ec906322361f4c6ec80b70fae07b411447d3803600b407d847f08de162c12481a9173636143e98a29109621fc63787d48fa7221443e88830fa617543f94dd9816e1f5c114801b22111f5e011801b00ca06a43eb80b7003619241648ed7054611bc23f82e305ca418c6e5c58b1397234c5718311159d1f5e00d80b70046088c032863b03da3132339c15917a2272c15c802908fa0b0c1038f6f0c9202dc7bd865f189a06a40168477028e06540f68f9285bf39bc74483111d2d08861f890e507d905665e881a5016e11fc237802908fa0b8c17482c502b22b64160906105be3ce415b9063040e162c11042df8582056456c82c508fe11bc014847d05c60ba4262858b056e081c110cf591ede1f5c08883cf0ac619ca0acc2c105be02dc014847d20c205647b782b7040d05660d286450c7619243208c4d04da056411042df816e00a423e84770582418415b82071ede18ec16f8c4c8bff067c2ff4d8f834e418a6c5c7cb139a1f0a6c3c84721be21ba132c1a104c936166c2887f0cb2220a6c2c6550cae21f26c1c08d0f811f5e237847d05c60b9c16081630fad19ce17182e705d219cc7158e391c5e0fec432484190821f0c42a852910ad35fe3328f528fdb1f9c86f87ec9aaf0b9c17490e890cf355c214842710cd) (ReplayFast.packedGroup 6 0x85215fc005057d1a76002886889bf001426f464b800a1cea117c005045d192600288168c8700144ab463d800a1bd2126c0050499074e00281d28c4b001456545e9800a25822afc0050abd166e00288a88ac300143fd44bf800a238a081c005020512de00285608913001481640f3800a03ca241c005090511f6002879e88a700142f44451800a12da222c00508f910c60028ed687ab00147694195800a192a0a8c0050329015e00281511dad003600280570615000e0068003011506261b6859b07a904be019909481bb04bc384403f8c4a248a002c005086200fc35e80dc807f06245f08b6901d200142188167007e1a721dfc3bf20f9043e24d810e86d30a8c1644189847e0624002843106d22d5c3e390d916d10e260098fe686d300142188167088a0da412987a518bd0da600283890861062613f863d03120b5a0c9c6b51d65063e7678727097d023e01d80fa800b064c002818f01ba0ef41e2808f06d1043e271861b041a1452002c19309121e3c22884530c86043c0028b1e821f043c0028b2a821f064c0c7839319ae1c0435a8007021d114e22986490c7a424a229c45301ae0d92228c33d08a2190e0028b2288a32ae40c98005082a190c31e845108a60cec30f8b450a7618045f28aff15be0bdc597478f832612245eb8b9f0f1e305c19e800516911e3e0f3818f07261e3a227c4c7099625fa1b4cbe51841063e0c7806901b90b1e76790a0831f0b1c3ea844f083a1f5c20a8189031e05ac05282c514e50b1e3eb816322061f2c16383690fc51f2e88181630faa113c20e87d70f961f8e0028b34889f1f5c22787db8582299a3ebc7d5089e108c20b82c5058229b23eac44f0faa0b0452b47d58faa0b141608a5e8fab10641608a588fa7297c20c8a568f9b108c20b8a6c86d311442278a6114ce0da452c47cb88a2113c57e8b0706d22bc23e3cb79169a094c5aa4489891212345cf47c3887e160c79d47c18ca63e423dfc82719e11ef627e850708a91eee280850f0b251ed6332855e8f67324465c8253195d1ec62f590048f4f323c64f825319591e5670c8d9304a63842398c2830e611e0e6908d0f04a633723bcc65308b91dde24d8bb48d5710ec09d86aa80af015c58b475f890605aa385c1a5013a1104373c59502d513b603f84ed04091aae0d28ee481830304017443586f61e8c21a8ff88d1b142446787108d13191431d85d28cef067c344829c8ceb010407583af020119ce2758454896312c440a401b80362e02311c01b1bc5179e00d8a028bcb006c53e45e1803626fa2cfc01b160104fe00d813e8b2f006c453459580363f022c9c01b0b3d13fe00d84fe8127006c049456f80362c52295c01b1f8514a600d870a8167006c05944d980362f3a261c01b1e35120e00d8fcc8903006c7a0447f80363c7223ec01b0bcd044e00d811288ef006c75d446f8036164a017c01b005d115600d848287a7180427a43c9843a083c08843819a7e0774670436f8b2a1aaa0b6c19d02d90d860d0889285ff00dc311405f86fa017a16cc03705b10ba61f784d884ef17ac89940bb892a2f7a015c01b042200ac05d4275850e304a115c2831f09017e23a8f5a8043146c02f401980420064030402b805606c40d98c27005608ac1b281b103661e52115c0c30a6208aa015c80700560b0c41f402b900e00ac16087e480571ef40cc802b105a0ba4418836f098500ae4038275052220ec17f883f0c9e00ac17488310bc609fc0da81b1198620cc2cb87bd1b121e0c3bd860509de042c16087b50fca020c67c4275836a06c413b82750c722a22015c02b0fca0b04403402b805620fc17fc2c3100d00ae0a4802b00320bfc3de80fb06c10dbe213883686c30ba441881b503620d841488295105a1ffc1208cdf19ea07646874361836a06c41e4882d0502090469142ff8ae220ea174c2b5100d0b9e14a806685cb0f647eb42e387de078a15fc5c30b92192a10ac5470a9222a2031c03d00c500a620f8429084a2c1a011c11b0b5e41dc5ba401b8052008c00d868d20ca01820e8c35b06c905b62128f48816319842e940898caa131c4e9402980520fdc044402d85fe0dbc3bc4029805a00a423f846f08fa11dc1618810805b00b41b18bd0805b0b9417481d121be02c432b8029005a0b8c00d821506c20d940b682e707021d3c3c282bf0ad60f3c16280fa870336ec33a87a685cf197c13f82d682db120423782e505ce06140c3816d06b50d8610a802908fe00b4171801b05ce0ba416280fb079e035c7838346857f16ec2de85990ff1074623e847703a211bc23f87c7225602c2099c74f0d1e0a2c09440b183a200a417282e9100621bc86f88470f9a0a1c1e980b11b0a21f43e181330fe20afc349878b1ddd0afe3e6819905ca0ba486f8fbf108d04ce423838110ee11243e98803057e214c2f282410ebe1b9c3ac40b18162066429440b186c2216c1438109070221dc22487d30a561b7c82a81bb1e9620e40588677025e04cc22a87f08a571a2c0914529858a1fc21e9c7cd05ca0ba486f8847050e04241c088770f62067c29587b10ce611243e9867707a604cc22ac2bf10a50f4e3f887d30f6204bc3398676870310d46ab42178cbe313210ac43f00510746663808882b30c4468940298052221c04487db07ea0a2c17282e921be213481f88808297336c68182531a19))))) (q (q (q (ReplayFast.packedGroup 6 0xcb68408d1a845b0d841c9806701a60e8414b8d1b076a0e943ba835f068e0fd462682170c7218dc465832d0d5608b420782c903161f1440983ec8eeb0a5c557856b0e26126c1998d1f1a26344424582ef0dee085c767810f1196216c3ba8ab9056a076c2668acb138e41cc43943a18dc60d8403383a1076a0e943d6835f068e0fd408d85af0f921bc402f8ab68f5b0d841d083a500ce0d7c1fa85af0f921bc45ff805f106640921d0c06706be098403380db01a6204c87f811b10f61eb4152c2a502a103c607880ed02a10d861d083610dba32cc50a8d1a86c30d841d0c2970fc90d8656c8d1b00ce036c0698d1f06be0fd408d81510f060d841e7837d222d0d861fa85af0dc61c4c1d08441086621fc46786f1028e24344b4873d124a28bc4fa8a7506c229c256ccd1b00ce036c069833f079e0fd41ee837d02a2445c3c14acb9a2e428468047f185a20ad43f845d38cb6174a3f2c7e51a212ae616282c10a291bd604781a70de9231e32f88c6956f0c2c467847320d60cb4116824a89d315fc2cd44e589ca13a237ac1530de92abe689803518ed2aae09481a118952a26075808e9277198c2d2893a94fb25a41254a5192d21df2516c2890a5d20865168a3d14c6208452849dd806e2772513c1e706f107e632d881a839b07e40e64a1d9e6e3c845244a15807a044c4154a11832a33a41874a09806a31ca4eec03318f925fe0278bfe92f716640848a2692ef1b0c2b9490f865e102a477c46d0a2913364bd88ef12fd113e22789dd099a25f20dfcd29037d04364bf8a15143a043450448ef92ee415c47746d99422286c50986d9121d29b626182288eeb01340e780b70ee929968848f24839b073422a471386c6019a360c7130d8242824a9cd8113ea24244f8903d13d924ee148895289b3295c26c447f94ae11fa2b2c5651275219632a8864865317cc19447bd94ca1ef2174c11505d129961b1801894af450400c438f88da0e3a514c1991039286632a905c8f5b16bc3d64a05874a425a501ce351c3a37c472e8ca893ff04b480f427984f23074089496b841e08244b4c2a3041d25262b38cb10f251cd61fa83f710561cd202fc3f500be0fda2b1c2bd0f26158a06ac969129203544b549d5a1ce3ed43b049d186fa1bc24e3c9ff142e28540468a04870f09141c38246937f2a6c53d8a99011a2a02282d0350a090fa623b83e88bcf0174237847701e60fb2282c80f041d08be079822e88a743e4229850503dd114e87c865d20ea179c40b84530035141632e850509f61ffc40d49818a3e299242fc0db10bd2116422819492c319842f34957811a245a49dc2a7048d23ee1fa83f7074e437a471c2a70bd1231e2f581948ed71dac2a9482b87ea16bc12d471b8e3620ac24048a996b61bec8358306914f413c3e68a5e914b10745334893827e10322c4c49b0b11203623e880c910f166c2c445ab8b5612ea442c41713a9220e1ea80f3079922062e990810bb121fe01183f490fb0ee42c6487b9816330a43bc8cf198521ce488828b143921c66cd8d97062236520accd1f02b23452437c3cf07ed0356046893a819f0354067486d833e2292435c2b91f3d0016002859b079d21a603e8efe8abf166c2af4867834e2e6a2dfc6550b7d219632b864f161d033e067886187aa11ba007c00f084e10644e8463d87ba316a159c5f105650aa6154863c90070134401485f81a60542429c4eb10a50f6e1fa83db07ed217642484be90b7126c46585148b53143c28085a8827b04f40a880ed0565215e2cd9024823b007408e485587be0fd2429c2ab0405214614a881a8f1f198c3c7484f961a286455740d9834a05aa068c0d901a20542426c50b1569212e2d48194909318fc1538278908f11a423a8dca84db0b44136484597a616ac22a43db87b60f3a421c33f07a1157e2af83ce8e1f1c3c7b7484180361a2241fcc7d19160e64640483d873634f241dcaef15ee109c4e3483993c2108c4ec45ad89620c2a2d4c5ad0b52115241bc5e1082304fc20844e989d20652372c6e502ad172e2e285cb032920d66d08da90622368a08ec02502390aa615481509067184c30c81949063171c2e78194905f19b41fa45db8612303c1f085db02a102ce23780b3010120b61fa882793020fda40dc5930ba5205e3449078902b18fc31b85d29027013c467890c9023075c033480d823a05423ffc5050cba085430687fe888b164c222480b9fe60d92404c35d060d201e776902a900711440ea4801809e2a823ffc45108a91fee074802e8ff311ec12347f7827e103a3f9c5e108151fc60a38150858f0b1c35647ed88fa01821e9c1b907a51fae6b8825519d51f9e01990e68fcb337412a8d208fc7135457d47d789aa3baa22fc4b70491101e203845e8fab178420847cb827e0cac040434f869e1e7214ec51d04620a723e3c1a11989102632b81a308111ed63f3874c86530dec194405585461e4a028c05500a205423d2c03b08610a1614287a51ad20e6c6a347a5872a0e5c6a84285850a35da324c6fb21520a4c336426f8cae308c76e8dea84db09bc13686490f3f01f40a8478f8b4a4032264c4c9051a16f228dc0af0a3608ca10ec21d101d1d7e0a8859508611cee71d8e2106221b5c71347099956328c18886d7194919ce50584bf096e19ca002c0050f6912c600284b08deb00143af4215800a) (q (ReplayFast.packedGroup 6 0xd7c10682d3184e13a2116c51303b60a541608fe906ae0b4c42b858d0726075c2f880851a26347c07e86a083b70b0415a8357045a034c06d805d0862076c14782d306b2272a116c22d002e0a3c1ab82b0845b005c01d82c101f5088e0ae822c83b707b41ab820d184e088c0249019051e0ad40ed8017802e38121abc3c70a260d5c1f085cd06be023c60743e180620a541e3835707ea0f841ec803100ba0fdc02780db01a60cfc1af83cf0f6e1d7a1abc04f078e018400b8eed0032144419f83330ada17341fa83d907c20d941ab83050fe618422b6c2e7067e013c1e38061007620b21e3c97f078e00c42b6851306be303c14a808e878f15b419f835f181e11d406980db0b2e0f441e382c11511165e0188625051e0c1e1838d2a8577401c15d81ac8adb0b9c289836506ae140c288833f0032013c018806103da005c01d82291862165c169856d11c634aa2cbc6390b2e3f2a30ac053215115fe1fa8cd50afd0e4666188a881870f1c30a839080a73cdc02940bf8fea02fc061830880a7014c4678469210d18564f483d0805700ac11145f7907620e42128429162116ee32b85ba8be30d9423fc3331491014e79b88cf08fe014c11145e190ca194c32c8b12818317840ca40bd817a03022b6c4df0ada06522f0c4510a65174604084768aff3e5c2064359848a1a7412380f106b215fa2e7c6390b2d171e09d840c883b276c20e89ce8b8b0ccc0e845a9848e15fc34e45978c7e191442244cd899a0a041458a3e80f701ec3cf4573802e310229ec3f10b5a0fb229cc60f057d141632987e91f49133648a8283124912ee699883d1a8512d61ec85ab0f79121601a90d28827061c2cb816a87070e0c5b343d3833622421d9c1a3033a22220fec1fd08a90e8624983d31d650d2e27585f6855b233c156430781e20922171c3c506950ab6388830716b612d413d42a584a23642134c0f1049509760148423110908be23d88ee83bf194c13341cf8d22338a0cbc1091549051e13482a4806300c406b8066827f04fc209410d8bc2103a047c4691ea901963de8523097500c601886dd206a023a018c065012e1c4c018803d067640e488480670092031406d847d032e051c179835f090a127c08685b10cc613143b88d2b0b8e0fc4378822f0f5608440e782350d9a1b54761876315c62b3c2548db9099e14ec67e41978062019c06d903908fa012c81a803d22120cec0328097112a313410b86390c76096c5328ce912ee1dc43e288cb1a55051e018806701b640e423e804900961b8c81a803d22120cec03280970e26043433182e3098a065c84083a30766171c0ef82c1028e1fc4320890e83bf1dc413f81111062073c56785dd055a27b44f289f313ce14e429e8ffc832f00c403380db021a198c81c847d098a1dc40258065012e0b8c02490350dba00f4884833b0e2634ac24f857d0b8a29b41af8197056a14140a341979ec62082086c27f006240e4025803d22120cec03280970e260a5c12e882b16ea1b0c4a982c305820ad410786d903e23f8408684c71bca33347468ea5032e1ae439041458b4a1742018c031028a0fdc03383a100ce00c40a283f70cc613143718065012e077c158c2b503b5077e088845f1395076e12289ca839f2b3c0f381e119b1051e508820e8063019c01888950062019c06d80d300ca025c0a285cd07de1b8c262880d0ee2272a0a2c065012e354a018c0310dc605140338065012e0fd462682170c9a18e40a381db05820ad412282b1039e077c4e389cb074a0fb408384cd0dca16a2158c6e300ce085c0ed82b5048a313431d8065012e33a44238f2c83b71b8c03280970ae6076c796846908ea162c12489ca828f19b408d90df0ace17c2018c067028a019430a86ab042e1b8c81a80db01a6025c0df8873006220342e782c1056a051c4e38433099a109c5a740318e2605140328615037e019c1c98c4d0c72085c36e80c5012e2994018835f0dea0b0415a82b108b6083c0f8810d06f23acc35986b10dfe1b4486d823d098e39e2158c33f05620f4237acee913ea1cf474646ab812e047a30ac065012e2dd4371814500ce173c62682b50c72091481b83e506fa0d7c30a820f128a0d1c1d489ca8c2b3c1c42145cf837e15ca0a2c14507ea0a5c0338065012e1f2408d90df10be0df42e7461185821fc22e7d1171395051603280970e26051436e85ce8be3445c42f45cf852e2dd413f85cf05860ac47b18d6d144e1b622e7cd6d06f21cf40f389f4828b0a5c032809716ea019c1e68d2b04d21e4c77e814510bd16a6485909d1221101e24d84df0c1a1452158c49b067e30c430885130b521854088819483a714ec73d4065a06a0192047c6e3011e059c37a406583a61b8c047806701b600ec032822d82a611f20e9c06703a6346c1d0822c855f344c1ca8d1883a71f941578067045a0d7c20382b10dc6036c38985cf0f060924122845f0ee215fc15181d2880f0ac437180db01a6198c49a880d0ee21e0a158cd1b07e2046c42f82b10e2219b4467894921bd0ac668d83f10236217c2d285cf0f06252437890df17fe0ac42d6422f880e08ba157c22d00ce346c15783a18b9a2252157c06706be346c371822d07de036c06987130f060e84124824508ea17c4796880d055e309c2bf88310fc90e8611684c500cd08b6116836187ee346a116c361045a) (ReplayFast.packedGroup 6 0x1e9410b83d105920ccc1af8f7100ee006c26682ad0f5a2d3a066d0650061010e236849b001a06a402180c3851e00c2021c0d30f4a0c1a006c343067e030c0d2847108d20adc0c4816b058a0ccc1af800d01a600c42448d8f01663e7c88d80cd093a07d40218260831314ac01840c38a0e127424d846d06860cfc1998267034e0adc13483650312062c09d8d2b203202c402780c30a8a0d6a0c4c47d0311099e0c681870092062680c816a8257445c69540cd899a01da058c03b220902ae43382c8803723c400d8993132206044cb865302ae1d3c3478785015602c44b98f77130a13144ca8571099102c605589910302265c329801b1326055c3a7878520ca2654263828b170902ae05589910342226400d83c6815722644c88181132e194c00d899302ae1d443b986850e9e1c344b9812b0996100c2ff8541019a0c5c5c680ab06ad006e4c88181132e194c00d8363113206244ca866101621f045fd8107130a12fc14888490591077e32987c102f23df2058c189132a077c4c685a30cc226440c089970ca6068400d827f02ae1d343bd80b121e615ac1f7898b0f6e41e427785050c06178c4c78ddd130d077e0ef859d130a06244ca801b0cc212fc0c08a0b054e0b220efc10b132206044cb8653034211743a7873906ba319c4c4418986c622644c88181132e06244c6828b0ca6068422e82670e9d062600d866513220d8c44c818912e621ac82b89850cda1c4425b81cb0f7a2ad20c4c9910302265c32981a108ba1d2c39f828d20ae177c4c281730b6206044cb899108120bd486f8b7506ce33544c790511e3106064c881df12e606044ca8657082d06060c4865d0302160c17e889f13190bf64c881810b061e3c4c282fd03423de434586df05721cdc4c342fd83be0a244b9418983be25cc4c881810bf2068400d87e10fba264c3e384cb1c1e1d3c3a8868f0e1a1ce43b98f77062e261422b8995052216946f08895118e0fbc095898f131a1d6c1bb810b05fa124428c81890ccd115e4c881df12e6196420bc28d0169077e20b81df1329105e0c0899120ca160c22988990f1e264c4c286591f9d077e00d8991109a264c43585b10cbe31340ef88988303105c4b98181113226440d08457078f264c377874f0ea21a3c34283c7223626141408bba878f260c1e38dfa83bf265437d81df2236260a22bc41712e626440348453132a0fdc435828b1a75114e14a8452882f06044c5801b109a100e44c81d7132206844c9812b0cb21bbc6628fa30a36132c3a5875105ea260c4c483770e7e1a14524862b0bfe0c641918175131e105c20141819322262c1b189930cb2055c3a787850cbe115c4ca83f7098e0604611898d130a1cbc5ba897305ea1f1a22bc99106c6264c32c906512e60a2405a418193220d8c4c9865903420602133c68f021622320efc0ad0a3a08c433b401b803623c2057c0691a35006e4c8811104ce226405789930a4a006c4c481df132d099e133897306c6264c32c81110a2e055c265867a84cf099c832899484cf18ec4358c4c815f196408886ef0ea21a1405789830a62099c4c440af834237ea00dc991034204443ef83630a4a14842918899131202bc43989950036032c34287510f32115a439c3631132195c133486b851e23c482b898490cb195c3298a78907309fc147883906c61784555892511e21704493485580b600c2428c2c100d1211e4ee8a089087369c07e8e5484ef09dc7b882c88d87366470e8037007607d401886c305b21acc130867d009e018406280db01a6035c0e083d5195206cc61a846e907b0e5486d483b832a09ac34e41bd8a62083441d82b9037920ee1ae80de8b570f642d546fb91e226444c2905713290e4637d83909073209453945698c7215a2415c657105520c61db83bb068d13ae2758204905b296c2638a5c9057196453a4825932224845388c2b14751aee35d87b71ad51aee2978a5d14be28d4615898a8427441c10986ba8c5f18bc76a482194ce108453947ff8a7608e21e6c3cb06720f323fdc83110a91fe615181368feb124c7ba87208fe3175c6ef85908fd312c418647b78f6e109421189968f7f1efc6be47b794e610a44c847ad974e229c53347ab94de131c538479f8b9e0fb23bacb3d1b69074e0e98e78880f18fc31b84068be717d479082070be6102a3b1c9690ff225aa2b6d0510ad91d7e7b18d1a87a706641e9473d917e1bd68018a748c13182453846dd82a603ea36cc49b110d1ae6223844b089a2b52355c4331fd51a8619d81da8d230cec080c50d03b503260cf80c881cb040484180e489f7195432889e0883b13ec20e4265851609920f0c1e115cd10de52b8a6c812b02547b94383886e0e0a23cc47912c119ce0da87fa8bf700641b18824805b0b8401645db809e176a2f8c64f0bf502ce02e80b28ba3198c33940058cca00122cbc66310a113de106886a883b06c43ff40578306015a12ec4f704ba10722b6ca7314ce10844c840f981f2249a29fc3b308b113a651888c1046229da0c8c18b032217420f9c06f211a3c5c0f943fd810203da07cca791482415c53940f781f203dc01743e184ae29621e3c9830462264a072c0e507d90ece0d083b286af00d41fe42b19d9e0c7213dc6550a7d08b60e5827a826f03c41224081826e0202031c04d00c5076e018851303da076c14a9025045a))) (q (q (ReplayFast.packedGroup 6 0x2dc16487a520c60f6c26940ef81de081405b8513022204720edc0b7023b08a420b821681df03bc20b820501b602dc06c810f0f4a1f92077c0db0062016c19d80ef040a02dc0878ce903b6243432286410a1e0cfc21b84d307160eb488d80250c7a0472077c20d040a037c24e80ef067e0d7c05b88130eb903be10280b706be204c20a80df093a081405b810f0366138c0ff803101b615bc23784d302a203bc1ea83cf21c9138e06c82c889a7036c05b81b303fe15bc23785e710be03bc1ea8ac0840b036427184f7041a3e7c276833f1ee208145ed801b09a6419441c420589c60834102801d09ee1f4427680df093a0cfc7cf8f7100fa009411780d9021e2b8442f830703aa046c7fb83f08af3173c2c983f481b30b1427184ef0af20834434833f016e027406c8489034a054408381b308fa120c79381ff20c6446c2db80d501f213343548a708b6f178426686e51f3216ce5d489150e62245a2bcc20d056e3e7a299c1b30bea42bc449451b87ee098221bc0b7086d076e0ed83068a3313742994517919e0c1a26cc0b709b1132e57086728853132c18f42ff9ae20bfc64580d7085220046ac44299af6145c88e42ff99e6145c6a882ff1afa124428c8d77085220442ce8d610a3233cc6bd85171aa203f418882851ab20f641a890fe88530bfc6be8cf30a2e354401b8d7b0922031401881d71a423acc07e91110a7610a228cc5190662358228cc2ff1afa33cc28b8d51006e35ec248851909960c7c1a48365018a16dc4ea42ff8a2e354428c8d2119e6146c17f81db1af60c446ac8d71012e07bc17280fd067e0a1217fc2ff006207bc28b8d511af633cc01b84990a363acc35986ff062235646b882e51ad20cfc41e8d7685ff00c469081110a2e35446798499006e075c75986b30cfa15e406281ed19d2035c17f8c8a8a8b0d4460742ff99e60bfc3f385448af3145c6a88cf3006e12640eb8eb30d5a3b3c28c8343191603f419f83331aee35840388267083e0c741a483648a2f16cc28b85788b6f14ec690451799e60cec6be81f50e421ab47678d7b091a145a2cec0710e421f5c26a826708421fd2265c48d0e3a3b3c35a8765094a132c3b0454189221daa214c6b10852374a28cc519009e150228cc5190a8335642a0833b1afa00c40eb8cf30a6a167457d85b3867a322a2cec33b1afa13542bcc32f1ac1151668684ed1ac1146628d8d7b19e6123469085790a8a322c6a880070d5a3b3c19d85191af915e62a2833d1aa115161b185451542322a2a2cd710a3633cc6bd8d21000e03f4357866914020e4c28d8d7b19e6123429a8cff0956429c267451b9af6146c6794541a02e354228dc1e71a4114661978d610a2f135403882670fea0c8419c84211aed01b6127806c860b0c145434505831a061c0b5430d81ee0fda02cc49b00b212e418683df061606c42e484df08aa15642ae8bd30a621922007c00f0ecd134e828882089a3300c57644c99c3a0e547164457a1620822072c45707760bcc23490e501ca0fc2261c7cd114a29ca072c03b0fb2039222bc0172219102601a8578878b2a84026830681cf039c36e43ad89c601ec10342ff806642ca08ec11d00f506b631c826b08bd0516331814482c736340d68163082e373a0d6cd091bf206b46fe8041049e09546fa8e0b078a3f1a0d6c1ad1c060c4470441ad82c61a946e7416381ae38240b18dfd193637bc17f86b30dfe00dc24681dd018a0bbc8888393029201a4684416382c6382c8408e0682c734246c681ad075a363411181631936125c01881d72222031480c43ad829236340d6c03d04a634240d68df484730e9c795421b80820eec7e341d989361f3c7cd85cb10b501b60368e12819f00ec75f406d9c9e01b46ed8d9f03b2033c723833b067a0cbc7288cb51c9614ec3f140cf80da376c6cf81d905fe03f418883931c9a392404b81ef081239448538bc680db01b406290c91a6101b66cf8e131c9e079c24684571ca214ec0368e4705b21ac435b87611c960c4472480cf012d01b67278e1308ae39440dd8d9f17d22f9c01881ed1c8201b419e8cb480db14ec0f3848d0066001c845840315f61acc35885b70b661344269867d0da218d404587ff0d9201b410d40cf83da393c70984571ca214ec0268d9f03ce06c425c830d0cda42a430a821100fe08e436786af000e32d4698820b019e0eb222bc4570676391a22bce4f1c26367c02681e705b21acc188867d1c92327469890c1196a115c6cf445d8b4a174a22bc7e71c95102622b84091c9d115e7278e131b3e00c40f68363018a079c24680d70d4232d40888033176633a4359867d0fce42cc72584ed1bed105e0f6803088130cec72383111c92252c698415b8712015e024801300ae056c23e44038e422bec357846121850f86261880e878f27dc6dd4377908e0bba1abc69505dd0c1e0f7803085fb205430f428d855a437a133c03321322eca0fac1d70061066e2e69028801b143c24e80430336003424d833f00ce0a3c14a8fe904cd066e0fa800d0086141c24e849b067e143c199819b03de01342eb901904cf0f4435d419b893612740f7804d09de433c80c85d707a21f94274801b17720f840cd41f58086019a0cdc2c91ee2006c0cd88e711da2fcc470419b833629ac5388bc514f101de28e8a2280870cfc006849d093606a402185d701a6) (ReplayFast.packedGroup 6 0x1d9406c8b830fce1c8411984f281b30ce4226831f0e321d1c47f86710aa231245c9844d063e1c7433f8033213e2dac0a480d8828702ec031844d0472050c18e895518120cbc1b58c36863b050c05d8063063a0ce4214833117f910a6226836b891e240a18ec633089a05c40bf8627006a0cc4619831f113a10a438e82330d6a0b645c7414380c602ec24784750aee0c740a1844d06623b245fe41438aee0c7403180bb091e113401a88fd08e20cc40a1836a88e31134198847082bf11342258b5e828715dc18e814307260fc41ee80cf0076057c0aa8f690fd9050e2268449088e050c56e431d88ea08e41c9806301763024253803511fa0c722bbc57700c511d603185770176018c2478239089a0ce41978ec9186d08e61c980630176123c226860107360e5c11c808318020cbc238cec9185d08e61cd8601091e1134602832f1d9230ca041c0bb00c6180420a848f0106113411c847108ea0cbc1b54475889a0cbc83f846d17223b2460c447183ca2fe4320834684731804247823921122d6211cc32f089a08e41b5cec916c108e6226804120fe11b4238823907ba0dac7648b8886d711340198ec91876011c5d280cf009a43242ca885e8177079405d8c11065e30fc6348b9908ea0dac356447583ca25021b5cecf11d502ee0f28c5900c612540f28475185202ec62783d90c8230fc1b581ea8c830f641a886b8817707940318495073207ac2a88c3f0ce20cc437e80bb18c511d60f2842d862231a2215c3311811079619d81e500c610b4320834316522d6419f8c0911d61c64338842b18020e5c2a8442b874e42220f2c42d00c612540f281eb07260e641cd833f094e0c768448c4883cb190421681e50686018c58c831d07360cfc59d431d888e0c7459d83b714b10c7622684490896111c2a086f70dfa1c0c76787270e8e0c7418d8551085600242308b330bf20c0c23a8b2c8c8310b419d834300c60cfc602849512aa07ac59b4541a1b62c72216c33b06660d0c0318b3117fa2d84216833f186d10b6224844701760e6c37b86fd0e4e1d1c2a8842d185e0524067866688eb2e441ec8475101208ba0f2c33b03c907ae4758ef5175907960f581010a82018c0f28beb06662ff447586490e3907960f581010c8215040f280628ccf125401a82ef0dee3b3c4758c3283cb125401a833305de1bdc76788eb17de00d424a833305de1bdc3808ecf0d6a23ac0f28b8883d70d0c3208b2902022c9c59f854103d603f458e4641867e0d0c0318641072630241cb8b5921123002324c6b51706079624b81e5176519061cd8399067e129c6298b3b189200d41998c370c8208345db4641889a153c38e867f213e0524067454180c62dfc3488255177d129e1cd8b6a80c7018c638833b182a129c5ce854118860cfc1a18c65168e23ac76786f7128620f42768c5112ca31722a0c063066631c2253cc2d00c631c419d8641182907760ee88f888530c7c0eecec707a5018e5ce844d0c922d1c0198063018a227462181dd065e30520eec06318da2f5429d803103ae03143248b470066124c75986b10da21ffc10880d301b601743208541185a2ef462e835f0bb5018e6368649168e10a460a8339065e319462183db03ae07740318bae885319245a38033089a129c63283310852310a253c649168e129c35986ff171a13b4188894b1859129e32488e4808f12a4226844b03ba011c75984a706051926324833d18291926324833518851926226844909aa0c6c38e86b503ea0b62320c31118d9189606586830241058e037807102c51746512892d058226741618a8b0a5a2a3a2ddc27f10cd11160cf874f0ea21a3c3428ff086c321042224345823e17441bc426d84da14bc0668a8d051642ac545426d835202dc31280cd0a5e0d14136827f042e1902136c36314b602dc1b18641042e0b141b08111105a060452e8f6f19d216ec1368a348c83163462282fe868b0d8c161858d05fe0d14324827f0c811926387804307ee1d7a1a2c34515e519061fb8d1b1a761a447b1463d9b3238d46548e3107b638a231dcd1d1a320e5c17f46358cd607ba317cce105fe094c691429f825a0a7a30acd6b05fe0e5c6b1460387b6338212ec25d174e00a4575842715d1177e49284c7124517461278d2d1a4a0c4469345cb849e34b22dfc25505fd032e0cf80ca899f3ebc26745bb8b3216dc76e85be8b6f06647df42fb85f6131c31745a987de168c3d1459d847e282a077c24101dd14f626383c689ef120483c41e19d9a3b0c0f044ed87360bfa158c26705b203f4356841f0561138e6788cdd0a7633ba269c3ef150d07160e2802a893b12345d94437865e0d6a1f5c5990b750e061c08cf687c3359455a43498b9a21f2114c349119d065e085819681db0d8c12287710b5203b443c4027804e08a21edc4930b390f560d983e087a712443b041ad8c8a06b21d6c29300610e2e1758846860306741e9404386c6010a167d0e50a7900b6180802c845300743e54219836617420e6c1b3039908161498de0824f1d2c3628757059e1a8c10c81071f7904762c183ea821f09fc09340d980820ebc7ab4043841a010c06f8217041a010c06f80d90c261864018841700b60d7c19d85ad0572352c082c11104c1010e06c820d008503be082875881b3083410280ef016e0cec06c810f067e0d7c40980db0062)) (q (ReplayFast.packedGroup 6 0x2984203840b0ab60dec30d85890a2a168c33184de81b30d9400482eb06460d1c289804101b20e4c067c1f5019d036686a8de70ab2102a067c083001203f45a5409b81062dca03cc08300f20cfc04d813b1279026e22484470fb501e60a4809b0662020c0058009006a01e45b0409b81360d7c1ae808300120bac2248627088e2d441a383510646033c58188df01b2078c5ba8b05155a131c4e9896281b3112404d835f088e0c8c46f835d1606033c1a8835301062d440a4800b001200d4020856b0c6618c431681770c4e036409a8139158603ac58284c70b721e043c486e90ee60a8413d829d09ae07ca075c5a30b920fbc32583ec81b3020c49e409b81361124223844d15ae04ec04183311279026e2248447089a2b5c09d86b900120bac020843d087610341a3837b1bcd020e06c811501360024175804101d601a421d8083068d045604d80d901d600241758041022a43a420583470ab2435208ac0d901362734075800b001200d42268447067e10e421d811513861fbc4de89db06ba275c03c800905da010406c809b139a2f2c16d8c2f187e2f7402b855509e21cb435384bd1875045606c8439082a01042b5862d02ee05c43138447029a1a5c34f86e90f2e181c56482a103e229cc19f820e81d7036404d800905d601041e183b1077a102c206863f0c6e060c0c587a30d720d74171840702020b5a06cc09b00821134224844715ae03641af835d05c62c0c0208449088e237c5c5844b15f20ef47738aad089a2b5c43a896301122c142be83050c46299a06cc449088e2144533409b81b20cc4020844d0892111c067811515ae026c551815b12a2050c2d190b700d20c2c59c813b179203fc32d80eb0c95056e2238115089a026c551844915ae0cac067804102b63c2c4a8828117da018c5fa415b889a111c4a8844d088e21640a185a3007613e20a1c447089a2b6c020856b02e2189c19b409b819e026c020866d02863c2c5ba4143819e045404d8876822b033c0208449088e0d4408a83231716437c5564115808204541918b8a822b0d4419880cf02860c8c1a880cf01b211242238875064e43941f6818b030a04542414143808215ac22481710c4e111c1f28a8707ce18fc0c5840f0285036619880410ad611240b88627088e0ec41de80cf1dce03641a884d307ca0f9c31f818b081e2ab40a1cb05066e258a06cc041077a033c226844710b2112456b803b01ce1be2067c9a11359026e19880cf00822f2c75a84490896111c1d8809a819f01041988bcb1d6a11242258447019e17d44b6835121be2be2067c04101d206d45c589490656033c0c38482819f01a402089491d6a1574795811b02ba054204dc3bd1dce17d457c40838762156c3bb4063862200260058009065e0cec0208fc9008f2d845b9808316950026606800900822d641de8c048013026c608800b00c62fe45c184a9178211342258033000e1ab435987030cfa0c0c0048863090e00cc02380bb974243245ac40638136010403185450176183c30b84b080c7018c1a340bb80822f242a2409b80160ccc494406380c6002c1988b8317fa020e226831f1d9e1d9438e86b50cfe18cc0b8817f0c4e124c39087e704661d8203cc8eb1dc6427a031c33f1821002e0208b1900163f2459440578aaa038c04d400b967e0c4459b8b2100162d0c0208b19077a2cfc29d81dd16620cc459d844d165a24040278351072a40641b18ad28017002c0208b19167e0cfc59d83951666156c5c883111659002e0058b1900823ca41ec8b2d06222cfa005c04109362c641de844d0892112c59985410dee1c0c767872706e2435c1b9846508c61534592800b063606d48148bcb06062cc430585910b9217b42588b2c80ab1c1c38b88f88083015403c8b1900f201540208b3303ca2d0c02b806306721dbc59d404180aa01e458e805500f2015c1d7804103ca2d0c0318449088e0cbc19c8b31167623e430087190e8e094c2178b2502920f0203cc33d00af01e402a81e500c6020c5948c111812015c474833517f9015e04180791812015459480bb00c60e5c6028b5900ae3002041c0bb00f2018c0a1808307360e6425389551892015e80c8057019d020e0a1807903ca03646318b93006e020c0f540d98176050c06c81e500c62e645a588ff203243243a1804f16f61c0c0af8b8681b30794031803701b22dcc0ad90c08287018c03c805516760e6c0a18037163902ee03c80bb063a0d5c02a81e516862cfc031876f062224021abc44d088e0d7c04f8a4e863b015406b8b3a83d70cd461b40d9892a03620a1c063092a01540f28b43167603661ab88fe8177015406b8b2881072fdc47c407980aa0d0458c80550d7a2cda02ac0630176123c0a18079006a23f417781eb0dfa1d1c47f8055185e0cc46244055828601e403180bb091e07ac224844700aa0cc45b083ab18662ba421d80ce80ab00d424782ef0dfa1d1c47f86f71d9a2e4c1298be30f26015414c90e1176d01e606c807906720cbc61b831d16c20ebc0418c32863b01e406c81430176018c18e8c2f0aa21ca43a288ff067230da18ec32f00f108e622684470d720dec568407981b22ff40a180bb00c62e0c03c8c010ede10aa03cc331181223fc3a3876900f2094c5d8805517b103660a180630176123c319844d02e205fc31384d5063e1c74767867f0d6a) (ReplayFast.packedGroup 6 0xc402d805d023e43e40d483f707ea025c0bd8c4d0c6e0e9c3fb8f09026a0e4c0eb80c5060e210c2b6835f056e0274028828d119e034c09b806b106a04bc3d941358776025a091c1a90a560adc43c868c823f047c19d803103ae04d208fc3071b4a394c730811f1cc638540df881906220b6472c86b1193a1adc1e98e5a823f00c418381d71ca636941a18cb706660cfc72d8e5f024608a408f419b8a7636ca0c9c9231116244c5be8920831b32a484087a7043631da097c12f0e41051e0a382688317238c0ca417f834a1b9a036c25500d905de26187d314b104d619e8339065e04d20b8c1e7091a133a0b4c18d0825025e0b88097067234ca04bc171012e0cfc6a0409782e2025c1a08c7a812f13bc0b48d111a7e025c1888d3482e305dc69f818b1a660c4469d8d3502fe05c41a3418b99c2344469f81e702ee31ec69e833b1a820f6c1978d3682e333840b88c9d070203f20b8cc9d02e105de1a1833d1a8234446708d33006e34fc0bb81e7037212920bbc53b02ed05fe01881d706760cfc1a183331a6e338463d80711a7a34cc24c82d901fa099c35686af07260e5425d841f1d9e19a469c849b0c36428419090971a0a118469f85b1041a251c06f417787a60cd469b416983ae05a469980351a8234fc67084a506221ac469a86b703de327468887911a6d05c64bf804f06620d442a28d3d061216ac1ca8d3882d3350419783391a6e34f401881d70c05057e03482fe82b70adc00d4153a15629ba0a6ce3d0b6a38ea0a1d0c903dd04ee0b48167107d04e63a481bb1275049e287850106c104960218f6e8247126403882b0823b0d7c28b41178792021208ac5bf19d904161ee83f081ff0d8c17383c481eb01241ad400b801622ba075cdc701fa39ea068c0250bf9031e45f88af001622ea060c55f07ed02be4b4824c812712dc695405182a60574028830c80f306d442f80d301b615bc13440258c1e186c30b861d012601e408e8581024e12fc01280c1058a01a406285f9015e33ac6b78d0b190604941eb40af8c1e186c30b861d012601e408e8127097e0304162809f015d0306049861b0c3a045403c85810c2e183c09384bf004a0b1408e80c0804b15741518b41004a0f52060c20f015f04440574079824e030403c827304d60c1a060c0c10126185c30d860f0aba06d4063812301d6163c29480d10ac20412075c61b02460454049855d222e18742c3838d01fe03ac2ae824b004a1e1c1a340eb857a0a8c0888299071a38c42648a0281a3024c15e8bcb0ac5031e2ae80c705721b8c12540c78c2e1cba060c0931dce157407a8c608127031c093855d222e06d4060809301a1030606386170182127c1dc819b189903060638363024e187430b861b0c1e15741af834701d616042d284bf0b9a326408b84e501821c42075c617024e15740da83f507ee16bc3e4858700f2139437540c78c36031c2c3858107ed031e09181150c3a0d1c30b860f0aba06d409380eb018e04e425f40c7836a157430786170c3a04540918347024e03ac063813989020d92063c0c7024f0ae484741238aba0ae4123812300f2185c307883b04e60c1a091c1270aba048a09acda51cbe398c65b83db1cb5049e2ae849f0c2e06d42cf4123893e06d42948364822b0ae4162855d04960b0c2b940eb8a520c9442540d986c6006424040cf900607ba063c3f50b5e01e2001c003024d02ee00185f08137000c34c40838006031a03cc6170c1e0652031c65b05f9015e1578d1c80ab1f0c2c185d2808f35242768d6a80830ca42e7400b91160684084828700161d3c02088c102461a2c36f82b921e21d62020c79d00360adc04688b080170684115400986ea3912001c0030012010402b8c1f1e162d72001c0090006002c84d8bec8017011c02a848b00c62e3c01b81e90016064c38e400b80060cd461988f90015018e00480030082015c5ae83bd18a9015e84d800280ab0024001909b1849011e00480030082011c840909b17f1011e001833d180900a61d88f5680170d0c62c4009800600241a1802900ad002600180d7008e00a40048bfd00aa002a004c047062230ec47c87150e0a002202bc42d1821011e19a800280530cf4001400b82be02ea004c31102be000c5b78bab01ae4322001c04100f2000c0678393125e002c2238449000601e44e7844d15ae0024067835f11be299c1ae8b0305d60d1c289820d00522f345db8c3704621b02005c0030892111c0048083089a2b5c1a88b5d06222dba001c003067e0cc404180470015000e001853501060024005844d0892112c223835d149e143404d806300ae2e3424286f708ca1c9c1b88b6480af018c226844700f2000c1ae89bd149e143404d8535010601042b5862d02ee05c43138057103a2b7202bc5f5008217e427a8a370eca2d4c393805716c9018e001844d06ba111c527850d0d72020c11c80d915ba197415e879315762d4c7a98b6f0482018c5518b5d0b5e046c13e839081b311342238079137a18b40bb81710c4e3232001c0d9018a1134223835f149e2544075809b00060b0c56e4003889a111c03c89bd0106002c00480410ad618b422481770c4e112c5148239171a1bdc38087270cfe000c1b98b6481d70314041800b001200d4199804302c6022c33c8ecf11d62d8206cc00905d60104225844706ca0c8c1a3849b01b2)))) (q (q (q (ReplayFast.packedGroup 6 0x29bc013c923004e010400d82c514ee04cc01885fb1b1e069c3d08a75056e18e431b8265149610640468a69147a1b6c35583830392028401740278082006c0188d8f004d010602088bd008a010445e8923006203bc10b85d514ed01064918107083629a42138a770bd604cc01881110bf6010414a812900a90106083841b14d217ec2138a770222231c09985eb0cbe2e8c0208a63021629d414580831045041e0998031022206740838109021628f45318173052a2c2c17483ef028a198c42e877c82e706740b980c5029229d43da853e833b06747d341338062296c09985b101de363c45e8923103e006a099ca5b14ea091c49181a102661162123c42508461eba120c2c514ed07ce31782ff04aa07ca11cc5930bb1076e1f781da846709fc05c41e189ae42440f087648453041442f422381f2006c41285c10c8e24920e2c28f0015051e0a38248813f02dc492403f84fe011404f4027851e00fa009c0130389005600a802680eb0e2c03a421b85d60dda109c6450ff507fe80c8223071107ce1288cde836f06dc65041f180760aea0f3c045042d07961c4803b099500b61b6802c83c7011462641db8b4610d20dac25519e106a620e86d880db1e5403682a51b39014e1068052834b2e5c036419984222322044c27f0111002e39e803f210a002c118891302c3415c50f415b864a0d6a094c65b0f760652092c069034a190a091c0d301b60c1c07886e110be09c4406410f852a00c2076c019036a0d9203ac9dd19c5007600e801302c2215403a847c816b194c05a8281051203b44f284cd0a5a363c00d40ef86c6419453a40ed821e09fc145828901da03bc32981a10a5a006c0919065145e0adc1af8a530d1a2602091c27f0a5a006c32981570e9a1dec145828901da03bc0d088bf115a0adc562878f116215ac45185e3116a181c22083ef074a106445b88b90a3e171c19188b2821f0a2c14480ed13ea131445540efa23627d444a88aa81db194c05b80d5a0ce1d4434280cb02f21b9205cc44520cd02de06a810f0ae20a2c29e81a101de193c0768031016e002c83381e701721d341f086290ef613bc30240b78baa006c145828f016e047c3d083f507ee18dc5b68265083229a2087c0d5051615c432780ed006204a48808c070f5613bc1f040ef81aa0a2c2b8864f01da0d8c077801b0baa1eac88040ef86c6035414580ed006203bc53785fb207a00fc531811b008a048a077c0d5051615c4076853d008a0adc08f860907ea0d7c34640d581da00c406a8a7514e219440878a3f22361bd445f852d003629c441480ee821f31bc53840ed8062363c07640ef8342383c3a7868f006214ac7ca885e81db044401882950cc6418c0c285f905922174066801b0a5a28ec1408fe9012d035606a801b0a5a29c206ac363117e00c42fc8a7110ca3f3c51f80b7851e219a054c27f00a200c414a809f851e022601f809b0caa131c04f88bb14760224490409f801627bc2cc80b51229026e45f8a71147e24944158fce807f29bc01f8a74810f297452c8a3520ae246a028c0510222076a028c051022233a40dd80310e820d8c0668087008a313432681e320ae414a043c0cd022233a41b18087082e177c0188111016e1d0452b81a910c2133469f4087819a2494493805102223dbc0ff895680a30444018874100a2419451f4051822200c43a08ce9024a16c42668417010e085c028408786c628f420b84c71cd101160668031008a035404f815b010e0a3c160809b156227640848199056a2b1c2f181810dda1a3c087409b84fe07a43c5869304fe04a2022c15b010e0b0c0d48045056a0b4c076828f03ea285a022c0c302b60ad406680d5013e0b04161827f008a13ec4f089b31376131c077404582b6021c1618ab3013e0664066815b056a03541618045159a19542638274808b027c066829703ae056c1608241025a042416681990352031413f85b701361a2c05486df0dd21e9412f82630536343c2568045042503b607680b7026d03560ad808705860d8c58780cd02b60ad4043836300620a3c427409f819a056c04380c3056a0b0c06a4087810e09fc0ad80cd03e1021e13f815b058603340f281f3025a027c0ce8363213a25c44b784c71c1e31ac50c874b0c5213bc04341f384fe0b0c15a81f1129a17044a741f185860d8c2f080b483cb056c1618363019a178413f81e5056a0b044dd89b711ee26e40f48f3f02ad07a62b88c4683cb03340ad82c3058207944828907011a030c47a41e5819a056c16082c306c607944f089df0e62030c4d941e5819a056c160827f03ca00c414787a913610796160836304fe02342b883c7098e113c14789ae830304b4805415b86c6056c832829103ea24244f989e51c0227c20adc27f00620a3c0ad818103ca03e42b889250f5228fa0f2c2b906c607c41b181e483030d8c538892114de28ec3d586550ae209d40c08a7282b70d8c0ad8a71124229bc51d87ab0caa07a413a8181858a06640c0415b82b60ae41b181e703e316cc49141eb87ee3a9a0adc36303d224844918925122a249c39885c102b6245a0f4c36303ce29cc30482b71049079e0f390c514e9079e4bd853d1479079641580b483c729c451f882b18dd077660d8c44837f18d403341b98926100a07ac04f01e906d605e843682f712cc28c413580d2025a028c03120ca) (ReplayFast.packedGroup 6 0x3ae06d80d30062017402d800f036600bc078886106be16b44e540dd8062003c02184a10366016c02e80d301b607dc26c802f01e203cc2b481e280ff0d7c02181b3068e04c403f89450bde10142f9853309421362007c0eb0232105c0d880f503ce0374007803100b6017406b80d301b6313431b813186be0d1c03f8945005e03cc3fb40eb83ce003c06e811908b6105c066858d0726023c018805b03ae035c1b180c5041e020c08e870f03aa1f241fa80eb038203bc7f088d12116383207ac0f50233011418340f583ce0334047835f181e16341da83c301ba003c1b1826101ea3d8c04140f583ce03342c683b501ba035c1d4808f06be105c6268639023200c40eb800f072603ac6078261078601d4219844100ba0314107812301ea09e40358f63047a1b4c33e86ff01161c9465d40f586c63d8c07a41219946040665f853b198103de7108d95025e328a06ec0cd03ce126c1998031000a43e4021800f00b6017406b80d301b6163404788cb204a0cfc2ad835f013a0c2c3d286f307ea06443cf400f808a00c402e80d700b60ce406d8fc921f21b9c5ca832f1126420419d83630ebe003c6b540d5849e34ba030c031052a0182064c1a50b7d000e06a852f015203dc00180c900ca040429786ef0e9e1d443478685024217fc06e8a0c824305e409041018a5e04042e8911b032e3e3c37741018a5e08c40568101032e1892080c3f115890326034852f00ca043c04b8a2d0502283c553911b0ba2134428e81390a5e1b1c34780dd15c9000e06a806901ee14bc05480650006043c04b8a2d0502283c5538711223606ec2e884d10d01000e07b852f01aa02a400182b9056a02d452f400380ca1964034852f000626d408089c920ce3f3c3a7874b0ea226ac38686e90d0a0a44284866d05ea08fc18a831320da13040ba813108120322080c2c30035000e03285a30a5e198c29681010522142433682ad047e1bbc3a586e902be04b414f85dd0c56065429885d1046202b400141018a5e14b4080415f957e0b0c522410182022aa41618a34820314bc140810f012d03de29780d500ca2354450865901ee236c21388b5056a02e446640f7858622d206ac1f5034e0b0483189ea80cb020c01389c505862bd457682b5213a2af2013caed00ca0b04013406592b20b1457a865300ca035446b40898516077a032c959008a225457983f702ed00160af82b701120194199833f02be0b1427e833b06ba151c1b185490a0e040400c8031052a0a3c049885707ea0fdc2bc884502d23bb407b800482d3233c0ea857f1e05040601882950d2202240af810109fa0d8c15b8eed040d040619f83430112057c29383630032089c0b4810080cb022401881ed009e0d8c00c84fd0a0e024c2bc8065052a0fdc4e883f482bf0224285803101120d8c2a48547052a215c19d81ed1fd2001601882950112151c19f809307ee0fd400284b5079d04ae75882b2811301143488031052a0a3c044409d813a016c02e818901a605fc24480b282030fdc04940df809e1fa2054c301076621b2049c047021e011c022800d0a16199419f83430a8e215c04981a7056e07fc0b589c11a55024e006850b008e143413f8031051e088a006c047008a003430d8047008a003402282c505720d9432f82d100620a3c0f68ff306b23fa46954061806202a40e2400d867e0034023833b020201841a181d9045e069c095816a801b011c19d8101001a0d9406f8f3701261b0a030c0470d22011c0ec804706760cfc0304093838a00c2030c06107a2057a030c0451fd1011e02385130a1e140430d82170cbe184c00c803103de07fc22887e508aa0444049404780c200c402387d108d20ccc19d8b9b03060d8c433833f02e609dc0ce41778516047a030c031066605cc19f8061008e216c10a87bc80c3011c0e8818121f201847b886bf0fa901860f7804d00c2406401e83d102ee35aa0e8d0f90302011c10b805d00b60cec1b187d10a2a13841af830b00860cfc41b834301a62d3c2b6817707fa1c2a0c0c047001905ce0b9849b0bad05ce8318187112a0064331817309c2137427e84df07c60742023c5030a22011c44a801902e5011e16085110a26143487c81ef009a0cec19f8333008e0ffc1b2863705aa017406984110f4a0602023c33b067e0b04288851306be07fc3798c31008e047c6b5852f051617da0cec1ff03031bcc12e8d6a82bf07740af41738cc608e201fc03f0061054e19a835a828b020c0a282c112f9051604181451436284c84e82b5140d05161618082826711ec12182088253198c46e410792ce096a07ac2f1023d03be29d80408143018407a8364811b124c2a140838106248c145808302a6248a041c0a114ee208c537808d0d1e020a046ca75011a006c07786210dda060414f859d147903be4918a6f01061a3c3a781568107248c0418a63034203760858120817306847af8ef713fd028653780b51245023604689228107248c041808d94de02d4120408394de020c05a8a768107006c537808314b6023413f8217103e22f2046c083026a028414a808c8143020c00d8a6f14b620ac7dc408383ce020a046c1f513e5020e0468083003502361448281051627cc51e8a7507de0812041c8bd14de020c53480dd04b220ac34d83ef0b4640043478291177628f2041ca6f0082076c41580b88083)) (q (ReplayFast.packedGroup 6 0x127424681710d5a09542d88ecf0e4e1dfc0d48a052142153c06883931cea00b400440779a8a31f467181d700ee05242b68d071a9a0fe4163849c80ef075c00d82670b762dc2038c5490a8e0d8c00c80050a0e1ef410a881b018101ae1b1833f006207fc03581d7002a001428588670f6e01c407e831119c901c63db806f81fa33ba035c06b062235ca035c0151aa901763068450802b0054018405b832a0f7c06f401594020052028c5650c3d011e24b808c808b1d8c10781fb2199010e8318185052a114c3328019095e282c2d2878f004e07242ae8043056a13fc3c9879b0b3e0d742c282ce8087044442e80aa802300040084027852608b2011cfa90329008609981fd0495005600281ee801f0a5414780f8800300c483280d301b600c400a805d008a0b0421882b506be003c00083f500460e1c0f94001802a011400080d70041008e156803100b62dd4336811b00be01e2010c047041d00561b1802700820144018804506be003c06b80c5042e078c3268043098e005418c8333065e1dd40118021124e244c48c851d069e169c17b8f6d00360bd448e878b056e142426681e88043075c0ab81a100421d3c3a587230f0a01ac05b8a5480d70b7438f8537098e0be47d8834d100a28c411a817d09e202ec1b786cc8047009c0228217004500560138045042e0054011ca73016e248200ac031008a43e40f1863700d60d8c013804101b6010c2638639042e01441af800100ba035c0698023124e244c48c89170bc6169c17b82f5123a06442f383ed002a02041b3891f0802006a011c031008a43e40f1863700d6009c0218363008201441af8023004101ae000803101ae034c06d856f027a02ca010c1a1098e334c010807680470d8c0138041008a078c3268043098e055c3a7870d062e0bac0d0872305ea09bc1af800101ae13bc1a3841500de006c0358a4314660bdc0118a4680df011410b800f088207740f5406b818a04b40a78f4502c63752021c217013e29e2013c045042e009c53c8925016a29c2013c1e30c6e00c410b8001001e075c06b80c5036e009c2638df31c2e01bc021814d025e366a021c03121f2000402d805d067e0ccc71b809d082215b2013c363010500060f3802706c601f40208051000201c406d80310366034c079846f00f601ac19783390086016c02e80d710a630f4208807f0ada0ebc373407d83660004038807d0062036c06980f308de0cbc06b814100f601ac5448793001e34aa03fc38f1d8101f619c803100b6017406b80db0cea1b9a038c02700020cbc19c80430366003c018805b00ba034c06d8363112601c4022821700fa0b043d28615079a019412e8c3c80fb0114018821700e2003c0008339065e01740d9805b1126009c021836300a2010408f8c3d0ada0adc1018fe108f60322038c0450002010c19780d701ea20c4018805d01b6034c1af80eb001e01c41fa90df0ff207ca038c00100860cbc06b80f510620ce40d9803100b601740bf8893001e0fbc09181f2804f0114000832f0672010c0d9803103ae035c06980db004e03cc237807b0c7a01ae1d18104804f0c1c000833906be010c007803100b6017406b802700d63b041f88469051a0754108826d01ca18ea035c32f10621f92013c001065e0ce4021803103ae035c31e40018086003c018805b00ba075c06b80d301b6031403f833101ba00040138e1b00e203da013c001004e010c1b1804103a600c404c803101e2036c06980d70062017402d800f00fe0cc4013805101ba010c3ba81b303ae03141db80cd07ea0aa423b806b0201000606e80270062017400780430eea06cc062803500fa0144000810305de1c0433f808b00d608042b7885f08ee41941fa41038062000404cc39301e10006013836300fa010406e803501b6034c06b803100ba016c007807f0662010c3ba81d7018a000404c806b011619f435982d91fc102660d9802f10c203cc165400180a200d40d980c505de1c0433f808b000201ac0a4802f09d603cc441813f03ce110a03ec07d013200c40eb80fd1b3103ae40985da8133036c06980d70062017402d800f00fe03d41db80450fc901f6069803100ba003c1c980eb00fa049404c407d836600c406980db01e608a403e846e81d70e4c069803100ba049468d40dd81b6034c06b803100ba016c007807f01ba040c0758ca28207009c02180d706c6040c66780ef1999040e06e839301eb00c4078d06507ed03ae1c9800f0062017406b80d301b631dc656810302aa0e646548229194d037601380430062075c06b8363010603d407e8120804f036c06980d70062017402d800f00fe010c06e806b00fa03ac01380f0820301d4045867f0cfa1c043b686b304363acc6d88dab0f2236ca013c00f0eea00c40eb80d706c603140a4844102ce04048888119004e102407b819b1b61046600781cf04520de2080c00f0062075c06b8101027608a4468410186c6031401380f501fa040407b40f5992a325c29d8c8e81e3034c06d87a500d6003c3ba803103ae035c062906301e20e4c1fb837911a204bc6b740f180ea03c40458c7d01fa31ca078c0750cfe19f438086b304363acc67140eb808a047206ec0dd061e036c06981b30062017402d802f01e603741af80eb0c7203c42ed83e921fd03c606d80d3036600c402e805b005e03c4430800f1395) (ReplayFast.packedGroup 6 0x24068402781c6063c3564009801200c200ac5bf036a3732004c0150012029400e4009801201a400a833d001203fc84d83f71aa5002600a80ff00ce002401c8027002e035c017909b0096015c19e83f507da00a41d284a101b2016202bc015213601ea013c01501fe009a014c7b907e9005609e805d00f2015c00a81050096019c0c6802900cb043c08340298052075c00485351c6a36642438bb30d621adc3b0832f1c51015e02e807900b20d7406b805700ba075c00485350a4625fc39d87550e1201944388afb07ee135c1c980fd1bd9015e02e802903ae002429a85b10cc201dc02b852512fe1cec38481b910e1017602c85210012035c3e240338d0e032a014c01500520cf4004853503ae01ac03780330fc604946bc403380d601bc019805d0052075c0048535065e3a5c74c83a10e423a6c35886b709ea17e41a48e9280df0494643406b824a33ba02ec33900530214037802900d6075c06a808d01fa0e4c1a0805d04750236014806f01aa33ba042c06f005203546a6402980de029401480eb1a9900a60378341014a028c0eb8009010a372475580fd07360e546bc8eaf00523a72042c00908b601bc19a8535010a154c3b0820b1c11021603781d70eda1ad416c80a501d633ba037c1d7001214d403780851d0632fc73884d515f636c2042c06f024a02140468d6c810b075c07e8085192902361c9810f07ed02160eb80090a6a021407e8dc8810b00d407e90fd1b7d01be19881251a9a075c03783931ada024411d407982220162032cc0f04c1017e3368a0b07e9017602f858c8033006429c857b0b02036c06c80d08033043c08180190b0215ec2c187f101be003430e80d1064a04ba00cc57b0b02002400c402780120f8200fc5a1004d004e00f801280b3002455a40578012152a029c085006100160028a7c808b0da40f940438c7e084a01dc20f026e0112006c0050086003401881ef1fae04a402c8092801b024c01d800d0676010c002803103de0b9419f812510de002442d4043806200ec006834300120cfc0688057045e1f44002805300860464099849b0d11010e00280430a09014e02e833b04c20024068800503de014c02e88fb07ea0fdc3e487e480bb0024068803b06860cfc02b8005006204440f781191b1e024c02988fb0a09015e02e805700760024018811120c6061c08c405780760024041801b001a0014277805700ba00c40f781c3024203dc12b812280bb0cec092815880af002400280d1060e014e23f803b001a00243e890ba801b001401881ef009a0024068805708fe140428780530c261864067845101e602c40de82d7030604ac28483f50019015e280850f000a00c40f78fd701ea002406883551065014e01880050cb607bc287850102360174080403b8126015c24d800500760b0c070882f0b16155c0478a0500a600c40f783f50de20752029c053027d015e004851106760ccc19f80d100ae001416182c1007600c409281ef00f20ad40f98793216a0a141e781cb00ca1744072823104ba023406e81151ccd01e601d809308fe209c05f406d8b7e338a02bc00500ae1f940f8806c80af001401d8093105e001416081e50fc900ee01880930a2601e401d81252102075c19f80571a2603f466e403b801201e4068800501e200ec03680e9041a03ec05e82bb01ce057404a80d302a103c600287e480f3144400281ef01260024078868900b204fc0bd8093000a417c0c2807881e31444281800503de024c004905f01e2061c02c8118827f002423f80d0827b00246bf413b865e29240684137826e087c34e4139802e2572099c0b101b6056a098cf35018904be83e8346825b2b3c07787be818f3cdc0684019803213da03cc01900f1000600080c6824f00040df402180320082086c0190219018600080608153000405440038002000a092c00103fd028600080a0820f0004083412380024212090c0010e79002e000800a81db0004076409b8002026a08ec0010325046e00c8126823300042e241138002202a082c00116c5040e00083c4820300640fc40f7800213a200bc001002d02f600c80bc81eb00642e740f38032212a078c0190b2d03ae0008fe881cb00643f940df8032164a06ec0011499036e00c852881af000477640d580021caa069c019022503460008364805f006401740cd80022302064c00111750316000888a8183000445f40bb800222c2059c001111d02c600c84548157000444d409f800222b204ec001118902660008896811b000446c408b8002230a040c001112101fe00088888033000400c407d9a820354678407b867a098203cc529010a156c2be822080af0e4c6f3805680ef002483c40739fae07ba038c00112cd01ae1a087130012256c07f835d06c600640048d650e360cf436b851a80cf002483a405f852a005200ec01d0cdd0046248871d0eda0042021c001028500561b18067003200243cd907500be19841ae8cfb20f2205c23c8015181e14842f280b1019e010c0ac405f86c6019c0f7804d037e00243cd80191afe2e6c1f08665156a06141ae80cf12fe098402f87350b3d00b624f80d0802b1984440400981261434035833b06860d8c0ff8075000a00c40f7833f0666075c2a48547002a14d4283850b09fa01c425181c7100e056403b8daf05be39ac6ff8e7f197a39540d584db00e6))) (q (q (ReplayFast.packedGroup 6 0xb0c00681d7060e005c09380d7024a040c00a8245003e008c03f821d032a166c1a58091004e001c11b86d5008e00b40088008809b0ad4006830701ae01340818065041e11cc23584e7043201d203ec01908b90076188801c80770b4c16882b5018600ea00fc08d003d01ee047801e804308440104007800e138a03ac21108ad019e867801e805700ac00f406584221f12030c00706f10176003883480b7084418740579fe6007a029c21100a5014688d801e8097001c7f040499fb6007a023c00719c500be0038d98805b001c6394027800e3372012c0071b2500760038ce48027089c00f400999ce001e0928009067a0024009801d004a420401e800d03ea3e745ca83bf07260cb41978007190e35e46b983db1ab9001e0fa80070a76020c0f680270fc6356a013c48d035631e463a8c81190a31fc25582e10aaa257c26a8466800f32246978d751abe359c0138006804b00b41d68138803b004c00681f5008e007456787830f7e01ec29d808303da0bfc1298cf5004a31e410581e1029500960fa8bb303721ac42b88dd2803b00240128d1b0026005c06b81050096012400e846d0ace0bcc1e584330c2200fa012c0090026005c082804b035a019200ec2d1028d004e093800983ea00c40928009004a043c017801d0cde082c1618049009e004c2c6839301fa344c029805c805f0094087841700120494017803f006f035c00682c3119602143e2402f83ea344c68d8c3901f900960128125001a01f4017803700f6015a01bc103024a0094161802f001a01f4249800901ae07d403a8eb3006e232c02b87c50a76066201bc5b1178e015a017cd11049e343a004c025024a035c00681f50f0607cc3ba88d30f7e00dc69589cb159e002429d82d3119208440284025802e00c4017895d051e040c0fa8031002e00bc4ae8b41044a1df41538025024a0034528805b0b1a0e4c07e80611a25016e331893b097e04443fe8158805f049400b8031005e016a02ec153005100be169828f08be091415a8111005d016e2df809680af172c69f4051a13625fc107830f00b5008e107821d094207cc05784b7039a09cc01140418dde1d4c051401f803e0ae415a8a31008202fc00f4041803e0ad405a8a2b056a007e055801f00ce244c49b82c112624274479401f803e010454d8041058628aa020c01f008201441618076808307d40588041052a003400f80ab0cb2015c03180a1082a02e202bc0410cb207d4058809d1462419c16090630e9a26a40c28ef104b2207c54a86e50ba216a40858a9080830174044809e803f007c02082c1145501060d381f50162418c020401f8156015c32880a9003e268c0208bc30ba202541f7899f02161b9204ac9a303ea02c40208295023e0a045628998803f007c0208a990bf207d405889bf00b30a3c045401f8156015c328800d03ea02c414a909d20c6060c0c281af0ba202cc04a8b0b003e08fc3c98f61082a1084549810d0b0a029a02bc05900ee0b0484e8056815702f40558a84817b0b0c51040ab8156266c1608a2081572a04296892a813f010454f408980ba0b0c517405d8082022449b805d008202240d181f5016236ec3a7808b051e08ac53f408b851602ca044c2c303ea02c4033828b01660a3c0b040678586244a02ec041013a0b0c04f40418082027c020808b00d20b042ea80aa808302f41608a2f008202f40d1805d00ce0a2c17d40678582244a02ec08900b9010605e806705820102033c6ef0e9e1e1426380bd0ae216f414582c100cd02f605e89a700ae131c2b888f305160f1a05ed09d017a28bc15a8a82817b175405e80bf856a244a05ed09d125502c605889fa8167049404b40b193c60b0c4fe80b112ea427415a89f881630b044f140a5842242ba04cc7eb023d018603b8061016e04c2040c5bf19dd01fe2e183e3068900560928017002a1df403e4015802a3502034c0c500d20b0c04c40698102029403f82b5213a02ca01ac3930aea16c405e858d05fe01a401a80a58582031201ac575017e068c22c874f0f0a029406588a3006a24e415a8914806b02fc2ba81a308b21d3c399839d06ce195c1cf83930b6202f42c682ff00d202c4063816507ee0bac0068ea907f600d41988e95002219fc84f40cb8aea02fc0d184590e9e1ccc1ce83670f0a02941c985b1017a163417f8069127e059c063cea30f1a0fca05fc3930aea16c405e858d05fe01a421182c1124d02f605080b18aea10941c985b1029201a417f858d0c3a0fdc6b540a585060faa051c2310a3a1b2c808874880c7006403140a185860b1400d409b80321ec204ac931050229ea049c11f012e0b1476d800b00d10246191802880130024096408f801204ea046c009018d021600481128007002400140838012051203dc00901dd0106004804080f3002405040778012020a037c00901d901ae004809a80cf002408e4061801203da02fc00905e10176004893280b3002454b405780122692028c009153900fe0048060801700240058057001a10fc01f865b052201840288782807f00fc005c127001625e402bc2c501d5002e02b800b00120184017400b8012015c6e8805906fe0df41ec83ef01a200bc00482b918c2017c50e800a80b3015c6e8800d00aa0fd202bc2c5151100fe004803e805f1e0c6898d1f0fca0c4468a897f002e06b4169818a8053) (ReplayFast.packedGroup 4 0x140c380270072004c02182ab057d009e0928026804b001c0088281009a0092019c04f0082001c0278231014602b4019405b8116002202bc02900fa0042002c005059100fe002803e80a70014049400b800a002a000c0050001003e002800e809f001403b404d800a02da024c0050169011e0028086808b00140354043800a011200dc005003500f600280f8807700142664039800a044201bc005019900b60028914805700140644029800a29ca011c005148100860028a38803f0014060401d800a245a00bc0050175005600289268023001451d4009800a29c2003c921000b00c40928005000e009c0f680170072002410583350056014c03c4005800a009c01e8009002e01c4037805300f50016003800503da002401b4005800a001c00a8d2a800b001c00481ed006e001c00b800d03da002400889cb12d20014122838507e90046006820f009e035c014804305a6004402b4007824e040c0f7800d0012007408f806100e632741a38099226e0ea47738006803b00340f78009003a3c141a38c9d00ba0ad40068009041e02940338007800e017a00ec00d03de009c0048117041e12840f98969003e0174040801d00d9007e06b84b9002e17a4122802100910056006803a80130024018401180b62ffc0ca4009852a013402882b50cc6)) (q (ReplayFast.packedGroup 3 0xc40278003000a004c13f828f000e1bbc007874f0f0a00245d48035005a14bc00583ea8013013c0098007007e19641194007809e004c1478003000a001c01480090022067c32a81090b3205bc0238337001715ac0054013809e000c00280130082014401e803b00a5004e02d80068007013c00982951b1e006c002800d00821bbc028874d1de2006400a80550572000c0b6801c8033013c32c8663001a31bc12c802301360082009c2951b1e001400380290032002c09a828100ad00160278005001a012c0178005800a00fc0134005809e00cc028802503461de43a78785000a00ec0f48044800b04942fc8d8f20c6) (ReplayFast.packedGroup 1 0x18800300d2001400f8059000100160188005009e363c00d8295000601a40158659001a018c15c84150172005a002c00300d200ac02480368007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26675 : (runProg 6 (evenMask 217) (s26675,get4 s26675 0) p26675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h22 h26 h36 h44 h68 h76 h82 h88 h90 h94 h96 h100 h102 h104 h112 h116
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s26675 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4204,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1070,Z5244,Z1070,Z1070⟩,⟨Z2318,Z6547,Z2318,Z2318⟩,⟨Z3194,Z7451,Z3194,Z3194⟩⟩,⟨⟨Z244,(R Z4720 u112 112),Z244,Z244⟩,⟨(R u26 Z1397 26),(R Z5450 u112 112),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2539 113),(R Z6895 u10 10),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3392,Z7765,Z3392,Z3392⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4917 u76 76) u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1783,Z5862,Z1783,Z1783⟩,⟨(R u102 Z2787 102),(R (R Z7068 u10 10) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3641⟩,⟨⟨(R u15 Z741 15),Z5072,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2115,(R Z6184 u82 82),Z2115,Z2115⟩,⟨Z3002,(R Z7175 u82 82),Z3002,Z3002⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4299 u22 22) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1174,(R Z5315 u22 22),Z1174,Z1174⟩,⟨Z2358,(R Z6584 u44 44),Z2358,Z2358⟩,⟨(R u63 Z3232 63),(R Z7529 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4761,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1471 u30 30),Z5595,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6947 u88 88),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3458,(R Z7844 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z587 u4 4) u10 10) u44 44),(R (R (R Z4948 u22 22) u76 76) u112 112),(R (R (R Z587 u4 4) u10 10) u44 44),(R (R (R Z587 u4 4) u10 10) u44 44)⟩,⟨(R Z1896 u38 38),(R Z6047 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2834 127),(R (R Z7094 u10 10) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3683⟩,⟨⟨(R u15 Z765 15),Z5097,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2163,Z6255,Z2163,Z2163⟩,⟨(R u127 Z3049 127),(R Z7228 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4424,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1236 26),(R Z5351 u22 22),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u102 Z2392 102),Z6624,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3254 127),Z7577,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4798 u22 22),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u96 (R u94 Z1540 94) 96),(R Z5694 u112 112),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u36 Z2659 36),Z6999,(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3524⟩,⟨⟨(R u79 Z658 79),(R Z4994 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6092 u116 116),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2882 u40 40),(R Z7116 u10 10),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3735⟩,⟨⟨Z941,Z5173,Z941,Z941⟩,⟨Z2180,(R Z6363 u88 88),Z2180,Z2180⟩,⟨(R Z3097 u44 44),(R (R Z7278 u44 44) u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z4652,(R (R (R u68 Z189 68) u76 76) u100 100),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1363,(R (R Z5404 u22 22) u112 112),Z1363,Z1363⟩,⟨(R u49 Z2514 49),(R Z6692 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),(R (R Z7679 u44 44) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4896,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5837,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),(R (R Z7041 u10 10) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3574⟩,⟨⟨(R u94 Z711 94),(R Z5046 u76 76),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u104 Z2066 104),(R Z6139 u10 10),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2953 113),(R Z7151 u10 10),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3794⟩,⟨⟨Z977,Z5192,Z977,Z977⟩,⟨Z2224,(R Z6432 u44 44),Z2224,Z2224⟩,⟨(R u63 Z3127 63),(R Z7359 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4127 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4256 u22 22),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1075,Z5256,Z1075,Z1075⟩,⟨Z2341,Z6555,Z2341,Z2341⟩,⟨(R Z3201 u30 30),(R Z7465 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4733 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1408 26),Z5486,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2543 49),(R Z6899 u10 10),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3399,Z7772,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4921 u22 22) u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1813 u100 100),Z5867,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2792,(R Z7074 u10 10),Z2792,Z2792⟩,Z3649⟩,⟨⟨(R u79 Z746 79),(R Z5080 u22 22),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2130,(R Z6203 u82 82),Z2130,Z2130⟩,⟨Z3012,(R (R Z7183 u44 44) u82 82),Z3012,Z3012⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4306 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5322 u22 22),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2367,Z6595,Z2367,Z2367⟩,⟨(R u63 Z3237 63),(R (R Z7541 u44 44) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z300,Z4767,Z300,Z300⟩,⟨(R u94 Z1481 94),Z5637,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2597 49),(R (R Z6954 u44 44) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R Z7848 u44 44),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z591 u4 4) u10 10) u44 44),(R Z4953 u76 76),(R (R (R Z591 u4 4) u10 10) u44 44),(R (R (R Z591 u4 4) u10 10) u44 44)⟩,⟨(R u102 Z1905 102),Z6063,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2846 127),(R Z7101 u10 10),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3701⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5101,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2168,Z6280,Z2168,Z2168⟩,⟨(R u127 Z3057 127),(R (R Z7235 u82 82) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3985 u22 22)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4460,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1285 u90 90),(R (R Z5359 u22 22) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6659,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),Z7604,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),Z4836,(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5704 u112 112),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨Z2665,(R Z7022 u44 44),Z2665,Z2665⟩,Z3540⟩,⟨⟨Z671,(R (R Z4998 u76 76) u112 112),Z671,Z671⟩,⟨Z1977,Z6100,Z1977,Z1977⟩,⟨(R u104 Z2899 104),(R (R Z7132 u10 10) u44 44),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3756⟩,⟨⟨Z951,Z5177,Z951,Z951⟩,⟨Z2184,(R Z6380 u88 88),Z2184,Z2184⟩,⟨Z3109,(R (R Z7290 u82 82) u116 116),Z3109,Z3109⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z4668,(R (R (R u68 Z193 68) u76 76) u100 100),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨Z1370,(R Z5409 u22 22),Z1370,Z1370⟩,⟨(R u113 Z2525 113),(R Z6703 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R Z7685 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z440 65),(R Z4900 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5843 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),(R (R Z7047 u10 10) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3589⟩,⟨⟨(R u94 Z717 94),(R (R Z5052 u76 76) u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2084,(R (R Z6152 u10 10) u44 44),Z2084,Z2084⟩,⟨Z2961,(R Z7162 u10 10),Z2961,Z2961⟩,Z3814⟩,⟨⟨Z985,(R Z5200 u22 22),Z985,Z985⟩,⟨Z2238,Z6447,Z2238,Z2238⟩,⟨(R u127 Z3152 127),(R Z7396 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4284 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,Z5300,Z1129,Z1129⟩,⟨Z2345,Z6563,Z2345,Z2345⟩,⟨Z3211,(R Z7489 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4747 u76 76) u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u96 Z1427 96),Z5498,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2547 49),(R Z6905 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3436,(R Z7808 u44 44),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z531 15),(R Z4936 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u36 Z1821 36),(R Z5871 u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u102 Z2798 102),(R (R Z7083 u10 10) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3658⟩,⟨⟨(R u79 Z751 79),(R (R Z5084 u22 22) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2135,(R (R Z6216 u44 44) u82 82),Z2135,Z2135⟩,⟨(R Z3016 u90 90),(R (R Z7202 u82 82) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z3873⟩⟩,⟨⟨⟨Z35,Z4322,Z35,Z35⟩,⟨Z1192,(R Z5326 u22 22),Z1192,Z1192⟩,⟨(R Z2373 u38 38),Z6608,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3242 63),(R (R Z7557 u44 44) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4787 u22 22),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1492,(R Z5648 u112 112),Z1492,Z1492⟩,⟨(R u113 Z2632 113),(R Z6968 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3491⟩,⟨⟨(R u15 Z632 15),(R (R Z4962 u76 76) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6071,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2852 127),(R Z7106 u10 10),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3708⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5125,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2172,Z6311,Z2172,Z2172⟩,⟨Z3071,(R (R Z7254 u82 82) u116 116),Z3071,Z3071⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4496,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1292 26),(R Z5394 u22 22),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6671,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),Z7632,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u104 Z383 104),Z4847,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5819 u112 112),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u49 Z2701 49),(R Z7030 u44 44),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3547⟩,⟨⟨Z702,(R (R Z5032 u76 76) u112 112),Z702,Z702⟩,⟨(R u104 Z2004 104),(R (R Z6116 u10 10) u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2920 49),(R Z7136 u10 10),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3761⟩,⟨⟨Z966,Z5184,Z966,Z966⟩,⟨Z2188,(R Z6395 u88 88),Z2188,Z2188⟩,⟨(R Z3118 u116 116),(R Z7308 u88 88),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R Z4111 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4688,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1381,(R (R Z5413 u22 22) u112 112),Z1381,Z1381⟩,⟨(R u113 Z2529 113),Z6711,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R Z7745 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4905 u22 22) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u102 Z1755 102),(R Z5849 u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2755,(R (R Z7051 u10 10) u82 82),Z2755,Z2755⟩,Z3596⟩,⟨⟨(R u15 Z730 15),(R Z5056 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2104,(R (R Z6160 u10 10) u116 116),Z2104,Z2104⟩,⟨(R u26 Z2978 26),(R (R Z7166 u10 10) u44 44),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3828⟩,⟨⟨Z1023,(R (R Z5204 u22 22) u112 112),Z1023,Z1023⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6464,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3163 127),(R (R Z7406 u44 44) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4176 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4292 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,Z5310,Z1154,Z1154⟩,⟨Z2351,Z6571,Z2351,Z2351⟩,⟨(R u94 Z3218 94),(R Z7511 u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4752 u22 22),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1447,(R Z5504 u112 112),Z1447,Z1447⟩,⟨(R u49 Z2551 49),(R Z6929 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3452,(R Z7815 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4944 u22 22) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1871,(R Z6031 u10 10),Z1871,Z1871⟩,⟨(R u63 Z2808 63),(R (R Z7089 u10 10) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3666⟩,⟨⟨(R u15 Z759 15),Z5089,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2144,(R Z6227 u82 82),Z2144,Z2144⟩,⟨(R u63 Z3025 63),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4356 u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1205 u22 22),(R Z5347 u22 22),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u102 Z2382 102),Z6616,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3249 127),(R Z7563 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4794 u22 22),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5652,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2636 113),Z6981,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3500⟩,⟨⟨(R u79 Z647 79),(R Z4979 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6084 u44 44),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2866,(R Z7112 u10 10),Z2866,Z2866⟩,Z3719⟩,⟨⟨(R Z887 u22 22),Z5136,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2176,Z6336,Z2176,Z2176⟩,⟨(R Z3092 u44 44),(R (R Z7262 u82 82) u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R (R Z4059 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4634 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u26 (R Z1311 u10 10) 26) u30 30),(R (R Z5399 u22 22) u112 112),(R (R u26 (R Z1311 u10 10) 26) u30 30),(R (R u26 (R Z1311 u10 10) 26) u30 30)⟩,⟨(R Z2477 u44 44),(R Z6683 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3272 63),(R Z7655 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4887,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1659,(R Z5832 u112 112),Z1659,Z1659⟩,⟨(R u49 Z2717 49),(R (R Z7037 u10 10) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3564⟩,⟨⟨(R u94 Z707 94),(R Z5039 u76 76),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u104 Z2013 104),(R Z6131 u10 10),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2943 113),(R Z7144 u10 10),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3765⟩,⟨⟨Z971,(R Z5188 u112 112),Z971,Z971⟩,⟨Z2217,Z6411,Z2217,Z2217⟩,⟨(R Z3122 u116 116),Z7330,(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R Z4119 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4701,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1390 u95 95),(R Z5417 u22 22),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2533 113),(R Z6888 u10 10),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,(R (R Z7760 u44 44) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z503,(R Z4913 u76 76),Z503,Z503⟩,⟨(R u36 Z1771 36),(R Z5853 u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7063 u10 10) u44 44),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3633⟩,⟨⟨(R u15 Z735 15),Z5061,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2109,(R Z6168 u10 10),Z2109,Z2109⟩,⟨Z2986,(R (R Z7170 u10 10) u116 116),Z2986,Z2986⟩,Z3832⟩,⟨⟨Z1053,Z5210,Z1053,Z1053⟩,⟨Z2295,Z6535,Z2295,Z2295⟩,⟨Z3177,Z7426,Z3177,Z3177⟩,Z4188⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4232,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1071,Z5246,Z1071,Z1071⟩,⟨Z2319,Z6548,Z2319,Z2319⟩,⟨Z3198,Z7453,Z3198,Z3198⟩⟩,⟨⟨Z247,Z4724,Z247,Z247⟩,⟨(R u26 Z1398 26),Z5452,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2540 113),(R (R Z6896 u10 10) u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3394,(R Z7766 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R Z510 u90 90),(R Z4918 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1791,(R Z5863 u112 112),Z1791,Z1791⟩,⟨(R u102 Z2789 102),(R Z7069 u10 10),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3642⟩,⟨⟨(R u79 Z742 79),(R Z5073 u22 22),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2116,(R Z6195 u82 82),Z2116,Z2116⟩,⟨Z3003,(R Z7176 u82 82),Z3003,Z3003⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4300 u22 22) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5319 u22 22),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2360,Z6588,Z2360,Z2360⟩,⟨(R u63 Z3233 63),(R (R Z7534 u44 44) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u102 Z292 102),Z4763,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u94 Z1478 94),(R Z5628 u112 112),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2594,(R Z6949 u88 88),Z2594,Z2594⟩,⟨Z3460,(R Z7845 u44 44),Z3460,Z3460⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z4949 u22 22) u76 76),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u102 Z1899 102),(R Z6048 u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2837 127),(R Z7095 u10 10),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3684⟩,⟨⟨(R u15 Z767 15),(R Z5098 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2164,Z6256,Z2164,Z2164⟩,⟨(R u127 Z3050 127),(R Z7229 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3884⟩⟩,⟨⟨⟨Z88,Z4444,Z88,Z88⟩,⟨Z1274,(R Z5355 u22 22),Z1274,Z1274⟩,⟨(R Z2397 u112 112),Z6627,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3255 127),(R Z7592 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4811,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z5698 u112 112),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u36 Z2661 36),(R Z7004 u44 44),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3525⟩,⟨⟨(R u79 Z659 79),(R Z4995 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6095,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2884 u40 40),(R Z7117 u10 10),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3742⟩,⟨⟨Z948,(R Z5174 u112 112),Z948,Z948⟩,⟨Z2181,(R Z6364 u88 88),Z2181,Z2181⟩,⟨Z3100,(R (R Z7283 u44 44) u82 82),Z3100,Z3100⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z4653,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨Z1364,(R Z5405 u22 22),Z1364,Z1364⟩,⟨(R u49 Z2515 49),Z6695,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7680 u44 44),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4897,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5838,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),(R (R Z7043 u10 10) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3575⟩,⟨⟨(R u94 Z714 94),(R (R Z5047 u76 76) u112 112),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6140 u10 10),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2955 113),(R (R Z7158 u10 10) u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3800⟩,⟨⟨Z979,(R Z5193 u22 22),Z979,Z979⟩,⟨Z2230,Z6435,Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R Z7374 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4128 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4264 u22 22),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u94 Z1110 94),(R Z5288 u112 112),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2342,Z6556,Z2342,Z2342⟩,⟨(R Z3203 u30 30),Z7467,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4735 u22 22) u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1410 26),(R Z5490 u112 112),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2544 49),(R Z6900 u10 10),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3432,(R Z7787 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z519 15),(R Z4925 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1814 u100 100),Z5868,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2793 102),(R (R Z7077 u10 10) u44 44),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3652⟩,⟨⟨(R u79 Z747 79),(R Z5081 u22 22),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2131,(R Z6204 u82 82),Z2131,Z2131⟩,⟨(R Z3013 u90 90),(R (R Z7185 u82 82) u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4308 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1181 u95 95),(R (R Z5323 u22 22) u112 112),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2369 u38 38),Z6596,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3238 63),(R Z7545 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4768 u22 22),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u94 Z1482 94),(R Z5639 u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2598 49),(R (R Z6956 u88 88) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,(R Z7849 u116 116),Z3467,Z3467⟩⟩,⟨⟨Z618,(R Z4954 u76 76),Z618,Z618⟩,⟨(R u102 Z1906 102),Z6064,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2847 127),(R (R Z7102 u10 10) u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3703⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5120,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2169,(R Z6283 u116 116),Z2169,Z2169⟩,⟨(R u127 Z3061 127),(R Z7249 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z3986 u22 22)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4464,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1286 u90 90),(R Z5360 u22 22),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6660,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7611,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R (R Z378 u4 4) u40 40),Z4837,(R (R Z378 u4 4) u40 40),(R (R Z378 u4 4) u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5705,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2666 36),(R Z7027 u44 44),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3542⟩,⟨⟨(R (R Z692 u10 10) u30 30),(R Z4999 u76 76),(R (R Z692 u10 10) u30 30),(R (R Z692 u10 10) u30 30)⟩,⟨Z1990,(R (R Z6103 u10 10) u82 82),Z1990,Z1990⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7133 u10 10),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3758⟩,⟨⟨Z952,(R Z5179 u112 112),Z952,Z952⟩,⟨Z2185,(R (R Z6384 u44 44) u88 88),Z2185,Z2185⟩,⟨Z3110,(R (R Z7291 u82 82) u116 116),Z3110,Z3110⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨Z194,Z4672,Z194,Z194⟩,⟨Z1371,(R Z5410 u22 22),Z1371,Z1371⟩,⟨(R u113 Z2526 113),(R Z6704 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3321,Z7737,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z441 65),Z4902,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1712,Z5846,Z1712,Z1712⟩,⟨(R u113 Z2744 113),(R (R (R Z7048 u10 10) u44 44) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3591⟩,⟨⟨Z719,(R (R Z5053 u76 76) u112 112),Z719,Z719⟩,⟨Z2089,(R Z6155 u10 10),Z2089,Z2089⟩,⟨Z2965,(R (R Z7163 u10 10) u44 44),Z2965,Z2965⟩,Z3816⟩,⟨⟨Z988,(R Z5201 u22 22),Z988,Z988⟩,⟨Z2240,Z6455,Z2240,Z2240⟩,⟨(R u127 Z3153 127),Z7397,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4286 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1130,(R Z5307 u112 112),Z1130,Z1130⟩,⟨Z2347,Z6564,Z2347,Z2347⟩,⟨(R u94 Z3212 94),(R Z7500 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4748 u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1429,(R Z5499 u112 112),Z1429,Z1429⟩,⟨(R u49 Z2548 49),(R (R Z6912 u44 44) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3437,(R (R Z7809 u44 44) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4937 u22 22) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R u36 (R Z1840 u4 4) 36) u40 40) u44 44),Z5872,(R (R (R u36 (R Z1840 u4 4) 36) u40 40) u44 44),(R (R (R u36 (R Z1840 u4 4) 36) u40 40) u44 44)⟩,⟨(R u102 Z2799 102),(R (R Z7085 u10 10) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3661⟩,⟨⟨(R u79 Z755 79),(R Z5085 u22 22),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2136,(R Z6219 u82 82),Z2136,Z2136⟩,⟨(R Z3017 u90 90),(R (R Z7203 u82 82) u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4346,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,(R Z5340 u22 22),Z1201,Z1201⟩,⟨(R u102 Z2379 102),(R Z6611 u44 44),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3244 63),(R (R (R Z7558 u44 44) u88 88) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4791 u22 22),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1499 u95 95),(R Z5649 u112 112),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2633 113),Z6969,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3495⟩,⟨⟨(R u15 Z634 15),(R Z4963 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6079,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2855,(R Z7108 u10 10),Z2855,Z2855⟩,Z3710⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5126,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2173,Z6312,Z2173,Z2173⟩,⟨Z3080,(R Z7255 u82 82),Z3080,Z3080⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4500 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1297 26),(R Z5395 u22 22),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6675 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7647 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u104 (R u68 Z386 68) 104),Z4848,(R u104 (R u68 Z386 68) 104),(R u104 (R u68 Z386 68) 104)⟩,⟨(R u96 (R u94 Z1645 94) 96),Z5820,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u49 Z2705 49),(R Z7034 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3550⟩,⟨⟨(R u94 Z703 94),(R Z5033 u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u104 Z2006 104),(R Z6119 u10 10),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2921 49),(R (R Z7140 u10 10) u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3762⟩,⟨⟨Z967,Z5185,Z967,Z967⟩,⟨Z2189,(R Z6396 u88 88),Z2189,Z2189⟩,⟨(R Z3119 u116 116),(R (R Z7315 u44 44) u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4692,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1382,(R (R Z5414 u22 22) u112 112),Z1382,Z1382⟩,⟨(R u113 Z2530 113),(R (R Z6884 u10 10) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,(R Z7754 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z450 65),(R Z4906 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1762 u100 100),Z5850,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7052 u10 10) u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3613⟩,⟨⟨(R u15 Z731 15),(R Z5057 u22 22),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2105,(R Z6163 u10 10),Z2105,Z2105⟩,⟨(R u26 Z2980 26),(R (R Z7167 u10 10) u116 116),(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3829⟩,⟨⟨(R Z1046 u22 22),(R Z5205 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6476 u44 44),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u127 Z3164 127),(R (R Z7408 u88 88) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4296 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,Z5311,Z1155,Z1155⟩,⟨Z2352,Z6572,Z2352,Z2352⟩,⟨(R u94 Z3221 94),(R Z7523 u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z287,Z4753,Z287,Z287⟩,⟨(R Z1468 u30 30),(R Z5505 u112 112),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2572 113),Z6938,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3454,(R Z7816 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4945 u22 22) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1892 u38 38),(R Z6032 u10 10),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2814 63),(R (R (R Z7090 u10 10) u44 44) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3668⟩,⟨⟨(R u15 Z760 15),Z5090,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2153,(R Z6228 u82 82),Z2153,Z2153⟩,⟨(R u63 Z3030 63),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4362,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5348 u22 22) u112 112),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u102 Z2383 102),(R Z6619 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3250 127),(R (R Z7564 u88 88) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4795 u22 22) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1534 94),(R Z5683 u112 112),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R Z2645 u116 116),(R Z6996 u44 44),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3501⟩,⟨⟨(R u79 Z648 79),(R (R Z4987 u76 76) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6087,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2872,(R (R Z7113 u10 10) u44 44),Z2872,Z2872⟩,Z3721⟩,⟨⟨Z917,Z5137,Z917,Z917⟩,⟨Z2177,(R Z6340 u116 116),Z2177,Z2177⟩,⟨(R Z3094 u44 44),(R Z7263 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4060 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4636 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R u26 (R Z1314 u10 10) 26) u30 30),(R Z5400 u22 22),(R (R u26 (R Z1314 u10 10) 26) u30 30),(R (R u26 (R Z1314 u10 10) 26) u30 30)⟩,⟨(R Z2478 u40 40),(R Z6684 u44 44),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3291 127),(R Z7662 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u104 (R u68 Z397 68) 104),Z4888,(R u104 (R u68 Z397 68) 104),(R u104 (R u68 Z397 68) 104)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5833 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z7038 u10 10) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3566⟩,⟨⟨Z708,(R Z5041 u76 76),Z708,Z708⟩,⟨Z2029,(R Z6132 u10 10),Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R (R Z7147 u10 10) u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3771⟩,⟨⟨Z972,(R Z5189 u112 112),Z972,Z972⟩,⟨Z2218,Z6412,Z2218,Z2218⟩,⟨(R Z3123 u116 116),Z7331,(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4704,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1392 u95 95),(R Z5439 u112 112),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2534 113),(R Z6889 u10 10),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R Z7761 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4914 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u36 Z1772 36),(R Z5858 u112 112),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2781,(R (R Z7065 u10 10) u116 116),Z2781,Z2781⟩,Z3635⟩,⟨⟨(R u15 Z737 15),(R Z5069 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2110,(R Z6171 u82 82),Z2110,Z2110⟩,⟨Z2992,(R (R Z7171 u10 10) u116 116),Z2992,Z2992⟩,Z3847⟩,⟨⟨Z1057,(R Z5218 u112 112),Z1057,Z1057⟩,⟨Z2300,Z6536,Z2300,Z2300⟩,⟨Z3182,(R Z7429 u44 44),Z3182,Z3182⟩,(R Z4190 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4253 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1072,(R Z5254 u112 112),Z1072,Z1072⟩,⟨Z2338,(R Z6551 u44 44),Z2338,Z2338⟩,⟨(R Z3199 u30 30),Z7459,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z249,Z4728,Z249,Z249⟩,⟨Z1402,Z5453,Z1402,Z1402⟩,⟨Z2541,(R Z6897 u10 10),Z2541,Z2541⟩,⟨Z3395,Z7768,Z3395,Z3395⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4919 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1808,(R Z5864 u112 112),Z1808,Z1808⟩,⟨Z2790,(R Z7070 u10 10),Z2790,Z2790⟩,Z3644⟩,⟨⟨(R u79 Z743 79),(R Z5075 u22 22),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2121,(R Z6196 u82 82),Z2121,Z2121⟩,⟨Z3005,(R Z7178 u82 82),Z3005,Z3005⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4302 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5320 u22 22),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2361,(R Z6591 u116 116),Z2361,Z2361⟩,⟨(R u63 Z3234 63),(R Z7535 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4764 u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u94 Z1479 94),Z5632,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2595 49),(R Z6950 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3463,(R (R Z7846 u44 44) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R (R (R Z589 u4 4) u10 10) u44 44),(R (R Z4950 u22 22) u76 76),(R (R (R Z589 u4 4) u10 10) u44 44),(R (R (R Z589 u4 4) u10 10) u44 44)⟩,⟨(R u102 Z1900 102),Z6051,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2840 127),(R Z7097 u10 10),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3686⟩,⟨⟨(R u79 Z786 79),Z5099,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2165,Z6263,Z2165,Z2165⟩,⟨(R u127 Z3051 127),(R (R Z7233 u44 44) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4452,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1282 u90 90),(R Z5356 u22 22),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2401,Z6628,Z2401,Z2401⟩,⟨(R u127 Z3257 127),Z7593,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z353,Z4812,Z353,Z353⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5702 u112 112),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u36 Z2663 36),Z7007,(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3536⟩,⟨⟨(R u79 Z660 79),(R Z4996 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1967 102),Z6096,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2885 u40 40),(R Z7129 u10 10),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3745⟩,⟨⟨Z949,Z5175,Z949,Z949⟩,⟨Z2182,(R Z6368 u88 88),Z2182,Z2182⟩,⟨Z3101,(R (R (R Z7284 u44 44) u82 82) u116 116),Z3101,Z3101⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z4656,(R (R (R u68 Z191 68) u76 76) u100 100),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1366,(R Z5406 u22 22),Z1366,Z1366⟩,⟨(R u49 Z2518 49),Z6699,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7681 u44 44),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4898 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5839 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),(R (R Z7044 u10 10) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3578⟩,⟨⟨Z715,(R Z5050 u76 76),Z715,Z715⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z6147 u10 10),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u113 Z2956 113),(R Z7159 u10 10),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3810⟩,⟨⟨Z981,(R Z5195 u22 22),Z981,Z981⟩,⟨Z2236,(R Z6440 u116 116),Z2236,Z2236⟩,⟨(R u63 Z3140 63),(R (R Z7389 u44 44) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4268 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u94 Z1111 94),Z5292,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2343,(R Z6559 u116 116),Z2343,Z2343⟩,⟨Z3208,(R (R Z7480 u44 44) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4738 u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1414,Z5492,Z1414,Z1414⟩,⟨(R u49 Z2545 49),(R Z6901 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3433,(R (R Z7788 u44 44) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4933 u76 76) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1815 u100 100),(R Z5869 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2795 102),(R Z7081 u10 10),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3654⟩,⟨⟨(R u79 Z748 79),(R Z5082 u22 22),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2133,(R Z6212 u82 82),Z2133,Z2133⟩,⟨(R Z3014 u90 90),(R Z7194 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1188,(R Z5324 u22 22),Z1188,Z1188⟩,⟨(R Z2370 u38 38),Z6599,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3239 63),(R (R Z7552 u44 44) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4784 u22 22),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1483 94),(R Z5643 u112 112),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2609 49),(R Z6958 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3488,(R Z7850 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z621 15),(R Z4959 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1923,Z6067,Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R (R Z7104 u10 10) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3704⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5123 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2170,(R Z6284 u116 116),Z2170,Z2170⟩,⟨(R u127 Z3062 127),(R (R Z7252 u44 44) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z3987 u22 22)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4468,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1287,(R Z5361 u22 22),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6664 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R Z7626 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R (R Z379 u4 4) u40 40),Z4842,(R (R Z379 u4 4) u40 40),(R (R Z379 u4 4) u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5707,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2667 36),(R (R Z7028 u44 44) u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3545⟩,⟨⟨(R (R Z694 u10 10) u30 30),(R Z5000 u76 76),(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R Z2001 u40 40),(R (R Z6104 u10 10) u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2912,(R (R Z7134 u10 10) u116 116),Z2912,Z2912⟩,Z3759⟩,⟨⟨Z961,Z5181,Z961,Z961⟩,⟨Z2186,(R Z6387 u88 88),Z2186,Z2186⟩,⟨Z3113,(R Z7292 u82 82),Z3113,Z3113⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4676,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1375,(R Z5411 u22 22),Z1375,Z1375⟩,⟨(R u113 Z2527 113),(R Z6707 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3322,(R Z7743 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z446 65),Z4903,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u36 Z1726 36),(R Z5847 u112 112),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2745 113),(R (R Z7049 u10 10) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3593⟩,⟨⟨(R u15 Z727 15),(R Z5054 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2095,(R Z6156 u10 10),Z2095,Z2095⟩,⟨(R u26 Z2969 26),(R (R (R Z7164 u10 10) u44 44) u116 116),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3817⟩,⟨⟨(R u68 Z1004 68),(R Z5202 u22 22),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2241,Z6459,Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R Z7401 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4288 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1133,(R Z5308 u112 112),Z1133,Z1133⟩,⟨Z2348,Z6567,Z2348,Z2348⟩,⟨Z3214,(R (R Z7507 u44 44) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u102 Z282 102),(R Z4749 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u96 Z1438 96),Z5502,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u49 Z2549 49),(R (R Z6914 u82 82) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3439,(R Z7811 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4939 u22 22) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R u36 (R Z1843 u4 4) 36) u40 40) u44 44),Z5902,(R (R (R u36 (R Z1843 u4 4) 36) u40 40) u44 44),(R (R (R u36 (R Z1843 u4 4) 36) u40 40) u44 44)⟩,⟨Z2801,(R (R Z7086 u10 10) u88 88),Z2801,Z2801⟩,Z3663⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5086 u22 22),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2141,(R Z6220 u82 82),Z2141,Z2141⟩,⟨(R u63 Z3019 63),(R (R Z7205 u82 82) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4348,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5345 u22 22),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2380,(R Z6612 u44 44),Z2380,Z2380⟩,⟨(R u63 Z3247 63),(R (R Z7559 u44 44) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4792 u22 22),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5650,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u113 Z2634 113),Z6970,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3496⟩,⟨⟨(R u79 Z645 79),(R Z4964 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6080,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2859,(R Z7109 u10 10),Z2859,Z2859⟩,Z3715⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5131,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2174,(R Z6332 u44 44),Z2174,Z2174⟩,⟨Z3086,(R Z7256 u82 82),Z3086,Z3086⟩,(R (R Z4057 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4508,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1303 26),(R Z5396 u22 22),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6676 u44 44),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3269 63),Z7648,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u68 Z390 68),(R Z4885 u112 112),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u96 (R u94 Z1648 94) 96),(R Z5824 u112 112),(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨(R u49 Z2706 49),(R Z7035 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3551⟩,⟨⟨Z704,(R Z5035 u76 76),Z704,Z704⟩,⟨(R u104 Z2009 104),(R Z6120 u10 10),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2932 49),(R Z7141 u10 10),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3763⟩,⟨⟨Z969,Z5186,Z969,Z969⟩,⟨(R Z2212 u44 44),(R Z6399 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3120,(R (R Z7317 u88 88) u116 116),Z3120,Z3120⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4694 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1388 u95 95),(R Z5415 u22 22),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2531 113),(R Z6885 u10 10),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,Z7755,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z452 65),(R Z4908 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1765,Z5851,Z1765,Z1765⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7055 u10 10),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3620⟩,⟨⟨(R u15 Z732 15),Z5058,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2107,(R Z6164 u10 10),Z2107,Z2107⟩,⟨(R u26 Z2981 26),(R Z7168 u10 10),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3830⟩,⟨⟨(R Z1048 u22 22),(R Z5206 u22 22),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6483 u116 116),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3166 127),Z7415,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4297 u22 22) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1168,Z5312,Z1168,Z1168⟩,⟨Z2354,Z6580,Z2354,Z2354⟩,⟨(R u94 Z3222 94),(R (R Z7526 u44 44) u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u102 Z288 102),Z4755,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1469 u30 30),Z5507,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2573 113),(R Z6943 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3455,(R Z7840 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4946 u22 22) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1893 u38 38),(R Z6035 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2815 63),(R (R Z7091 u10 10) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3670⟩,⟨⟨(R u15 Z762 15),Z5095,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2159 u10 10) u44 44),(R Z6231 u82 82),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨(R u63 Z3037 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4364,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5349 u22 22),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2384,(R Z6620 u116 116),Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R Z7566 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4796 u22 22),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1535 94),Z5690,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u36 Z2653 36),Z6997,(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3517⟩,⟨⟨(R u79 Z656 79),(R Z4988 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6088,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2877,(R Z7114 u10 10),Z2877,Z2877⟩,Z3724⟩,⟨⟨Z922,(R Z5168 u112 112),Z922,Z922⟩,⟨Z2178,Z6347,Z2178,Z2178⟩,⟨(R Z3095 u44 44),(R (R Z7267 u44 44) u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4644,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1341,(R Z5401 u22 22),Z1341,Z1341⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6687 u44 44),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3292 127),(R Z7673 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z406,(R Z4890 u112 112),Z406,Z406⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5834 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),(R (R (R Z7039 u10 10) u82 82) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3569⟩,⟨⟨(R u94 Z709 94),(R (R Z5043 u76 76) u112 112),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6135 u10 10),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2947 113),(R (R Z7149 u10 10) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3773⟩,⟨⟨Z974,Z5190,Z974,Z974⟩,⟨Z2219,Z6419,Z2219,Z2219⟩,⟨Z3124,(R Z7338 u44 44),Z3124,Z3124⟩,(R Z4125 u22 22)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4712 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1393 u95 95),Z5441,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2535 113),(R Z6891 u10 10),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,(R Z7762 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R Z507 u76 76),(R Z4915 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u36 Z1773 36),(R Z5859 u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u102 Z2782 102),(R Z7066 u10 10),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3637⟩,⟨⟨(R u15 Z738 15),Z5070,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2112,(R Z6176 u82 82),Z2112,Z2112⟩,⟨Z2994,(R Z7172 u10 10),Z2994,Z2994⟩,Z3848⟩,⟨⟨Z1058,Z5221,Z1058,Z1058⟩,⟨Z2313,Z6539,Z2313,Z2313⟩,⟨Z3183,Z7445,Z3183,Z3183⟩,(R Z4192 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4254 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1074,Z5255,Z1074,Z1074⟩,⟨Z2340,(R Z6552 u44 44),Z2340,Z2340⟩,⟨(R Z3200 u30 30),(R Z7463 u44 44),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z258,Z4732,Z258,Z258⟩,⟨Z1404,(R Z5484 u112 112),Z1404,Z1404⟩,⟨(R u49 Z2542 49),(R (R Z6898 u10 10) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,(R Z7771 u44 44),Z3397,Z3397⟩⟩,⟨⟨Z512,(R Z4920 u76 76),Z512,Z512⟩,⟨(R Z1812 u100 100),(R Z5865 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2791 102),(R Z7072 u10 10),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3645⟩,⟨⟨(R u79 Z744 79),(R Z5076 u22 22),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2125,(R Z6199 u82 82),Z2125,Z2125⟩,⟨Z3008,(R Z7180 u82 82),Z3008,Z3008⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4304 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5321 u22 22),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2364,(R Z6592 u116 116),Z2364,Z2364⟩,⟨(R u63 Z3235 63),(R Z7537 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z294,Z4766,Z294,Z294⟩,⟨(R u94 Z1480 94),(R Z5634 u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2596 49),(R Z6953 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3464,(R (R Z7847 u44 44) u116 116),Z3464,Z3464⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z4951 u22 22) u76 76),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u102 Z1901 102),Z6055,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2841 127),(R Z7098 u10 10),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3697⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5100,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2166,Z6264,Z2166,Z2166⟩,⟨(R u127 Z3056 127),(R Z7234 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4456 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1283 u90 90),(R Z5357 u22 22),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6656 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),Z7596,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z356,(R Z4834 u112 112),Z356,Z356⟩,⟨(R u94 Z1546 94),(R Z5703 u112 112),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u36 Z2664 36),(R Z7013 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3539⟩,⟨⟨Z669,(R Z4997 u76 76),Z669,Z669⟩,⟨(R u102 Z1975 102),Z6099,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u104 Z2888 104),(R Z7131 u10 10),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3746⟩,⟨⟨Z950,Z5176,Z950,Z950⟩,⟨Z2183,(R Z6372 u88 88),Z2183,Z2183⟩,⟨Z3107,(R (R Z7285 u44 44) u82 82),Z3107,Z3107⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),(R Z4660 u112 112),(R (R (R u68 Z192 68) u76 76) u100 100),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1369,(R (R Z5408 u22 22) u112 112),Z1369,Z1369⟩,⟨(R u49 Z2524 49),Z6700,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,Z7684,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z437 65),(R Z4899 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5840,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),(R (R Z7045 u10 10) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3579⟩,⟨⟨(R u94 Z716 94),(R (R Z5051 u76 76) u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2083,(R Z6148 u10 10),Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z7161 u10 10),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3813⟩,⟨⟨Z983,(R Z5196 u22 22),Z983,Z983⟩,⟨Z2237,Z6445,Z2237,Z2237⟩,⟨(R u127 Z3151 127),(R Z7395 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4282 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5294 u112 112),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2344,(R Z6560 u116 116),Z2344,Z2344⟩,⟨(R u94 Z3210 94),(R Z7486 u116 116),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4739 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u96 Z1425 96),Z5493,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u49 Z2546 49),(R (R Z6903 u82 82) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,Z7793,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z525 15),(R Z4934 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1817,(R Z5870 u112 112),Z1817,Z1817⟩,⟨(R u102 Z2796 102),(R (R Z7082 u10 10) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3656⟩,⟨⟨(R u79 Z750 79),(R Z5083 u22 22),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2134,(R (R Z6215 u44 44) u82 82),Z2134,Z2134⟩,⟨(R Z3015 u90 90),(R (R Z7199 u82 82) u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4320,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1189,(R Z5325 u22 22),Z1189,Z1189⟩,⟨(R Z2372 u38 38),Z6607,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3241 63),(R Z7556 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4786 u22 22),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1490,(R Z5647 u112 112),Z1490,Z1490⟩,⟨(R u49 Z2610 49),Z6959,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,(R Z7852 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z622 15),(R Z4961 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6068,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2850 127),(R Z7105 u10 10),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3706⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5124,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2171,Z6291,Z2171,Z2171⟩,⟨(R u127 Z3063 127),(R Z7253 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z3988 u22 22)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4492,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u26 Z1290 26),(R (R Z5393 u22 22) u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6667,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7631 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4845 u112 112),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5818,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2669,(R Z7029 u44 44),Z2669,Z2669⟩,Z3546⟩,⟨⟨(R Z695 u30 30),(R Z5001 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z2002 u40 40),(R Z6112 u10 10),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2917 49),(R Z7135 u10 10),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3760⟩,⟨⟨Z964,(R Z5183 u112 112),Z964,Z964⟩,⟨Z2187,(R (R Z6392 u88 88) u116 116),Z2187,Z2187⟩,⟨Z3116,Z7299,Z3116,Z3116⟩,(R Z4109 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4680 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1376,(R (R Z5412 u22 22) u112 112),Z1376,Z1376⟩,⟨(R u113 Z2528 113),(R Z6708 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3323,Z7744,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z447 65),(R Z4904 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1737 u38 38),(R Z5848 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2753,(R (R (R Z7050 u10 10) u82 82) u116 116),Z2753,Z2753⟩,Z3595⟩,⟨⟨(R u15 Z728 15),(R Z5055 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2096,(R (R Z6159 u10 10) u116 116),Z2096,Z2096⟩,⟨Z2977,(R (R Z7165 u10 10) u44 44),Z2977,Z2977⟩,Z3823⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5203 u22 22),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2271,Z6463,Z2271,Z2271⟩,⟨(R u127 Z3162 127),(R Z7403 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4173 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4290 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1142,(R Z5309 u112 112),Z1142,Z1142⟩,⟨Z2349,Z6568,Z2349,Z2349⟩,⟨(R u94 Z3216 94),(R (R Z7509 u88 88) u116 116),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z284,(R Z4750 u76 76),Z284,Z284⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5503 u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2550 49),(R Z6915 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3451,(R Z7812 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4940 u22 22) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R u36 (R Z1844 u4 4) 36) u40 40) u44 44),(R Z5934 u44 44),(R (R (R u36 (R Z1844 u4 4) 36) u40 40) u44 44),(R (R (R u36 (R Z1844 u4 4) 36) u40 40) u44 44)⟩,⟨Z2806,(R (R Z7087 u10 10) u88 88),Z2806,Z2806⟩,Z3665⟩,⟨⟨Z758,(R Z5087 u22 22),Z758,Z758⟩,⟨Z2142,(R (R Z6224 u82 82) u116 116),Z2142,Z2142⟩,⟨(R u63 Z3024 63),(R (R Z7206 u82 82) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4354 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z5346 u22 22),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2381,Z6615,Z2381,Z2381⟩,⟨(R u127 Z3248 127),(R (R Z7561 u88 88) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4793 u22 22),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5651,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2635 113),(R Z6977 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3498⟩,⟨⟨(R u79 Z646 79),(R Z4965 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1960 102),(R Z6083 u44 44),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2863,(R Z7110 u10 10),Z2863,Z2863⟩,Z3716⟩,⟨⟨(R u26 Z879 26),Z5135,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2175,Z6335,Z2175,Z2175⟩,⟨Z3089,(R (R Z7260 u44 44) u82 82),Z3089,Z3089⟩,(R (R Z4058 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4512,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u26 Z1310 26) u30 30),(R Z5398 u22 22),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6680 u44 44) u116 116),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3270 63),(R Z7649 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u104 (R u68 Z392 68) 104),Z4886,(R u104 (R u68 Z392 68) 104),(R u104 (R u68 Z392 68) 104)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5828 u112 112),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2707 49),Z7036,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3563⟩,⟨⟨(R u94 Z705 94),(R (R Z5038 u76 76) u112 112),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u104 Z2010 104),(R Z6124 u10 10),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2940 113),(R Z7143 u10 10),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3764⟩,⟨⟨Z970,(R Z5187 u112 112),Z970,Z970⟩,⟨(R Z2214 u44 44),(R Z6400 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3121 u116 116),(R Z7319 u88 88),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4117 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4696 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1389 u95 95),(R Z5416 u22 22),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2532 113),(R (R Z6887 u10 10) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,(R Z7759 u44 44),Z3327,Z3327⟩⟩,⟨⟨Z492,(R Z4909 u76 76),Z492,Z492⟩,⟨(R u36 Z1770 36),Z5852,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7056 u10 10),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3632⟩,⟨⟨(R u15 Z734 15),Z5060,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2108,(R Z6167 u10 10),Z2108,Z2108⟩,⟨(R u26 Z2984 26),(R Z7169 u10 10),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3831⟩,⟨⟨Z1052,(R Z5207 u22 22),Z1052,Z1052⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6484 u116 116),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3175,Z7422,Z3175,Z3175⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4298 u22 22) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1171,(R Z5314 u22 22),Z1171,Z1171⟩,⟨Z2355,(R Z6583 u44 44),Z2355,Z2355⟩,⟨Z3224,(R Z7527 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u102 Z289 102),Z4756,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1470 u30 30),Z5508,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2575 113),(R Z6946 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,(R (R Z7843 u44 44) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),(R (R Z4947 u22 22) u76 76),(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨(R Z1894 u38 38),(R Z6036 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2826 63),(R (R (R Z7092 u10 10) u88 88) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3680⟩,⟨⟨(R u15 Z763 15),Z5096,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2162 u10 10) u44 44),(R Z6232 u82 82),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨(R u127 Z3045 127),(R Z7226 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4366,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,(R Z5350 u22 22),Z1235,Z1235⟩,⟨(R u102 Z2391 102),Z6623,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3253 127),(R Z7573 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4797 u22 22),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1536 94),Z5692,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u36 Z2655 36),(R Z6998 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3519⟩,⟨⟨(R u79 Z657 79),(R Z4990 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6091 u116 116),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2880 u40 40),(R (R Z7115 u10 10) u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3733⟩,⟨⟨Z940,Z5170,Z940,Z940⟩,⟨Z2179,(R Z6355 u88 88),Z2179,Z2179⟩,⟨(R Z3096 u44 44),(R (R Z7269 u82 82) u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z4648,(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨Z1362,(R Z5402 u22 22),Z1362,Z1362⟩,⟨(R u49 Z2510 49),(R Z6688 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7678 u44 44),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4894 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5836,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),(R (R Z7040 u10 10) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3572⟩,⟨⟨Z710,(R Z5044 u76 76),Z710,Z710⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6136 u10 10),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2952 113),(R Z7150 u10 10),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3774⟩,⟨⟨Z975,Z5191,Z975,Z975⟩,⟨Z2223,Z6420,Z2223,Z2223⟩,⟨(R u63 Z3125 63),(R Z7340 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4126 u22 22)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4716 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1394,Z5442,Z1394,Z1394⟩,⟨(R u113 Z2537 113),(R Z6893 u10 10),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,(R Z7763 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4916 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1782,Z5861,Z1782,Z1782⟩,⟨Z2783,(R Z7067 u10 10),Z2783,Z2783⟩,Z3639⟩,⟨⟨(R u15 Z739 15),Z5071,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2113,(R (R Z6179 u82 82) u88 88),Z2113,Z2113⟩,⟨Z2997,(R (R Z7174 u82 82) u88 88),Z2997,Z2997⟩,Z3854⟩,⟨⟨Z1063,(R Z5243 u112 112),Z1063,Z1063⟩,⟨Z2315,Z6540,Z2315,Z2315⟩,⟨Z3189,Z7449,Z3189,Z3189⟩,Z4194⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26675 ok26675)
