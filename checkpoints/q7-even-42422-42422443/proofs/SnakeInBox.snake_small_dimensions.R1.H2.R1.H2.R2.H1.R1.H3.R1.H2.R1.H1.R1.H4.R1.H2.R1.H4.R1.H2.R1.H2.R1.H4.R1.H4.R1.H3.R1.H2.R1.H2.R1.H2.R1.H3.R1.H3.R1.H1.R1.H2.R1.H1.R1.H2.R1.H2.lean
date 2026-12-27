import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s16979 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 118758396649510) (lf 57349) (lf 57349)) (node (lf 1107986125593821334) (lf 1062977062656868400) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7584211023) (lf 13087211544)) (node (node (lf 13624254603) (lf 990866690986508296) (lf 13624254603) (lf 13624254603)) (lf 16175079631) (lf 13872528070710125199416) (lf 113262784905294)) (node (node (lf 10330320810210796666888) (lf 8707754992490189996044) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 121510733439179) (lf 3490077) (lf 954876376337989660)) (node (node (lf 127005875314855) (lf 101158828245028) (lf 127005875314855) (lf 127005875314855)) (lf 1990819) (lf 3359063) (lf 1008901982364893230))) (node (node (node (lf 1335435) (lf 945866978798223434) (lf 1335435) (lf 1335435)) (node (lf 2105505) (lf 9002956965054864048184) (lf 2105505) (lf 2105505)) (lf 62129856913457) (lf 123158389325852)) (node (node (lf 3154239499) (lf 972878683709046792) (lf 3154239499) (lf 3154239499)) (lf 8929206032956583854226) (lf 974959) (lf 13087244408)) (node (node (lf 85837127537679366701088780) (lf 1044916484390027284) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 51133398294557) (lf 3162411) (lf 15033761888)) (node (node (lf 1400875) (lf 1098987168514752548) (lf 1400875) (lf 1400875)) (lf 7047274567) (lf 3539297) (lf 1080987064193646688))) (node (node (node (lf 9463472261) (lf 134154915053663) (lf 9463472261) (lf 9463472261)) (node (lf 1035941177349128326) (lf 8707908146763358076998) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16846332147) (lf 1597498)) (node (node (lf 3422724115) (lf 8707854069482969071624) (lf 3422724115) (lf 3422724115)) (lf 134705007239381) (lf 8657969249) (lf 95665833492496)) (node (node (lf 1319055) (lf 7748461254658811691028) (lf 1319055) (lf 1319055)) (lf 778319) (lf 3277113) (lf 123157516910646)) (node (node (lf 130853629149326) (lf 9002812839971183280166) (lf 130853629149326) (lf 130853629149326)) (lf 132506789404841) (lf 3424633) (lf 909804096918732812))) (node (node (node (lf 1122313) (lf 666607514057605128) (lf 1122313) (lf 1122313)) (node (lf 1941707) (lf 1099008065946943596) (lf 1941707) (lf 1941707)) (lf 8121147495) (lf 1008913530592428078)) (node (node (lf 10182728842672787832836) (lf 118756651335692) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 118211661586583) (lf 3375377) (lf 1080959575597105176)) (node (node (lf 352291) (lf 8707809040083765051412) (lf 352291) (lf 352291)) (lf 942181) (lf 3375433) (lf 119861129461846)) (node (node (lf 16443138197) (lf 1044943972181000240) (lf 16443138197) (lf 16443138197)) (lf 16040943787) (lf 13086515224) (lf 1044916484390510612)))) (node (node (node (node (lf 155655) (lf 990885382885965866) (lf 155655) (lf 155655)) (node (lf 1515703) (lf 9002920932959310135346) (lf 1515703) (lf 1515703)) (lf 16175194347) (lf 1597468)) (node (node (lf 13624500363) (lf 8707610875103090622472) (lf 13624500363) (lf 13624500363)) (lf 50033618231379) (lf 8389615675) (lf 1080980471888609364)) (node (node (lf 10330428900450345582600) (lf 1062968268711362572) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 120410684874907) (lf 3490079) (lf 981901273039798300)) (node (node (lf 8486322021408760414342) (lf 14495907876) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 860261) (lf 3391835) (lf 1008922871206674490))) (node (node (node (lf 7158066364012550996100) (lf 1062960569982378058) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1728707) (lf 1098997068683182136) (lf 1728707) (lf 1728707)) (lf 13577380161132323242032) (lf 1376291)) (node (node (lf 11745222791) (lf 972886380290555912) (lf 11745222791) (lf 11745222791)) (lf 51132995624981) (lf 2105591) (lf 229392)) (node (node (lf 10478164982626875768844) (lf 828743699055116308) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 68725987057693) (lf 3359023) (lf 954876381975183438)) (node (node (lf 128654538793122) (lf 1098989367538040868) (lf 128654538793122) (lf 128654538793122)) (lf 16577798375) (lf 3309933) (lf 74773166325768))) (node (node (node (lf 1105927) (lf 1098999263142862940) (lf 1105927) (lf 1105927)) (node (lf 860169) (lf 9002956974950468698186) (lf 860169) (lf 860169)) (lf 16577880243) (lf 14228414548)) (node (node (lf 10403094675) (lf 9003074032256896827400) (lf 10403094675) (lf 10403094675)) (lf 1098999269854716114) (lf 3162371) (lf 11677319192)) (node (node (lf 1237135) (lf 8707691946493453205524) (lf 1237135) (lf 1237135)) (lf 1827023) (lf 3350935) (lf 15033172026)) (node (node (lf 167129056133136) (lf 118758664699946) (lf 167129056133136) (lf 167129056133136)) (lf 128108541542568) (lf 3219847) (lf 1044912086343999500))) (node (node (node (lf 9739988966106397196292) (lf 7748299118475156291592) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1941645) (lf 7986667575) (lf 954870335600754742)) (node (node (lf 1237015) (lf 8560036924712169029644) (lf 1237015) (lf 1237015)) (lf 9076798001593970114710) (lf 3490065) (lf 1376284)) (node (node (lf 1466531) (lf 1062968269248233492) (lf 1466531) (lf 1466531)) (lf 1925349) (lf 3244363) (lf 14630715482)) (node (node (lf 2007189) (lf 1044946171204288560) (lf 2007189) (lf 2007189)) (lf 9224444023324234301610) (lf 116561319460880) (lf 108858027065380)))) (node (node (node (node (lf 1204357) (lf 1044936275599810616) (lf 1204357) (lf 1204357)) (node (lf 67623924949019) (lf 9003056040948131495986) (lf 67623924949019) (lf 67623924949019)) (lf 16040943823) (lf 10939219996)) (node (node (lf 1206980094371930122) (lf 909801896485978120) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 12470512453668838203410) (lf 138004951548122) (lf 117660831416406)) (node (node (lf 6107144219) (lf 8707908114877520871436) (lf 6107144219) (lf 6107144219)) (lf 9224371956933029675162) (lf 3227941) (lf 1008926169741606940)) (node (node (lf 128104447402121) (lf 134148203610148) (lf 128104447402121) (lf 128104447402121)) (lf 7315693605) (lf 3342685) (lf 8265123242996786741326))) (node (node (node (lf 2483101701) (lf 1044950569250971730) (lf 2483101701) (lf 2483101701)) (node (lf 5839118407) (lf 972888583474593862) (lf 5839118407) (lf 5839118407)) (lf 16175177961) (lf 113260973285454)) (node (node (lf 26939175854089) (lf 8560199052099731406856) (lf 26939175854089) (lf 26939175854089)) (lf 6241820693) (lf 2023663) (lf 475152)) (node (node (lf 221207) (lf 990873288056373268) (lf 221207) (lf 221207)) (lf 123709890978005) (lf 3244337) (lf 119858445107246)) (node (node (lf 1433647) (lf 120960775323684) (lf 1433647) (lf 1433647)) (lf 16040911015) (lf 3457393) (lf 118756383383560))) (node (node (node (lf 10134560903) (lf 5460866824533992112136) (lf 10134560903) (lf 10134560903)) (node (lf 1486237360290619402) (lf 990910679370924114) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 2007157) (lf 14631329882)) (node (node (lf 12013756563) (lf 7305577262904345001996) (lf 12013756563) (lf 12013756563)) (lf 1098999269854716052) (lf 3285391) (lf 14227767320)) (node (node (lf 2214830097) (lf 8560181044298291658772) (lf 2214830097) (lf 2214830097)) (lf 12987084341976450695200) (lf 3260741) (lf 119860592590926)) (node (node (lf 1466419) (lf 8560199070791429079082) (lf 1466419) (lf 1466419)) (lf 7315742795) (lf 3441021) (lf 747678908379611156))) (node (node (node (lf 1138699) (lf 8707529810309797806088) (lf 1138699) (lf 1138699)) (lf 12322920488879339913230) (lf 16577781943) (lf 116561319460922)) (node (node (lf 5838675991) (lf 118756651433996) (lf 5838675991) (lf 5838675991)) (lf 14564376788) (lf 3277077) (lf 13825064988)) (node (node (lf 1315106069256880132) (lf 9003056024455457079316) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1925351) (lf 3440975) (lf 15033401440)) (node (node (lf 93696104730989123407855638) (lf 1062964968028782640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1639371844329750628) (lf 13086457880) (lf 14496292900)))) (node (node (node (node (lf 1204359) (lf 990900776048754758) (lf 1204359) (lf 1204359)) (node (lf 516151) (lf 8707755016679445807160) (lf 516151) (lf 516151)) (lf 16040714415) (lf 116561319460892)) (node (node (lf 1171471) (lf 1044909887320358920) (lf 1171471) (lf 1171471)) (lf 133605361377491) (lf 14020102025499227553884) (lf 1080987068958376032)) (node (node (lf 14698111115) (lf 891794094777729044) (lf 14698111115) (lf 14698111115)) (lf 53332555817045) (lf 3162407) (lf 12215189558)) (node (node (lf 127554691580040) (lf 990893079265738788) (lf 127554691580040) (lf 127554691580040)) (lf 15906709733) (lf 3440993) (lf 981901275321548884))) (node (node (node (lf 106501) (lf 120960775348316) (lf 106501) (lf 106501)) (node (lf 12027736550504854511622) (lf 1062968272603676742) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7852679251) (lf 13087653934)) (node (node (lf 10035244966473436872712) (lf 990910674404868104) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 119311307530389) (lf 8658067569) (lf 15033171984)) (node (node (lf 778255) (lf 7748434233061047418900) (lf 778255) (lf 778255)) (lf 123160135155924) (lf 3277107) (lf 11677958190)) (node (node (lf 91277957943849737030778894) (lf 1044956066809085988) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 9076870068535266164902) (lf 3228021) (lf 1098953083654496264))) (node (node (node (lf 13355835527) (lf 972854494452875272) (lf 13355835527) (lf 13355835527)) (node (lf 15772377291) (lf 9003056058540317540434) (lf 15772377291) (lf 15772377291)) (lf 16443662549) (lf 983075)) (node (node (lf 15944596496403) (lf 76969035464716) (lf 15944596496403) (lf 15944596496403)) (lf 119311441748167) (lf 3178765) (lf 16107044888)) (node (node (lf 6509830161) (lf 9002920916466635718676) (lf 6509830161) (lf 6509830161)) (lf 15101272225) (lf 3211591) (lf 123159530176596)) (node (node (lf 1089971177395601554) (lf 118759604289584) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 16846266603) (lf 3359103) (lf 945837291984273428))) (node (node (node (lf 5033517067) (lf 828737101985251336) (lf 5033517067) (lf 5033517067)) (lf 13893165199) (lf 66528306077753) (lf 10939760698)) (node (node (lf 14429642887) (lf 7305739392490930634764) (lf 14429642887) (lf 14429642887)) (lf 51133398278219) (lf 3375389) (lf 15033171996)) (node (node (lf 10847144912192639614982) (lf 93461709930532) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1990891) (lf 3195219) (lf 8264961095818015064110)) (node (node (lf 828762948696850582) (lf 134154915053616) (lf 828762948696850582) (lf 828762948696850582)) (lf 16175177963) (lf 13086703640) (lf 127550328922148))))) (node (node (node (node (node (lf 90117) (lf 1044926379995160614) (lf 90117) (lf 90117)) (node (lf 1515577) (lf 1099005860212703280) (lf 1515577) (lf 1515577)) (lf 7584210991) (lf 13087244312)) (node (node (lf 11476787339) (lf 1044909887320260616) (lf 11476787339) (lf 11476787339)) (lf 1974497) (lf 2056315) (lf 963886881576763476)) (node (node (lf 10330428900450345598996) (lf 9002902897670079692812) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 138003542139091) (lf 3522845) (lf 963883575726948380)) (node (node (lf 6715398561535624495238) (lf 108856349163556) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8929278100447367282850) (lf 3408215) (lf 1080959576402952238))) (node (node (node (lf 1597579) (lf 118760812568650) (lf 1597579) (lf 1597579)) (node (lf 17181376672) (lf 990910677626093624) (lf 17181376672) (lf 17181376672)) (lf 62129722695729) (lf 13087211548)) (node (node (lf 5301985295) (lf 8117396129536604045320) (lf 5301985295) (lf 5301985295)) (lf 8929206034056095482002) (lf 909407) (lf 1879244816)) (node (node (lf 10478164982626875818004) (lf 1098959680723779604) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 68725718605853) (lf 3195179) (lf 16107503728)) (node (node (lf 10994736874783047434250) (lf 118760812396580) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 7047274535) (lf 3162467) (lf 131949717815408))) (node (node (node (lf 10000343173) (lf 134155385634932) (lf 10000343173) (lf 10000343173)) (node (lf 1035945575395639430) (lf 9003056051943247773766) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16443662547) (lf 13825761358)) (node (node (lf 5570207763) (lf 9003001974662858768392) (lf 5570207763) (lf 5570207763)) (lf 121510599237781) (lf 17248952545) (lf 1008922871206674448)) (node (node (lf 1269911) (lf 972878684514353172) (lf 1269911) (lf 1269911)) (lf 1843423) (lf 3359035) (lf 131953610063926)) (node (node (lf 130853629116558) (lf 972878685722312742) (lf 130853629116558) (lf 130853629116558)) (lf 132506789388457) (lf 3449251) (lf 945832893937762316))) (node (node (node (lf 13745036271623) (lf 666607514862911496) (lf 13745036271623) (lf 13745036271623)) (node (lf 1663117) (lf 9003056064037875679324) (lf 1663117) (lf 1663117)) (lf 8121147479) (lf 1080959575597105187)) (node (node (lf 10182981044251920580612) (lf 990868890009763852) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 9076798002144061571270) (lf 3408145) (lf 981897974504865816)) (node (node (lf 417827) (lf 9002956945263654748180) (lf 417827) (lf 417827)) (lf 876647) (lf 3457353) (lf 123159664394326)) (node (node (lf 1515669) (lf 1062958370958917680) (lf 1515669) (lf 1515669)) (lf 16846250187) (lf 1597475) (lf 1062930883168428052)))) (node (node (node (node (lf 9518673074317735018500) (lf 891810589130145842) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 12416639145) (lf 9002956961756329164850) (lf 12416639145) (lf 12416639145)) (lf 16175194343) (lf 107214061027356)) (node (node (lf 1155085) (lf 8560054936911655288840) (lf 1155085) (lf 1155085)) (lf 12470512453668972429395) (lf 8255135803) (lf 116561319755860)) (node (node (lf 1269787) (lf 1098997065730392076) (lf 1269787) (lf 1269787)) (lf 138003407855771) (lf 3522847) (lf 1008922871206674460)) (node (node (lf 8486322024707295297670) (lf 120952453464100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7047258149) (lf 3178845) (lf 8043735292514105196622))) (node (node (node (lf 1089541) (lf 1098989367538212938) (lf 1089541) (lf 1089541)) (node (lf 827477) (lf 9003002001051137835064) (lf 827477) (lf 827477)) (lf 13577380161132323209264) (lf 1376419)) (node (node (lf 13892706439) (lf 8707754990291166740488) (lf 13892706439) (lf 13892706439)) (lf 7852433491) (lf 2105583) (lf 1376272)) (node (node (lf 270363) (lf 891794094777827348) (lf 270363) (lf 270363)) (lf 68725718556701) (lf 3506479) (lf 100067235512366)) (node (node (lf 1053937981793255562) (lf 990907372917112868) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 15638257863) (lf 3342701) (lf 891787499385962504))) (node (node (node (lf 2617319431) (lf 1062977062656868447) (lf 2617319431) (lf 2617319431)) (node (lf 180326886850568) (lf 8560280153176907939914) (lf 180326886850568) (lf 180326886850568)) (lf 16846315731) (lf 14362632278)) (node (node (lf 14161191059) (lf 666609713080860684) (lf 14161191059) (lf 14161191059)) (lf 990910679573217428) (lf 3187075) (lf 12214255640)) (node (node (lf 999887088542466190) (lf 9002839851673342902292) (lf 999887088542466190) (lf 999887088542466190)) (lf 1843297) (lf 3547567) (lf 16107044922)) (node (node (lf 167133284016174) (lf 9002812842170206535722) (lf 167133284016174) (lf 167133284016174)) (lf 131957033582760) (lf 3375485) (lf 1062926485121916940))) (node (node (node (lf 9195012228) (lf 972858892499451912) (lf 9195012228) (lf 9195012228)) (lf 129757137682572) (lf 16577880279) (lf 1008913531129298998)) (node (node (lf 1677910035) (lf 8560054939110678544396) (lf 1677910035) (lf 1677910035)) (lf 123709622509781) (lf 3522833) (lf 11677319196)) (node (node (lf 160531180961796) (lf 1098997066267262996) (lf 160531180961796) (lf 160531180961796)) (lf 1990885) (lf 3260747) (lf 14630748250)) (node (node (lf 134152768077972) (lf 1098989367538040880) (lf 134152768077972) (lf 134152768077972)) (lf 1941613) (lf 123158389325840) (lf 111057050353700)))) (node (node (node (node (lf 1335429) (lf 909835982755938374) (lf 1335429) (lf 1335429)) (node (lf 11585104751532957909018) (lf 9003074055346641010738) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16040943791) (lf 13086703644)) (node (node (lf 1206980094170578948) (lf 945830694041813000) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 12470512453668972421138) (lf 68727732084845) (lf 1008926176385433690)) (node (node (lf 3959644179) (lf 9003074034455920082956) (lf 3959644179) (lf 3959644179)) (lf 9224371956933029609626) (lf 3260709) (lf 119855089664028)) (node (node (lf 128105521160329) (lf 1098976173398310948) (lf 128105521160329) (lf 128105521160329)) (lf 958565) (lf 3318163) (lf 981897976786665550))) (node (node (node (lf 73733) (lf 1062964968028889170) (lf 73733) (lf 73733)) (node (lf 6912860231) (lf 8117477228414757322822) (lf 6912860231) (lf 6912860231)) (lf 17248952557) (lf 117659019796566)) (node (node (lf 26939175837705) (lf 972892977360420872) (lf 26939175837705) (lf 26939175837705)) (lf 7852433429) (lf 1958111) (lf 13825064976)) (node (node (lf 221199) (lf 1044916484390125588) (lf 221199) (lf 221199)) (lf 15101305051) (lf 3309873) (lf 123156980039726)) (node (node (lf 26941189349415) (lf 127557845188644) (lf 26941189349415) (lf 26941189349415)) (lf 16577781959) (lf 3482023) (lf 990866691188293640))) (node (node (node (lf 11208302727) (lf 630578717038575624) (lf 11208302727) (lf 11208302727)) (node (lf 1486246156383641610) (lf 1098997070428012626) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 68727597867123) (lf 15033720928)) (node (node (lf 14161240211) (lf 7748299120674179547148) (lf 14161240211) (lf 14161240211)) (lf 1761367) (lf 3293443) (lf 14362001432)) (node (node (lf 6509830173) (lf 8707754996888236507156) (lf 6509830173) (lf 6509830173)) (lf 1585337444088922144) (lf 3293509) (lf 123159127523406)) (node (node (lf 11289920813158002606098) (lf 8560280135584721895466) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7315742763) (lf 3473789) (lf 81370236190740))) (node (node (node (lf 2885787659) (lf 9002677715489687502856) (lf 2885787659) (lf 2885787659)) (lf 13893198023) (lf 16577650871) (lf 119857706909754)) (node (node (lf 5838659591) (lf 1044912086343614476) (lf 5838659591) (lf 5838659591)) (lf 15034163414) (lf 3326229) (lf 14227767324)) (node (node (lf 1315106069256880132) (lf 9003074038853966594068) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1990887) (lf 3457359) (lf 16107110512)) (node (node (lf 93696104730989123407757334) (lf 1098993765584617520) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1639378441600868458) (lf 286744) (lf 14967046180)))) (node (node (node (node (lf 1335431) (lf 1044943972181205062) (lf 1335431) (lf 1335431)) (node (lf 516143) (lf 9002902921859335503928) (lf 516143) (lf 516143)) (lf 8855513644349823500462) (lf 117660831105052)) (node (node (lf 1140973575) (lf 1062924286098276360) (lf 1140973575) (lf 1140973575)) (lf 8929206034056162730178) (lf 1056863) (lf 123158389522528)) (node (node (lf 119857170497674) (lf 945837291111481364) (lf 119857170497674) (lf 119857170497674)) (lf 68725987057755) (lf 3211559) (lf 1376314)) (node (node (lf 1044936279962468488) (lf 118760543928356) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 16443580645) (lf 3473761) (lf 8855446078252865290324))) (node (node (node (lf 2483200005) (lf 122610312216668) (lf 2483200005) (lf 2483200005)) (node (lf 127008023109831) (lf 1098997069622706246) (lf 127008023109831) (lf 127008023109831)) (lf 7852679219) (lf 12214255651)) (node (node (lf 1204243) (lf 1044953869933412360) (lf 1204243) (lf 1204243)) (lf 134705007206611) (lf 8658067553) (lf 16107044880)) (node (node (lf 86441664369572614215221262) (lf 9002812830075578630164) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 794719) (lf 3359031) (lf 12214288438)) (node (node (lf 131403384971431) (lf 1062970465587003428) (lf 131403384971431) (lf 131403384971431)) (lf 1908841) (lf 3342709) (lf 666609717040283660))) (node (node (node (lf 11208417415) (lf 8559919828922833928200) (lf 11208417415) (lf 11208417415)) (node (lf 129207314800843) (lf 9003074072938827055186) (lf 129207314800843) (lf 129207314800843)) (lf 134706416615636) (lf 1335420)) (node (node (lf 46731190509587) (lf 828739301008506892) (lf 46731190509587) (lf 46731190509587)) (lf 135804250415315) (lf 3244301) (lf 983064)) (node (node (lf 1843361) (lf 972892978165727252) (lf 1843361) (lf 1843361)) (lf 9445746397716005191840) (lf 3227975) (lf 131955623329876)) (node (node (lf 1515699) (lf 909835981346619440) (lf 1515699) (lf 1515699)) (lf 15906726091) (lf 3383707) (lf 118757188689940))) (node (node (node (lf 9597722763) (lf 909801896485879816) (lf 9597722763) (lf 9597722763)) (lf 8781650092016033906830) (lf 13872528070710259515496) (lf 13087244346)) (node (node (lf 14429905047) (lf 972878683977482252) (lf 14429905047) (lf 14429905047)) (lf 67626072629275) (lf 3391773) (lf 16107044892)) (node (node (lf 100617059377319) (lf 828755793682972708) (lf 100617059377319) (lf 100617059377319)) (lf 1925315) (lf 3227987) (lf 819750798014988334)) (node (node (lf 1107986675685277862) (lf 1044956066809086000) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 16175177957) (lf 116561319460888) (lf 129749620613156))))) (node (node (node (node (node (lf 155653) (lf 1062940778773078054) (lf 155653) (lf 155653)) (node (lf 66524279136281) (lf 1099008059235991600) (lf 66524279136281) (lf 66524279136281)) (lf 7449927727) (lf 13087604764)) (node (node (lf 11476885643) (lf 1062924286098178056) (lf 11476885643) (lf 11476885643)) (lf 16107962574) (lf 8389615731) (lf 981901280086278228)) (node (node (lf 10330428896601853558792) (lf 8560199054298754662412) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 121510733439131) (lf 3359007) (lf 981897974504865820)) (node (node (lf 8486322024707362447522) (lf 111055640854564) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1876069) (lf 3424599) (lf 95665834098734))) (node (node (node (lf 1335443) (lf 990902975072010314) (lf 1335443) (lf 1335443)) (node (lf 1630403) (lf 1044953873154637880) (lf 1630403) (lf 1630403)) (lf 70926084186161) (lf 10939760668)) (node (node (lf 11745222795) (lf 8707691939896383438856) (lf 11745222795) (lf 11745222795)) (lf 1744981) (lf 115457138689183988937637950) (lf 196624)) (node (node (lf 10478164982626875817996) (lf 9002758786880050085908) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 68725987057749) (lf 3309867) (lf 1376376)) (node (node (lf 10994736881380117200906) (lf 990902974870536228) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 6912794663) (lf 3178861) (lf 630578720997998600))) (node (node (node (lf 10000375941) (lf 1044956066809110620) (lf 10000375941) (lf 10000375941)) (node (lf 860231) (lf 9003074066341757288518) (lf 860231) (lf 860231)) (lf 16443662515) (lf 13826023502)) (node (node (lf 5570453523) (lf 8707908112678497615880) (lf 5570453523) (lf 5570453523)) (lf 134704738771093) (lf 2105585) (lf 229400)) (node (node (lf 1269903) (lf 8117396136133673811988) (lf 1269903) (lf 1269903)) (lf 1827035) (lf 3506491) (lf 12214829110)) (node (node (lf 1071952929991475342) (lf 8707908129171172032550) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 131957033582820) (lf 3506553) (lf 118756651819020))) (node (node (node (lf 13745036271621) (lf 6789068426640514777096) (lf 13745036271621) (lf 13745036271621)) (node (lf 1941725) (lf 9003074078436385194076) (lf 1941725) (lf 1941725)) (lf 8121147447) (lf 107214061666350)) (node (node (lf 10182981046450943836164) (lf 1044912086343516172) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 9076798002144061571222) (lf 3440913) (lf 1008919572671741976)) (node (node (lf 1368227) (lf 990910675210174484) (lf 1368227) (lf 1368227)) (lf 13060808272824844976162) (lf 3162443) (lf 14362312790)) (node (node (lf 2007225) (lf 1098987168514752560) (lf 2007225) (lf 2007225)) (lf 16846250155) (lf 286736) (lf 1099000914557960212)))) (node (node (node (node (lf 1106053) (lf 990889780932476978) (lf 1106053) (lf 1106053)) (node (lf 12416639145) (lf 1098997068280528946) (lf 12416639145) (lf 12416639145)) (lf 16175194319) (lf 100066497314844)) (node (node (lf 15944059559947) (lf 8707628889501600137224) (lf 15944059559947) (lf 15944059559947)) (lf 12470404365078758055954) (lf 16846315739) (lf 116561319788628)) (node (node (lf 1946378259) (lf 8560280119092047478796) (lf 1946378259) (lf 1946378259)) (lf 9224371956933029675210) (lf 3178789) (lf 116556554731548)) (node (node (lf 101716168335497) (lf 127550328537124) (lf 101716168335497) (lf 101716168335497)) (lf 7852630117) (lf 3244381) (lf 8265096221399022469198))) (node (node (node (lf 872488965) (lf 122610043732050) (lf 872488965) (lf 872488965)) (node (lf 178127595274244) (lf 9003056044246666379320) (lf 178127595274244) (lf 178127595274244)) (lf 16175194349) (lf 1597608)) (node (node (lf 13892968591) (lf 9002902895471056437256) (lf 13892968591) (lf 13892968591)) (lf 5704933397) (lf 2056439) (lf 11677319184)) (node (node (lf 270359) (lf 945837291111579668) (lf 270359) (lf 270359)) (lf 12839492374438441861204) (lf 3178801) (lf 11677417518)) (node (node (lf 128654337392778) (lf 1062964968028782628) (lf 128654337392778) (lf 128654337392778)) (lf 15638257831) (lf 3285391) (lf 909801897895477256))) (node (node (node (lf 4765048839) (lf 1099005860212703327) (lf 4765048839) (lf 4765048839)) (node (lf 1663051) (lf 8707908148962381332554) (lf 1663051) (lf 1663051)) (lf 16846315699) (lf 14362894422)) (node (node (lf 12013723795) (lf 666609713886167052) (lf 12013723795) (lf 12013723795)) (lf 1098997070630109332) (lf 3219847) (lf 475160)) (node (node (lf 1318945) (lf 7453376399873705295892) (lf 1318945) (lf 1318945)) (lf 1585320401457348640) (lf 3178821) (lf 983098)) (node (node (lf 1369155862660497424) (lf 972878685990748202) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 131957033566376) (lf 3391869) (lf 1098955282677751820))) (node (node (node (lf 11275411590) (lf 8117233999950018412552) (lf 11275411590) (lf 11275411590)) (lf 1695823) (lf 16577880247) (lf 107214598537270)) (node (node (lf 1677910023) (lf 891789696731316236) (lf 1677910023) (lf 1677910023)) (lf 123159866687700) (lf 3178773) (lf 12214255644)) (node (node (lf 160535408844834) (lf 8560280123490093989908) (lf 160535408844834) (lf 160535408844834)) (lf 1876163) (lf 3342667) (lf 131956428636256)) (node (node (lf 1499191) (lf 990907372917112880) (lf 1499191) (lf 1499191)) (lf 68727060930667) (lf 13087211536) (lf 115455096930340)))) (node (node (node (node (lf 1597573) (lf 945864779774967878) (lf 1597573) (lf 1597573)) (node (lf 11585104751532957843482) (lf 972886383511781432) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16040911055) (lf 113262784528412)) (node (node (lf 1206980094371930116) (lf 118756382998536) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 120410953392339) (lf 68727329366109) (lf 119859854639194)) (node (node (lf 6107389979) (lf 81367081975828) (lf 6107389979) (lf 6107389979)) (lf 9224371956382669815962) (lf 3309861) (lf 123153624596508)) (node (node (lf 101166412513416) (lf 891813885987192868) (lf 101166412513416) (lf 101166412513416)) (lf 7852564517) (lf 3375457) (lf 8265105231896812109908))) (node (node (node (lf 1409392645) (lf 1098993765584724050) (lf 1409392645) (lf 1409392645)) (node (lf 5302181895) (lf 8117513257211776352326) (lf 5302181895) (lf 5302181895)) (lf 17248952553) (lf 11677319203)) (node (node (lf 10035172900632860393480) (lf 8117513223126915891208) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 121510599237843) (lf 1153058960071049438) (lf 14362001424)) (node (node (lf 778267) (lf 1062930883168043028) (lf 778267) (lf 778267)) (lf 14832853205) (lf 3326257) (lf 131953073193006)) (node (node (lf 91277957943850287122169870) (lf 129756868476964) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16577781927) (lf 3506545) (lf 1044909887320743944))) (node (node (node (lf 13355786375) (lf 630578717843881992) (lf 13355786375) (lf 13355786375)) (node (lf 1486246157188947978) (lf 8560280157574954451026) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 68727597867093) (lf 15033983072)) (node (node (lf 14161436819) (lf 972858892767887372) (lf 14161436819) (lf 14161436819)) (lf 12618104422856248672278) (lf 3318163) (lf 14630469656)) (node (node (lf 2214797329) (lf 9002902902068126203924) (lf 2214797329) (lf 2214797329)) (lf 15101305049) (lf 3342661) (lf 131955220676686)) (node (node (lf 11289920815357025861650) (lf 8707908131370195288106) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7181262891) (lf 3506557) (lf 891794096455729172))) (node (node (node (lf 5033271307) (lf 765686706262540296) (lf 5033271307) (lf 5033271307)) (lf 16040714443) (lf 1112522164304265398) (lf 119859854393402)) (node (node (lf 5838921751) (lf 1098955282677366796) (lf 5838921751) (lf 5838921751)) (lf 15034163412) (lf 3424537) (lf 14362001436)) (node (node (lf 1368103) (lf 828753594659684388) (lf 1368103) (lf 1368103)) (lf 1892547) (lf 3490127) (lf 16107143280)) (node (node (lf 135802102669479) (lf 127557845188656) (lf 135802102669479) (lf 135802102669479)) (lf 1639378441399517284) (lf 1335320) (lf 120952655151140)))) (node (node (node (node (lf 1597575) (lf 1062958370959122502) (lf 1597575) (lf 1597575)) (node (lf 1515681) (lf 972888582535069752) (lf 1515681) (lf 1515681)) (lf 1974385) (lf 119857706909724)) (node (node (lf 3154255887) (lf 1098953083654111240) (lf 3154255887) (lf 3154255887)) (lf 8043744303020015894674) (lf 1007735) (lf 123158389555296)) (node (node (lf 51129237020685) (lf 118757188206612) (lf 51129237020685) (lf 51129237020685)) (lf 53332555816989) (lf 3260711) (lf 13825802318)) (node (node (lf 1044936279962468488) (lf 990900775847247908) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 16443613413) (lf 3490145) (lf 1008922873085821012))) (node (node (node (lf 172037) (lf 127557845188703) (lf 172037) (lf 172037)) (node (lf 1035945575865442498) (lf 8707854103567829532742) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7718199347) (lf 12215148598)) (node (node (lf 1543675923) (lf 1062968268442927112) (lf 1543675923) (lf 1543675923)) (lf 121510330785941) (lf 8658034801) (lf 983056)) (node (node (lf 1319067) (lf 7305739396888977145876) (lf 1319067) (lf 1319067)) (lf 778331) (lf 3424567) (lf 116560447045686)) (node (node (lf 96218677297294) (lf 1098999263142838308) (lf 96218677297294) (lf 96218677297294)) (lf 66528037642343) (lf 3252619) (lf 76972189581324))) (node (node (node (lf 13355901063) (lf 8707493781512778776584) (lf 13355901063) (lf 13355901063)) (node (lf 8634058124478159274122) (lf 1044956074325377116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023543) (lf 1597564)) (node (node (lf 15944596496389) (lf 891789696731217932) (lf 15944596496389) (lf 15944596496389)) (lf 135804250415303) (lf 3293453) (lf 1015832)) (node (node (lf 303139) (lf 8117513229723985657876) (lf 303139) (lf 303139)) (lf 843877) (lf 3293511) (lf 14228062292)) (node (node (lf 1466517) (lf 118760543928368) (lf 1466517) (lf 1466517)) (lf 15906726059) (lf 3408255) (lf 122610043224084))) (node (node (node (lf 10403029131) (lf 945830694041714696) (lf 10403029131) (lf 10403029131)) (lf 1843407) (lf 13872528070710259515448) (lf 954876383787122766)) (node (node (lf 963870385950048390) (lf 972886380558991372) (lf 963870385950048390) (lf 963870385950048390)) (lf 104576584825608357357961242) (lf 3440925) (lf 983068)) (node (node (lf 127005338443943) (lf 118758664650788) (lf 127005338443943) (lf 127005338443943)) (lf 1925283) (lf 3277139) (lf 1080959575597203502)) (node (node (lf 1107986675685277846) (lf 1062970465587003440) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 131957302051044) (lf 119859854393368) (lf 134148203995172))))) (node (node (node (node (node (lf 90119) (lf 1098969576328912934) (lf 90119) (lf 90119)) (node (lf 171527639580696) (lf 9002902918560800620594) (lf 171527639580696) (lf 171527639580696)) (lf 7449731119) (lf 1335324)) (node (node (lf 13624369291) (lf 1098953083654012936) (lf 13624369291) (lf 13624369291)) (lf 1728595) (lf 8389615707) (lf 1008922877850550356)) (node (node (lf 10330428900450345598984) (lf 9002956940865608237068) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 138003407855819) (lf 3440927) (lf 1008919572671741980)) (node (node (lf 8486285992611741450374) (lf 115454224236580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7315726437) (lf 3359067) (lf 8855446061760190873654))) (node (node (node (lf 1597587) (lf 1044946171204460618) (lf 1597587) (lf 1597587)) (node (lf 1663171) (lf 1062968271664152632) (lf 1663171) (lf 1663171)) (lf 13577380161132323242088) (lf 13087244316)) (node (node (lf 13892706443) (lf 9002839845076273135624) (lf 13892706443) (lf 13892706443)) (lf 6241820755) (lf 2105595) (lf 123151744958480)) (node (node (lf 10478164980977407000588) (lf 9002776801278559600660) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 53332555767837) (lf 3326251) (lf 1376380)) (node (node (lf 95668988559498) (lf 1062960569982205988) (lf 95668988559498) (lf 95668988559498)) (lf 16040927463) (lf 3244397) (lf 666607518017028104))) (node (node (node (lf 81373256810629) (lf 1062970465587028060) (lf 81373256810629) (lf 81373256810629)) (node (lf 581641) (lf 972892981789605962) (lf 581641) (lf 581641)) (lf 16577880275) (lf 14227767331)) (node (node (lf 10134659219) (lf 9003056017858387312648) (lf 10134659219) (lf 10134659219)) (lf 134705007206549) (lf 2105569) (lf 1376280)) (node (node (lf 1826971) (lf 8560117993903508357140) (lf 1826971) (lf 1826971)) (lf 1827031) (lf 3522875) (lf 14227767354)) (node (node (lf 62125695688721) (lf 9003074048749571244070) (lf 62125695688721) (lf 62125695688721)) (lf 1080992019110461608) (lf 3187075) (lf 990868890211549196))) (node (node (node (lf 1677860873) (lf 7305577260705321746440) (lf 1677860873) (lf 1677860873)) (node (lf 1810573) (lf 9003074085033454960744) (lf 1810573) (lf 1810573)) (lf 7986798647) (lf 100066497347638)) (node (node (lf 116558232961156) (lf 1062926485121433612) (lf 116558232961156) (lf 116558232961156)) (lf 9076798002144061472918) (lf 3457297) (lf 1080987063388209176)) (node (node (lf 1400995) (lf 1044953870738718740) (lf 1400995) (lf 1400995)) (lf 1892581) (lf 3195211) (lf 123159932829786)) (node (node (lf 16443187349) (lf 945866977925742640) (lf 16443187349) (lf 16443187349)) (lf 15772246187) (lf 1597456) (lf 91265840758820)))) (node (node (node (node (lf 1138821) (lf 1044932977064927282) (lf 1138821) (lf 1138821)) (node (lf 1515689) (lf 9003001997752602951730) (lf 1515689) (lf 1515689)) (lf 16175194287) (lf 107214597963804)) (node (node (lf 1206973497100812292) (lf 891787497708060680) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 12470512451469814947858) (lf 16846250203) (lf 1008923977362178134)) (node (node (lf 3959660571) (lf 8707854071681992327180) (lf 3959660571) (lf 3959660571)) (lf 8191345281055680184474) (lf 3195173) (lf 1008923970718318620)) (node (node (lf 128105521160359) (lf 129749620228132) (lf 128105521160359) (lf 128105521160359)) (lf 893029) (lf 3277149) (lf 8265105228598277226574))) (node (node (node (lf 1409359877) (lf 990907373118521426) (lf 1409359877) (lf 1409359877)) (node (lf 1630279) (lf 9003074058645175894072) (lf 1630279) (lf 1630279)) (lf 16175194345) (lf 100066833752118)) (node (node (lf 927837190347636870) (lf 972888579313844232) (lf 927837190347636870) (lf 927837190347636870)) (lf 7852499029) (lf 2056431) (lf 12214255632)) (node (node (lf 778273) (lf 118757188304916) (lf 778273) (lf 778273)) (lf 12839366271999406669852) (lf 3211569) (lf 116559910174766)) (node (node (lf 1053937981793255562) (lf 1098993765584617508) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 16040911047) (lf 3441009) (lf 945830694914506760))) (node (node (node (lf 9597689991) (lf 1099008059235991647) (lf 9597689991) (lf 9597689991)) (node (lf 1486246157188972619) (lf 9003074068540780544074) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 16309182643) (lf 14631067738)) (node (node (lf 14161207443) (lf 6789068428839538032652) (lf 14161207443) (lf 14161207443)) (lf 1098999269653364884) (lf 3260675) (lf 13825064984)) (node (node (lf 2214830105) (lf 8117459186528457113620) (lf 2214830105) (lf 2214830105)) (lf 12987084341976450695200) (lf 3227973) (lf 1015866)) (node (node (lf 167133284016144) (lf 8707755008982864412714) (lf 167133284016144) (lf 167133284016144)) (lf 1925227) (lf 3416479) (lf 81370236092436))) (node (node (node (lf 11275411588) (lf 8559955857719852957704) (lf 11275411588) (lf 11275411588)) (lf 12322920488879339945998) (lf 16577781975) (lf 116559171977274)) (node (node (lf 3691192343) (lf 945832893065068556) (lf 3691192343) (lf 3691192343)) (lf 123159866687700) (lf 3227925) (lf 475164)) (node (node (lf 1315106069256880132) (lf 9003001981259928535060) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1876131) (lf 3359055) (lf 15033368672)) (node (node (lf 31339772796967) (lf 1044950569250865200) (lf 31339772796967) (lf 31339772796967)) (lf 68727060930661) (lf 13087244304) (lf 14496030756)))) (node (node (node (node (lf 1138823) (lf 118760544133190) (lf 1138823) (lf 1138823)) (node (lf 516155) (lf 8117459206319666413624) (lf 516155) (lf 516155)) (lf 16040911023) (lf 116559171977244)) (node (node (lf 9463480452) (lf 990866690986606600) (lf 9463480452) (lf 9463480452)) (lf 133605092925651) (lf 14020102025499227619420) (lf 119859854671962)) (node (node (lf 14698111123) (lf 828743699055018004) (lf 14698111123) (lf 14698111123)) (lf 1810525) (lf 3326245) (lf 11678318638)) (node (node (lf 127555698237606) (lf 118759604289572) (lf 127555698237606) (lf 127555698237606)) (lf 827429) (lf 3408225) (lf 8265123246295321624660))) (node (node (node (lf 2483134469) (lf 1099000918718709842) (lf 2483134469) (lf 2483134469)) (node (lf 56630687883271) (lf 1044953874094161990) (lf 56630687883271) (lf 56630687883271)) (lf 1153054011731837160) (lf 11678277678)) (node (node (lf 10035244966473436872716) (lf 9002956938666584981512) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 134704738771155) (lf 8658067577) (lf 14630469648)) (node (node (lf 188431) (lf 1098959680723877908) (lf 188431) (lf 188431)) (lf 15101305045) (lf 3162419) (lf 11677925422)) (node (node (lf 91277957943850287122137102) (lf 134154915053604) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 15503777959) (lf 3539313) (lf 1062924286098661384))) (node (node (node (lf 11208351879) (lf 6789032397843495747592) (lf 11208351879) (lf 11208351879)) (node (lf 14698537163) (lf 9003002015344788996178) (lf 14698537163) (lf 14698537163)) (lf 13724936101522781798484) (lf 16107044899)) (node (node (lf 1220629) (lf 9002677717688710758412) (lf 1220629) (lf 1220629)) (lf 12618104422856248573974) (lf 3293449) (lf 15033171992)) (node (node (lf 6509830169) (lf 7748542319452104507412) (lf 6509830169) (lf 6509830169)) (lf 17248821465) (lf 3162439) (lf 13825441870)) (node (node (lf 16308953267) (lf 1098976173398310960) (lf 16308953267) (lf 16308953267)) (lf 16040960235) (lf 3539325) (lf 909808494965243924))) (node (node (node (lf 2885902347) (lf 74770012209160) (lf 2885902347) (lf 2885902347)) (lf 16040714439) (lf 66528440393785) (lf 131952334995514)) (node (node (lf 12282159239) (lf 9002812825677532119052) (lf 12282159239) (lf 12282159239)) (lf 1794139) (lf 3490073) (lf 14630469660)) (node (node (lf 10847144907794593103878) (lf 118758396182564) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1892515) (lf 3162451) (lf 1015928)) (node (node (lf 135801968418983) (lf 129756868476976) (lf 135801968418983) (lf 135801968418983)) (lf 1639378441600868452) (lf 1597464) (lf 122610311200804)))) (node (node (node (node (lf 1204363) (lf 1098987168514957382) (lf 1204363) (lf 1204363)) (node (lf 2105529) (lf 972892980581646392) (lf 2105529) (lf 2105529)) (lf 62129856946225) (lf 119859854393372)) (node (node (lf 5301739535) (lf 9002812823478508863496) (lf 5301739535) (lf 5301739535)) (lf 8929188018558074372242) (lf 1007711) (lf 131954482577520)) (node (node (lf 10477894764999764770828) (lf 990873288056274964) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 68725718605909) (lf 3309863) (lf 14228455508)) (node (node (lf 127555698237576) (lf 1062958370958917668) (lf 127555698237576) (lf 127555698237576)) (lf 134156258181349) (lf 3514795) (lf 1008926171620704346))) (node (node (node (lf 303109) (lf 129756868477023) (lf 303109) (lf 303109)) (node (lf 963883583311200390) (lf 9003002008747719229510) (lf 963883583311200390) (lf 963883583311200390)) (lf 16577896691) (lf 13087719478)) (node (node (lf 1812111379) (lf 1098997065461956616) (lf 1812111379) (lf 1812111379)) (lf 134704470319253) (lf 8658034785) (lf 1015824)) (node (node (lf 1319063) (lf 7453313349478921994260) (lf 1319063) (lf 1319063)) (lf 778327) (lf 3522871) (lf 117659958689846)) (node (node (lf 130853629149350) (lf 1099008059235991588) (lf 130853629149350) (lf 130853629149350)) (lf 8121098345) (lf 3375481) (lf 891789698409218060))) (node (node (node (lf 13356032135) (lf 9002641686692668473352) (lf 13356032135) (lf 13356032135)) (node (lf 1810635) (lf 1098999269853921372) (lf 1810635) (lf 1810635)) (lf 8121147507) (lf 954870335063883822)) (node (node (lf 46731190542357) (lf 909804095509135372) (lf 46731190542357) (lf 46731190542357)) (lf 135804116164807) (lf 3326221) (lf 1008901980485435416)) (node (node (lf 319523) (lf 8560235087493820203028) (lf 319523) (lf 319523)) (lf 876645) (lf 3342663) (lf 14228095060)) (node (node (lf 2007219) (lf 990900775847247920) (lf 2007219) (lf 2007219)) (lf 16040943819) (lf 3506559) (lf 990873288258060308))) (node (node (node (lf 11476770955) (lf 118756382900232) (lf 11476770955) (lf 11476770955)) (lf 1974479) (lf 13872528070710259417144) (lf 1008919579315667022)) (node (node (lf 31337759285257) (lf 8560181039900245147660) (lf 31337759285257) (lf 31337759285257)) (lf 104576584825608357357895706) (lf 3473693) (lf 1015836)) (node (node (lf 100616656707719) (lf 97859890708516) (lf 100616656707719) (lf 100616656707719)) (lf 1990851) (lf 3342675) (lf 8265096203806836424750)) (node (node (lf 1107986675685179542) (lf 1098999263142838320) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1957999) (lf 123158389325848) (lf 945847187588923430))))))
set_option maxRecDepth 524288 in
private def p16979 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13ae2a584ea8277167c09d45018b3e14022a4c59f0ae913a62cf84e88a6b152429a45178a92145a26fc54909bd002e2c9800a89bb164c26e45ad8b6616c22b9c5b30ae5158e2d985628b0b170c2c245a38b9e17322c4c5cf0b1114262ed850889a7176c26945878bb6161a2c0c5db0b0115be2ed856e8a87176c2a1458f8b5a163a2a0c5ad0a8116362de858c8ad316f42b445318b7a14c226dc5bd09b514be2e4852e86cb171c1b244c98b8e13222bbc5c70aed12962ee84a48a17177c25245098bb212921b2c5a306c904ee284813a8a0f142c09d45058a0e04ea269c5050275002e269800a899f133c00544c98992002a109c2170425085610b821485fb0cf417e42d5867e0b5216bc33f05ad09c61a08270869f0cec1a7434d86760d3254ec15b15392abe0b38aae955b08a4556435182b20d42294c44f0a512a161c885a6869301545424081842e020213dc34904f5069e0b381a68353059c0d4430d868a0c3212ec22704b906260b28188830b05940c2418b82ca062a0d6c16703590a8e11482a2853b08a414e418382ca060a121c22504850ba61a382e885cf0d1c17342e5868e0b920ecc16903b106be0b381ae84830894120423d844a08f211fc225047d0a8611482a085c70d1c171435b86860d6a18ac34506290c461a28310861f0d141874313868a0c4a14dc22905352a8e0b38aa294f70d1c53d4ac982062b1e2cc84f58b8613d2562c18303120ec40e0453d8b8614f2561c40f086d2b0605480a50051256e15582b312b50a7e114829e957f043c0914abd897e0c9c5598abb82a62ae62d081230a07152c2814115822a122c14482fc86a70cec1a94ab7875a0f22204c40b08120e0a23dc47b156b16642e0c5c30b812ace19d8153064e0d3a52bc96f055a295a14fc44f053d20de11482cc8fcb1f941568836956324dc15689f2853f035414f4aaf844e0f9c1c145278a92149a556c0cb05410a6e1a2834705352aae1da83b10969074e0b181d2923f08a4065829e92372aac48d82a7123d2aae15882ad13552aa6114829e89af164c26b4aa7844a0eac1204aa5813a06da551c3e7011206b2550c1bf082f105c2098382953f058403981a4946f09241238a36953b131c1114a9b8072230e1c7822c8aa7164c2a944f38a9213ca45ac8b50556230a54cc37106e61242265c3b709952a36201821b038e02740da4351867613041a84a6b871a287e0188850939b0e441e9816100e6169c0d1859d8a4214322b2c079034514de2e385368a53035415141f1843207c228cc5db0a5113ee2cb84d58b9e13ea0c3c165030d132e0b28a6a85ff044417f41738b3e1672040c48b022a084a024c385132e057401f8173009228941cd8a290a2a13542a9850d099615941cc8a27132e00fc1c2836f06da0dac1b4822d0a32020415282ab151a287c50e82a107a20bdc12a8079035a2732547c1ab0a210126024824911412a3615982af0556250c5118a1f01960db41b582a505562a32024c08100912a161b683670481270e21183f082db05740b645a782ba2a120b8c3d107e101264cb803f02ba2a3c51483850092010c4a1817114fd01264cb803f02ba01245478a29070a0dbc1b680290a3205c62a984d50a2a05c228cca7f045a250c15580cb143d05be1e983f08093012401f89968093014c4e1804902dd0e862a781ab8b7a169a0b7c15f070a05ba024c04900aa285428684cb0a32014c4e1815f074205dc0d589cd036627620d5c055142a0e8402989c30a1a132c28c804902be05dc0d8836f06d206aa547c997007e05741ce8a27070a0db41b38245049228544508055048209cc50e83d102e22a3c4a1839b144a09141248a1511422a5e02a8a93808601aa547c51509aa154c28684cb0aca265c01f839b144a0e141b68367151e287411682b1048a09245118a1511420154120826d04a601d413388fa951f2a3c158825f14452a3e4cb803f070a08b2544c3d104a92a1e23980fb03f902065438a1d0102154c26a8515070a2a22543ca87070a2a4c2a984d50a2a2a3a543c033150d2a4e1c2836700e2008c00b8a9314520e741cd8a27144a265c1e88245142a090413682530aca132c54ac50d10a12a4e1c2822d054a29fc4a18a91803e003c0734a8f90a2265a543ca81114102061c2836b0046007c04088fb007208b41528a87142a0914512839b14520abc1558a23151b287c18082a0950f0d9c0118017150d2a2e2b285c70a992a2604088fb007202244e6816102df05bc4cb4a8784e60902542c03702e52a0e2b285c70a192a0600b800f00d529fe1c9803d056608b253ec39502e529ee23980fb05c929e60a9813b069e14142ed859489c702e42e685cf09c513c628985ad09e129de2b285c709b113de23f84f70b3e171253ac141027e070c25881fe8a770864077846503e611fc1fbc53b0bb616fa037c07f012d01b6037800d00d90fce1fb835f07e503261e883f4818f0324063814a8afb0d2420c827a8abb164c2ae45598b8e15922abc4cb0aad14862e3852089a313442be453989a214e2266c4cd0ab129ce13e82f494e30fd4291c5650b8e169228dc51b0b92148a537c4bd08f929b62e3851889cf166c2d984e694d7017c0c44a69854e287a454c245049222a2428c15d02dd00be0178851005a00c44654851805e218401b8850805f00bc01a803b10a5) (q (ReplayFast.packedGroup 6 0x2bf25f7c03b10a12fb601c822c81930e3c0644b2f863a2cba56ac32115a92f9e0c88be682ff131411140f781ee05fa592c47316492ab615c8b428b9f054c2e7456582c215922c9c15d0b250afe15f8aac97d70e5c1588b9097d301cc1e981a2962f11cc58b4be787362ada0b5c15d099214340b54be58652175a0f8c46503e12f8e03f807b03812f861ba836d07892f7e02e823e97bb064c03643af875e09025edc059029505fe0bf81fe97b30abc159896c964b2c9407d82b705cd2f5e2c6857a97ab0c9c4b2441188220e0a5e9c15b098e0d6a5e2c25307a209b45e283f097a31d6422a876e979f054c0914b23897e2c8a5e6c07f0b792ece5d9870a979712fc596455d8aba145214dc2b705352f2603f81ae85770aec14d42c786860d141638338978f0f740d6429d857a0a725e2c41d05092f0e1ee83fc97830e2c2d3429185f20a42585cb471616230a5dfcab508fd2ef61a1834705e52eee54588c28e1b0de415143e786860d143868799063a1e72044c08907ce09725dcc1fd03fe075c0c0838295a72b4c2154bb7836605da14ec347068a0a7214dc44305350a76065829c8a5308a42944bb580aa08fa5d9c70d0e130c6c3844bb187a22e561c78b94975f05940cb4bad819e0adc5544bab809a05da5d4c0b3074701d4047425380ea0f44129404b8746012a5d3c473164929c603a83d114e2094a5d2cacd04592e8e01f839704592e861528b6295cf2b9c4284291818a0a425cfc39702d90a4621e829096d32da42854b9d80822bd25cdc0cb01cd2e661bc845a87eb0f4c1fa4b9787562d825cac22d07420fc25c9c06b03292e4601f8b4c96eb0e645ba4b8f80ce1b225c6c19700d92e2e156822c971305b45c3ca8f07e12e065c0850c970b01040354b8380a62a4a5c0c55904a52dfe04781c703452df62218aa896f70de40d74b7985822d3a5bbc39907892dd621883c496cb06a45b281a696e7062c029819e96e301cc0474b6f8a2e07ca5b6c3e7011206ba1eac3d504a52dae21c828e96d30d04051813a96cf0edc02f818a96cb0dc400b818a96c700fc1cb8b4c96ab01d45aa4b6185b22d7e02a824296bb01d40494b5b854a2d3a5acc2d916af0d541774b558a2a13740494b538886116a5a8c0d5089e07625a7c35505e92d3642885151697154c1164b4982d6136c04749c3950a14440d5839107e10e1e1c389c2968f01cc0494a9f87a62a7a26dc4db0a2101a60038068968b00ec07184f110a12d0e16c891e96830b641d58242955b110c5564b3f842e12242844af782ce05940df444d889a2bda59ec48909312cee01d816a9673100c0e3842a8ae7056404f857306a52a9625d8aa48427043c2448212966f0cdc1ad4b3582b20d4a092c3290249278612389e0966713542cb834e9663055c29f45478a8e0d3a29fc353165614fc2d044ff8b5a13fa597c32306421e72596c15302220c7456fcadf069d2b161028ac48b8f043c0a985cf0912171a595c20501de11940bc4b298dae1db43a083bf0a752c9e593876b063a1bfa593c31b06521bda592c0fb05d1041e0ab81069647118c23e4ac581de2b12067c0d3019e052a562c4bf02ae2b12590c89b048e278a57ec06715f90f361ee81ae87970f2c1b383cc963f0a54172404b8096057a576c41915d92c760de814904012c6e033810687cb0f940d645018a02048a2b9c26f0ae6166a58cc32502ae2a9258bc0fb05cd2a961a78aa5092d2b2e25d8aca962b08a4113830e95db02b40e1457195da15c2587c20d044612a42558b0e8a0314042a24b138a06125a588c2170a86134c10980e903a207f2587c17b038605240ff4b0d876e017c1214acf815a2b3a585c4df0aa92c260d2804b0a4b002c2924b0788320a12582c061160705d4580c3bb03392bfe552834e95f7054c06f8afb1565133e2c2859883a703b407581d30a72133a57ec0ef020d2bee563810895f311ac25a4af7889212d257ac05500d52bce087812495e312ec1a74aef821e122410a45638ac6166a576c58505ad2b8e03380b895b302640998ae288532b642144aeb82b2019c562c353158e041a2ebc4c1158a0d42209c1bd0386104c0d645378a2e1552233c0a304e11016244810f042e0ca425d8153067616542cb854309aa168c10a82130246049424c84970b8601cc1e9843b01820fc42d285210a6e0d940d181d308ce101428445038a06175a574c391150a2b9e54783f495c3054c5704ae581be048a571c21503420702570c35115bf13ec0924add87360f2256dc401046209c256ccad306a52b5e118824a95ab0444243828905f92b4e0b985b489d713ac05c4ad1881e0702567c41903812b36268855095970d3c562c499154b168c2cb4a7d86a229e627380b88bbf134c2ca45dd809e01440a545b78276142a275c4eb0b6d0bfe24382fe8bb7027c05c45d9872626422e7c4bb0b9b0ca41a745c9881e06fa2e3c2150a8f151c2d045c3892e0e3424c45bd808a025a2d9c33b14f116c60b28ac48a77081429d4115867a04522cfc21b154915961ea856485ff0cf417f4593807629f22bac39510a1152e020809683e70e2c428416b82ba05aa0dac21b036906960b081a4834705840d14179843207ca0afc15f02f105de0af8176836f086c0db41b9843606e20eac16303a909be1a0826e8a0f152c28345478a96151a29fc54b0a7d) (ReplayFast.packedGroup 6 0x9ac5708c2b04a622ba0ddc6d900ce0e140dd885d10a214542a98bed117a0a9453941b986d20d9c20d8527025a000404281b8846703ec0ff41c988aa2d8a0dcc1b1070a00fc42885110a62072a094c3d11711021625584b1010a0eec1198425025201840c98191153a088c09f81ff03721064605897b08ca26540e386a5040a2e3a0dcc4ab044605045408412825308cc04283bb09560e141ff84b1007e214428685110ab214c45d5826d083209dc13a8c0b0252094c2598195153a088c2978175027e16541358519185617740dc81c88bbb2dfc45744b3883210941dd84b282531064605827504ee12ac25885dd153a088c297814d027e165c13584d5062e30ac44486a50d5204a442c80ff009122265bf88588bbb1094259c27d187106e6428851509ba136c04780a1037108ce04283bb09560da41ff82330326064454e8223028230b414281bd04ea302c29784bd0b35104e1b483670826106a119c08507360eec255838507fe00fc428850d0a2a144453685530a6208cc259841904ea302c25e84270b6a05cc107852f897a2a741118c37029a09ac35c8317069912ce1b4836708360a140d88a9d0392063c56b80b311562a0c444423390ba244c484823304ee091c4804233850a0d5411682af121d02161b483850a5e2a041198423010a00dc2d3850d0a2a14842ac84dd175609b420c827504a606bc4e8807317d2071c047408588462a041b48385010a09b420c8275035e2414475807907a22e040b6408597e623fc1b4838506ce12cc20d828503622a740ad818d11d2021402683a50bba05dc0358a6d00562a52119c52f15020da41c2888d122200dc428850d14da15645f988c504da106413a81af149a01d41ea8232918b2fcc520836906ce106c14281b1153a063454189c4911b0efc1cf89cd0e630a1420c8c0a8a77083c0cb452f841e067a296c4bd0a75143e00c806a8467275412289ce837700c401b885c800304b4293854b0e62022c1c286d90d76055403380010e6a02741078a9d0eda1dcc25f8ae080031aec04583ff036210640e587550a5a14d4297809f0a4229b42d5850f016a214427080010ade09c413782330aca05dc0b8888d03762222398c8c508461094255808b06d20d9c257826704c630d420d827d181630e4111813d06261cc40e38c1a8e631ccc3758bcb0e6130e6101820d12f611945c781c716fe26563648ac50e6523161b4836707fe30d420d827d118a0eec60584bd084e16d40b98c370d4a265435c4c37838e2cd439948c5833e080c106897b1816119425e83bf118a2dfc5c74c3588322eae1428b71841e2a72570c15906a6139c05a4a83874a2eaa26dc03716e2136c42845d7917a091c51c412b95060952093c127025604a2096c5d70a4d042620285ce820b04240968104939b079454e45d7986a2a744ba81b10e461ba435587210e361c9c19485cf021e12242ca8ae10bae150c4e68aee986b0824391897508320ffc38ec6e90d561c74393871b0d8e1c9438c81510682027c25c8217021e122460e4c338a7a07c2618c3290b9e13ec0944c2f85662d8a4bac9750e4502a612080a903792fde0c3805f17ed30b65408285083206ba615c2f505e60ad4174454b9502152a0c3c05f030d30a64d98423136913de23284f715f922a645488ba810b051404281bc915b22b412288c6916b019c45a4ad788322b5a60bcbd912e1149e2938c171845309e3a58775184b0ca4202834e9847195c3b98a9d0eda1aec3a587750df612fc2028b34984308243a587750df61d0c10b810f091212dc60ec46501de16da60bc527182b083c3914bbf897e26560ab835290f3265443c4b8f8d4a1ae40ab8bbe96ff071c5c74ad7875e005c05484128a37146c0bb49758d56071c38b452786d212ac2588c15153a088c0a6813f0282149c5bf8ad700c206440ff89751502104c605897b040a2f9635281c70d9125ee39581c70d5d25d64ba82850832302c0d4897b03661b243998ac50e552b5e1ff8c17084a2b5c5f286cd0dba1b1436b86db042e122419d85cf06522a942ca84770a112f9621284b1050a106413a827718320bd417982e9056a0a54135808b1836071c5f2873898371aa435c8b2d0d6d2f960e380670e661bac194888095af21e456b828496ff067c0cb805306ce12c4142841910eb0e7c0c581df03f9214e35286cd0dba1b145f286d68a4f1c9c03686c7183a306c1f6839b06d2307c4438495050a2204136841904ea099c0d4887b10a621d403a8253007215b429384df16fd307e03386aa983b306c21188830e361ba439086ab021e0ca40598ae098371c6c37487210d562f962448be4983321fc123899a95af09dc4ca456184622b5c16b85810ac1305e0ca8885048e267c13b805f154d265612389948ac7158c1a94c1583ca083c1e5839e810b02142094c1395920d4a608c23105ad303e38c8725040a1b1a606c3550509302e35e8c09838e1cda603c739038e1afa602c01f012d2efe5df8352980705ec0ff4c0189ba0e8a04ac2c105e90246232847e80070254001809097ff01545534bfd91860e840644bfb884e11fc2e085ae8b37166c2d6842697f301541204bf788320eba5fac277075d2fce13b834897e31c8c5d6c3bf0e4916fe2df847c97130e445c4429b85362eb25c5c03d171504960a98124963312ec58c4afd82aa))) (q (q (ReplayFast.packedGroup 6 0x12945dc460785860bd22fac455064a2a920afc04d02bd17ce1958ae48b9b12dc2e6456180ce0efc23180f10ac1178e19f84630b6d177e0e3877e8b5f03541504563848e229a2a3c05905d114fe06b81ea810b01340424505848e28ea100c26717a507f61948730831b07f40c682008497158c1254503944e108c51242d5888a0b52233c153186110565318245147d102603e807b029502be006800f015d016602c824087c30f840d742d585aa0b3214bc3350619093610983290a8d075e18e81110b6504961948b330249028e10780a28267037c55e4131840a028a090c16702ca05a458e4109875e0ba2000c0010506000454e824d041e25d207acc330a09028e0ab873d156a0a5a000c4150002196435e876f02b21bf43a68777080a1cfa000c415049a000425583ff0962028c3b686b90e66194c32a86d70e4210340aa821b08121d4c1a0820f044604fc37c87490ee2043c25b848911121d04077846516d1028e20a84ab097e03d4111814d014617cc36286cd184a1b72051c0f50956088c0a684bf0676105412684b102121aec35686a9081a086c35986b10d7e028c087848906520d3c2d9859501de2c44357410981ea12ac111813f029a10540008121040a0424376863b0e7604c43a24109897e042425884a503fa04cc0eb84090bc618243208131880a1cf2090c415097e12ac111814d021204fc00084b1024204c4304860708121cf42cc85c1052e22243764131882a12fc2558223029a042409f833b049a000409881330e9e1ce43a28217021e027407785df0e7904ce25884a503fa075c32e84088263105425f84ab04460534084813f00020ca41a785990b2a17042a1813102660a5e25f88a882671cec31d8404826312c425281fd03a2084c32081d70811042632b8c270df503d608480f5041e048637484150e4e12fc0ab8329069e18a408240f5897e0cec20a824d00021b6435286c90bea17dc36286c7081a056404e8409041a1b3c07a8297024216542e786dc8243086c1ff84b10ade119c099822f09a603a4174410989560484111814d02121b6c3ae876f0dfa037c2d7410989560484111814d02121b5c3ac86f901be1d243b8810f091212dc5e8832b0a0504260908415097e04242f986d10d8a2acc36684050db9042608486f30dfe1bbc22a853e821312fc2558223029a1054084832701be2acc55e85990b2e04c408784f509aa040409380b30d610426323874702121d7a090c20f04061c943748721097e054c363871f064e2acc06f8afb10ba165c09880ef09aa048405982090d5d1b2e1eb83fc8a7f122458c44a582ca05a40fd447f867e2b54243858909490e9e1d383c4882b1054126841d16e225d220ac24d181612f4255841d12ea2f94258873502ae0d4c2ca8543082a25ec1068223027e07f436581d1180e084c326441582ae12f41a985990b8210744ba820508ca2b14030853f02ea083c580847e8823105420846cb8dd6071c354464d8e5a0d360e386b085330c9c06f834d158e0402137c9690846259a126c85316e21c72099c4af07fe04cc085811104de1b541268299062915ce11482250c9a2e9c31f42fb808a039a07cc2e505c603e412042d582d208a4227838281eb0cec25783ff0d9e1b2c35286d3043203d42328159013e0d4c2b985990b2a09342c2850909a60b5417d810b050e0c5436a48ab841a2c3c0bd8a7491532cc45628b05012122363298655070522260eb81fc8a93152456d487586660c3242ec15701be2b24559471d881e10641ff8853153a1c8c104871c90a7103c583475582860ba23a5c0a30ae303d42b84503892e140c091474382ea065a398caff167915c611884690ae1166e17982f5052a2e9a000c0010b360f0c2078367095612c41078223033e065c09f8053031607f40ef87308e7f1cf43bb85cf0df91cf625f83528e630fec1cf45af8eba1d34193810f15720d322cdc0010a771c9c14186e90c52107439085cf020b101438d40018002041436c4001820a00041f586c7041e2a74429452f81ea0b52240c76f040a1d0213bcabb069d041613b8a9d041e09dc54e810507fe25d420c86bb0ee61d540aa8341013e308220dc1d903d509de082841b095612c43b686bb0ee6055c03384bf158a083c1a987430446165409f854303fa1bec0e8877504261d2a082c00109560ffc13b852f0902056c2cd8a9d04060fac60f81050e4914be24082091539120613b841b960e25d213bc27716e21cc213bc00107320fac5b88276820b0efc25e84270a5e16bc232846309ea1704082848105661cf4175873e84ef106c1ff827702ea14ea20dc4ab07fe08340cb822302f6053420d87358d72071c399427784ee1abc3a081550835177609e83108ae315c4138459b84ca0d6a297c4bd17f514b60bd820b032d149e07884b283e303bc0f844b38462118c16b442589820d4a20dc3bf0375104e51b88a884ef0efc29640c7818e03f213ac465040a11fa0ddc4c10b360d4a0dcc2f5052a0bca096c2d305e502161d282388003149c09680010372021425584b10d761b6403381bb041e2a74111876d027e09d40c8877303fe2b143a142758376106425583670962083c0cb822300a604fc43a41bb810a1aec25584190e6a1b64033809d04da0e1425881bb007e1dcc428850d0ab209dc13a820f153a088c3b6813f097e) (ReplayFast.packedGroup 6 0x12642e184ed09de114c1e8857706ca13240d5828f08c203cc11b80bf02e1040e3138103021e19ea081c60302ae1a8425f8103062e0d3c2cc85c109ea075c11282290592035c41b831d174e19b41f2824904e90c761a582f28593055c25f831704ed040e301831b0d42055c0eb834b044a08a416482cf01ae2efc2cc84f5020608143a4866c8637089411480f101de0c720ebc31b0d42180c2288627147212fc0ab833b044a08a405186650436186c2e28615040a19b45d3869101e22efc2ca867503ae02742f7467584361a5c58a810b0bde0274269461b82e62efa30ac4bf044a08a423e8b230c17119418e431b814628e41a582270452182c186831b08a219d2305c4510696120c3058b150636256a305c4af090612b425d833b044a089c114810b02860514174827b154a0ca42f886230c16186c30a8157043603c42318a54954b120c228895a94ab101c5b44675844e08a44ad84830912121c186867494730b04320495b8b122a940ab85f0915f086c330c0a30cc1223620084030cbb19fc52a8660828f051c25a4291807e0e5c5d282908c8b2a2c1294293867e0cf41494641802a007431fc06b02510dd60188391170e2142094c22518320e5c31f841306da0dd41138129115e214428881ab078a2dd420e81710bad04a61128c190826089c1238a3117c210742188129147118fe019803f10fd057e1d2815e8c5b08a42fbc95b12d60ab4529431d8cda2e9c348431b86360c7431340a38bee18b42f88605041e2a7431080a30c4518b62fb860f115618120fac1f5031117de2f3815114aa0dfc1b6837b06ea191432e8341013e18b4455863f16e222342e785a10c8229342fb4641821e1902572c225045203bc078866b0c3f2e9c34745618d3e1a0435086030ac21a4218ec31d0d39028e10280a2863b0c7434b431b86360c8c19486928637188418d861e95c32b8419583290d0d2b8630c83250c4128f61238a3c94ab10641128227015a09ea51ac225045229541228a35055a253a52aca55055a25b2528ca510556297a56fc37f06da0dec1ba888c95b7089411383ff080209ec33e4ad5844a089c04e809f15a92b5e112822901de03c4334457d815a15f2334c669174e1a0a56ac67d0afa197a569c27f0b390c1e25a8307159526ce5b189b2959b0e741ee4acb888e0a82057c279015d25a616c82ce849713041df824a92430ca40a98aca875f10341d743d987ae0f6425a43e581de081408343dd882e0e0c1ee81c0843f0f9410f84b488f326cc23c89b683ab25a41598a6081070f7404141a988760752041cbc70352020c0e144f189e22cea472c8e5023a248239ec1590e792b2635580670d8d2b1e18085ae957b09cc2ce4abb86e62ae61b583c4956b09cc1204ab383662fa2558c2af17d92a561558b6294eb0d1c57c4a73889a076252cc39717d9293610c80ef0a0d290e104823290bb071c20184c115a624c23bfc77f10b9031e063814a838b059c0e24a418166023a51dcc010a2920ee1398bfe8e97101c3a547f790761fda49cc517173d20ee5b18343054a0bd441d451b8a3624ec15589388a370acc1568a0a8347146c0d14437898a10da51bc187015a16722c4c32902a62a9208ac31f0229160e2c485829443054c56f4a1b83be2a1a08cc3ab0479045e08c811693f306441e5425b88d60e0c12d83128f170ab441945f386562c4c2f942978736116a08bc1170051096612c829689ef081427b448d866e1e2a1fbc27507ee07c2235c48d091e0e0a1d4c3a908d60e0a4facaad06e62d824f0c2af1071277616c881293ab006407344cf86820cf4267432d867a0cec19649d1867a0cfc21c828a91630cf419f82ab087222c4461432d892a0cb2458cacd0515222e1a0833d11070f44127485b97821f32267c07504a10b5e08e811317ae0cba0d2c11d065d044e19e833f01860a3207ac2510ab2162a03bc52100ee069408984c8817f109426782d6817b02fc05e80c101e9167602f83b70481159644188b110b6222c1ca80370aca167442849cf88de0b9a052c0a5037d1406087850115dd111e22584470969273623584b508960ba24d5c2ab1355029605281ac938b110421f84b4932b063c55b497b874629dc129496782aa2c6a498c4c1166924be44a824913e924b648283ca92230eb40ca45058a0a22fa2b1c5631435243e57b80291582014c0e141c582ca0712368c4bd0da124261ce8b9907f924160ca83ad078924061b983c485970dcc02c42a385a20b2c22c82a2915322a44ff82b3126123fe1b3837107f923ae124889691d30e5c15680c3168923161e8838683e308140f8423388e608ca0c3c3b7030d074e07781d2917b00f45d843b187622fda1d7c055075d22de0a183108b1b16342a7474f94b20ab44b846538e9e194c55848a985620abc49b48a793f609144ef488f87620612444c2af04590f561248247148501e603c83d490d30abc5b1485d92960aac4a0485385722e6a2ecc3970bb11dfe15982ad14411d7e3af8869055621ca3afc2b3055a22da3acc9f9056624ba3a7c2b315611d265d382f28e8f2d8c4c6473f8e7e2264122888e8e7f09244f04731912a091c4ee45af889e16ba38fc07316911c7616c82ee8da30efc21546bb8556257232bc111063a2f3a32ac9f5048a2772329c2ab125910a626084288c8f037c5ea44a58416)) (q (ReplayFast.packedGroup 6 0x96614a825880b7016c02b814a803710e400d4415882a0a9c1578962882b1aec4b7441189121622204c45b080210fc220842f086a0aea200c90108b50a761c8816c80bb0a7402e41d7853a075a1ecc29d07b10c1e14e830687cf0a74565421f853a087a063c29d018d0f7614e8a72878f0a744e643a9853a10221c1c29d088d0d1e14e89c486870a7422640cf853a033a163c29d15550aee14e84b48297052c14ecbbd06861fdc15d8843053a0d1a15dc3430fee0aec16387dc85770d0c3fb82bb105a0ab41a3cb630fe50a7615582b3105a0a743ee43458e1a09721a1c343068e0bcc3f98397068a0a945c84381871200f4116437f801a27521a2c34506fe0f9a1a2c343068a04ec1c08319063e1c521c0c345068604ec38983250e210dfe1a1834506fe1c24385437f86860d1419483230f2d02d60aa80b486fb12ec575428f83ca286a061c3f907f60a2200dc0c3055a0a3a009c62b00360594009820f17250dee26c8b46816f056405b405d80ba2f6a1b7c0ab00510db60ac8a7c869f02cc0188a3b15090cde43f8033136a2ec44d140b5813e03c4033822701690c7619882eb06b604fc58f431b82aa019c27586d082530eb40944015802a0f72188c0151599096e00a825a85ff005423542fd802a0ea208bc015022d0b5600a890e85930054252429b802a104214cc015082d0a4600a8aa0805300540144289802a0e0a13bc49507e5059e0a9816682c70dac0b14271854e0a4211bc0370ae907f61c98ab083a70e2c5f74021802a06c40108ac0838b054c13b4167897607f20b1c37305a904860a782988213058c0e940f9806e1c7a079c443053502b60a785cc8133081457e402380722d1a010c63700460084142816502ce1722012c565118d008e05684190389008631b8af7096204840b38165037a05040a28099095e12ac2e48aed0702009400d836f00420df4009823701e60974199831106b62aa416c83a70002008a079c63715ee059457681670b9206f404c81410962048411b80f9095e051400d81490702009418982a102120ffc07940f98c6e2bdc0b28aed02ce17240de8099028212c4090823707fe0d5407c40f38c9609c430686110c3a185c079862484e309c433986670cde19dc33c821908d212e423f42718c9e196c31e864901e711a407941098962042207cc381004a0ddc19982a101f218f432185710c9508de2558b3707fe006c1b7816500260bac1d3806b033218cc31885710c5d08c64ac82ab12ad08a60a78213065215140b98af0844f08c42b7858104e212846084091897e0242112c2d91619080e54085bc83af10b421989c482770c8419583270f3d04ce07d847318562c5a094c191078d0496218873e82170d54135402784f60a12011c06b0e7d00762018175036d005609980150d3a0494112822905120a0c5d386030d3e19b408185ee802b0054085832b004e184a00ac10b024a115409d837f06da008c22d801d002a08941418be100d610541aa812882670d2c09d4115877e2172085c027004619c2051c54d14fd009e0118027002a039c05180230c320dfc1b6845b024a08a42f8810b0c1e08143bf820f0c09042e051837f06da008c22d86190c5a08941148ba705e103ce11b85830229028e0118125021e028c34680f30d3a04cc30140f3824a028c0eb810b097a03ca0ebc2270452120c24588750d2d042e051810b04fa1a02085c0a301e6028c2f78341024a028c08582170802043c0a8809f0b6e0c6c30140a3842e04940118225044e08a424484b701460c5c570832306560a0c34281d70bd21a2458a830d04fa050c0a284ad0cfa2b5456d82e90682142c2a486828147080c01185fb0406075c09284b70912043c10b8023029e2b5c051865f059219f417e809d0bd10bf62d9827d0d0d0b261a08a548407049425b848906fe0db4011845b004e0dec00a822908aa125c2c485d10b820b2407387e515be0ccc2638491153a080c23e865308ba000425a42c9804e005411480e714ad0a26011801d002a0bc431f4103897a040a0ebc1250046089411481d6846f0a2429741d788c61194334413b80460bd432041258c82049401182f4824b0a0c011868b17c21a8409286950c460cac1998027002a039c51a41258d420dfc1b6802308b62f84345801d04520c7c3008125146a2a4c45a85ec824b007400a83550c7d048e0ab8c128217089411484630c1502fe0ac8a78812f121c2c44023817e008c04b8620816b138405a4103877e13da079c2830d3d025e05f80970d3a17bc141827d0c820bac2b04097817e008c2ff869b0bd6025c079888d0d3209fc33f84070cc103ce25b814f15ca22bc1128227045203cc3498335162a0c340858143095a120c17485e30d1d03ce25b814f15ca22bc1128229067a121c088813b183a142c33584630c3d025e04f809d0cb9008e0118015012e0db41bd80f305060ff2079c227066e09aa05fc0bf020618240eb80f30ca20ca425d8153069e165c26a8229066a0b3c58a80d70216048a079c111065212ec05185e702a60d3c2d0833b0c72086c04e85b3149a03c42b940bf8206182419484bb02a60d3c2cb84d50b2a161c0eb82a501e617f4243811105fe0bf432b86010976054c092803500ea02fa079c229066a17e4167810f01ae048a05fc5e1065212ec0a9834f0b2e168c06180e312b6) (ReplayFast.packedGroup 6 0x167c37686f502ea290a20cc6c50d52000437e83ff0da216d4274806702aa0c6c2ed809d0dd610643784455897e12ec3bb4401807e11ba0d1c07303450ee624086d6876b2d8c4cb41a3874a068a1adc39b08010c765b18990843b29a451141b9854a066614182f483130eac55a4185854e2e8a068c331052a0c741ad84ad0bb900960128083886213ba012c025041e01b202dc2d9077100960f28269041e0614012842d0866020c29481e304ca098413f859d0412087424881b9076a034402d4185850600961078083041223fc1308189030a005c0d88bc70049020e29481e3010610cc216828305ea0bcc1328455090e1802041c199010600043194083810625d431945f3862a0acc23545298c6e14a420e85f3020918e636286f90dda1bf40338ac48be717cc0cc4637850614a610785288c672b245f8889888271674209402595922fc401245cd913a092450143df8eb60efc3ae401f803e2f1a1a2c75906aa22a20d9c4a106aa17da0d1c1b3009a068a193c8c9048e2912192c29f03d505961a28327064a1bfa014c16500be00a21a2c77106561be2174c76d077e1dba164c2c905d1034e2758563092a1732043c0d3010d0c2625684a707bd021e0438309068918ae593862a8bf7053c2fd463189760d4a202c405015918be35e8c090ee518b615782a713e5185e39c86eb0e5a059c3994499873a14e202dc05b01050b8e16482e3093112c619d833f06821e3a163c2c703150ed60c2888f15320ed220ac9ed055627fa17fc2ff06710a660098298872b0c5c20a436f872a287a17ec34b06dd07de25882fc82d305a40fb44098736102218ccbb30632185a315c7710ece0c8c37c462980be0652313c76f02ce1d32312c7390d7e071c3ba461391020abc44345f982ae17e2265c17b04650b262548612837f06fc1644057899615f402b450f85721d22008c0110a1d112e5b188d885c7112c171462396c6262a310c9e5048e2272054c0a916cd0c3e5258245146506e617981b9061d187e5b1891485970b2c0cc40a9959e02a20dec8eb13f502a60de859d06ce02a230ec8bf055622ca02dc05b03111866019803d10c114de130857c815702ac0c542cb8a6e061a148cb0d14f62d9a0decacf0b3a0a4416581bc8a6f082c5b34021804207020c1c53717d9015e0c38183111e015c13d436f891e12ec26087a2814f029c1b740cd819a0f72187c755061d185630a86188c370e0c48f45e78bce294230cc9ab1379179e15785e68c2f1c5418f8710804f09840134615855e0a9c4d74613895a12c424c43d58e9e0acc155895e862b0f5445642ff85fe0c52308c3a104ed0c1e0088c04859b0a0c16642ef85b60c1a11dc23b05dd183e5e48b6d04d5183644b824713bd182e479824910a90b360ca82cc8c131b5c36d86c517961b52302c86b056622fa245c48b11a911c61e785fe88db11c4236894a8c071a9435e86b902621aba300c3b9018517fe01c8b948bfb0f4c5ca45fb82a21a9a2fcc15902a61a8a2f9cad3082517c61a3829687672a741d9405b8032016a0ffc59d03fd0ece16683b30a531c8c39283bf159222ea1d9c3cb059b1074082c6290e421aac392873d0dd2041439341ff846608f45ef83b303fd046e16682d1066a14a202dc0170236016a0fdc1bf03f510a62018428863304ec19283188bc70de42f145ef877e26ca068ca990575033606680d08943105425043df873a0f641fe40fd87be03f22f6cc1717b20ac453141d996f607622f5cacf154615f2237c03908dd17a602a8bf48bcf0a9c52945e386d60ff22f0c6e90e421c9c0b3871a85330a640e145c3854a170a00ac01300290c4600983108a9300e4585416386f2058a148c0130521123e25e854884b3123c12c40c38026030a1dac3b5057505860a785f280ef058403b40bd843202f2060c0c112fd17463ac85c88b9b285c12388a281a303440a5449989320aea2e4cb63131117163ae86db01be1bf217ec4ad05f9045e08b830e8b870a7c2fb45b7873a116a29cc34708b511be01e88ca877311bc1dc431986321c4a0d4c539035116ce00b8aa68b0f23cc12288ec8b0721dc12389828b03263412289828aeb24cc122892a859f0b3c17a4573939e062a2b8c03d12290ea61d485bc8adf043c0e2456585060bca2b0caed050911ee25f847b1669121e1a384868a9312fc25b87a08a8b0e4c1cb838f137d14be1a383830599142e42c824711f913be47f8b7689db03fc47443e992a6091c43842fd87d20bf2275c8a5048e286225acb51059d1246179849105e912be5438b0c89570e0c55442d5802e0b52252c26517a510561588414894310541598a5685ab003416a449994ea11bc144449185b60b3a245c2b31215031e1ac835505d6031a243c383059d11fe481824710bd11f64b082ab12e511c615882b3145511b6157894488d711ac437824712a111ae124824510cd0f8e4a7824710d906fe238846d051103f61f182ba8107020c0df40cf959e0a12063c14b05e2031c07e80cf059d11a642b824711f11156179896905e907d61da81f483ef0d0c0fb83d905110b5600c82d4879b2a041e6425d85fe0972226c2ff0619111e11982f287470e441ca8972861700dc1d1412b87a204aa12ec3e304b9051e185814688831d943ab87390e961d12189c2ff062510fe46d8999023a245a20bc02d1481)))) (q (q (q (ReplayFast.packedGroup 6 0x90615b835a844f2c7c14a88b682770c64597813b0f320ca43cb41f58652054c2e784fb15e506de15881b683df05242a3415582aa2b8a052c0a5053103ce16c80f283b3095c13d41cd856a16ba0dbc2af000505be04684c880470e5c01c88510a2a154c54d851103561374286852109b6008c0a8816f17d22a7c01183f5065612e455f84ff167106ce2218aac835f000421b419d85660ac452f4169880606da095c38f02e1034617580d0824f054c2fd411785de12aa088c905033d04061e5891116ed03a608082528127083c0ce4083971a0672016cb5103d5000e4b58923005a256400188730066020c4b98249048e25c44aa83ab0126235c133896f07a20e3c4288b630a1a14442ac81ab0192128418f82d9049e09b411e4093810625cc0018116805b000c439824912e2091c4aa83ab04e608f412f82d9024d000e00188d701262e744aa40039246020c4b9838f005a25bc0888959005a248c001897116c60914250895505b209cc5da402d86aa03a40418973124600fc0018971005a0404129826d0509049e2508b62823f09cc5fc4083924600fc1cb893710a2145426e850d0ab200b413488d716c60994130896f12b201d404c830b01060c84059897104a221cc122826d12aa0a14016827d11fe2fe208bc873069e24da088c075150a04ac1e8809906462ba2080cb6f0ad903a612f8958805b03a443989370222235c059802d020225cc20e892307462a1428a851109ba14c40e681b106ea136c04783cf124e01c40d74111924603a44398101074600c44288511035625cc20e817104c62562080c0e910e610c4124897081d303a402a810081d303a4080c09312a903a64b5892316c62b4c15283af00060bd417882810482016c0d94093800609144b8400380da06440c98923126e24944a58b9f0a1a29b40088a810126255402683a51506057c5db81b103da07bc49381d90005024e4918b9f0a2a154c26e850d0ab20e5c01f805510762ffc5c2895904da235c03a825317da09440498973064209944b740c784be15f205ac8e51371027e178833105e501fe2d9825c80fb2a1c0b4823280f7078c2de807d00f6077402282630586004c15c8017022e01fc10182c50116035c04081f5018e2a1c179827d06b20ea407480b50dba1b3c35286d50da6027c191822709f2049a05ac14f020213f408f81110ea21d8405a86b6820313d42c2810100ce1acc35e84b30d69031e04082fd018e0ecc30442fd85fa119c596876a87671db43b786b902061d020fac283059a0bcc5438ad10b6207d40c543b1947a23021caca910b790e2e5b38572870b177c3cd43638022039a1a9cb8500a62e3217dc01105f50ce615a8b4e8637066c1d94255950a14342ac83d100ea0954174c2f7067107d61e0819e82af2a740ab41c18756063e1cd83c4830f0f2c55b82cc8007000c4eb400787562ae4556400393262e7c5b1851509ba154c0018a1304d2098413288f7031e283c05981850562227c5058a0d043e24ea001c993030e27045cf8511035614542a984dd0a1a29b42908b63007e070450881f504c6097c47b8a0f1566061415889cb1416283449d800307e62ba41b182e9011e001c0bb81b116d90ba60c389c10166071c44f8a83172e281a001c32b000602cc44f821f8086214a0fac993173e14440d58b630382284450480c903ea099c507832b010107d64c9818713822e7c28881ab072e28240b8851509ba14342ac8a6d11ee063c1a78253038e227c1368a8317fe281a0e0c3bb030e264c5cf8b630a22092412282a50356227c5068a0700aa01b40cb82e91426231450482f104be0b645078a930729061e0c38a110382227c4c98053173e14541228553140e0edc549831a8383061c1248a10830f275c0c388f706fa227c0598993173e145426e818f048e281c02f8188831f23dc1a98992830f0e141238a0700be0e2c0c781f5030e28dc1d881c117c6087a1c5c247140e017c1d68243150e02a403f853f0b7a24ea1c2c89f06fb064403643538616282218dc93b0702146c1228a0d16c2281a174c19314220e2c1228a0700aa2a5c5c2893b11ee09845048099023a0994507420785820a5a0ffcab700da0b320c0c4010459022613e808882b7163411640f78c5a1052078c1ff174d026601b8b550b4d00ae2628ac2803f009454e83ff07f60e741cc836b06ce09941428099032e014c015818b159e2a4c00f841a80570e6404c819700a607b41cc8099073a0e141f5806b0056010c1688049010203c423c88510a26150410380f70bda191c174415781e2020207bc3df136503c631387768133067c1d940818d8a1ba4354808106361bea040c6fd02b61aa437c86ff0976055c19d80810dea118c1a985950dd2026410286ed11561bac3778b3f080e09fc37840998976055c1a980f10b31020635486ff02b61be404084730dda03bc102837c8103026426282bb0906056c37c86ff0976055c1a985950a861ba4107813102fe1bb409f80f7150e08cc2fa81d10686060437986ef0186020421b827f0dee2a9c2cd8b1e8637056c37e8639063622ac37540f189ea03c44b343ff80da0eca18dc09d0806071c18d415b8dfa0a0c0ad84c704461bec35486e902060834376409987fe000437e84190df6103420786a90de21bac362806702aa176c27284e109ea161428c80990a4e) (ReplayFast.packedGroup 6 0x4bc2048844825f027c1ac80b9006e09243d98245103203ce16c8bb504f203ca074c087008220e43ed82b10349031615681128173027c19980b9013e0d0419e827d091902e605c809f06820cf413e87048173027c01b8451093e0d0419e8135093609f43c981610dc5027e19d833d0ece00dc228849f068204d4097813909360cec14a8317066a027c3c6879d0f1209fc361879b092e17542e585d309d2150c2d6821503422b3c39783851672092405c409f852a0cd4132825f010e010401b809f0fae1f8c26783d10ab210242d287e1070e1f4a04fc09f052a099412f80410f160ab441082810fd9027e14a825f006e0d0419f833b050e027c387870704fe0bbc12080c4813f00dc14a833504be0c5c020803908a2128c24f849b0676027c190879d04fe1e6c5b184970ba616b43f582bd05fa0e24213409f852a099412f808700820aa41a0833b01be1b94115829504ca097c13f831701d2010401b816d052614341208559099e209c122881305b2027a074c041007200dc228849f068204bc09c849b0fd61fc43fd897b01d2090453887f9092e108c12484e2852b0a541a0833b04fe1d4a14ac037067e0cec142825704d61d8c184830d08860a542db40c5808200e40628827104209144ee42ef808200e4062882285bb09144254227848a2112068c0d10952089a07ac0f50fc50b5e19e833b104a1f5c16b882085531f5c3f182810f9d03d642380f510510a4e4118281107d08de1528408844f129c11341fd85ba0aea0adc2a9022503162678a7716b9028e21e80c50525010602087bb010f07a401b4041806e0d0419e8041054a00f404387cb04c21f043e282b70f86044c2bd84d10ad21544127835f0459021e01e8041054a00dc461854d0aee044c3e182b70f89010601b80a3008209143df4041808209243d240418f8a01043e3833f06760ac41c0854d0aee044c3e182d9176a09f43ca4041808200dc15687c30f8a021c051c4090f91021e1aa82450e3a1efa020c03d04be1f0413282bd0f9500de043804103fa08dc01b82af05562784423882f0fea29ac2868559048e222c40c805d1049021e0fe80410066021c01b8393045a155428b836e810f08dc01b87f502b61fea020c1fd006e010415782ab05de27843d9821f105d010604381fd046e010442387f5007e0af418c4041810e08dc01b8301007a056c3db8237006e00f40ad832310960df4402804115ea2074042855701450c8e0208037007a056c11b824515ea2072180c30106560cb401f8322865b08dc01b815b048a1f8c3db8a9710390cae11b803710961fe401f815a86030c04191c237006e1fec3e787a9065a2a4c5c1858b00aa1f9c2ab80850fd10c0611b8037007e056c3f187b715260df402a8805103a2e7c2ae8084810f00dc0fe80870f8e0abc180803f0f790c66131882482b70e4c0ad4301806e0e4c04382370f961f1c0adc15b06590af65dd888a83fb021c11b803704ce097c3e587c1111615b42ac85170a9a29fc3dd8319010e00dc15587c30f8a1ef40438037043e0dbc3d24087806e021c1c681fd007222c411682fd0aa2163c19682bd1042097c41742bd83fa00dc043838d05fa0cfc19d83230656097c3eb82bd10460d541808794865700e41c6822d0aa2163c19685550a2e2a143fa4323806e021c0fe8039071a08b42aa85170b2615442c7832d0646097c3fa432380720e3411685550a2e164c17e87ea86430d0419d84b1052a1e32140c341050107f601b81fd13c207f4043834104be208c129856d0a2e2e7c3f8408586820cfc04241fd83fa00dc043808b046e2d6c1778039116220bc135805d1032087c12387b28603087c16c87ad048e204a0fec2af006d03d603a8341067a03d40d24087846e20fc01b8393046e0c0440e81fd10660b6402e882905fa0a941578b57108d017616c8273047e12c4043835900b907f611b803707260aac17e89d11052134412f855103fa211a180c039006e0e4c11b830110660aac5d289d0860308dc12387b7006e0e4c191884706aa0ad418082b306410c0619e833b05fa1e5c1808828864708dc01b833d067607f415785510b1e0cbc08e8321843e1f8a18ccba30f79069619e833b03490bf62678a8b17d908de18c82fd006e00e41c98261045a15342aa85590a2e133c11b87ea863309a417e8b630f790bf61348037055e09943e38261104a133c2b68517046e1fd2177c2af05661f7a01bc7fd006e213c17787b904c220ac13487cd099e15642a68249109a10c4123881f04ca212452c8185036e20d4003884085df00dc42782ef0ffa0bf4415826504d221243e684cf0ab2153452c8185036e20d44fa884085fb00dc130884e85df207c01b884f06820cfc13482610f9a20ac2678567048a13344268399086204a4042880681d3094c291812a806f1ff401b80e9048e207a074c2ef0f9a0d0417e8037049221341d5884104e6097c11e884905b22d8c1538834806f1ee417787cd068200dc42680e904be0bf641582818532094a074c2ef07d609ac41d8281103d00de17787cd006e0d0417e884904be03a441542fd85de1f3417e85150aa62a6c0db8245152e207a17ec85b05df0bbc131882a85df0d0419e83d1049e0a6649c856c85030d0419f8245109a0df4403804d074a08e449c855e84bb0d0c0f5425187222b9a052c17d0149)) (q (ReplayFast.packedGroup 6 0xeec066826b026601741a380fd012e11cc2b2409788ba0f3c228841d08ea0a0c17a860304b2034c1dc847b012e0202099c431019a09ac21a800100f60f0c4ca83c1002607ac1a1828901fa0a0c24840cd80f6167421a8001078626541e0835516f20ce41798133034a12b461581ef027e03340f541a586aa0bd4218825f054a16741798133000210d45bc807b0786064400982bb03ee1514017841d16ca06c40e58b4b0a6506764cf8199848e2212069c46909d6270c43c407b82f2034c03d819881a705e40cc8179078626540c884310776159416282b905860bac135819d04fe2af407880d3006d067616182eb05720a9406b826b0026107413f8abd01e20ee401b817f010204fc1948467059211c41d8418580f60e520bcc17903220a94569818396c630620bcc18302f206440c28001086a186c13f859d183210242f38b62830b2b4c398418383220f0c21883c10026107421a842f04fe16742eb8c19072200fc428851103560fc41e782e3051105e621a843104fe167412f8267050610bc1e18191083a0bb430d85390bae3064282816107a22a5452341618a16175c4e18c18825f0a0c5f38bdd088e2f740b0854b025e0eec228860301020ee401b85890822127423d874c825f066416282c1054a2f74097416197ba0e6c0ff415b8be2130c17a41399576081a09ac393111104be0408b63087d04665b18876806300c4128411389ce24c2083c197033e014c16340098012293205ec009017903d60048b1081e7002426940e98012141a072c0090a11034649a82b113f9031601f857081730bd404f405180a22a4a04bc7690ede025c3bb409f833a06dc4b240938d4a024c2cc86bf0b9e0202049c465040a03bc25f84f50a7a1704083817904ea01840ba83bb01261aaa044c34b0c05021645c82b110d501761cd83470511010635f80670db900de3a287710d7e1ddc36e845509ed002602e80d10112010401b839b07560f140728089002601041d58037073600241a0833d0676098c141827f089a1e42020c0410fd2010400480850082022440b8037013e2054051c443056e0a5a04fc041006e06142a68577018a028c3ea81e110150226020808901d2206a044c0b9011203d407980b900c200dc1a080d1022603a44228811106213b415387e1058a027c4138273157a066c394409f8172204427687e1006e09c404f4113817209243fc40f58172092441e80e581ca00da079c0b9011200dc06881e701d221143f080f301ca20c2079c7f9018a13442a8818481d3092405c40e5856e0b6417840b9808200dc05c87b10f561ea406887b3173e14542a98ba3030a0a9415887af0f4e110c5a140b9817201763f882990012098c411888b00b902e60208009006e03a407280b90fa90396072804101d21fa400481d30a2a154c07982b1010903ce1c080e481d32e7400440e58082002440d8b9d0f690226124883c810f12bc054408584ce2062020c041010e091441e405d84d220fa020c00904c6017404380410ab615a441f888b104501061dd8087048e02140204087806e021c15b84090012022413482dc81130394122838f104e222c2b685670a2e13340448bef0ff1021e0438009006e091412388310f5e01745f388330ffe02142ad85691116098c41040e584c60022068c2670011021e0048087054e0344133883881a3021c15382ad01a2028c2bf85790a2e133404440d180120344133803703c22032068c00904ce1f7a04fc1e1101d021e043854d0aaa155c2bb8517048e02141228113013d021e19e833f010e0a34145800506c208b2043c57f0af2145c2668247010a021c122809f808202261228085001200dc044809f17ce1f4405cc2c505f5027e3f08b8310050226123805d0f6e0a743d44087848e15fc28b808700ba1edc1c78bef0f51021e01e82450af213342bf8517010e2cec3fc4087810a0df402e88c310090176134800880831ec4400837d1079002605c825f010e00243ed809f001203a4020834104fa017404480d101e61c02044c09f04fa00240208341067e03cc381405d813e017400480b90082022407280f3823a20e2072c0e900822a6c2a8858f067a0cec19785491011017600480b904c220fa004c0e90172010419e833b01e60024072811d065e162c2c785770aa2056c54d82610172207402e883281cb027c1ab80b9010e00dc3ea8273025e1e9c12487e107360eac08c83c505d610bc2f84009808202e40438037048a00243f082610fc62a6c07a854c8013010401c8341067a0cfc19d811d065e162c2c8858f0aae13cc2a88bed06ba08e400480e4825f027c1ab80b9006e09cc02a8bf5176a0d241a382eb08b503ce3fa80870fbe0e5c5f780e903060102074c12f05620ab441c882f01e620640748226825f021c3ef87db054e1f6407987d5048a03a43f040f58aae091c04287a717ce1f42079c05d017103a611b8036817302e40438041006e0cf419d80e9104a1f5c411811d05620b5c197858f0aa20e0454d8827105210c412040e98172021c0208039006e0cf419f84cf0ad61564268858f0a9a03a407982bd05fa2e8c07a8361051604bc21882410fd904be02082fd0712021c42281a50fc103ce04f83590172021c01b82a5025e1f7c15387d9026a1f8412487a7048a03cc3ea4135881200da097c2a5017200dc15882ad105e) (ReplayFast.packedGroup 6 0x297c61789b0820b039c077cb63131d039e5b180e391b226143228a9a818b03141b240e1841e01fa066c12f079500de02a803681970ad41bf8b408193067c063c005073624b205ec2c306fd012602480bd114203244cb80cb025228940638a2713b2140c1228b9f142a144455e81ab02562872065c0bd114203241be8a25048a2b4c50a40c98192289c4cb89d900fe065c002803f173e143428a85590aa62a74142826d076a032c511821d026a0ac45148039057e0bdc12b88831439032e133825f11f6094c50e40c9819209945118197076a0a9415784091451032603f89d8818f09941da8a2305620abc01c81e9145102f64cb80cb144e031c0308b9f0a2206ac2868559076a098c13380bd048e28745118195142a0f44064859d063e09b412740cb84d2031e1248a25018e10c40308100818f289c4ec899711f609245128061069e091c50e80bd142a18a40c440c588be121422984b701ca16fa05ec8a1009209240c38a24816300fc30c407586e20da403a40978db21a94364885d0dad00d601a84f101c202340b54093806a036c0b7401980322aa2048c399033d01d61e48005078900c61e8803080b70e6c0c3403980b600e413289488073016c01c8267119d00e601c838f00b6024420e825f050624fc03a817117621694152855905d22a22048c917173e14342ac894300b63034136825f04a624fa02dc091012e251c124824510ca250c49e809300b609aa04bc917012e251202dc91716c62af402d409184d225144a48929122e00fc04b894701222a3c0f9409796c608dc096409188460242049c265122e25145b182a5054e11b44a0839d16a502460958263127d016e2f4805504be09cc08f8945047e016c1538940810b063c0028adc80ff1aac042872102b201fc20e8725097a25d400089310b2a150c04882090e4e1c6c2f08081042e122456c841f021e03d422e80e4812301fc35580850e4224c42cc85c10a7a16842ca8159083a1c9425e897503621c6410c8465181e1b1c0488a6f158a2cac0f880ef08420ef403180b102ee048c07280bd01d2147410881a8810b1b1c03f8725153a1aac10481030e3101fe3918283020901ee0eb80c280bb2e0c0cb4051832e2e0c0cf404f818e0a1201bc04f04f500be04986ae800b083c2628005050600bc0bc80d707760654111806100220144021814d01ce0a940ee83b5010207e401b83b9097618c419481c50b32043c27a86cd0e760f943a6402f812e0a94042800107860f0400284310026107421a827f0a5e017414483cf005e0b345fc807b018a098c03f40c584d62d8c557897d133625dc0d188e080f70a94062402f83260f0c1e08013010a000421a8005012e14bc14483cf054a10c420e807b04c600bc5ca80c080f7001404b8193054a10c420e807a812f021400083c307820014218809681832d8c4da4097886a004c20e8409012e15142fb838305120f3c0ea83f10b56145c5cf891d056626da04bc41d012e107406080c584be01fa060c545083a2d8c4da89b1136e18440c0409784ce098c04f807e810b00144c4800516c60a94204875880ff2d8c4d189b5117a247203dcb63066d0176002805c80371af435780930d71001600281e5010a10c41668097003609fc2ce819c8037025c03d8005003601fc15280cd123501fe03d807f010a025c30c8001000a0f0c1e08013083a2e541e7828908b2056a04bc07f000200145d0815a80ff021403d800500360f0c21883c1083a031403f8005046e2d8a03fc98b10ee263c48a8981071e0ac407f822d176217f42aa898512f213cc55780e3088a030203dc005010a01ec0f382cc800b025c20e8431010a032c09981470002151400289bf110a267c1578033045a15342bb82af08620f0413f807f047a269c16982d9135a10e417c828a800b10742188085019604cc0a38097050600042a2801b000a00cc0b0854f035604ac13b89a900fe26820b0c22d026a0a9430a871d13410016141841d086202140658133028e00042a2801b07860f040024097850610742188085019604cc0a380010a8a006c1e183c102c2091c002c8870c2609dc2d285a90aee154c1168a7f000a218404b82f310fa0b4c5b54161886202140658198828f21dc4c78991006609dc1d0813482670214065801b110204cc123899c82670214065801b110200cc4c58001086226ec1e0841d04fe01fc11e89a505b218545d8407f87860f04009843504fe08f403f81fc825b06dc5b140cb83722d8a04bc0130572032c04b82f481fb121c17a40978986025a00dc01b169e0b041528431007e15145a6401b86aa10c45a782c1056a0b0c15280fd018a263c48a8991130e230c2a68577025a006a07ec25f08622d3c160854505860a94042841d04ce00bc116855509be14d407e88e7134e2ea444240fd805e2ec443d88df0166073a069cb63130d03361e18b52812f045c25583e706260b6c0a34085878210c41e18193032204bc21a842f0aca0a0c13f8bff05ea0a941198011002610740bf854b027e0f741e381eb0512181c1e782590c562d8c4dd85ff11c5017604b859d086a000403d819108620f04009841d0bae30640c1809f010a01741e78374812f099c04b859d086a000403d83c3132a064421883c1002610740b083cf0512017412e40978b3a10d400083c3132a064421883c10026))) (q (q (ReplayFast.packedGroup 6 0x56421280270852217401b85950b42018c0328519151a167c1e98073001201dc02c837a80130024079804b0016147a02cc09d021e043409b403b86520d442cb85a309aa16542a185a10976085c59e8213021e2bcc24485c7011a125c21d8109018203cc04d806a802f005c01d4035806a06ba02bc035086d00b60168326806f044c05b4027817e24c200fc03509de009c01a88ff003e09e402c401f803e00d447f8027004a00dc0cb8225161a178c132805702520b3c188828f16cd015e012819f006f0fac2f04027806a051c040802507d6009c01b807f032e05ec31786250e6a0efc0b381530376100c396403784ca1cfc45381290105009e01a8025004e0a1402b8197006d015e29b803511fe015a013c03511fe009403f8001032e0a1401a85370156009a02bc02516e6015a061c59d032900ae01a802a8183086c04e80e88027004c0fd40a78026029a057c0130535029615a801881472dc4036405784c2015a04cc3ed018902461c7856d0b562f12044c10b0509017602e806c80f30bd41528b630b0100d600f808908620094036819704ca04a403c817d006901e6219842d050603f4061403584ca09841348129079a01e401a40838aea2fac2c040798862020c141808102ca01e45b1824511ba047448c4079810205945b180b4806b10042188083061e02040488245121a25b44dc89d316c60e5c42880f901be036c28680350ab208d403c4091810610cc216899d129e2d8c61782a5093228fa044c025001e01fc0928083804a09fc2ce82cd04fe01b45ff80250b3a020a03ec02f03d5002e07580ed001501ee012810080d701cc2928be8802b005403d827f00d60a9404481c100f90226152806d00aa004454981eb02c6046c20d8233032201f6048814680d72e7402a801100fa01ec139826b04fe09e454985e900d6090c044809903d617dc22782df05c20a8418283030296088415d4099862e015403d827f152608bc0e08099051e2d9c5c64099809201b403088ab0c06051c1dc808102b2092c36d85c504de0482044c14701120704048c0c11366108c2e4408980aa01ec035824304e62a4c00981eb01120dac227844905ca050c17f4089828e01540088a930b92030421189b313f208cc20d407b80aa01ea03ec05504fa01ee553859d171901ae1db83ab171900fe0a387350c5e02240e386c902621caa017c02f16e201aa017c06b000a00fc03d802f0c5d01ee04280a300d600140e083ad00260e6c1d3807500f900be179807b097e0eec035800503820bd4592802f028e025c42e84f70e5501ee35c8085075a01ac002801307360e9c03a80a3038201ec03ec07d038501ee1dd806b000a070417a807b05e61b9c0488b2509ee1e1a03dc06b000a00fc1dd81c105ea12f40e382f30dbe2c9427b8778807f01ec03580050272021417a82a50246188c16283ad00ea187c5f5803f023a263c2a48978812301ac002848e80f701ec051806b000a0704009839b074e01d4142827b00fb052416482f280f70bd41528263089501ae066839b03ca061a02dc0c700b5017e16c814c806f01b439f401f804a005603d805f04fe0ffc03d8b75175e005400f805f094a178c36583fd17860f6c567803700d605040488b8d16be062c110807c80d70ffc00a807b00be007c36583fd07b600dc5e18acf0bc62dd45d78265094a088c254801115262e34035818b013205140a480af04b6063417381df0b860a8c1ef812c81332f0c56785e307d6024404381df05a2027c04c83df0e8d024614d802680f723fc13f805f07fe23fc262837708620d9c1b9817f027e00542058371094a0fac0408049037e02941dc8197020e014c241838b1242110202fc3ff04c22dd4132805f07d601ec0a38909054a17bc0ab405f894a005400f8baf00be0c4c09e817f0509017e0cb805315260b4409d811e802b024400a84c5022100561118141012212940ad837106f20f5c1fc807507b20054013831b00be090c16f829082b702441fe843104fe104c16640bd889e006205cc0bd152502660a38a9d0c4a020430b873502ce0d3200cc2d900322d02049c2a5017101365be832480772db41f08036805b26fc01d802d1526000c5f58a6500da244c2a28b9f0a2a154c0af8a4504be2e7c28a855309ba143401d89130a8a0574527815b17da02640498245009a299c0c889c682bf29845f68b8b054a2d6452d415b82b6244a01dcb85005b0584001803b00a6271c02a8a45072e05a45f7850d0a2a29b42a9815f03da08b400182ad005a296a0b4c055148a2f741228a6682c32d8c152837e82b70c2c527414d847a08fc1b98018828f305461141378b3e2c240da4121824204dc1b64135919a0acc47a413394060acc499412f83be12d2096c13b14b904ae139826a807f0a14576860e806700cc01f88768087010c1b14129804a01b45498053171a048e00284ee81e30f2c036807f0c65007604e885d12620eec2ca8519003a066a070c40309c213a428c85b502d22c0c21540cf90ee09244c6400f800a067a006c07f008603840cf8195000a0eb45bb800f01c22a74022800d05e6181c17a82b90a1e09ac13980f0801b0384007804300fe067c0ca83ad010a00140bd800d0c5e18940ee8a87048630640e48504801f0034021807f01c206540cf83ad0316001454e80cf001e01d40d6411f92ca) (ReplayFast.packedGroup 6 0xc011400f802e035c10780010012003c0ca808703422f3454e80450082020418b806f0a021b3403386b0801f00a400b80d7041e00240168731153a0084027800e805b0024014820f0e622a740184029800e005a011c20f0012067a00cc00900b5005e1078009000203240f5401596c60a945cd861c800b0274050808e8007002403d400183ba077c0ed8001153a099c0498b628003076c00180010a8a0024058885100e614540ca84dd0aa6174400480471746181404f85f703aa122c123825f01aa0d3c20b8a3100e200a2000c0010007002403d8009033e01ca000cb630002005c123854502da145412481b7054a00240238005002a00d40ca8019000600e4155802312ba02f41f1402380060aac12f8023069e00cc01b894c8047234c01b88d08033137426b8009016230bc15680190086105c05980ff00d1006623f8225120d00561cf8014802f0a9400480bf00460a7c16c83e9185e00b2002c2a5004e194c09a88a9068a04cc227801904aa2b1c4ed400196c60a942a2816d0a2a154c00480470112005c3af80d5089e00642d7804b007a00141ab8001022d012e053800103b1010e0048b630ac60924236877f145a00de22780a4806708c427682b31491008e23e84ed0566296a00ac00916c60a9401b85ed002a0f5200bc00916c60a943af80d5009a0b6418a8c2f08d5005606a844f039a013405380af05b20762004c07316e2002400380d71526080c00a800105aa00c200ac05500a6007c013803d00f2195447880170776008c4e440098012004e107807280132a74009800900e614b41a9803d01562a0400885eb035a03041bc841b012a0052009c00906a6004c228807700661cd4030808108221932019c009002602045c68a8103be069c04385870caa15d417a8095023a0a943114013802600c601280770e6a01840e386b10102171c07c81f4802700f4136801f0ba20bd4152809b020a0c7430f862b04be0312004c011001201cc0c88193153a01dc03181eb03a20eec01e8aed004a01ac0098735038e032c35882290101004e03985d105e6023420d400980e606440c983bb02ba00bc0518031007a2bb4012801300ee0ee4035803f0012006a009c0750736077c009403180e6064c024402b926205cc0484025804a00ac01886de804b009401587850f021b040258717153a0834081877a804b00c4012873280632dc438b402b8e72009635680810e6e0094364863501161cb2012c05100b2101402b4007800e01fc06b802116e2181c007c081003e01dc1358097154600f43158acf00c21cd432684b90add001e00381e300ba001c0f1819f0106001c00781e300b9003e007800713f626340128b630e7e0a9c0d989ee804b21a4501400f86aa007c05c800704ce003c0674007805e009405c8355003e00f4133825f004e09b400780e313220aac0038986804b00940618043006200ac06080b6806300bc06c80f7000f001c068402b8086098c013802f006600ac44e803113d500ae01780270086098c0158033931626444c282af00662ff2021c0c300da064403c8a93007a009c01785d90086087c15280d30c460c7421c849508ae16ec2dc8517035605b41fa801712f10096012839902520192061c0cd0186034206cc027063a125431140c383c6033413e80c30069034601786210056160a066cbdd1539032e03b87770ee21afc08a8738818f049c36b824d0d990316617898a8183007c022409b803e0cd404d408b821e12e419480c080df05440a786a4808b04ac01e4021872a02040c282a5008a0804037830700ee01142e4808b00020084326873503ea0182060c0c101b20712048c1c7080614ac2da859f012210aa060c3510b2e13540ac803b01ba2afa05fc039056628ba05bc00f0b0500fe54e803e81572b3c01e409b84d6025e12b803c81230eec3a1408d841608ca044c89d14fe218a041cbad00ed0016002808880f7001403d4079800a158201fc005007d01de002814680e70014078406b800a025a027c005009d0196002892c800f00140034063800a2aea030c0050c49017e0028b2880b300143704057800a1df2028c0050cc5012e0028782807b00141424035800a0f2a007c02b004e00d400785cd000a2a1418e85170c42001c07b835504be02444f5400f804e00bc5428517007a226408c873f0366224c153889706aa097c048800e807b009c0178a850a2e2d8c124873f036627bc15389fb06aa097c04889e8806b23d4017860a805700ac133802b1742009c5b182ab006a012c028825f007a279a028c25f1121012e1aa8254807b0924123835504aa276c06589e8806b23bc42a82470c16032c476402b96c6001422882af01ee06f4003860c804f00d4502802b1136009c4fb802f00da079c02840358056226c01389f7131e02e45b182af13f900ae0028061004e092459089f7140200bc0038a0513e20aac077402793ee009c2aa8517126a263c015802f0b262812015c98f126a00f40f98a00804f001449a8a7f140a00bc50082490702226c15280d1055a09144f889e316c20d5411d8c0c800b001429d400f84922242002c00f000a00aa007c00f006a009c00282cb0e7d003e0078027806a001402b827f0506001420585e900f2009a01bc2a507aa017c2f94035800a00d2013c65517f224ba005c0e102a90026201809d0436)) (q (ReplayFast.packedGroup 4 0x59c20885950b2e039451083ef09aa11742308477157e03d404c80dd09b20012000c0010006083c393400380ee00043b884c10dba1ddc3938131005600a43a24001802600041ff800300ee007c00b803d038e008c01680210109000e0008081001e049c03b83ff0972007c00b804900060064006803d038e11dc20f8493005a0024072817500be1654318400180ee02040078007000200bc039819f0a9602541df8034800301cc03b84b90016001c0f581d10102031c00781270002067c0ca83bb00c605d41fb80b10836017c39d863b017600ea000c2f5000e07ac0088a81083604bc1bc8063035a00fc00080a900720092005c07705e608cc23980fb001601b41be8033038e0002007c0770cb21d343b7808b0db5002e0398077006200ac01b809d00ee002c03b86a5003a1b5a000c03d04da007c0138007032e067c007801506a60acc0008abd01cd00fe0cb8072807306c401f40018002160201bc1b10e6900960278024806b000405a403389960092018cc03004900b65768024805322ac0124023800230a2010c17d0049006600087ee802f00044c4401580022452007c0011321003600089b6801305ec0124003936a0006039820f0046003c00c8017041e00040f5800d0006002400a40178006002444a400f8002001c03e4003801e) (ReplayFast.packedGroup 1 0x98a9d00e601dc000801b0052100c10d820d0d4a1ae435e85f90982179404086bf0d6202b41948489021e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16979 : (runProg 6 (evenMask 217) (s16979,get4 s16979 0) p16979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h34 h36 h44 h72 h76 h82 h88 h90 h94 h96 h98 h100 h102 h104 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u90 Z1527 90) 94) 96)
  have u86 := (R u96 (R u94 (R u90 Z1537 90) 94) 96)
  have u78 := (R u96 (R u94 (R u90 Z1538 90) 94) 96)
  have u126 := (R u96 (R u94 (R u90 Z1539 90) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s16979 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6275 u44 44),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1393 u95 95),(R Z7564 u88 88),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u63 Z2814 63),(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u65 Z227 65),(R Z6760 u82 82),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u104 Z2064 104),(R Z3097 u44 44),(R Z4648 u126 126)⟩,⟨⟨(R Z587 u44 44),Z7007,(R Z587 u44 44),(R Z587 u44 44)⟩,Z2326,Z3456,(R Z5165 u78 78)⟩,⟨⟨Z952,(R (R Z7203 u82 82) u88 88),Z952,Z952⟩,(R u113 Z2538 113),Z3716,(R Z5505 u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6607,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 (R u94 Z1648 94) 96),Z7677,(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,Z2866,(R Z4176 u78 78)⟩,⟨⟨(R u15 Z314 15),(R Z6824 u44 44),(R u15 Z314 15),(R u15 Z314 15)⟩,Z2134,(R u63 Z3241 63),(R (R Z4732 u124 124) u126 126)⟩,⟨⟨Z693,(R Z7050 u82 82),Z693,Z693⟩,Z2355,Z3517,(R (R (R Z5204 u20 20) u22 22) u86 86)⟩,⟨⟨Z1023,(R Z7264 u82 82),Z1023,Z1023⟩,(R u49 Z2597 49),Z3764,(R Z5870 u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6687 u44 44),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1814 u100 100),Z7794,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u113 Z2943 113),(R (R (R Z4268 u22 22) u86 86) u93 93)⟩,⟨⟨(R u1 Z414 1),Z6879,(R u1 Z414 1),(R u1 Z414 1)⟩,Z2174,(R u63 Z3272 63),(R (R Z4812 u72 72) u126 126)⟩,⟨⟨(R u79 Z744 79),Z7112,(R u79 Z744 79),(R u79 Z744 79)⟩,(R u63 (R u15 Z2421 15) 63),Z3585,(R (R Z5348 u22 22) u86 86)⟩,⟨⟨(R (R Z1179 u88 88) u95 95),Z7331,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,Z2680,Z3860,Z6071⟩⟩,⟨⟨⟨Z141,(R Z6731 u82 82),Z141,Z141⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z7848 u44 44),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u63 Z3023 63),Z4356⟩,⟨⟨(R Z480 u26 26),(R (R Z6912 u44 44) u82 82),(R Z480 u26 26),(R Z480 u26 26)⟩,Z2230,Z3392,(R Z4963 u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7161,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u49 Z2511 49),Z3652,(R (R Z5403 u22 22) u86 86)⟩,⟨⟨(R u90 Z1324 90),(R Z7536 u88 88),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u113 Z2739 113),(R Z3898 u76 76),Z6159⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6335,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z7611,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,(R u127 Z2834 127),(R (R (R Z4128 u22 22) u78 78) u86 86)⟩,⟨⟨(R u65 Z239 65),Z6777,(R u65 Z239 65),(R u65 Z239 65)⟩,Z2084,(R u63 Z3128 63),Z4664⟩,⟨⟨(R Z591 u44 44),(R Z7029 u44 44),(R Z591 u44 44),(R Z591 u44 44)⟩,Z2339,Z3465,(R Z5173 u78 78)⟩,⟨⟨Z967,(R (R (R Z7210 u44 44) u82 82) u88 88),Z967,Z967⟩,(R u49 (R u34 Z2544 34) 49),Z3735,(R Z5689 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6623,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7681 u44 44),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2883 u40 40),(R (R (R Z4189 u20 20) u22 22) u86 86)⟩,⟨⟨(R u79 Z343 79),(R Z6851 u44 44),(R u79 Z343 79),(R u79 Z343 79)⟩,Z2143,(R u127 Z3249 127),(R (R (R (R Z4752 u22 22) u72 72) u78 78) u86 86)⟩,⟨⟨(R Z697 u30 30),(R Z7083 u88 88),(R Z697 u30 30),(R Z697 u30 30)⟩,Z2364,Z3536,(R Z5285 u20 20)⟩,⟨⟨(R (R Z1071 u86 86) u93 93),(R Z7271 u82 82),(R (R Z1071 u86 86) u93 93),(R (R Z1071 u86 86) u93 93)⟩,(R u113 Z2622 113),Z3816,(R Z5963 u82 82)⟩⟩,⟨⟨⟨Z88,Z6699,Z88,Z88⟩,⟨(R u36 (R u34 Z1834 34) 36),Z7807,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,(R u113 Z2953 113),(R (R Z4286 u22 22) u86 86)⟩,⟨⟨(R u65 Z437 65),Z6883,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z2183 u98 98),Z3317,(R (R (R Z4937 u22 22) u76 76) u86 86)⟩,⟨⟨(R u79 Z751 79),Z7116,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u127 (R u79 Z2447 79) 127),Z3613,(R (R (R Z5359 u22 22) u86 86) u93 93)⟩,⟨⟨(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R Z7406 u44 44) u88 88),(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R (R Z1203 u20 20) u22 22) u32 32)⟩,(R (R Z2697 u100 100) u124 124),Z3868,Z6091⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6742,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u104 (R u102 Z1966 102) 104),(R u63 Z3037 63),Z4444⟩,⟨⟨Z512,Z6929,Z512,Z512⟩,Z2241,Z3397,(R (R (R (R Z5057 u20 20) u22 22) u78 78) u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7165 u44 44),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u113 Z2526 113),Z3665,(R (R (R Z5410 u22 22) u86 86) u124 124)⟩,⟨⟨(R u94 (R u90 Z1333 90) 94),(R Z7543 u88 88),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,Z2750,(R Z4024 u72 72),(R Z6199 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6483,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1466,Z7631,Z1466,Z1466⟩,(R u127 Z2846 127),(R (R Z4142 u78 78) u93 93)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z6798 u88 88),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,(R Z2108 u33 33),(R (R Z3175 u93 93) u126 126),(R Z4692 u126 126)⟩,⟨⟨(R u15 Z622 15),Z7034,(R u15 Z622 15),(R u15 Z622 15)⟩,Z2344,Z3491,(R Z5183 u78 78)⟩,⟨⟨Z1006,(R (R Z7214 u82 82) u88 88),Z1006,Z1006⟩,(R u49 Z2548 49),Z3749,Z5828⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6663,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u36 Z1770 36),(R Z7771 u44 44),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u104 Z2897 104),(R Z4222 u20 20)⟩,⟨⟨Z359,Z6860,Z359,Z359⟩,(R u34 Z2154 34),(R u127 Z3257 127),(R (R (R (R Z4787 u22 22) u72 72) u86 86) u93 93)⟩,⟨⟨(R u15 Z731 15),(R Z7091 u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2375,Z3547,(R (R Z5322 u22 22) u86 86)⟩,⟨⟨Z1129,(R (R Z7283 u44 44) u82 82),Z1129,Z1129⟩,(R u113 Z2633 113),Z3829,(R Z6011 u44 44)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6713,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z7833 u44 44),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,Z2965,(R (R Z4296 u22 22) u86 86)⟩,⟨⟨(R u65 Z449 65),Z6892,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z2188 u98 98),Z3324,(R (R (R Z4945 u22 22) u76 76) u86 86)⟩,⟨⟨(R u15 Z760 15),Z7142,(R u15 Z760 15),(R u15 Z760 15)⟩,(R Z2478 u40 40),Z3637,(R (R Z5392 u22 22) u86 86)⟩,⟨⟨Z1235,Z7465,Z1235,Z1235⟩,(R u49 Z2706 49),Z3876,Z6107⟩⟩,⟨⟨⟨Z194,Z6746,Z194,Z194⟩,(R Z2002 u40 40),(R u127 Z3062 127),(R Z4488 u93 93)⟩,⟨⟨(R u15 Z519 15),(R (R Z6954 u44 44) u88 88),(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R (R Z2292 u76 76) u100 100) u124 124),Z3417,(R (R (R Z5080 u22 22) u78 78) u86 86)⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z7171,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R u113 Z2530 113),Z3683,(R (R (R Z5414 u22 22) u86 86) u126 126)⟩,⟨⟨Z1364,(R Z7555 u88 88),Z1364,Z1364⟩,(R (R Z2776 u22 22) u38 38),(R (R Z4052 u76 76) u78 78),(R (R Z6215 u44 44) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6587,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7658,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2852 127),(R Z4164 u78 78)⟩,⟨⟨Z300,(R Z6803 u88 88),Z300,Z300⟩,Z2121,(R Z3201 u30 30),Z4712⟩,⟨⟨(R u79 Z659 79),(R Z7044 u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2349,Z3498,(R (R (R Z5195 u20 20) u22 22) u86 86)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R Z7234 u82 82),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R u113 Z2568 113),Z3760,(R Z5846 u126 126)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z6675 u44 44),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1791 u33 33),(R Z7789 u44 44),(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u49 Z2920 49),(R (R Z4256 u22 22) u86 86)⟩,⟨⟨(R Z378 u40 40),(R Z6874 u44 44),(R Z378 u40 40),(R Z378 u40 40)⟩,Z2166,(R u63 Z3266 63),(R (R (R Z4795 u22 22) u72 72) u86 86)⟩,⟨⟨(R u15 Z739 15),Z7101,(R u15 Z739 15),(R u15 Z739 15)⟩,(R (R Z2397 u78 78) u126 126),Z3559,(R (R (R Z5326 u22 22) u86 86) u126 126)⟩,⟨⟨Z1155,(R Z7287 u82 82),Z1155,Z1155⟩,Z2645,Z3845,Z6027⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6726 u44 44),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u102 Z1905 102),Z7841,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u90 Z3001 90),(R (R (R Z4305 u22 22) u86 86) u124 124)⟩,⟨⟨Z460,(R (R Z6903 u82 82) u88 88),Z460,Z460⟩,Z2217,Z3372,(R (R (R Z4949 u22 22) u76 76) u86 86)⟩,⟨⟨(R u15 Z767 15),Z7151,(R u15 Z767 15),(R u15 Z767 15)⟩,(R u104 Z2498 104),Z3644,(R (R Z5399 u22 22) u86 86)⟩,⟨⟨(R Z1287 u93 93),(R (R Z7507 u44 44) u88 88),(R Z1287 u93 93),(R Z1287 u93 93)⟩,(R u113 Z2731 113),Z3880,Z6147⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6752 u82 82),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u104 Z2010 104),Z3086,(R (R Z4510 u93 93) u126 126)⟩,⟨⟨(R u79 Z556 79),Z6973,(R u79 Z556 79),(R u79 Z556 79)⟩,Z2300,Z3451,(R (R (R Z5084 u22 22) u78 78) u86 86)⟩,⟨⟨(R Z941 u20 20),(R (R Z7188 u82 82) u88 88),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u113 Z2534 113),Z3699,Z5439⟩,⟨⟨(R Z1388 u95 95),(R (R Z7560 u44 44) u88 88),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u102 Z2782 102),(R (R Z4076 u76 76) u93 93),(R Z6223 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6283,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1394,(R Z7565 u88 88),Z1394,Z1394⟩,(R u63 Z2815 63),(R (R Z4120 u76 76) u126 126)⟩,⟨⟨(R u65 Z232 65),(R Z6761 u82 82),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u104 (R u102 Z2070 102) 104),Z3124,Z4652⟩,⟨⟨(R Z588 u44 44),Z7008,(R Z588 u44 44),(R Z588 u44 44)⟩,Z2327,Z3458,(R Z5166 u78 78)⟩,⟨⟨Z964,(R (R Z7206 u82 82) u88 88),Z964,Z964⟩,(R u113 Z2540 113),Z3718,(R Z5507 u126 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6611 u44 44),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z7678 u44 44),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,Z2872,(R (R Z4184 u78 78) u124 124)⟩,⟨⟨(R u15 Z320 15),Z6825,(R u15 Z320 15),(R u15 Z320 15)⟩,Z2135,(R u63 Z3244 63),(R (R (R Z4733 u72 72) u76 76) u78 78)⟩,⟨⟨(R Z694 u30 30),(R Z7052 u82 82),(R Z694 u30 30),(R Z694 u30 30)⟩,Z2358,Z3519,(R (R (R Z5205 u20 20) u22 22) u86 86)⟩,⟨⟨(R Z1046 u22 22),(R (R Z7267 u44 44) u82 82),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u49 Z2598 49),Z3765,(R (R Z5872 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6688 u44 44),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1815 u100 100),Z7795,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2946 113),(R (R Z4282 u22 22) u86 86)⟩,⟨⟨(R u1 Z415 1),Z6880,(R u1 Z415 1),(R u1 Z415 1)⟩,Z2175,(R u127 Z3298 127),(R Z4885 u72 72)⟩,⟨⟨(R u79 Z747 79),(R Z7113 u44 44),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u127 (R u79 Z2437 79) 127),Z3589,(R (R Z5349 u22 22) u86 86)⟩,⟨⟨(R (R Z1180 u88 88) u95 95),(R Z7338 u44 44),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,Z2686,Z3861,Z6079⟩⟩,⟨⟨⟨Z146,(R Z6734 u88 88),Z146,Z146⟩,⟨(R u104 (R u102 Z1954 102) 104),Z7850,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u63 Z3024 63),Z4357⟩,⟨⟨(R Z483 u26 26),(R Z6913 u82 82),(R Z483 u26 26),(R Z483 u26 26)⟩,Z2236,Z3393,(R Z5031 u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7162,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u49 Z2514 49),Z3656,(R (R Z5404 u22 22) u86 86)⟩,⟨⟨(R u94 (R u90 Z1326 90) 94),(R Z7537 u88 88),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,(R u113 Z2743 113),(R (R Z3910 u22 22) u86 86),Z6163⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z6415,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u90 Z1422 90),Z7622,(R u90 Z1422 90),(R u90 Z1422 90)⟩,(R u127 Z2837 127),(R Z4132 u78 78)⟩,⟨⟨Z247,Z6790,Z247,Z247⟩,(R Z2104 u33 33),(R u63 Z3140 63),(R Z4668 u124 124)⟩,⟨⟨Z618,(R Z7030 u44 44),Z618,Z618⟩,Z2340,Z3467,(R Z5174 u78 78)⟩,⟨⟨Z969,(R (R Z7211 u82 82) u88 88),Z969,Z969⟩,(R u49 Z2545 49),Z3742,Z5818⟩⟩,⟨⟨⟨Z35,Z6627,Z35,Z35⟩,⟨(R u36 (R u34 Z1726 34) 36),Z7684,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,(R Z2884 u40 40),(R (R (R Z4190 u20 20) u22 22) u86 86)⟩,⟨⟨(R u79 Z344 79),Z6854,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u34 Z2144 34),(R u127 Z3250 127),(R (R (R (R Z4768 u20 20) u22 22) u72 72) u86 86)⟩,⟨⟨(R u15 Z726 15),(R Z7086 u88 88),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2367,Z3542,(R (R Z5314 u22 22) u86 86)⟩,⟨⟨(R Z1072 u86 86),(R Z7279 u82 82),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u113 Z2623 113),Z3817,Z5995⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6703,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z7812,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,(R u113 Z2955 113),(R (R Z4290 u22 22) u86 86)⟩,⟨⟨(R u65 Z441 65),(R Z6884 u82 82),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z2184 u98 98),Z3318,(R (R (R Z4939 u22 22) u76 76) u86 86)⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z7117,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,Z2454,Z3620,(R (R (R Z5360 u22 22) u86 86) u93 93)⟩,⟨⟨(R (R (R Z1204 u20 20) u22 22) u32 32),Z7422,(R (R (R Z1204 u20 20) u22 22) u32 32),(R (R (R Z1204 u20 20) u22 22) u32 32)⟩,(R (R Z2698 u100 100) u124 124),Z3873,Z6095⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z6743 u44 44),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,(R u102 (R Z1975 u98 98) 102),(R u127 Z3056 127),Z4456⟩,⟨⟨(R u15 Z513 15),Z6943,(R u15 Z513 15),(R u15 Z513 15)⟩,Z2269,Z3399,(R (R (R Z5073 u22 22) u78 78) u86 86)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z7166 u44 44),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,(R u113 Z2527 113),Z3666,(R (R (R Z5411 u22 22) u86 86) u126 126)⟩,⟨⟨(R u90 (R Z1338 u82 82) 90),(R Z7545 u88 88),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,Z2753,(R Z4036 u72 72),(R Z6203 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6571,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1470 u30 30),Z7632,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u127 Z2847 127),(R (R Z4144 u78 78) u93 93)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z6800 u88 88),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,(R Z2109 u33 33),Z3182,Z4696⟩,⟨⟨(R u15 Z630 15),Z7036,(R u15 Z630 15),(R u15 Z630 15)⟩,Z2345,Z3493,(R (R Z5186 u78 78) u126 126)⟩,⟨⟨Z1016,(R Z7226 u82 82),Z1016,Z1016⟩,(R u49 (R u34 Z2549 34) 49),Z3756,(R Z5831 u126 126)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z6667,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u36 Z1771 36),Z7772,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u104 Z2899 104),(R Z4230 u20 20)⟩,⟨⟨Z365,(R Z6869 u44 44),Z365,Z365⟩,(R u34 Z2156 34),(R u127 Z3260 127),(R (R (R Z4791 u22 22) u72 72) u86 86)⟩,⟨⟨(R u15 Z732 15),(R Z7092 u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u102 Z2376 102),Z3550,(R (R Z5323 u22 22) u86 86)⟩,⟨⟨Z1130,(R (R Z7284 u44 44) u82 82),Z1130,Z1130⟩,(R u113 Z2634 113),Z3830,Z6015⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6714 u82 82),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z7836 u44 44),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,Z2966,(R (R Z4298 u22 22) u86 86)⟩,⟨⟨(R u65 Z450 65),Z6895,(R u65 Z450 65),(R u65 Z450 65)⟩,Z2189,Z3325,(R (R (R Z4946 u22 22) u76 76) u86 86)⟩,⟨⟨(R u15 Z762 15),Z7143,(R u15 Z762 15),(R u15 Z762 15)⟩,(R (R Z2479 u40 40) u44 44),Z3639,(R (R Z5393 u22 22) u86 86)⟩,⟨⟨(R Z1259 u26 26),Z7483,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2707 49),Z3877,(R Z6115 u88 88)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6747,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u104 Z2004 104),(R u127 Z3063 127),(R Z4494 u93 93)⟩,⟨⟨(R u15 Z530 15),(R Z6956 u88 88),(R u15 Z530 15),(R u15 Z530 15)⟩,(R (R (R Z2293 u76 76) u100 100) u124 124),Z3420,(R (R (R Z5081 u22 22) u78 78) u86 86)⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z7172,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,(R u113 Z2531 113),Z3684,(R (R (R Z5415 u22 22) u86 86) u124 124)⟩,⟨⟨Z1366,(R Z7556 u88 88),Z1366,Z1366⟩,(R (R Z2777 u22 22) u38 38),(R (R (R Z4057 u22 22) u76 76) u86 86),(R (R Z6216 u44 44) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7659,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2855,(R Z4168 u78 78)⟩,⟨⟨(R u15 Z305 15),(R Z6804 u88 88),(R u15 Z305 15),(R u15 Z305 15)⟩,Z2130,(R u63 Z3235 63),(R Z4716 u124 124)⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z7047 u82 82),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,Z2351,Z3500,(R (R (R (R Z5196 u20 20) u22 22) u86 86) u93 93)⟩,⟨⟨(R Z1020 u82 82),(R (R Z7260 u44 44) u82 82),(R Z1020 u82 82),(R Z1020 u82 82)⟩,(R u113 Z2569 113),Z3761,Z5847⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6676 u44 44),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1808,(R Z7790 u44 44),Z1808,Z1808⟩,(R u49 Z2921 49),(R (R Z4261 u22 22) u86 86)⟩,⟨⟨Z406,(R Z6875 u44 44),Z406,Z406⟩,Z2168,(R u63 Z3267 63),(R (R (R Z4796 u22 22) u72 72) u86 86)⟩,⟨⟨(R u15 Z741 15),Z7106,(R u15 Z741 15),(R u15 Z741 15)⟩,(R u63 (R u15 Z2411 15) 63),Z3572,(R (R (R Z5340 u22 22) u86 86) u93 93)⟩,⟨⟨Z1168,(R Z7288 u82 82),Z1168,Z1168⟩,Z2647,Z3849,Z6031⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6728,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1911,Z7842,Z1911,Z1911⟩,(R (R Z3012 u124 124) u126 126),(R (R (R Z4310 u22 22) u86 86) u126 126)⟩,⟨⟨Z466,(R Z6905 u82 82),Z466,Z466⟩,Z2218,Z3375,(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z7158 u44 44),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,Z2503,Z3645,(R (R Z5400 u22 22) u86 86)⟩,⟨⟨(R u94 (R u90 Z1315 90) 94),(R Z7531 u88 88),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,(R u113 Z2732 113),Z3881,(R Z6151 u44 44)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6756 u82 82),(R u65 Z221 65),(R u65 Z221 65)⟩,Z2029,(R Z3092 u44 44),(R (R Z4512 u93 93) u126 126)⟩,⟨⟨(R u79 Z557 79),(R Z6977 u44 44),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2315,Z3452,(R (R (R Z5085 u22 22) u78 78) u86 86)⟩,⟨⟨Z948,(R Z7190 u82 82),Z948,Z948⟩,(R u113 Z2535 113),Z3701,(R Z5442 u126 126)⟩,⟨⟨(R Z1389 u95 95),(R Z7561 u88 88),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u102 Z2791 102),(R Z4096 u76 76),(R Z6227 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6287,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1404,(R Z7566 u88 88),Z1404,Z1404⟩,(R u63 Z2824 63),(R (R Z4124 u20 20) u78 78)⟩,⟨⟨(R u65 Z237 65),(R Z6762 u82 82),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u63 Z3125 63),Z4656⟩,⟨⟨(R Z589 u44 44),Z7013,(R Z589 u44 44),(R Z589 u44 44)⟩,Z2328,Z3460,(R Z5167 u78 78)⟩,⟨⟨Z965,(R (R Z7207 u82 82) u88 88),Z965,Z965⟩,Z2541,Z3719,(R (R Z5508 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7679 u44 44),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2874,(R (R Z4186 u78 78) u126 126)⟩,⟨⟨(R u79 Z340 79),Z6827,(R u79 Z340 79),(R u79 Z340 79)⟩,Z2136,(R u63 Z3247 63),(R (R (R (R Z4735 u22 22) u72 72) u76 76) u86 86)⟩,⟨⟨(R Z695 u30 30),Z7067,(R Z695 u30 30),(R Z695 u30 30)⟩,Z2360,Z3524,(R (R (R (R Z5206 u20 20) u22 22) u86 86) u124 124)⟩,⟨⟨(R Z1048 u22 22),(R Z7268 u82 82),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u49 Z2610 49),Z3810,Z5955⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6691,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u36 (R u34 Z1821 34) 36),Z7796,(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,(R u113 Z2947 113),(R (R Z4284 u22 22) u86 86)⟩,⟨⟨(R u1 Z426 1),Z6881,(R u1 Z426 1),(R u1 Z426 1)⟩,Z2178,(R u127 (R u96 Z3299 96) 127),(R (R (R (R Z4905 u22 22) u76 76) u78 78) u86 86)⟩,⟨⟨(R u79 Z748 79),Z7114,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u127 (R u79 Z2443 79) 127),Z3595,(R (R (R Z5351 u22 22) u86 86) u126 126)⟩,⟨⟨(R Z1181 u95 95),Z7395,(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R (R Z2694 u100 100) u124 124),Z3863,(R Z6083 u44 44)⟩⟩,⟨⟨⟨Z152,Z6736,Z152,Z152⟩,⟨(R u104 (R u102 Z1964 102) 104),Z7851,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,(R u63 Z3025 63),(R Z4368 u126 126)⟩,⟨⟨(R Z484 u26 26),(R Z6914 u82 82),(R Z484 u26 26),(R Z484 u26 26)⟩,Z2238,Z3394,(R Z5032 u76 76)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z7163 u44 44),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u49 (R Z2524 u33 33) 49),Z3661,(R (R (R Z5407 u22 22) u86 86) u126 126)⟩,⟨⟨(R u94 (R u90 Z1327 90) 94),(R Z7538 u88 88),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,(R u113 Z2744 113),(R (R (R Z3985 u22 22) u72 72) u86 86),Z6168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6435,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z1425 96),(R Z7626 u44 44),(R u96 Z1425 96),(R u96 Z1425 96)⟩,(R u127 Z2840 127),(R Z4138 u78 78)⟩,⟨⟨Z249,Z6791,Z249,Z249⟩,(R Z2105 u33 33),(R u127 Z3162 127),(R Z4672 u126 126)⟩,⟨⟨(R u15 Z619 15),Z7031,(R u15 Z619 15),(R u15 Z619 15)⟩,Z2342,Z3488,(R (R Z5177 u78 78) u126 126)⟩,⟨⟨Z1004,(R (R Z7212 u82 82) u88 88),Z1004,Z1004⟩,(R u49 Z2546 49),Z3745,Z5819⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6656 u44 44),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z7686,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,(R u104 Z2888 104),(R (R (R Z4192 u20 20) u22 22) u86 86)⟩,⟨⟨(R u79 Z346 79),Z6855,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u34 Z2145 34),(R u127 Z3253 127),(R (R (R Z4784 u22 22) u72 72) u86 86)⟩,⟨⟨(R u15 Z727 15),(R Z7089 u88 88),(R u15 Z727 15),(R u15 Z727 15)⟩,(R Z2369 u38 38),Z3545,(R (R (R Z5315 u22 22) u86 86) u93 93)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),(R Z7281 u82 82),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,(R u113 Z2624 113),Z3823,Z5999⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6707,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1871,Z7815,Z1871,Z1871⟩,(R u113 Z2956 113),(R (R Z4292 u22 22) u86 86)⟩,⟨⟨(R u65 Z446 65),(R Z6887 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z2186 u98 98),Z3320,(R (R (R (R Z4940 u22 22) u76 76) u86 86) u93 93)⟩,⟨⟨Z758,Z7137,Z758,Z758⟩,(R (R Z2476 u40 40) u44 44),Z3632,(R (R (R (R Z5361 u22 22) u86 86) u93 93) u124 124)⟩,⟨⟨(R (R Z1205 u20 20) u22 22),(R Z7429 u44 44),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,(R (R Z2699 u100 100) u124 124),Z3874,Z6099⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z6744,(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,Z1977,(R u127 Z3057 127),(R Z4468 u126 126)⟩,⟨⟨(R u15 Z517 15),(R Z6950 u88 88),(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z2289 u100 100) u124 124),Z3412,(R (R (R Z5075 u22 22) u78 78) u86 86)⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z7167,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,(R u113 Z2528 113),Z3670,(R (R Z5412 u22 22) u86 86)⟩,⟨⟨Z1341,(R Z7553 u88 88),Z1341,Z1341⟩,Z2755,(R (R Z4044 u72 72) u124 124),(R Z6211 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1471 u30 30),(R Z7655 u44 44),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u127 Z2849 127),(R Z4160 u78 78)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z6801 u44 44) u88 88),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,Z2110,Z3194,(R Z4704 u124 124)⟩,⟨⟨(R u15 Z634 15),(R (R Z7039 u82 82) u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2347,Z3495,(R (R Z5189 u78 78) u126 126)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z7229 u82 82),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,(R u49 Z2550 49),Z3758,Z5839⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6671,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u36 Z1772 36),Z7783,(R u36 Z1772 36),(R u36 Z1772 36)⟩,(R u104 Z2902 104),(R (R Z4253 u22 22) u86 86)⟩,⟨⟨(R Z375 u40 40),Z6870,(R Z375 u40 40),(R Z375 u40 40)⟩,Z2163,(R u127 (R Z3263 u95 95) 127),(R (R (R Z4793 u22 22) u72 72) u86 86)⟩,⟨⟨(R u15 Z734 15),(R Z7093 u88 88),(R u15 Z734 15),(R u15 Z734 15)⟩,(R u102 Z2379 102),Z3551,(R (R Z5324 u22 22) u86 86)⟩,⟨⟨Z1153,(R (R Z7285 u44 44) u82 82),Z1153,Z1153⟩,(R u113 Z2635 113),Z3831,Z6019⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6717 u88 88),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1896 u33 33) u38 38),Z7837,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,Z2977,(R (R Z4300 u22 22) u86 86)⟩,⟨⟨(R u65 Z452 65),(R Z6896 u44 44),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z2212 u44 44),Z3326,(R (R (R Z4947 u22 22) u76 76) u86 86)⟩,⟨⟨(R u15 Z763 15),Z7144,(R u15 Z763 15),(R u15 Z763 15)⟩,(R u104 Z2491 104),Z3641,(R (R Z5394 u22 22) u86 86)⟩,⟨⟨(R Z1260 u26 26),Z7486,(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2719 49),Z3878,Z6135⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6749 u82 82),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u104 Z2006 104),(R Z3068 u124 124),(R Z4496 u93 93)⟩,⟨⟨(R u15 Z531 15),(R Z6958 u88 88),(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R (R Z2294 u76 76) u100 100) u124 124),Z3434,(R (R (R Z5082 u22 22) u78 78) u86 86)⟩,⟨⟨Z917,(R Z7176 u82 82),Z917,Z917⟩,(R u113 Z2532 113),Z3686,(R (R (R Z5416 u22 22) u86 86) u126 126)⟩,⟨⟨Z1376,(R (R Z7558 u44 44) u88 88),Z1376,Z1376⟩,(R (R Z2778 u22 22) u38 38),(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z6219 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z7662 u44 44),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,Z2859,(R Z4170 u78 78)⟩,⟨⟨(R u15 Z308 15),(R Z6805 u88 88),(R u15 Z308 15),(R u15 Z308 15)⟩,Z2131,(R u63 Z3237 63),(R Z4720 u126 126)⟩,⟨⟨Z689,(R (R Z7048 u44 44) u82 82),Z689,Z689⟩,Z2352,Z3503,(R (R (R Z5200 u20 20) u22 22) u86 86)⟩,⟨⟨(R Z1021 u88 88),(R Z7261 u82 82),(R Z1021 u88 88),(R Z1021 u88 88)⟩,(R u113 Z2572 113),Z3762,(R Z5849 u126 126)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z6679 u44 44),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1812 u100 100),Z7792,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u49 Z2932 49),(R (R Z4262 u22 22) u86 86)⟩,⟨⟨(R u1 Z408 1),(R Z6876 u44 44),(R u1 Z408 1),(R u1 Z408 1)⟩,Z2169,(R u63 Z3269 63),(R (R (R (R Z4797 u22 22) u72 72) u86 86) u124 124)⟩,⟨⟨(R u79 Z742 79),Z7109,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u63 (R u15 Z2417 15) 63),Z3575,(R (R Z5345 u22 22) u86 86)⟩,⟨⟨(R (R Z1176 u88 88) u95 95),(R Z7289 u82 82),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,Z2652,Z3854,(R Z6035 u82 82)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6729,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1923,(R Z7843 u44 44),Z1923,Z1923⟩,Z3018,(R (R (R Z4312 u22 22) u86 86) u126 126)⟩,⟨⟨Z470,(R Z6908 u82 82),Z470,Z470⟩,Z2223,Z3378,(R (R (R (R Z4951 u22 22) u76 76) u86 86) u126 126)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7159,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u49 Z2509 49),Z3649,(R (R (R Z5401 u22 22) u86 86) u124 124)⟩,⟨⟨(R u94 (R u90 Z1320 90) 94),(R (R Z7534 u44 44) u88 88),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,(R u113 Z2733 113),Z3882,(R Z6152 u44 44)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6758 u82 82),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u104 (R u102 Z2058 102) 104),(R Z3094 u44 44),Z4624⟩,⟨⟨(R Z562 u76 76),(R Z7004 u44 44),(R Z562 u76 76),(R Z562 u76 76)⟩,Z2318,Z3454,(R (R (R (R Z5086 u22 22) u78 78) u86 86) u124 124)⟩,⟨⟨Z950,(R (R Z7197 u44 44) u82 82),Z950,Z950⟩,(R u113 Z2536 113),Z3703,(R Z5451 u93 93)⟩,⟨⟨(R Z1390 u95 95),(R Z7562 u88 88),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R (R Z2801 u86 86) u126 126),(R Z4104 u76 76),(R Z6231 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6291,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z1415 u20 20) u26 26) u32 32),Z7604,(R (R (R Z1415 u20 20) u26 26) u32 32),(R (R (R Z1415 u20 20) u26 26) u32 32)⟩,(R u63 Z2826 63),(R (R (R Z4126 u22 22) u78 78) u86 86)⟩,⟨⟨(R u65 Z238 65),(R Z6763 u82 82),(R u65 Z238 65),(R u65 Z238 65)⟩,Z2083,(R u63 Z3127 63),Z4660⟩,⟨⟨(R Z590 u44 44),Z7026,(R Z590 u44 44),(R Z590 u44 44)⟩,Z2338,Z3463,(R Z5168 u78 78)⟩,⟨⟨Z966,(R (R Z7209 u82 82) u88 88),Z966,Z966⟩,(R u49 Z2542 49),Z3733,Z5647⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7680 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2880 u40 40),(R (R Z4188 u78 78) u126 126)⟩,⟨⟨(R u79 Z341 79),Z6828,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u34 Z2141 34),(R u127 Z3248 127),(R (R Z4747 u72 72) u76 76)⟩,⟨⟨(R Z696 u30 30),Z7081,(R Z696 u30 30),(R Z696 u30 30)⟩,Z2361,Z3525,(R (R (R (R Z5207 u20 20) u22 22) u86 86) u126 126)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R Z7270 u82 82),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,(R u113 Z2621 113),Z3813,Z5959⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z6695,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u36 (R u34 Z1822 34) 36),(R Z7803 u44 44),(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,(R u113 Z2952 113),(R (R Z4285 u22 22) u86 86)⟩,⟨⟨(R u65 Z434 65),Z6882,(R u65 Z434 65),(R u65 Z434 65)⟩,Z2181,(R u127 (R u96 Z3300 96) 127),(R (R (R (R Z4921 u20 20) u22 22) u76 76) u86 86)⟩,⟨⟨(R u79 Z750 79),Z7115,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u127 (R u79 Z2446 79) 127),Z3596,(R (R (R Z5356 u22 22) u86 86) u93 93)⟩,⟨⟨Z1192,Z7397,Z1192,Z1192⟩,(R Z2696 u100 100),Z3866,Z6087⟩⟩,⟨⟨⟨(R u36 Z159 36),Z6739,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z7852,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u63 Z3036 63),(R Z4422 u93 93)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z6915 u82 82),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z2240,Z3395,(R Z5051 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z7164 u44 44),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u113 Z2525 113),Z3663,(R (R Z5408 u22 22) u86 86)⟩,⟨⟨(R u90 Z1330 90),(R Z7540 u88 88),(R u90 Z1330 90),(R u90 Z1330 90)⟩,(R u113 Z2745 113),(R (R (R Z3988 u22 22) u72 72) u86 86),(R Z6171 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6439,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 (R u90 Z1431 90) 96),Z7629,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,(R u127 Z2841 127),(R Z4140 u78 78)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z6797 u88 88),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,(R Z2107 u33 33),(R u127 Z3164 127),Z4680⟩,⟨⟨(R u15 Z621 15),Z7032,(R u15 Z621 15),(R u15 Z621 15)⟩,Z2343,Z3489,(R Z5179 u78 78)⟩,⟨⟨Z1005,(R (R Z7213 u82 82) u88 88),Z1005,Z1005⟩,(R u49 (R u34 Z2547 34) 49),Z3746,Z5824⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6659,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1765,Z7687,Z1765,Z1765⟩,(R u104 Z2891 104),(R Z4202 u20 20)⟩,⟨⟨(R Z349 u72 72),(R Z6858 u44 44),(R Z349 u72 72),(R Z349 u72 72)⟩,(R u34 Z2153 34),(R u127 Z3254 127),(R (R (R Z4786 u22 22) u72 72) u86 86)⟩,⟨⟨(R u15 Z730 15),(R (R Z7090 u44 44) u88 88),(R u15 Z730 15),(R u15 Z730 15)⟩,(R Z2370 u38 38),Z3546,(R (R Z5320 u22 22) u86 86)⟩,⟨⟨(R Z1075 u93 93),(R Z7282 u82 82),(R Z1075 u93 93),(R Z1075 u93 93)⟩,(R u113 Z2632 113),Z3828,Z6007⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6711,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1892 u33 33) u38 38),Z7817,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R u113 Z2958 113),(R (R Z4294 u22 22) u86 86)⟩,⟨⟨(R u65 Z447 65),Z6889,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z2187 u98 98),Z3323,(R (R (R Z4944 u22 22) u76 76) u86 86)⟩,⟨⟨(R u15 Z759 15),Z7141,(R u15 Z759 15),(R u15 Z759 15)⟩,(R Z2477 u44 44),Z3635,(R (R (R (R Z5362 u22 22) u86 86) u93 93) u126 126)⟩,⟨⟨(R (R (R Z1208 u20 20) u22 22) u32 32),Z7459,(R (R (R Z1208 u20 20) u22 22) u32 32),(R (R (R Z1208 u20 20) u22 22) u32 32)⟩,Z2700,Z3875,(R Z6103 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z6745,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,(R Z2001 u40 40),(R u127 Z3061 127),(R Z4486 u93 93)⟩,⟨⟨(R u15 Z518 15),(R Z6953 u88 88),(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z2290 u76 76) u100 100),Z3415,(R (R (R (R Z5076 u22 22) u78 78) u86 86) u93 93)⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z7169,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,(R u113 Z2529 113),Z3680,(R (R (R Z5413 u22 22) u86 86) u124 124)⟩,⟨⟨Z1343,(R Z7554 u88 88),Z1343,Z1343⟩,Z2764,(R (R Z4048 u72 72) u126 126),(R (R Z6213 u44 44) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6583 u44 44),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7656,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2850 127),(R Z4162 u78 78)⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z6802 u88 88),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,Z2112,(R Z3200 u30 30),(R Z4708 u126 126)⟩,⟨⟨(R u79 Z657 79),(R Z7041 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2348,Z3496,(R (R (R Z5193 u20 20) u22 22) u86 86)⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R Z7233 u44 44) u82 82),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,(R u49 (R u34 Z2551 34) 49),Z3759,Z5843⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6672,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1785,(R Z7788 u44 44),Z1785,Z1785⟩,(R Z2907 u88 88),(R (R Z4254 u22 22) u86 86)⟩,⟨⟨(R Z377 u40 40),Z6873,(R Z377 u40 40),(R Z377 u40 40)⟩,Z2165,(R u63 Z3265 63),(R (R (R Z4794 u22 22) u72 72) u86 86)⟩,⟨⟨(R u15 Z735 15),(R Z7094 u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u102 Z2385 102),Z3553,(R (R (R Z5325 u22 22) u86 86) u124 124)⟩,⟨⟨Z1154,(R (R Z7286 u44 44) u82 82),Z1154,Z1154⟩,(R u113 Z2636 113),Z3832,Z6023⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u102 Z1899 102),Z7839,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z2990 u26 26),(R (R Z4301 u22 22) u86 86)⟩,⟨⟨Z459,Z6900,Z459,Z459⟩,(R Z2214 u44 44),Z3357,(R (R (R Z4948 u22 22) u76 76) u86 86)⟩,⟨⟨(R u15 Z765 15),Z7146,(R u15 Z765 15),(R u15 Z765 15)⟩,(R u104 Z2497 104),Z3642,(R (R (R Z5396 u22 22) u86 86) u126 126)⟩,⟨⟨(R u90 Z1265 90),(R Z7500 u88 88),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u113 Z2727 113),Z3879,Z6139⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z6750 u82 82) u88 88),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u104 Z2009 104),Z3075,(R Z4502 u93 93)⟩,⟨⟨(R u79 Z555 79),Z6970,(R u79 Z555 79),(R u79 Z555 79)⟩,Z2295,Z3437,(R (R (R Z5083 u22 22) u78 78) u86 86)⟩,⟨⟨(R Z940 u20 20),(R (R Z7183 u44 44) u82 82),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u113 Z2533 113),Z3697,(R (R (R (R Z5417 u22 22) u86 86) u124 124) u126 126)⟩,⟨⟨Z1382,(R (R Z7559 u44 44) u88 88),Z1382,Z1382⟩,(R (R Z2779 u22 22) u38 38),(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z6220 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6599,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 (R u94 Z1645 94) 96),(R Z7673 u44 44),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,Z2863,(R Z4172 u78 78)⟩,⟨⟨(R u15 Z309 15),Z6817,(R u15 Z309 15),(R u15 Z309 15)⟩,Z2133,(R u63 Z3239 63),(R Z4728 u126 126)⟩,⟨⟨(R Z692 u30 30),(R Z7049 u82 82),(R Z692 u30 30),(R Z692 u30 30)⟩,Z2354,Z3505,(R (R (R Z5201 u20 20) u22 22) u86 86)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R Z7263 u82 82),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,(R (R Z2593 u82 82) u98 98),Z3763,(R Z5865 u126 126)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z6683 u44 44),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1813 u100 100),Z7793,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u113 Z2940 113),(R (R Z4264 u22 22) u86 86)⟩,⟨⟨(R u1 Z411 1),(R Z6877 u44 44),(R u1 Z411 1),(R u1 Z411 1)⟩,Z2172,(R u63 Z3270 63),(R (R (R (R Z4798 u22 22) u72 72) u86 86) u126 126)⟩,⟨⟨(R u79 Z743 79),Z7110,(R u79 Z743 79),(R u79 Z743 79)⟩,(R u63 (R u15 Z2420 15) 63),Z3579,(R (R Z5346 u22 22) u86 86)⟩,⟨⟨(R (R Z1177 u88 88) u95 95),(R Z7292 u82 82),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u36 Z2664 36),Z3858,Z6067⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6730,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z7845 u44 44),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u63 Z3019 63),Z4344⟩,⟨⟨Z472,(R Z6909 u82 82),Z472,Z472⟩,Z2229,Z3380,(R Z4962 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7160,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u49 Z2510 49),Z3651,(R (R (R Z5402 u22 22) u86 86) u126 126)⟩,⟨⟨(R u94 (R u90 Z1321 90) 94),(R Z7535 u88 88),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,(R u113 Z2738 113),Z3885,Z6155⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6759 u44 44) u82 82),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u104 (R u102 Z2059 102) 104),(R Z3096 u44 44),Z4636⟩,⟨⟨Z579,Z7006,Z579,Z579⟩,Z2319,Z3455,(R (R (R (R Z5087 u22 22) u78 78) u86 86) u126 126)⟩,⟨⟨Z951,(R (R Z7202 u82 82) u88 88),Z951,Z951⟩,(R u113 Z2537 113),Z3706,Z5490⟩,⟨⟨(R Z1392 u95 95),(R Z7563 u88 88),(R Z1392 u95 95),(R Z1392 u95 95)⟩,Z2806,(R Z4108 u76 76),Z6271⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16979 ok16979)
