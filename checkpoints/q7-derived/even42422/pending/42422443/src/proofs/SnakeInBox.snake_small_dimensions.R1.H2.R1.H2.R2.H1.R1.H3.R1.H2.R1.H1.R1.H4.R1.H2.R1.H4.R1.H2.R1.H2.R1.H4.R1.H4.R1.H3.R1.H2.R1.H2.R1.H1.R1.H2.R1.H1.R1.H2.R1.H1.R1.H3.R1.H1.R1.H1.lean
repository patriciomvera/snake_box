import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s27908 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11678277678) (lf 90117) (lf 90117)) (node (lf 102815948431499) (lf 111057050353676) (lf 102815948431499) (lf 102815948431499)) (node (lf 134704470319301) (lf 120952453365772) (lf 134704470319301) (lf 134704470319301)) (node (lf 8255332443) (lf 107759387836464) (lf 8255332443) (lf 8255332443))) (node (node (lf 1140973579) (lf 981877083783626776) (lf 1140973579) (lf 1140973579)) (node (lf 133603213631667) (lf 120952655151152) (lf 133603213631667) (lf 133603213631667)) (node (lf 12839492374438441861204) (lf 134150351650852) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8657969249) (lf 1098997068683182136) (lf 8657969249) (lf 8657969249))) (node (node (lf 1261038684137005064) (lf 11275075624) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 7010609527555859234970) (lf 134148204101727) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1108016365720617126) (lf 1098999265290518620) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391797) (lf 120960775422044) (lf 3391797) (lf 3391797))) (node (node (lf 6509830173) (lf 136353267253326) (lf 6509830173) (lf 6509830173)) (node (lf 58829979639883) (lf 882803388063301640) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846315699) (lf 134154915053604) (lf 16846315699) (lf 16846315699)) (lf 3178861))) (node (node (node (lf 872488965) (lf 16107044899) (lf 872488965) (lf 872488965)) (node (lf 59927477723179) (lf 14497079444) (lf 59927477723179) (lf 59927477723179)) (node (lf 9002984002601856041108) (lf 103358119936012) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68726792364093) (lf 120953259130928) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 26939175854093) (lf 786456) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852236837) (lf 122610043519032) (lf 7852236837) (lf 7852236837)) (node (lf 778327) (lf 9932996656) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 990910677894529084) (lf 3211529) (lf 3211529))) (node (node (lf 14698111115) (lf 102266124582956) (lf 14698111115) (lf 14698111115)) (node (lf 103916399599773) (lf 91269397528584) (lf 103916399599773) (lf 103916399599773)) (node (lf 16846250155) (lf 93465736462372) (lf 16846250155) (lf 16846250155)) (lf 3293509)) (node (node (lf 88859811084653856798556166) (lf 16107044960) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 909830483788398600) (lf 1695823) (lf 1695823)) (node (lf 139104664461525) (lf 828753597881057318) (lf 139104664461525) (lf 139104664461525)) (lf 3424633))) (node (node (node (lf 891803995751956615) (lf 756683908678221840) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 12617883818) (lf 14497079332) (lf 12617883818) (lf 12617883818)) (node (lf 9076798001593970114710) (lf 101162049536012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345000124) (lf 882803390479368242) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013723795) (lf 9297933718055750565916) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 107759388057668) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990885) (lf 101165002752056) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 945863680867319876) (lf 3440925) (lf 3440925))) (node (node (lf 121508719730837) (lf 113261375242286) (lf 121508719730837) (lf 121508719730837)) (node (lf 565315) (lf 101158828146696) (lf 565315) (lf 565315)) (node (lf 7449731119) (lf 990889780730806308) (lf 7449731119) (lf 7449731119)) (lf 3490127)) (node (node (lf 31338833174565) (lf 1117012562409160794) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033618231379) (lf 1098987168514752520) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130775) (lf 891806191956049962) (lf 16712130775) (lf 16712130775)) (lf 9663963152))) (node (node (node (lf 5033517067) (lf 136349106503696) (lf 5033517067) (lf 5033517067)) (node (lf 26941189365801) (lf 105014769352746) (lf 26941189365801) (lf 26941189365801)) (node (lf 9224371956933029675210) (lf 14496399372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 9002857885863061717048) (lf 2105567) (lf 2105567))) (node (node (lf 5838675991) (lf 94569274638376) (lf 5838675991) (lf 5838675991)) (node (lf 12416630952) (lf 111057922941002) (lf 12416630952) (lf 12416630952)) (node (lf 7315693637) (lf 108861584113734) (lf 7315693637) (lf 7315693637)) (node (lf 3227943) (lf 1098997069622706246) (lf 3227943) (lf 3227943))) (node (node (lf 1319063) (lf 119858981978166) (lf 1319063) (lf 1319063)) (node (lf 5302181895) (lf 891806189405683720) (lf 5302181895) (lf 5302181895)) (node (lf 13577380161132323242088) (lf 891820483057057828) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3318163)) (node (node (lf 57728186064937) (lf 120952655151112) (lf 57728186064937) (lf 57728186064937)) (node (lf 8929188018558074372242) (lf 9932406796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775554745) (lf 990893079265738800) (lf 136905775554745) (lf 136905775554745)) (lf 878297596391964716)))) (node (node (node (node (lf 1204357) (lf 12483584058) (lf 1204357) (lf 1204357)) (node (lf 6862972516324592599178) (lf 120952655151116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134705007239381) (lf 91262686642188) (lf 134705007239381) (lf 134705007239381)) (node (lf 16980599003) (lf 108858631045168) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301985295) (lf 1134999473395925016) (lf 5301985295) (lf 5301985295)) (node (lf 1089971177395601554) (lf 134153237332016) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 139103053766869) (lf 1098969578476568614) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304157634800) (lf 7305793462074738245692) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 3959660571) (lf 9298086847040151207976) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 3221323784) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258153) (lf 91262686642212) (lf 7047258153) (lf 7047258153)) (node (lf 3424567) (lf 134154915053672) (lf 3424567) (lf 3424567))) (node (node (lf 10805813393) (lf 14227865684) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519691862294538) (lf 97863783038984) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8389566579) (lf 7248609316) (lf 8389566579) (lf 8389566579)) (lf 3342701))) (node (node (node (lf 4630618117) (lf 16912769148) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 12819005548) (lf 59926672416805) (lf 59926672416805)) (node (lf 12618104422856248672278) (lf 14495907852) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672121417788) (lf 134148204068912) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 82208726765350394861289480) (lf 113256140750872) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1499191) (lf 118760075132988) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 882803393432158258) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 990895279094595644) (lf 3293453) (lf 3293453))) (node (node (lf 10478020867438799962124) (lf 119858310889516) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 103916332482716) (lf 103364025614344) (lf 103916332482716) (lf 103916332482716)) (node (lf 68727060930605) (lf 107756703318052) (lf 68727060930605) (lf 68727060930605)) (lf 3424585)) (node (node (lf 127005338443943) (lf 138554572243056) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893198023) (lf 103361072824328) (lf 13893198023) (lf 13893198023)) (node (lf 1117027414004498644) (lf 828755793683021866) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 3219847))) (node (node (node (lf 1140924421) (lf 9297933711458680799248) (lf 1140924421) (lf 1140924421)) (node (lf 91277957943850287122169870) (lf 12818677796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 136354006221012) (lf 103361072824332) (lf 136354006221012) (lf 136354006221012)) (node (lf 1056891) (lf 9002902918560800620594) (lf 1056891) (lf 1056891))) (node (node (lf 117108525670547) (lf 113260167282716) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 945864779774967878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 118759873478716) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 1098997069488488516) (lf 3359007) (lf 3359007))) (node (node (lf 990895282651873428) (lf 11677728814) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1614019) (lf 14495809544) (lf 1614019) (lf 1614019)) (node (lf 16175194287) (lf 891813885987192868) (lf 16175194287) (lf 16175194287)) (lf 3342675)) (node (node (lf 26940786663433) (lf 12819005448) (lf 26940786663433) (lf 26940786663433)) (node (lf 63228026183699) (lf 118761349333000) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781975) (lf 846774590507466800) (lf 16577781975) (lf 16577781975)) (lf 107212852920344))) (node (node (node (lf 13624500363) (lf 10469212184) (lf 13624500363) (lf 13624500363)) (node (lf 62125695688745) (lf 118760074985514) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956382669815962) (lf 134148204101644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 8117450199120411656248) (lf 2056383) (lf 2056383))) (node (node (lf 12282159251) (lf 8855211866882985787432) (lf 12282159251) (lf 12282159251)) (node (lf 16644513960) (lf 115455969452114) (lf 16644513960) (lf 16644513960)) (node (lf 6778560549) (lf 111060607369290) (lf 6778560549) (lf 6778560549)) (node (lf 3195179) (lf 118760812642378) (lf 3195179) (lf 3195179))) (node (node (lf 1269911) (lf 138550679928886) (lf 1269911) (lf 1269911)) (node (lf 963883583311200390) (lf 101158828245000) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13577380161132188991536) (lf 1098986069003108388) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3473761)) (node (node (lf 12349415590) (lf 134148203995144) (lf 12349415590) (lf 12349415590)) (node (lf 51132995625029) (lf 103364025614348) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641107641) (lf 882808885621522480) (lf 136905641107641) (lf 136905641107641)) (lf 11544059948)))) (node (node (node (node (lf 1204359) (lf 14227767363) (lf 1204359) (lf 1204359)) (node (lf 8633913991695749628042) (lf 7248535564) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704738771093) (lf 828755793682972684) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846250203) (lf 1098989367538040880) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892722831) (lf 1116988373152940056) (lf 13892722831) (lf 13892722831)) (node (lf 3825623077) (lf 891817741525762098) (lf 3825623077) (lf 3825623077)) (node (lf 139103053766813) (lf 103364025614384) (lf 139103053766813) (lf 139103053766813)) (node (lf 3227907) (lf 882808888305942588) (lf 3227907) (lf 3227907))) (node (node (lf 6107389979) (lf 1080956277062631464) (lf 6107389979) (lf 6107389979)) (node (lf 8389107771) (lf 107756703023112) (lf 8389107771) (lf 8389107771)) (node (lf 108807751488355205487820840) (lf 91266444738596) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391803)) (node (node (lf 352291) (lf 14362083414) (lf 352291) (lf 352291)) (node (lf 15772377291) (lf 909828284765110280) (lf 15772377291) (lf 15772377291)) (node (lf 8389566549) (lf 828753594659766310) (lf 8389566549) (lf 8389566549)) (lf 3457393))) (node (node (node (lf 2617319431) (lf 9663873040) (lf 2617319431) (lf 2617319431)) (node (lf 33538124849165) (lf 6375735332) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311441748119) (lf 134148203610124) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067245757) (lf 828760194950823986) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10035244966473436872712) (lf 1117024657037197336) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 93696104730989123407855638) (lf 909834889686761540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695200) (lf 97866467835954) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522833) (lf 1098981670956924988) (lf 3522833) (lf 3522833))) (node (node (lf 10478164998020038606860) (lf 138550008840236) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 138551150084252) (lf 14496727048) (lf 138551150084252) (lf 138551150084252)) (node (lf 13429788193594314407980) (lf 14495907876) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3244363)) (node (node (lf 127005875364007) (lf 981897974907617358) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893165199) (lf 118760409694216) (lf 13893165199) (lf 13893165199)) (node (lf 8121147507) (lf 93465468076074) (lf 8121147507) (lf 8121147507)) (lf 3506557))) (node (node (node (lf 1677860873) (lf 100065222246416) (lf 1677860873) (lf 1677860873)) (node (lf 131403384971431) (lf 860285396503117862) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398278219) (lf 107759119400972) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007735) (lf 118759202029618) (lf 1007735) (lf 1007735))) (node (node (lf 116558702747794) (lf 10469769244) (lf 116558702747794) (lf 116558702747794)) (node (lf 3825655833) (lf 108858899685446) (lf 3825655833) (lf 3825655833)) (node (lf 1990851) (lf 891820488291565636) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 1098986069003403332) (lf 3522847) (lf 3522847))) (node (node (lf 270351) (lf 927837187193028654) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 91262686642184) (lf 1613893) (lf 1613893)) (node (lf 16040911023) (lf 101162317971492) (lf 16040911023) (lf 16040911023)) (lf 3359063)) (node (node (lf 57727112241161) (lf 107764957872136) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953392339) (lf 14496366600) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 97863514603568) (lf 2039929) (lf 2039929)) (lf 1335320))) (node (node (node (lf 15944059559941) (lf 1080949679992307736) (lf 15944059559941) (lf 15944059559941)) (node (lf 62125695672337) (lf 105015306240048) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332555816989) (lf 103364025614372) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 891813888269008952) (lf 1958079) (lf 1958079))) (node (node (lf 14429905047) (lf 8855220874082240544808) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124557991190806554) (lf 120959097700444) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7047274567) (lf 115458653880402) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 1098989367538286666) (lf 3359023) (lf 3359023))) (node (node (lf 1237135) (lf 116560715481146) (lf 1237135) (lf 1237135)) (node (lf 7047012421) (lf 111055640854536) (lf 7047012421) (lf 7047012421)) (node (lf 7718199347) (lf 118760812396580) (lf 7718199347) (lf 7718199347)) (lf 3162467)) (node (node (lf 1507497) (lf 105014769303564) (lf 1507497) (lf 1507497)) (node (lf 1531287651155091538) (lf 134150351650828) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 9445854497302812229816) (lf 103361341259824) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 927848737165393964)))) (node (node (node (node (lf 1335443) (lf 14630469699) (lf 1335443) (lf 1335443)) (node (lf 59926672416811) (lf 105014501736486) (lf 59926672416811) (lf 59926672416811)) (node (lf 134704470204565) (lf 93465468026892) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 120960775323696) (lf 2072701) (lf 2072701))) (node (node (lf 13892706439) (lf 13825064984) (lf 13892706439) (lf 13892706439)) (node (lf 7852154917) (lf 105015306682418) (lf 7852154917) (lf 7852154917)) (node (lf 16980353181) (lf 115458653700144) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 891816087560699964) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 783720899605282860) (lf 14698127515) (lf 14698127515)) (node (lf 4094009373) (lf 6979420168) (lf 4094009373) (lf 4094009373)) (node (lf 7181262891) (lf 846770192460890148) (lf 7181262891) (lf 7181262891)) (lf 3547567)) (node (node (lf 1466531) (lf 14630518874) (lf 1466531) (lf 1466531)) (node (lf 1663173) (lf 101162317971464) (lf 1663173) (lf 1663173)) (node (lf 139104664576213) (lf 91266444820518) (lf 139104664576213) (lf 139104664576213)) (lf 3277173))) (node (node (node (lf 13355835527) (lf 6715371526736136437776) (lf 13355835527) (lf 13355835527)) (node (lf 12617883818) (lf 108858027065380) (lf 12617883818) (lf 12617883818)) (node (lf 9076798002144061571270) (lf 1098976173398310924) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224522429) (lf 846774593728774194) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10134659219) (lf 9150341751067296202780) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 990899676537126980) (lf 135802102669491) (lf 135802102669491)) (node (lf 942187) (lf 882806691967041592) (lf 942187) (lf 942187)) (node (lf 3490073) (lf 891820485607211076) (lf 3490073) (lf 3490073))) (node (node (lf 121508719730843) (lf 9298140892434703007788) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564859) (lf 134150351650824) (lf 1564859) (lf 1564859)) (node (lf 7584211051) (lf 134148203610148) (lf 7584211051) (lf 7584211051)) (lf 3359055)) (node (node (lf 8486322021408760414342) (lf 1135023662652194900) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695889) (lf 1098986069003108360) (lf 1695889) (lf 1695889)) (node (lf 7986896951) (lf 846770195682263082) (lf 7986896951) (lf 7986896951)) (lf 3473791))) (node (node (node (lf 1138699) (lf 117657408552976) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 909832139229970470) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357961242) (lf 108858631045132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 1098976173398786098) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237015) (lf 8855419025868775440412) (lf 1237015) (lf 1237015)) (node (lf 8120639529) (lf 990902975072010314) (lf 8120639529) (lf 8120639529)) (node (lf 7852597349) (lf 107762072485956) (lf 7852597349) (lf 7852597349)) (node (lf 3260709) (lf 972892981521170502) (lf 3260709) (lf 3260709))) (node (node (lf 188431) (lf 9298276001523035996206) (lf 188431) (lf 188431)) (node (lf 1026937276495052932) (lf 91266444738568) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 70926084186217) (lf 990895278289027108) (lf 70926084186217) (lf 70926084186217)) (lf 3359067)) (node (node (lf 31338833158153) (lf 111057050353672) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410819158163) (lf 1098999263142838280) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872496543863466164280) (lf 882806686598234160) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 13087506460))) (node (node (node (lf 9887652997286160605194) (lf 11274616856) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 91882494582086001678942224) (lf 111063492804656) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 68725987057749) (lf 14496727076) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067569) (lf 9002956965054864048184) (lf 8658067569) (lf 8658067569))) (node (node (lf 1261025489527685128) (lf 113260972589096) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 103916399583387) (lf 7248609375) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040911015) (lf 14496727148) (lf 16040911015) (lf 16040911015)) (node (lf 3211569) (lf 118761349546066) (lf 3211569) (lf 3211569))) (node (node (lf 8191210140627507527822) (lf 138550948364346) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 180324605132808) (lf 6979715080) (lf 180324605132808) (lf 180324605132808)) (node (lf 16443662515) (lf 115455969345572) (lf 16443662515) (lf 16443662515)) (lf 3178857)) (node (node (lf 90068884532266470469812234) (lf 103360468844556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134704738771155) (lf 103358119837708) (lf 134704738771155) (lf 134704738771155)) (node (lf 2056315) (lf 945863679390810160) (lf 2056315) (lf 2056315)) (lf 107213927219244))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 11677491246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 115455096930316) (lf 129205167038635) (lf 129205167038635)) (node (lf 117112149942421) (lf 6979616780) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255135803) (lf 1098986069003108400) (lf 8255135803) (lf 8255135803))) (node (node (lf 1140973575) (lf 92365419511832) (lf 1140973575) (lf 1140973575)) (node (lf 133603213598867) (lf 12818645040) (lf 133603213598867) (lf 133603213598867)) (node (lf 12839492374438441861148) (lf 882796796362391590) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050873) (lf 9003002001051137835064) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269787) (lf 131952670539816) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 9932210184) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8121032807) (lf 9932996712) (lf 8121032807) (lf 8121032807)) (node (lf 3424565) (lf 120960775454812) (lf 3424565) (lf 3424565))) (node (node (lf 2214797329) (lf 138552290541646) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519692063694914) (lf 891810587452260360) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16309182643) (lf 120953259130916) (lf 16309182643) (lf 16309182643)) (lf 3244397))) (node (node (node (lf 2483101701) (lf 16107044931) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964941) (lf 120956211945564) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002017000365523092) (lf 107756703318028) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672658419804) (lf 120953527566384) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 26939175854089) (lf 16107044888) (lf 26939175854089) (lf 26939175854089)) (node (lf 11363716799950966112292) (lf 105015709335608) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 778319) (lf 134150351650864) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 118759873118268) (lf 3178765) (lf 3178765))) (node (node (lf 14698373275) (lf 113261241024556) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021037) (lf 9932505096) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772246187) (lf 97859890708516) (lf 15772246187) (lf 15772246187)) (lf 3342661)) (node (node (lf 88859811120682653817520134) (lf 16643981408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920488879339946054) (lf 945859281344233480) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9298276040563618513108) (lf 846767996659007526) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3449251))) (node (node (node (lf 13745036271623) (lf 8855193839290336739344) (lf 13745036271623) (lf 13745036271623)) (node (lf 1540269) (lf 14496292900) (lf 1540269) (lf 1540269)) (node (lf 136903762043093) (lf 101162317971468) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153060609606779068) (lf 9002893911361545863218) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12013756563) (lf 95667980976156) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 1098986069003329604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876163) (lf 1098979474081218616) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 990910678431400004) (lf 3473693) (lf 3473693))) (node (node (lf 846764701413228692) (lf 116559910174766) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 581699) (lf 103358119837704) (lf 581699) (lf 581699)) (node (lf 16175194347) (lf 1098976173398310948) (lf 16175194347) (lf 16175194347)) (lf 3539279)) (node (node (lf 22542605918217) (lf 9298239996915272777818) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834460741651) (lf 118760812396552) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130743) (lf 118758665191466) (lf 16712130743) (lf 16712130743)) (lf 10939924496))) (node (node (node (lf 11476787339) (lf 138548129792016) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365777) (lf 882810541734133802) (lf 26941189365777) (lf 26941189365777)) (node (lf 8191345281055680184474) (lf 134154915053580) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 7305793459875714990136) (lf 2105535) (lf 2105535))) (node (node (lf 3691175955) (lf 7600833269868454576168) (lf 3691175955) (lf 3691175955)) (node (lf 16644513974) (lf 1098989367538212938) (lf 16644513974) (lf 16644513974)) (node (lf 7315693605) (lf 108861584146502) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 990900776652734534) (lf 3309863) (lf 3309863))) (node (node (lf 1319055) (lf 12214599734) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 93465468026888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13577312605488510992432) (lf 118760409694244) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3375457)) (node (node (lf 57727649128457) (lf 12818645000) (lf 57727649128457) (lf 57727649128457)) (node (lf 8929206032956583854226) (lf 9932505100) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775325369) (lf 101162049536048) (lf 136905775325369) (lf 136905775325369)) (lf 819749701120606252)))) (node (node (node (node (lf 1335429) (lf 13087752250) (lf 1335429) (lf 1335429)) (node (lf 8633913991695816810658) (lf 12818645004) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 121510599237781) (lf 118758396182540) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980598971) (lf 108858899480624) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956875) (lf 11543085080) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376418857106) (lf 134148203995184) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733455517) (lf 93468420866090) (lf 121510733455517) (lf 121510733455517)) (node (lf 3162371) (lf 7748515319844572790844) (lf 3162371) (lf 3162371))) (node (node (lf 6107144219) (lf 9298122875837170237480) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 97859890413576) (lf 1548349) (lf 1548349)) (node (lf 8121098345) (lf 828753594659684388) (lf 8121098345) (lf 8121098345)) (node (lf 3506487) (lf 134154915053676) (lf 3506487) (lf 3506487))) (node (node (lf 10805805200) (lf 131955623329876) (lf 10805805200) (lf 10805805200)) (node (lf 14698537163) (lf 846777889042399240) (lf 14698537163) (lf 14698537163)) (node (lf 68727597867093) (lf 134148204068900) (lf 68727597867093) (lf 68727597867093)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 16913031292) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350157) (lf 9932996703) (lf 33538393350157) (lf 33538393350157)) (node (lf 12618104422856248573974) (lf 120952453464076) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852565098911132447113276) (lf 134148204101680) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10035172900632860393480) (lf 119853210615832) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 990895278490615868) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585337444088922204) (lf 891810592686915634) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3326221) (lf 9003002003250161090620) (lf 3326221) (lf 3326221))) (node (node (lf 10478164982626875817996) (lf 11543511084) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 138551150198956) (lf 107762072190984) (lf 138551150198956) (lf 138551150198956)) (node (lf 13429788193594314408036) (lf 108856349163556) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3457353)) (node (node (lf 100616656707719) (lf 138555109113976) (lf 100616656707719) (lf 100616656707719)) (node (lf 16040714443) (lf 103361341259784) (lf 16040714443) (lf 16040714443)) (node (lf 1135041812513980628) (lf 846770192460939306) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 3391869))) (node (node (node (lf 1677795333) (lf 95667175669776) (lf 1677795333) (lf 1677795333)) (node (lf 91277957943850287122137102) (lf 7248535588) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16644776150) (lf 103361341259788) (lf 16644776150) (lf 16644776150)) (node (lf 1056887) (lf 909824988512075826) (lf 1056887) (lf 1056887))) (node (node (lf 117108525670533) (lf 116558702215196) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 118760544133190) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 103364025974844) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 990899677141106756) (lf 3408159) (lf 3408159))) (node (node (lf 990895282853224596) (lf 131953073193006) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1630403) (lf 6979616776) (lf 1630403) (lf 1630403)) (node (lf 16040943823) (lf 118759604289572) (lf 16040943823) (lf 16040943823)) (lf 3391829)) (node (node (lf 57727649128487) (lf 9932890120) (lf 57727649128487) (lf 57727649128487)) (node (lf 102158438020456222141603906) (lf 990907372917112840) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 882803388063301680) (lf 16577781943) (lf 16577781943)) (lf 94568939094040))) (node (node (node (lf 909820593553129611) (lf 927827290380009496) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 62125695688721) (lf 990885382885965866) (lf 62125695688721) (lf 62125695688721)) (node (lf 1810525) (lf 9932505124) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 882806689014251576) (lf 2023663) (lf 2023663))) (node (node (lf 14429642899) (lf 9150359772062875484200) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 120960775348316) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 1098989369685868618) (lf 16443547845) (lf 16443547845)) (node (lf 3244331) (lf 1098997069891141706) (lf 3244331) (lf 3244331))) (node (node (lf 1269903) (lf 927841585239539766) (lf 1269903) (lf 1269903)) (node (lf 1035941177349128326) (lf 103358119936008) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17181843694) (lf 118760543928356) (lf 17181843694) (lf 17181843694)) (lf 3490145)) (node (node (lf 1384614) (lf 9932890124) (lf 1384614) (lf 1384614)) (node (lf 64327672045651) (lf 14496727052) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956054201) (lf 118759872757808) (lf 141303956054201) (lf 141303956054201)) (lf 11543273516)))) (node (node (node (node (lf 1335431) (lf 14228676692) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 134148203995148) (lf 1417261) (lf 1417261)) (node (lf 134705007206597) (lf 846770192460890124) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846250171) (lf 990907372917112880) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745222795) (lf 12214255640) (lf 11745222795) (lf 11745222795)) (node (lf 7852204083) (lf 909832140035276850) (lf 7852204083) (lf 7852204083)) (node (lf 16980353237) (lf 107762072191024) (lf 16980353237) (lf 16980353237)) (node (lf 3252619) (lf 972886383780216892) (lf 3252619) (lf 3252619))) (node (node (lf 10537361555) (lf 1116985074618466344) (lf 10537361555) (lf 10537361555)) (node (lf 33539064438813) (lf 108856348868616) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925227) (lf 91266713174052) (lf 1925227) (lf 1925227)) (lf 3506491)) (node (node (lf 417827) (lf 131955757547606) (lf 417827) (lf 417827)) (node (lf 14698504331) (lf 118759604289544) (lf 14698504331) (lf 14698504331)) (node (lf 112434676557187077582389332) (lf 882796790993518630) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3482023))) (node (node (node (lf 4764803079) (lf 954842291477086224) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723173) (lf 107764957872164) (lf 59927477723173) (lf 59927477723173)) (node (lf 135804250415303) (lf 828760191729549324) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067049149) (lf 9002839868166017318962) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10035244966473436856328) (lf 6346436651858344083484) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 93696104730989123407757334) (lf 909834883244310596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585337444088922144) (lf 97866467868722) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3375385) (lf 7748524331441874059332) (lf 3375385) (lf 3375385))) (node (node (lf 10478164998020239958028) (lf 927836087681400876) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516155) (lf 120956211920904) (lf 516155) (lf 516155)) (node (lf 13429788191944845590572) (lf 120952453464100) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260747)) (node (node (lf 6715398561535624495238) (lf 1117005965339394126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405532717255) (lf 990899676335603720) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147495) (lf 93465736511530) (lf 8121147495) (lf 8121147495)) (lf 3539325))) (node (node (node (lf 2751602697) (lf 102264245534736) (lf 2751602697) (lf 2751602697)) (node (lf 131403384971407) (lf 860288695038050342) (lf 131403384971407) (lf 131403384971407)) (node (lf 67626072694859) (lf 107759387836428) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007727) (lf 1098997068280528946) (lf 1007727) (lf 1007727))) (node (node (lf 116558232961156) (lf 131951865233436) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120639543) (lf 945866978798223434) (lf 8120639543) (lf 8120639543)) (node (lf 8929278100447367282850) (lf 945863683820109892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 1098986069003436100) (lf 3178789) (lf 3178789))) (node (node (lf 778273) (lf 9150512897748741242926) (lf 778273) (lf 778273)) (node (lf 11953940565910645915652) (lf 828753594659684360) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040714415) (lf 1098979471933243428) (lf 16040714415) (lf 16040714415)) (lf 3424599)) (node (node (lf 31339370061861) (lf 107758515421192) (lf 31339370061861) (lf 31339370061861)) (node (lf 133605092925651) (lf 14496399368) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528306077753) (lf 97863783039024) (lf 66528306077753) (lf 66528306077753)) (lf 548888))) (node (node (node (lf 24740957921293) (lf 1134992876326060056) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695639569) (lf 107764957872176) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725718605909) (lf 107762072191012) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445859000902036996286) (lf 891813888537444408) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 963870385950048390) (lf 100066832859176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399648939) (lf 120959097733212) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047274535) (lf 1098993767732379730) (lf 7047274535) (lf 7047274535)) (node (lf 3457327) (lf 1098989367538319434) (lf 3457327) (lf 3457327))) (node (node (lf 1564823) (lf 119859250413626) (lf 1564823) (lf 1564823)) (node (lf 4765294601) (lf 115454224236552) (lf 4765294601) (lf 4765294601)) (node (lf 16577896691) (lf 111057654333476) (lf 16577896691) (lf 16577896691)) (lf 3228003)) (node (node (lf 1400875) (lf 12818186252) (lf 1400875) (lf 1400875)) (node (lf 1531287651155091524) (lf 93461307228172) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 1121531563521802424) (lf 1098981670956531760) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 963864889196724268)))) (node (node (node (node (lf 1597587) (lf 14631329882) (lf 1597587) (lf 1597587)) (node (lf 33538124898341) (lf 12819005488) (lf 33538124898341) (lf 33538124898341)) (node (lf 9003002018649834406084) (lf 93465736462348) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329366109) (lf 14496366640) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892968591) (lf 14227767320) (lf 13892968591) (lf 13892968591)) (node (lf 4094107685) (lf 105015306715186) (lf 4094107685) (lf 4094107685)) (node (lf 1135028616763703452) (lf 14496727088) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3318163) (lf 972888582803505212) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 100067101294636) (lf 12550627475) (lf 12550627475)) (node (lf 8389107757) (lf 7247855624) (lf 8389107757) (lf 8389107757)) (node (lf 16040943819) (lf 891806189405683748) (lf 16040943819) (lf 16040943819)) (lf 3178821)) (node (node (lf 3020234789) (lf 131956025983066) (lf 3020234789) (lf 3020234789)) (node (lf 1810635) (lf 1098979471933243400) (lf 1810635) (lf 1810635)) (node (lf 139104933028069) (lf 91266713255974) (lf 139104933028069) (lf 139104933028069)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 6862945479326081286160) (lf 11208417415) (lf 11208417415)) (node (lf 12617883818) (lf 111063492804644) (lf 12617883818) (lf 12617883818)) (node (lf 8191327264458147414166) (lf 882806686598234124) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664395965) (lf 9002857882564526833714) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10403094675) (lf 94568469331996) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 107764958167108) (lf 101717107859607) (lf 101717107859607)) (node (lf 106994141370981130044981282) (lf 909828289731313720) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522841) (lf 9002902928456405270596) (lf 3522841) (lf 3522841))) (node (node (lf 103914654638229) (lf 1135001672419639340) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564855) (lf 91262015537160) (lf 1564855) (lf 1564855)) (node (lf 7584211047) (lf 828760191729549348) (lf 7584211047) (lf 7584211047)) (lf 3408207)) (node (node (lf 8486322024707295297670) (lf 981902372954128470) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1974417) (lf 118760543928328) (lf 1974417) (lf 1974417)) (node (lf 7986667575) (lf 7305793452179133595690) (lf 7986667575) (lf 7986667575)) (lf 3506559))) (node (node (node (lf 2885787659) (lf 119856431841296) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260750) (lf 105014501376038) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357895706) (lf 108858899480588) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105595) (lf 7231970454783723536440) (lf 2105595) (lf 2105595))) (node (node (lf 1677910035) (lf 1080949679992864796) (lf 1677910035) (lf 1677910035)) (node (lf 8120639513) (lf 111063493050442) (lf 8120639513) (lf 8120639513)) (node (lf 7047258181) (lf 1098986071150985284) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 990910678565617734) (lf 3309861) (lf 3309861))) (node (node (lf 778255) (lf 113261912113206) (lf 778255) (lf 778255)) (node (lf 1630279) (lf 91266713174024) (lf 1630279) (lf 1630279)) (node (lf 62129722695729) (lf 103361072824356) (lf 62129722695729) (lf 62129722695729)) (lf 3391835)) (node (node (lf 57728185999397) (lf 115455096930312) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361377491) (lf 7248609288) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259417144) (lf 891813885987192880) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 11275624488))) (node (node (node (lf 9887652997285959254020) (lf 927833887449874456) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466419) (lf 111057050353712) (lf 1466419) (lf 1466419)) (node (lf 53332555767837) (lf 120956211920932) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067553) (lf 990910677626093624) (lf 8658067553) (lf 8658067553))) (node (node (lf 1261038684137005078) (lf 116559507521576) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 138001394393259) (lf 134153237332072) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577781959) (lf 134154915315828) (lf 16577781959) (lf 16577781959)) (node (lf 3244337) (lf 1098997070428012626) (lf 3244337) (lf 3244337))) (node (node (lf 1318945) (lf 116562057658446) (lf 1318945) (lf 1318945)) (node (lf 180326886850568) (lf 7248150536) (lf 180326886850568) (lf 180326886850568)) (node (lf 16577880275) (lf 120960775323684) (lf 16577880275) (lf 16577880275)) (lf 3211625)) (node (node (lf 102816082665643) (lf 107764957872140) (lf 102816082665643) (lf 102816082665643)) (node (lf 119311307530389) (lf 107756703219724) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389615731) (lf 118760409694256) (lf 8389615731) (lf 8389615731)) (lf 1135001675037114412))))) (node (node (node (node (node (lf 1106053) (lf 13087653934) (lf 1106053) (lf 1106053)) (node (lf 102816082649227) (lf 14497079308) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704470319253) (lf 7248052236) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599027) (lf 909835981346619440) (lf 16980599027) (lf 16980599027))) (node (node (lf 3154255887) (lf 1080956277062172696) (lf 3154255887) (lf 3154255887)) (node (lf 837769598262853778) (lf 12818677808) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12839492372788973043740) (lf 945847191145693222) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249050865) (lf 101162318364728) (lf 17249050865) (lf 17249050865))) (node (node (lf 1946378259) (lf 136350717116456) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150620029082) (lf 2416017416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 62129454227497) (lf 134150351650920) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506485) (lf 1098999269853921372) (lf 3506485) (lf 3506485))) (node (node (lf 6509830169) (lf 117661971955796) (lf 6509830169) (lf 6509830169)) (node (lf 12175256455500754599946) (lf 118759201587208) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9224480056519836713138) (lf 120953527566372) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3260781))) (node (node (node (lf 4630585349) (lf 16107724912) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350181) (lf 12819005544) (lf 33538393350181) (lf 33538393350181)) (node (lf 9003002018649834291348) (lf 108856349163532) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 114852675792889672658419772) (lf 1098999263142838320) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 26939175837705) (lf 16643981336) (lf 26939175837705) (lf 26939175837705)) (node (lf 1387172460931514418) (lf 101162049855544) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1827035) (lf 828760197903614002) (lf 1827035) (lf 1827035)) (node (lf 3195149) (lf 118759873151036) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 116559775957036) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 97866467393544) (lf 139100906021021) (lf 139100906021021)) (node (lf 1126030764498567338) (lf 101158828245028) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3162439)) (node (node (lf 100617059377319) (lf 16912449632) (lf 100617059377319) (lf 100617059377319)) (node (lf 12322920488879339945998) (lf 118759872757768) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135043461982863588) (lf 972888581327110182) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3506553))) (node (node (node (lf 22541129293831) (lf 94567664025616) (lf 22541129293831) (lf 22541129293831)) (node (lf 1433647) (lf 120952655151140) (lf 1433647) (lf 1433647)) (node (lf 14564376788) (lf 1098979471933243404) (lf 14564376788) (lf 14564376788)) (node (lf 1139548161054572732) (lf 972886383109128242) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14161436819) (lf 100066027552796) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 909835989198389318) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876131) (lf 882808890990297148) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 118760409989188) (lf 3490077) (lf 3490077))) (node (node (lf 990879889489084564) (lf 117659421818926) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 614467) (lf 107756703219720) (lf 614467) (lf 614467)) (node (lf 16175194343) (lf 846777889042399268) (lf 16175194343) (lf 16175194343)) (lf 3227987)) (node (node (lf 57727112241189) (lf 1135039055815114848) (lf 57727112241189) (lf 57727112241189)) (node (lf 63228026200147) (lf 111057654333448) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880279) (lf 93465736970282) (lf 16577880279) (lf 16577880279)) (lf 9664225296))) (node (node (node (lf 13624270987) (lf 981863890047156240) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 882798991828877354) (lf 62125695688749) (lf 62125695688749)) (node (lf 9224371956933029675162) (lf 120953259130892) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 7748515317645549535288) (lf 2056439) (lf 2056439))) (node (node (lf 5838659603) (lf 7822194198753371848744) (lf 5838659603) (lf 5838659603)) (node (lf 136351858475176) (lf 990907373118521426) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852564549) (lf 1098987170662613062) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 108858899759174) (lf 3326247) (lf 3326247))) (node (node (lf 1564833) (lf 131953610063926) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 93465736462344) (lf 127008023109831) (lf 127008023109831)) (node (lf 13577380161132323242032) (lf 107759119400996) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3408225)) (node (node (lf 57728185999369) (lf 12818677768) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206034056095482002) (lf 97866467393548) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283609) (lf 101162317971504) (lf 141303956283609) (lf 141303956283609)) (lf 878301994438541356)))) (node (node (node (node (lf 1597573) (lf 13826023502) (lf 1597573) (lf 1597573)) (node (lf 8633859947400709554314) (lf 6980100108) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134704738771141) (lf 91266713174028) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315739) (lf 118760812396592) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956871) (lf 1135001672419213336) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 882810542271004722) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980353243) (lf 97866467393584) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 972885284268572732) (lf 3187075) (lf 3187075))) (node (node (lf 3959644179) (lf 981877084186689576) (lf 3959644179) (lf 3959644179)) (node (lf 4094124077) (lf 101158827950088) (lf 4094124077) (lf 4094124077)) (node (lf 7584161833) (lf 846767993437601828) (lf 7584161833) (lf 7584161833)) (node (lf 3522871) (lf 1098999263142936668) (lf 3522871) (lf 3522871))) (node (node (lf 303139) (lf 136353669906516) (lf 303139) (lf 303139)) (node (lf 15772278987) (lf 882806686598234120) (lf 15772278987) (lf 15772278987)) (node (lf 8389599349) (lf 134148204101668) (lf 8389599349) (lf 8389599349)) (lf 3375473))) (node (node (node (lf 13221666949) (lf 756683904919994384) (lf 13221666949) (lf 13221666949)) (node (lf 59927477755949) (lf 105014500835364) (lf 59927477755949) (lf 59927477755949)) (node (lf 119311441748167) (lf 6979715084) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792886373586534460) (lf 6936804531906789441586) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10035244958226898321416) (lf 1135026961187029016) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 65424767508519) (lf 891820491177246788) (lf 65424767508519) (lf 65424767508519)) (node (lf 1585320401457348640) (lf 118759202390066) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3440913) (lf 103361341620284) (lf 3440913) (lf 3440913))) (node (node (lf 10478164998020239958042) (lf 131952938975276) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 138551150198940) (lf 108861583835144) (lf 138551150198940) (lf 138551150198940)) (node (lf 110016824881924623630630956) (lf 111055640854564) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3539273)) (node (node (lf 127005875314855) (lf 9298113889528636407886) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893197967) (lf 1098981670956531720) (lf 13893197967) (lf 13893197967)) (node (lf 1135043461982748884) (lf 882798990016774186) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 3416479))) (node (node (node (lf 2751537157) (lf 7895990169053459496976) (lf 2751537157) (lf 2751537157)) (node (lf 91277957943849737030778894) (lf 134148203995172) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16644776148) (lf 891820483057057804) (lf 16644776148) (lf 16644776148)) (node (lf 1056879) (lf 9002920932959310135346) (lf 1056879) (lf 1056879))) (node (node (lf 85771907383428) (lf 117658213859356) (lf 85771907383428) (lf 85771907383428)) (node (lf 1515577) (lf 990900776048754758) (lf 1515577) (lf 1515577)) (node (lf 1892515) (lf 103364026007612) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 990899677409542212) (lf 3440927) (lf 3440927))) (node (node (lf 270363) (lf 136351119769646) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 7248052232) (lf 1663171) (lf 1663171)) (node (lf 16040943791) (lf 990893079265738788) (lf 16040943791) (lf 16040943791)) (lf 3424597)) (node (node (lf 31338833174537) (lf 12818087944) (lf 31338833174537) (lf 31338833174537)) (node (lf 102157552558725185994768402) (lf 1098993765584617480) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 909824986230177840) (lf 16577650871) (lf 16577650871)) (lf 107213926793240))) (node (node (node (lf 15944059559947) (lf 981870486713761816) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941055115281) (lf 105014769811498) (lf 26941055115281) (lf 26941055115281)) (node (lf 53332555817045) (lf 97866467393572) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023615) (lf 882806689282687032) (lf 2023615) (lf 2023615))) (node (node (lf 12282159239) (lf 9297933724652820332584) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 14497079404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16376438980) (lf 118761349873746) (lf 16376438980) (lf 16376438980)) (node (lf 3309867) (lf 990902975675990090) (lf 3309867) (lf 3309867))) (node (node (lf 1564827) (lf 981884780768084022) (lf 1564827) (lf 1564827)) (node (lf 1035945575395639430) (lf 107756703318024) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852679251) (lf 108858631045156) (lf 7852679251) (lf 7852679251)) (lf 3514795)) (node (node (lf 12349415590) (lf 6375637004) (lf 12349415590) (lf 12349415590)) (node (lf 64327135158341) (lf 9932963852) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315284696) (lf 990895278289027120) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 13087637548)))) (node (node (node (node (lf 1597575) (lf 14362894422) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 12819005476) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330671253) (lf 891806189405683724) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846119099) (lf 115455700910128) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706443) (lf 1080963973643681816) (lf 13892706443) (lf 13892706443)) (node (lf 4094058533) (lf 118760075051058) (lf 4094058533) (lf 4094058533)) (node (lf 14832803997) (lf 108861583835184) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 8117459208518689669180) (lf 3260675) (lf 3260675))) (node (node (lf 10537361547) (lf 9150666016837537234984) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860077) (lf 14495612936) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315742795) (lf 93461709930532) (lf 7315742795) (lf 7315742795)) (lf 3522875)) (node (node (lf 1368227) (lf 136353804124246) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 990893079265738760) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104933028083) (lf 891803990382477350) (lf 139104933028083) (lf 139104933028083)) (lf 3506545))) (node (node (node (lf 4765048839) (lf 85771570872336) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 107758515421220) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441649815) (lf 118759201587212) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719069) (lf 972880885550907442) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10738606222) (lf 6862945485923151052828) (lf 10738606222) (lf 10738606222)) (node (lf 101717107957927) (lf 945863680263340100) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 1098976175546335282) (lf 876645) (lf 876645)) (node (lf 3408153) (lf 972886384317087812) (lf 3408153) (lf 3408153))) (node (node (lf 103914386186389) (lf 963864884700430380) (lf 103914386186389) (lf 103914386186389)) (node (lf 516151) (lf 9932963848) (lf 516151) (lf 516151)) (node (lf 13429788193594314358828) (lf 6979715108) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3293515)) (node (node (lf 8486322024707362447522) (lf 1135020364117311566) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092016033906830) (lf 107759119400968) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 1098971775351783466) (lf 8121147479) (lf 8121147479)) (lf 3359103))) (node (node (node (lf 2751668233) (lf 113259361976336) (lf 2751668233) (lf 2751668233)) (node (lf 131403384938639) (lf 860290894061338662) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033349713947) (lf 118760543928332) (lf 50033349713947) (lf 50033349713947)) (node (lf 974959) (lf 9003001997752602951730) (lf 974959) (lf 974959))) (node (node (lf 954848892909928580) (lf 136349911810076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136281) (lf 118760813355082) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876069) (lf 118760410349636) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 972888583474593862) (lf 3195173) (lf 3195173))) (node (node (lf 221207) (lf 1116988373153349678) (lf 221207) (lf 221207)) (node (lf 15369674949) (lf 945847186716147720) (lf 15369674949) (lf 15369674949)) (node (lf 8855513644349823500462) (lf 891816085010481188) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473751)) (node (node (lf 26940786647049) (lf 108864469516296) (lf 26940786647049) (lf 26940786647049)) (node (lf 118211795902611) (lf 134154915053576) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710259515496) (lf 1098976173398310960) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1597464))) (node (node (node (lf 9887580933094851559428) (lf 774711497837576216) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11215841098488869093392) (lf 107758515421232) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51133398294557) (lf 108861583835172) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105473) (lf 972888582535069752) (lf 2105473) (lf 2105473))) (node (node (lf 31338296188937) (lf 9150404808059149271080) (lf 31338296188937) (lf 31338296188937)) (node (lf 103916399648923) (lf 120953527591004) (lf 103916399648923) (lf 103916399648923)) (node (lf 6912794663) (lf 120960775782492) (lf 6912794663) (lf 6912794663)) (node (lf 3506479) (lf 990910679370924114) (lf 3506479) (lf 3506479))) (node (node (lf 1564815) (lf 12483035194) (lf 1564815) (lf 1564815)) (node (lf 7047012361) (lf 14495907848) (lf 7047012361) (lf 7047012361)) (node (lf 16846332147) (lf 111057922768932) (lf 16846332147) (lf 16846332147)) (lf 3309923)) (node (node (lf 32438747504683) (lf 105015306240012) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510599237843) (lf 3221520396) (lf 121510599237843) (lf 121510599237843)) (node (lf 1153058410315055288) (lf 891820483057057840) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 963877534184423468)))) (node (node (node (node (lf 7158066364012550996100) (lf 1335392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 111060607295562) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117540287063797563540) (lf 97859890708492) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329366077) (lf 14496399408) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7600842263877932630150) (lf 14362001432) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852236857) (lf 891813887665029176) (lf 7852236857) (lf 7852236857)) (node (lf 794719) (lf 120956211920944) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 909830485801779260) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 7896026213243641315372) (lf 14698111123) (lf 14698111123)) (node (lf 8389107741) (lf 134148203315208) (lf 8389107741) (lf 8389107741)) (node (lf 16040943787) (lf 118758664650788) (lf 16040943787) (lf 16040943787)) (lf 3227973)) (node (node (lf 88255274378863047984037892) (lf 136354072559706) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1810629) (lf 882808885621522440) (lf 1810629) (lf 1810629)) (node (lf 139104933028053) (lf 1098969576328527910) (lf 139104933028053) (lf 139104933028053)) (lf 3375481))) (node (node (node (lf 13355901063) (lf 92368640737296) (lf 13355901063) (lf 13355901063)) (node (lf 1417386) (lf 111057050353700) (lf 1417386) (lf 1417386)) (node (lf 9076798002144061571222) (lf 891813885987192844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153060609606975708) (lf 7305793456577180106802) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12013707411) (lf 8043555121041219354652) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 107759119622212) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892581) (lf 990893083024130104) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 909834883848290372) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682645) (lf 100067235512366) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564847) (lf 93461307228168) (lf 1564847) (lf 1564847)) (node (lf 7584211023) (lf 846774590507466788) (lf 7584211023) (lf 7584211023)) (lf 3440975)) (node (node (lf 1384489) (lf 1135024762163822678) (lf 1384489) (lf 1384489)) (node (lf 16107815056) (lf 990900775847247880) (lf 16107815056) (lf 16107815056)) (node (lf 16712130803) (lf 882798992432857130) (lf 16712130803) (lf 16712130803)) (lf 1597475))) (node (node (node (lf 5033271307) (lf 9664462864) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664227982) (lf 105014501408806) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407855819) (lf 111057654333452) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105591) (lf 846777891995222072) (lf 2105591) (lf 2105591))) (node (node (lf 1677910023) (lf 9298239962830412316700) (lf 1677910023) (lf 1677910023)) (node (lf 66524279021593) (lf 111057654505546) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047258149) (lf 118760544567366) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 118760544206918) (lf 3326245) (lf 3326245))) (node (node (lf 86441664369572614215221262) (lf 116560447045686) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5839118407) (lf 93461709930504) (lf 5839118407) (lf 5839118407)) (node (lf 70926084186161) (lf 103361341259812) (lf 70926084186161) (lf 70926084186161)) (lf 3244381)) (node (node (lf 57727112224777) (lf 14496292872) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605092909203) (lf 134148204068872) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710125199416) (lf 909828284765110320) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 13087604776))) (node (node (node (lf 9887652997286160605188) (lf 954855485616750616) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3959873587) (lf 14497079344) (lf 3959873587) (lf 3959873587)) (node (lf 68725987057693) (lf 9932963876) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034801) (lf 118759604682808) (lf 8658034801) (lf 8658034801))) (node (node (lf 1261038683667218440) (lf 117659019165736) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 102816351084699) (lf 134148204068959) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781927) (lf 120956212019292) (lf 16577781927) (lf 16577781927)) (node (lf 3309873) (lf 990907373722501202) (lf 3309873) (lf 3309873))) (node (node (lf 2214830105) (lf 13825212494) (lf 2214830105) (lf 2214830105)) (node (lf 180326886834184) (lf 134148203610120) (lf 180326886834184) (lf 180326886834184)) (node (lf 16577880243) (lf 14496366628) (lf 16577880243) (lf 16577880243)) (lf 3228009)) (node (node (lf 96218878664843) (lf 107758515421196) (lf 96218878664843) (lf 96218878664843)) (node (lf 134705007206611) (lf 108856349065228) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615707) (lf 990899676335603760) (lf 8389615707) (lf 8389615707)) (lf 1135014320024813612))))) (node (node (node (node (node (lf 1138821) (lf 13087719478) (lf 1138821) (lf 1138821)) (node (lf 129205167055019) (lf 14496292876) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510599237829) (lf 134148203511820) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980599019) (lf 118760543928368) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301739535) (lf 1116985074618007576) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620322978) (lf 7248535600) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14832853205) (lf 91269398069286) (lf 14832853205) (lf 14832853205)) (node (lf 17249018097) (lf 1098979471933636664) (lf 17249018097) (lf 17249018097))) (node (node (lf 1946378251) (lf 138549740404776) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150619963546) (lf 93461307031560) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8121032805) (lf 134150351650924) (lf 8121032805) (lf 8121032805)) (node (lf 3359031) (lf 14496399464) (lf 3359031) (lf 3359031))) (node (node (lf 6509830161) (lf 119860995244116) (lf 6509830161) (lf 6509830161)) (node (lf 12175328513094792527882) (lf 97863514603528) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007157) (lf 1098999263142838308) (lf 2007157) (lf 2007157)) (lf 3309933))) (node (node (node (lf 2483134469) (lf 16644595832) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 9932963935) (lf 26941055082509) (lf 26941055082509)) (node (lf 12617996332616565440534) (lf 111055640854540) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 114852675792889672658288700) (lf 7248609328) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 26940249612301) (lf 16912449560) (lf 26940249612301) (lf 26940249612301)) (node (lf 1387172460931514404) (lf 882808887433527356) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 1827031) (lf 846774596413128754) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 1098997068951617596) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569869) (lf 117659287601196) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905906333) (lf 101165002326024) (lf 139100905906333) (lf 139100905906333)) (node (lf 68727060930661) (lf 103358119936036) (lf 68727060930661) (lf 68727060930661)) (lf 3293511)) (node (node (lf 96218610196615) (lf 136355548954736) (lf 96218610196615) (lf 96218610196615)) (node (lf 12322920488879339913230) (lf 990895278289027080) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135043461982863572) (lf 118758396723238) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3187075))) (node (node (node (lf 1140924423) (lf 8855211853688846254096) (lf 1140924423) (lf 1140924423)) (node (lf 26941189349415) (lf 12818645028) (lf 26941189349415) (lf 26941189349415)) (node (lf 136354006221012) (lf 118759872757772) (lf 136354006221012) (lf 136354006221012)) (node (lf 1153060609204125884) (lf 891810589734125618) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 7748434236364146507923) (lf 102265050841116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 909835982755938374) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 909830488754569276) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 118760410021956) (lf 3522845) (lf 3522845))) (node (node (lf 990895282853224602) (lf 119858445107246) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 680003) (lf 108856349065224) (lf 680003) (lf 680003)) (node (lf 16175194319) (lf 882806686598234148) (lf 16175194319) (lf 16175194319)) (lf 3277139)) (node (node (lf 31339370061863) (lf 6375440392) (lf 31339370061863) (lf 31339370061863)) (node (lf 63228026216531) (lf 111057922768904) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 828760191729549360) (lf 16577880247) (lf 16577880247)) (lf 13087408144))) (node (node (node (lf 11476885643) (lf 783712100156669976) (lf 11476885643) (lf 11476885643)) (node (lf 26941189333009) (lf 891817740988891178) (lf 26941189333009) (lf 26941189333009)) (node (lf 9224371956933029609626) (lf 7248609292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 972885284000137272) (lf 2056431) (lf 2056431))) (node (node (lf 5838921751) (lf 774711501327269928) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475176) (lf 115461539561554) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852564517) (lf 118760813002826) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 1098987168515031110) (lf 3162411) (lf 3162411))) (node (node (lf 1826977) (lf 136351656640566) (lf 1826977) (lf 1826977)) (node (lf 1035945575865442498) (lf 97859890708488) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13577380161132323209264) (lf 107759387836452) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3440993)) (node (node (lf 12349415590) (lf 134153237331976) (lf 12349415590) (lf 12349415590)) (node (lf 1744981) (lf 101165002326028) (lf 1744981) (lf 1744981)) (node (lf 141303956283577) (lf 1098979471933243440) (lf 141303956283577) (lf 141303956283577)) (lf 11543085091)))) (node (node (node (node (lf 1138823) (lf 14227767331) (lf 1138823) (lf 1138823)) (node (lf 8633913990596238000266) (lf 12818677772) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311307415701) (lf 93461709930508) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846315707) (lf 111057654333488) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745239183) (lf 11677319192) (lf 11745239183) (lf 11745239183)) (node (lf 4094107699) (lf 882803389875388466) (lf 4094107699) (lf 4094107699)) (node (lf 14832853149) (lf 101165002326064) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 882808888037507132) (lf 3219847) (lf 3219847))) (node (node (lf 3959644171) (lf 9150566937645734903848) (lf 3959644171) (lf 3959644171)) (node (lf 4094124061) (lf 103358119641096) (lf 4094124061) (lf 4094124061)) (node (lf 8121032745) (lf 118758396182564) (lf 8121032745) (lf 8121032745)) (node (lf 3359035) (lf 134148204101736) (lf 3359035) (lf 3359035))) (node (node (lf 319523) (lf 138552693194836) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 891813885987192840) (lf 13893197963) (lf 13893197963)) (node (lf 8121131093) (lf 6936741474914936373286) (lf 8121131093) (lf 8121131093)) (lf 3441009))) (node (node (node (lf 13154549893) (lf 774698303697911824) (lf 13154549893) (lf 13154549893)) (node (lf 59926672416781) (lf 12818186276) (lf 59926672416781) (lf 59926672416781)) (node (lf 135804250415315) (lf 7248150540) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245789) (lf 8117396152626348228658) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10035244966473436872716) (lf 138546787385368) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 93694038668630720082395158) (lf 891820484734795844) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12987084341976450695200) (lf 990889784489246770) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3457297) (lf 1098981670956892220) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280076) (lf 136350985551916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135011022429847708) (lf 115458653700104) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 13429734148749317144620) (lf 115454224236580) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3162443)) (node (node (lf 100617059360903) (lf 963883576398102606) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714439) (lf 945863679390810120) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 118758664699946) (lf 2023543) (lf 2023543)) (lf 3441021))) (node (node (node (lf 22541666230281) (lf 8855220860888101011472) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218744414351) (lf 860280998456541222) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 945863679390810124) (lf 1794139) (lf 1794139)) (node (lf 1056863) (lf 990910677223440434) (lf 1056863) (lf 1056863))) (node (node (lf 954848892909928580) (lf 119857237147676) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655849) (lf 108864469794886) (lf 3825655849) (lf 3825655849)) (node (lf 1990891) (lf 1098981673104474172) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 107759388131396) (lf 3473695) (lf 3473695))) (node (node (lf 270359) (lf 138550143057966) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 134148203511816) (lf 1728707) (lf 1728707)) (node (lf 16040911055) (lf 101162049536036) (lf 16040911055) (lf 16040911055)) (lf 3539285)) (node (node (lf 57728185999399) (lf 12818186248) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020455122562727954) (lf 120960775323656) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 118759201587248) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 286744))) (node (node (node (lf 24740957888523) (lf 85768349646872) (lf 24740957888523) (lf 24740957888523)) (node (lf 62125695672361) (lf 105014769844266) (lf 62125695672361) (lf 62125695672361)) (node (lf 68725987057755) (lf 101165002326052) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 9002893914660080746552) (lf 1958111) (lf 1958111))) (node (node (lf 14429642887) (lf 95668786282536) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 14496399455) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892455) (lf 990907376675291218) (lf 1892455) (lf 1892455)) (node (lf 3326251) (lf 111057923014730) (lf 3326251) (lf 3326251))) (node (node (lf 1826971) (lf 9150666024534118629430) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 108856349163528) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679219) (lf 108858899480612) (lf 7852679219) (lf 7852679219)) (lf 3539297)) (node (node (lf 12349415590) (lf 105014500835340) (lf 12349415590) (lf 12349415590)) (node (lf 64327672045637) (lf 9932996620) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410315284664) (lf 103361072824368) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 927836092177694764)))) (node (node (node (node (lf 1204363) (lf 14630469667) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 9932890148) (lf 26941055131661) (lf 26941055131661)) (node (lf 134705007206549) (lf 118758664650764) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298289549712696230074) (lf 1098993765584617520) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222791) (lf 12482723864) (lf 11745222791) (lf 11745222791)) (node (lf 7852236851) (lf 990889780932476978) (lf 7852236851) (lf 7852236851)) (node (lf 139103053717661) (lf 111060607123504) (lf 139103053717661) (lf 139103053717661)) (node (lf 3285391) (lf 891816087292264508) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 95669054717996) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 120952453169160) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742763) (lf 828755793682972708) (lf 7315742763) (lf 7315742763)) (lf 3350935)) (node (node (lf 1400995) (lf 138552827412566) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 101162049536008) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905641320661) (lf 990883183661023270) (lf 136905641320661) (lf 136905641320661)) (lf 3539313))) (node (node (node (lf 11208351879) (lf 6346436645261274316816) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 108864469516324) (lf 59927477723149) (lf 59927477723149)) (node (lf 135804116164807) (lf 97863783038988) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719037) (lf 8117414167024857743410) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5570453523) (lf 92369446043676) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 118760409915460) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 846777894948012088) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 8117459212916736180292) (lf 3424537) (lf 3424537))) (node (node (lf 121506572230805) (lf 981879283209945132) (lf 121506572230805) (lf 121506572230805)) (node (lf 516143) (lf 9932996616) (lf 516143) (lf 516143)) (node (lf 1957999) (lf 7248150564) (lf 1957999) (lf 1957999)) (lf 3342667)) (node (node (lf 8486285992611741450374) (lf 963886874932985940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1974479) (lf 107759387836424) (lf 1974479) (lf 1974479)) (node (lf 8121147447) (lf 846770195413827626) (lf 8121147447) (lf 8121147447)) (lf 3383707))) (node (node (node (lf 79790579942186610048679940) (lf 116557896908816) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 855780147877691534) (lf 882796792805621798) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357961290) (lf 990900775847247884) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 909407) (lf 1098976173398753330) (lf 909407) (lf 909407))) (node (node (lf 116558702747780) (lf 138548935098396) (lf 116558702747780) (lf 116558702747780)) (node (lf 3825541145) (lf 118760812568650) (lf 3825541145) (lf 3825541145)) (node (lf 7315726437) (lf 990899680093896772) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 909835983359918150) (lf 3227941) (lf 3227941))) (node (node (lf 221199) (lf 9150666020136072118318) (lf 221199) (lf 221199)) (node (lf 15369543813) (lf 118758396182536) (lf 15369543813) (lf 15369543813)) (node (lf 1974385) (lf 118759872757796) (lf 1974385) (lf 1974385)) (lf 3539287)) (node (node (lf 57727649128485) (lf 111063492804616) (lf 57727649128485) (lf 57727649128485)) (node (lf 133605361361107) (lf 120953259130888) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070710259515448) (lf 846777889042399280) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 10940022812))) (node (node (node (lf 9887652990688889487364) (lf 819747494782369816) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124826914795126824) (lf 108864469516336) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 68725718605853) (lf 111060607123492) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 8117513249515194957880) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330428900450345598984) (lf 102265856147496) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001394393267) (lf 12818677864) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040911047) (lf 14496727144) (lf 16040911047) (lf 16040911047)) (node (lf 3178801) (lf 118761349513298) (lf 3178801) (lf 3178801))) (node (node (lf 1826959) (lf 131953878499386) (lf 1826959) (lf 1826959)) (node (lf 7046995977) (lf 120952453464072) (lf 7046995977) (lf 7046995977)) (node (lf 16443662547) (lf 118761349333028) (lf 16443662547) (lf 16443662547)) (lf 3342691)) (node (node (lf 90068884478223274941366282) (lf 97862910623756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530437) (lf 101158828146700) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058410180837560) (lf 909834881834975280) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 94568939520044)))) (node (node (node (node (lf 1089541) (lf 1597536) (lf 1089541) (lf 1089541)) (node (lf 59926403964965) (lf 115458653806674) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002018649834406036) (lf 101158828245004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329235005) (lf 134154915053616) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1187857) (lf 14630469656) (lf 1187857) (lf 1187857)) (node (lf 7852204069) (lf 118760075100216) (lf 7852204069) (lf 7852204069)) (node (lf 778331) (lf 9932963888) (lf 778331) (lf 778331)) (node (lf 3350935) (lf 945859282820808764) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 819749696624312364) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 9932406792) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846250187) (lf 93465468026916) (lf 16846250187) (lf 16846250187)) (lf 3260741)) (node (node (lf 1368103) (lf 138553095848026) (lf 1368103) (lf 1368103)) (node (lf 14765605060) (lf 891816085010481160) (lf 14765605060) (lf 14765605060)) (node (lf 136905641205973) (lf 9002812839971183280166) (lf 136905641205973) (lf 136905641205973)) (lf 3408249))) (node (node (node (lf 13356032135) (lf 7822176171160722800656) (lf 13356032135) (lf 13356032135)) (node (lf 12617883818) (lf 115455096930340) (lf 12617883818) (lf 12617883818)) (node (lf 9076798002144061472918) (lf 118759604289548) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609606975676) (lf 972885283597484082) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14161191059) (lf 774704904257503260) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 107764958199876) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925349) (lf 101165002719288) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 972892981386952772) (lf 3391773) (lf 3391773))) (node (node (lf 121508719763613) (lf 102266258800686) (lf 121508719763613) (lf 121508719763613)) (node (lf 1597507) (lf 3221520392) (lf 1597507) (lf 1597507)) (node (lf 7584210991) (lf 118759201587236) (lf 7584210991) (lf 7584210991)) (lf 3457359)) (node (node (lf 26940786663461) (lf 1080983764853325914) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 108858899480584) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 891806191687614506) (lf 16712130791) (lf 16712130791)) (lf 878287698908119056))) (node (node (node (lf 5033385995) (lf 131951059927056) (lf 5033385995) (lf 5033385995)) (node (lf 8781505959233624260750) (lf 1098983323579875366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855771) (lf 14496366604) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105583) (lf 846777892263657528) (lf 2105583) (lf 2105583))) (node (node (lf 3691192343) (lf 6862963506918730334248) (lf 3691192343) (lf 3691192343)) (node (lf 136901614297257) (lf 111063493083210) (lf 136901614297257) (lf 136901614297257)) (node (lf 7852630117) (lf 990900779605524550) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 118760544239686) (lf 3162407) (lf 3162407))) (node (node (lf 1319067) (lf 117659958689846) (lf 1319067) (lf 1319067)) (node (lf 6912860231) (lf 882798990016725000) (lf 6912860231) (lf 6912860231)) (node (lf 70926084153393) (lf 1098981670956531748) (lf 70926084153393) (lf 70926084153393)) (lf 3277149)) (node (node (lf 31339370061833) (lf 120959097602056) (lf 31339370061833) (lf 31339370061833)) (node (lf 8929206034056162730178) (lf 134148204101640) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775554777) (lf 118759604289584) (lf 136905775554777) (lf 136905775554777)) (lf 783720904101576748))) (node (node (node (lf 1171471) (lf 963862685005709336) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 120959097602096) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718556701) (lf 9932996644) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034785) (lf 118759604715576) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330428900450345598984) (lf 119858042454056) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260109995) (lf 134153237332076) (lf 138001260109995) (lf 138001260109995)) (node (lf 15503777959) (lf 120956212052060) (lf 15503777959) (lf 15503777959)) (node (lf 3326257) (lf 1098993765584797778) (lf 3326257) (lf 3326257))) (node (node (lf 2214830097) (lf 131955220676686) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 828760191729549320) (lf 1663051) (lf 1663051)) (node (lf 16846315731) (lf 14496399396) (lf 16846315731) (lf 16846315731)) (lf 3342697)) (node (node (lf 129204361732267) (lf 111063492804620) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510330785941) (lf 14495809548) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615675) (lf 107759119401008) (lf 8389615675) (lf 8389615675)) (lf 11677319203))))))
set_option maxRecDepth 524288 in
private def p27908 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12a41da4209832e0822106c1970419082e0cb820a88c312942304397869a0e5a2d6c1990b590b1619d82c485930cec16442cb86760b2a1efc34f07bd0c2619c830886070ce4181430186720c020dcc195037106d60ca81b4837706540dd420f832e083a142c19905090a260cc828887cb0d3c1f241b3832a06ca1b6c34b06d911062538440887f129c21f443d894e10f2161c33b05850b1e19d82c6851b0664146428783320a1a145c199051508460cb821086df0d2c1b7436b86960daa1b3c34b06cd0da61a5836887c70d3c1f14439894e10e221dc4a7087511a6252846888cb12942324463894a118a233c4a508cd3f3e1a58fce9f43065c7d04f47894e3d1a3c1c1990f053d4e19d8f529fbb03ec7edc7670d6f1e8c35b4fd99a72186c6994fd7817e0352365c6cb02b91c263d187089fab00dc0bc4fd38a9215aa644c1170285320e6418c889fa313f42f742558ce609540bc4fcf807e13fc1b74fcd812e024c00e4fcb84da09bc42f4c8599da0fb466a43e1869e0f82641cc8507da320a7e4c67f08f63efc0c08fc78ede04b4363c7190d8d3f1630583029eeb3dd409544b3893a12ca7e1c5450a86134a7e0c7670f431e8c3d04fbf893a060423d84ae9f7b262c4c983c113353eee32e86650c790f862c183e09f731a1431f43e1818a0f827dbc34d0a46134a182c33906091bbe38b86ee9f6b02fc1f14fb389fa13e43394fb184d625327d7c22d046e2fd27d6c34f017e0f827d5c60b06093d363428f4c8f1b0d3c1f046f18ace1e343784fa9810a092a7d3c189064a12647d1430786720c1a7d2c3390c160c1a7d1c117028d3e862918069041d3e7e33b858d0c4d097619e825c9dbb0964762c5510a9a134a0fcc19100b607e275acedd1d8a0dd475a46e784461b9a76ec37706e63b727cec3ab072d3e6e332865b0be93e6633c86269f2f0ce42ba857906113e560148f229f27064403081f89e4713841a946e789c2145c1a0819100b600a40fc86e706a51c863b0872097b318ec20485a697972f2c5ec83ed17651bae26384c90c2d1abe25f84c10c2d16e627f8f2281c7061c340849d0a7e0cdc04282eb0ec61da43db87930d921bc43da86af0f223e4412580af016215942b381f309e600c402d80210a2e135c0fc86ed0dd61d843cd86990ee61b8400184bb0346038c2dc815d0cb2040c2fc83069f2314fc19b826b010a09227c7c49d0d0212c23a3c4df0e8d3e367bc86830ce53e2e03081f69f1309a44254ed389ce138c7694d699ace137c6b44f87818a0f92158c33505613e161a5803901360dba7c1c2b51e453e063db86f09eff1274258812b1efb1d947bdc7ad0d7d3de6303860509a53dde28d8554836f06540db4f23832a3c8a7bac157015d3dae30484910c853d8e085845a9eb314fc13485669eab18341eb84648ed71db43b54f4f8c0604441764f4d8a8619ca740c4a50672185433947838b060314144414b8ae6134c2df85a8829305240af814a8d4312ec7b185328d271ea435045f79cfa2e4c6a581dd1eea3d5473a84d51cfe14547a7819d0dae1a4c3c185f71e9a14b22fbc5f71cfe3d64740861b073a39ea2fbcf6b172517ce2fb865d0be53dd60118d4a9ee71a1431e4f559eaa3dc61cc8e669edf3d4436b4f6d8ea21edc3594f6b86ee399a7b4c1dd03393d9e30d85329ecb1a4c3c1852e9ec71e043d387709ec314542974f5f8a2e088c2974f5d85f205e27adc71d1ea31e6c3c146e79ea21b9a7acc4eb1eaf399c73e8f5586ee2e4a7a9c5cd01e20b1a397c72f1ea31e9c38d4f4f846a30fa7a6c55b1bbd3d2e39787a70da53d262c0861505153d1e2e680f108793d160c0815d095e1b243db87629e871cbc3d386a29e831ae43b687a49e7f10440684f3d82c6058412e866b05913cee2a4825c8a6b0cd406f85b70566176c38387b70f39035e304846481a3035c00480d08a6314c41148227163514c6582822f169912d629a84b50a613ce678b80cc9e6f14542994f17817602e40bc425b867a096a323c4a90aa60ed2322c6450cb6191a372c1991e2d1a7e34f86e48e4f1d8439347358e6a1b9a3c6c7b70f191c963d3872e8d1b1a34392477b8f4e1b9a3a3c61d0a651a5e34b87468d1f1a3c3bd4f358a663cce39787358f4e1e0212bc33d04ad1a6e34d87349e6319f42eb4f2f881e0d6236fc7a70dbd0d661a483589e5b1da4795c7930d5d3ca607580ef00393c9e07680e900393c96304811908c93c8e01f81b88b5b02f414445a78b5a13042d34f219e42259c16789049e430b4c16c88f29e3f3c7c16d82d311253c7e4b382d111493c7660d8c0f046a36ca60dc229044e085460d4d1597ea34dc1118d149e3735fc698822f17fd301e6c68d39045e301a78cc235045230c24b9cf1912e60c34494846d125525ce4ba846d12e53c66492830d12e13c5e05e857905113c560b08169028d39e60b1816b028d38ee1f783e91cf12eee1b883771775357e15a82e2833b06340ce4d53832a132414081ba9a7b34ec6a98d3d1abe0a4471d4d3b9a760a74147829b1a853986730829d053634e269ec293053e34f2719c8250f8e09ac4024e2d9a4e0a646e44d539c5a34ee6a98297054234ea6a9cd53052a38ca730cd250542379a716cd451c5a0a647304f13806e00ec0bc4b03960600840118be096072c7c0138b029e23088411682331a29) (ReplayFast.packedGroup 6 0xccc0bf80a30252028405286bf0d6e03da051c6c10d7a1adc34e80a301ed432e865811d0509436e018818ea16b154c85a50d980a203fa865c78321960a1a86bc521041d43560aa82eea1a705f409650d18bfa18a2867c6b90e15433614c8b7ca197160423250c9874a431e39f87689f470c847d14113822603240a250c584fa3d3a861c479030a42f2860c0bd050942fe078843ea17b3f8485dcfa90c4d254e043808512a50f961f28422a0ef1ce43a89077074d3ebe33d8faea1733f3412e439387260f443328464a16f0d3c1a68462a16b026c12e50b381fe056405850b18b760ac21c9c3d108c610f41c98f28a11f037c84750af8726048423350ad80220332825d04b0e7942ae35d8742a1531b1438950398a7a40e2258c47d0961429e0fe825aa14b0ccc387869d05da036413d82c6a147042c22c50a181be03ea84dc1a504b2095c335909aa13f0e6c234509d834a097484dc1710591426627f803f06d93fae04d8feaa12f01dc84ac6ab0e45424e34c86eca123154c1de508f85a240fa398c7310d2142367d48fe0a0e306048388fbea11710641ac5089817a034a843c4bf099e16a2813c20d0412148c81350858ea61d9a841c75b0ec91b3605b86cca103013c058507f810e02ba83ec7510ec612ca828c10920a141ee08981150039414618b9050a0f3037c07f50778caa10aa15fc2bf051141d60cf82c89e8b14340298f448d5b1ab40585073896641c67ed8100a0cb14fc04287630ed23e04795878b1f224194057506f8d561e22836c5c50ce541ae2a083a4a0d315f433950678a820922832c2230ac9415e08b9056a0c700a403d50618a42084282fc5532051417633d8fe0a0b71da43c58f2b0ec63e0413980850a7e3d643c881d1016141660fd823a81c709ac071505783f640a482ac667060d414e08490518bfe0bba827c4eb06b141363958768a0971d4c215504980a202c2823c6092027046480950459fee1592821c7b120831dac255503f830e014481ec4b31fb603fa81dc0cb028940e61bf83a4a06f095c12e854d041d1ab635b86aca06b3c9c164503381120e9a818c61508d140be082812ca007060413880731fbe400c3b481571e5602ba816c35d0b76039c2154fff8a7a3ffa815c08f205307ec12d50278246119a3d9c6c70f654096088860305dd305e60b82351b85408e088845aa043084411e501f83e608f280ec38b08c5406e0588f2b0ed212ca7fccff901f1406608c8466a02f14f41d25015821611dc2fe845aa0270e2c23350119ede14ca801c1812005403e80383a4a01b0e3c035500b871615a6091861508cd158e2b4864d0ac54026047825aa00f0dfc1cf50058b4218f2801cfdf20033df40974fff810e0e927fec109025d3fee29e835d074d3fe67bd86b49fef3fb42594ff586ba0dea7f9c10b0bfa3fc61e084589fdf3f847f6c76b0f293fae2a9825a9fd315041254f4581623d142b34fe781663cac3614fe58d2e1c7a7d7cfe10c523ea63bb87649f3b3f7c79680b09f17074469a46ef8dde1b3a7c4c0e101f53dfe6f28da91bb21b9c60f4f678ee21d8a7b1c40b01a13d3634e87628d9b1a643664f458d621e5a79ec5fd0e313c8e04380b09dbb19ec23e8fe08f770fb464947b9985a389c1118db08f6f152412c47158e2a1dba3dac0c50b060a2a3d6c00500220352071c33901c5095619e82548f570d347ce47a9893a3d123d3c33d1db91e8e0c08f7e895f19fc257479b89be3d9a29ac2d50a691e663038f4c8f2708cc7d74791866e3ea23b6c2731f111d861a08f228e8314647c54719893e3d8a159c1651e79092619b824883ef06440fb41a3866a0aca0c7c18f034506860c781a084970cdc1254387868a0e1a157c335055d093619b824c86a70d041a9436386860d8a1e5c34707950f361a383cc88b7127c22d43a589460e9222bc49f08ad1b2638c86c88e2b1c6438a470d8e321c3235dc7190d751ac638c86b08d8b1db436247178eda1d0235cc76d0d71000e38b80028dff1c5c37f46dd8e2e1b72355c7170d551a663b086988d531d84354478b8f261e4239fc7930e7d1cae3c9872a8de71e4c379474d8f461d32381c7a30e051d4e3d187528e531e8c39447778f5a1eaa3adc7ad0eb51d2e3d6874a8e231eb438847018f5a1c023b8c7b70ee11a763db869c8eb31edc3ac47518f6e1d4239cc7b70e711c3e3db870e8e0f1edc38347758f161e623afc78b0ebd1d763cd875c8e631e6c39846fb8f361bea353c79b0d4d1be63d486f88da31e9c368468b8f4e1a2a32cc7b90cb11dce3dd86588ee31ed432c44bb8ee612ea368c77109751b3e3bb84ba8d9b1dd425d415d8d9e0572364c6d102b91afe366815c8d3b1b240ae40038d3a000a34cc69900051a5634a80028d231a44001468b8d16000a258c181093a12c43b287ad0d7e3f8e084812c85e30ccc17842ed86660bb2177c33305dd116624f84588853128421444278942109a215c4a108550e8e25183a2874f128c1d34385868a0e121c4c34507110e0e1a28382879f0d1c1e74fe1893a12ba255c49d095512b624e84ac9f8b0ce47e240d7894a035a7dbc1971f6d3eae19c8faa9f6b0d3c7da4f8389fe3e0a7efc1871f1d3e4e28c8f929f0f160c7c34f4983323d227a7c3331e9d3d562528f549e770cf479d4f2589223c9212cc33d04b1097e19e825e876b)) (q (ReplayFast.packedGroup 6 0x299e27990da94c30ad41444a5b8b9a43da50ac05d0a2a3cd41c34a0b804e008c58846e1834209e437d86e093ff0cec0de82e093eb06fc0ce45718bd22f621e7c0b70ae20f3a4f9d0931f2527c628b853293cf17a42d349e58dbe06824f1c5170a5d277e1a98f5b0a5d27364e6819c93af005c14249d586720cec86049cd94b61b6a4e4c2350339063628b879a80b301648aa818c8d9b01742288388831b1b340c6805922662a444e48371151927264ea86cd14e2275c4e6818d09ba27241cc819d15362a4c36b855b0a2a3d924eac6cd139a009c4fa49d19ede14ba366c9c90d9a27340c684dd00b244cc4ea89d7033a274436b8a771ea245a428b851514ce453456249d7831a27340eb81dd139d27460c689d513921b344e684dd033a1b4c36d86d70e4a1aa47a889d122d2145c28a89ff06ea275a4e8c9d51392274436689cd031a13744f98399073a29e44f18a7e93af1b5c7a886db0d521b4c39289d1073a0e644e486cd139a063426e89df13ae278e79b851521d5275650789c913a21b344e6818d09ba2a140eb819d0db61aa41cc8adf00ba01dc05289e49393272402c821322c62734113821d14c127460c68059226627445378aac93a3063402c913313aa27424e4c0590426458c4e689f1043e2852366c9cd004600ac00f82991392274484589e6831b063457b44ef80ba0e1a0c6ca0b139a278c01184e3046a45b45368adb00ba063436986db0dae1c943548f51071201ec299847715e20e745378aba831b45b44e6823509c601648998acf0066008c1a1818d02e60cec336833d033a06f40ec81b5227e2a8c26484ef15320a6457d8a25228610fc8ac8ae70ae21b32536d16d139a282c11a84e313c6008c8a68a6d0de22a0c0ce46f180b61b4c36d86d70ef61aa47a881f700ee14bc299853f014a19e43788790a2db145c28a8a6d229a2b6a4e6c059226627328b5c263129527fe4f8914d13fd45a626b80590ab614bc1098219045e458c4f84a378ab624b24e6ca47146e0dd44e6516784d6223a537c05922660ddc1b98ace942b2a1402c821322c6085453749c9942a27228b2c41901a51bbe26782108a3314643778f9295ff0b5448d49d586e20ddc4ea4af395fe0fbc579516386720cec19e912f841644bc1044aad955a0dd44e84a8383aa2a0a347c68f0a21458605b868aa2bf0384879915d9e8203ea8adc26b1285456605f84050f19455e002801101a544fe19c833b067a06cc0da8011227d455619c833b067a454e1438285099200440dd515180b601da8a7c4c70375453619c833d2297148c0348210a293145c36851478a320e1a50ac023142944fe264828ca2670cec19e913189fe00fc0dd512f898e003c0dd50eb80ba43ac03d4a5f8ba2113252ac05d14a9297602e807a94b71c841a9469980661a6252ac6db0d5201ea529c0c50b060a32296cf510a5928b652c807680b301645164a518af20a1a527d06f00f5286602d807a93df005c0694059a26206f48978a51052a0a6450c8a5514be29745298a5b09ba293c4f78027033a016452cc6a70dad293e19c913301a1016619c833d024a27bc03d805900b601745278a590a460842529d12f14a20a4489f8a52a28b00b48455143867645062f482e2a27f0cec171513d8daa1a3c36b8f5109ba08a42ad852f096e144289dc42d1f5944e62029137817e034a845c4eb2115297652e823513dd44d601683589f6b15dc7da5131945a44bc528833b052244c2899c59d065944c61708a52a25f0ce419d90c114310cce19985ff0ee10f76264836b07b944b60cb819504b10f761ee8440a2571a1c2b550698b0241a2894c5ff0c51429e00e8fcd214d449e2cc85a11d89449612d825d03fe06a4269506b811241aa891c65d0cd615aa890c46f0bfa19ec0c08edd063a42ea864c187010e4324259511f8312051a326c0870eaa1d4439f8763074e1934889511d8246185423250bd8cf642f288dc18500a241ca88cc5ff05d9445e2e582caa22b19ec2378fe0a0ff061c83f5113830e12ca888c5bb01ce068a829c31f03ea414a887c0e10b6a10a2704ce0906e637fa886ce2717b607546c4510b83b234d27d4cfa90c594426884910b1a9e07546f1510b83c60774692510996d22e5c0eb8b40a20f1d9c3b487a10f16176c32a85608e1b12cc880870d0edd44161fc8440a0030604085847120023f82876c2d521d9440e1dc836aa2030b5406f85b7034543fe87f8235045e34d287fcc2d0452300a87ed0fd183e08a45fb50fd846a08bc6924c439886089c6a850fb9b12389c1138c66a1f31d9c2594939824e2faa45ec8bd127211c446048bd88de11f445e4f1b9e3643e411a8229185143e670e822718c143de078844090e711bc43950f58bfa3eba879c5b50bad247606f80e1123943b606f90eca1e314341bd50ef845e3612876c67f207b061481e50eb88ee0e227ccc5fd08e63e6283cc339022e05e2806c117060d0e4608c839108cd0afe0289078822b354c15f4113892a40ec089801c812b045404a900c9b57349c610821d1b5542c607390b0a1d304ec78b50238c06408a823c48d208d439e24c8642a1cb0c9c12150e3822e3eaa870c5790b5142be08584750259409e8578123204e0c1a86fcf2d015d437604b81af04b9406e0c3901a8d5b05fc02886ad02013f9e1e8843c8d7f3f9c09440a38212) (ReplayFast.packedGroup 6 0xba2472c8e51af20ebc90c4d7983d612fc25e8555034e46ec90c48e59b122d340f184bd240e154c90c850b06ee0d9c4978d671afe110c21684eb073a23946bc8d8d07d6361290dd09122e548666c48d5d1699485e5a48d6306e635aa90ac3e7089935261b98d489aa335442ad8d4ea09b413425951ef8cfa47ba909c2f900ce40da908c05511c1483e33f81c6a41b0b4c48d520b9116246c06f91fd02f643e4495520986ba10aa903c8e104d2245a902c0fb02aa04a2901c50f11d147f68fe91ff82e202d275cc37506ee3ae28face6d06ee2e628f4c6031ecd45ce48b826b1089211e2c8892480fb211c8f4807d045a356a03ec84723d201f449641c7a2e612ca03ecd5b0cbe01f43338d4f038e24c431f859b23f5071e6a786211b060e741cd8d65180635cc01481f123ea238454181c704d21a8c688877b239607dc68f51fb925e102616d888a80fb01f48fd8d5b045a10248ff52018d522a0a8ffc6670cbe190c49851fd897e12f433891db016a12a40478554a3f7356c3108d83081335f42f484090899176e2f4844c80fb199c32f863f23f6356a03cc5b70bb5000603e800100f147ee11689310c3a362a8fcc26d120547de42291f584e623828f9cfc1096547c616e888aa3df16dc2b085db23db1e843c751eb811e095a8f4c8471b11479e3b4878b0ac147964d382db1145478e18d894ea3c309944a651df84a215528eec921062224c2181c4c1097e12f43338303056a0a24008811b0376094418351db82be05ac05a51d181820a220a1c1890285211e8ea88469aab314c1bb8b1a946f154c8dd4847a3a228dc423839d23a5211e4238c050cce197c3218d8503d6049c25f84bd169a0294010807d0d461dec1bb8d6709d60e646c68d750c3e355442491d9877215528ebc3af237535761ba8d6e9aab091412887411a41211e6ae855b17f207ac25f84bd1686029442383b90aaa069c1ba836b1aa947468e891d5a3aa08b41158c04a3ab2fe41178d5ca39712fc25e91caa3a7359c1bb8b4ca3a323840f18a371699473e0c480b4a39b11f447351cb84a206dc007820c8607199c181830504a2019c10640b7832602da28cc3450a31429e89690a6a24b3b148925073830a41ca832c27120c91eae28d87aa8d4f137c35344bb89c212ea57bc67715ed44f60eb913ca1eb11bc87a41158076045287dd0ff21f5430e33d90c2857f060c15f50278c2a409a258c311096111460c08450a1bf061c86f519788e2465a4e4c027139146d60148352a277138479b50578642415a81dc4952075401624990049fe711d47f944af893a12ba0fbc22303ed404e07691b4890b17342424f6980463da2533c1d114cd282e0158a0a9f6b0fec89d4391891e0e4276ec1811db93e56247901286830d047ca474183221d02792c4051f6912962528f2483c344240e981e1169507de02d851703ed42fe2e690bea38f122c8e342b18b6e0ac28e4cfe1218e0e9a8e3c3d1238b046423251c38cd6199c2c28fc2a38300f41b451bf82d205840a243dd802203ac1ee51bd892a123c1f151bb89ee0daa8dcc6710cd6129c077843f236f00e40bc51b583560b22885c1df03ca442a8d9c9491282253c33d90c899cb062404681788de3145c3784cab99560a6467251b199620a6468251afa0d20a2a254c4a9012205e287bc195069613fc7bc4485a1ee03c41fc843e88a311c47f043cf88a20f3c24291ad8eba1d128d5c47b19e946a613e82a4a34f152c26950df84d6021486f8fdea34b14a433c8564a347021c29e83a6a0370e1c28a83a1203614ba8d0c65f0cce18f28cfc6830bd946760c0847123373f1c7f051998a7a424a8cbc10b232546560c0812ca327060409751918cfe43ca83ec67f030a41f4887518f8af229828c6c5790b49462e33f90008e4f1c9c36d5189802e0e5a8c3c0bd01a946162ce8330a3070f9c2225181856a0a1a8a4c4f10d4143ae0a080d09387064426b914891bb270c46e46a78c36164a25dc0290682145c111819109761b4435086a70e36286423f8f949387270c23889c4a12b02f40664661804e137411381d7033905de1a9909500f5059e330866f0ad605dc0b384a921d545fe3928386a2fb186424d4f6989ba3da28bdc4dd03390f2634583c90da1406e2ab83bc8d2b021c80d40b7868a0f3c05b8694a08b1a0482243cf88a20f3a8bcc57922ef02f41454a778af229da8bac223143242543b046958d2e1a528b9cfc10bb545c607081850cf645be7ee8fe0a2db061487cc0fb0d6e43e28b4c00909820d628acc4eb081a44d20c6c223031945560348523072d453631d849aa28715e4145513f85e60caa899c2f30651273601589cc915f00b4456c40f01a521b643688af115611f445648af88e211dc45750678112419a875c0b50779424e3408fdf1fdb3fb42b346918d4e1a42845c14f09653e1e15a82e09ecb0d3c7c34f358cf618b276fc61502460c1a6a9c51513bf13844ef4bd9832a07a257bc49d08f2162c25788739f82175a436c86d10e621ba578c6870be92b9e15a8d5305112b6e10e8b64959f2c9414c8b1e958b0bcc7d04aad85e60ad41424a9b85e6083a549c4c903712a460f18d38950b0e841c34a8380ba01da53fc44d14f21a1c3394a79889a170422241a189e600c40d04a7785e60a2a1c3c05d0a2a0e1a537c517044607e2536c3751dbd))) (q (q (ReplayFast.packedGroup 6 0xb6c33f87a321f109b603e854904c309b4934884504c2212a934c83d04db49a41368267122d49a6470826311dd499e07882caa4cb0c7476e847d24c71d9c3b286b71ef6498607c81552329497e0ea8c7ca3ef0c748fb4fa98cfe16347d44caba36232ac1ba832ea4bb039c2144fa988fa3b7418e8fa8a4b70c6492cc18509661d947bd90f920e605540528128a4af06940f44841830a060c42049158cfe245292ac1e32361464e7be91929a2f189432885d69823345c5fb82151821345e11382171a2d47be28591eea097412c1d35253878210a2928c1e9034a2592254c18909513db60708ffd1eda03fa8b9d16b22e51d5e07583e28eab037c1ae85bb08561d543ab873f0d763fec0a880fea40f335466e837119ed053e5ad814e9ffb038490347a382aa1e8a189c18106263ff2927c46708c204743c6520786ba16d421551fd8d0212ca8d8d1b118f932ae6558c7491ff23fc35951e783d606948ecc2e303e11c36495888b030a1c3275ac159074d1c36445892b123624bc340870c97773ad45dd45358a1614d27a5d16b22e624b27a0c84f240e24b26dbc31911a535861bb83751ac12d6e1328acf16b62522181c8a3029f0994447407da3b201f40a78303045208540f58251097a2d946e28375243e37023a0c50b0e812d6e0c285370e812b3e132850b12991d0634091e709651bc67a080fe860724b45ad809f029e01f426a830323b206f40f58acf04a2156c5b18f4b16310c0e927814f037a01f45ad84d5097a199c32f8023033a1b4c3bd91d9048a47f40c4924903d62b3c0cf921f04a2156c928925309d60e741cc863d0e820cc4378830323ba36da929cc510de236f2928c351244a3ad2924cd5503d51d0662e87412491493e0f8814ea3b312fc25e91d916b54936091811b07c52d6e1de855322d62d6c496524b81e20b22924cb07182a0dd460c5247881643aa922c46b0959403e1b98c5a8a6b19f429a4b5ba01e486a4f2c9e50da50e8e1bf83a2959f154c12281bd03d6067c12881a72376472c9228acf16b54916013819d0da61dec7a580a517b62efc1b88741176e0e645e351cb98ce2c6c1ba8c5a96b72d941288b5a9dcb2f6c76783731dc94546333865f21230c94321452d8a5a1b5a807d09122d540060c384b31e5a02aa6aac1a505c523fe38381a291d31dac38b84ab096611ac0a8900e85eb030c17a45618b3e17b20a7c07d0ac206fc0a7807d0ac224b40ea81d312561a04839888a8ac323a403e856104522382474c84f240e23a22b0cfcb00fa23844818c4b1836472c5e08227044a023c3338537016a05ec0c488b712021a0425990010ed223fc3c585611aaa0e641ce84669e97009c52c915099c7009c0008a5994b20672606cce306ea340a567cdc106ea3712197cacf16710536197846682673d2c1c4413182620534099414f8452306c11391cb1819040633f907281fb04040a780fca48705540964c37853230da920c2cd2235312e1128229044e312a8fbc47d1dba3df40994fcb9f9647dc496523f8cf612c26a8cfcf1f0a095a61dc36b012e095a51bd217007e28da4b7c44d08960fd42204895912a09c42ae82d310a11576138886080fb01f42ae81f11f9647f4427853117e643ec8e581e30566354448148b1961a31041bb8c3a912b22c416d82d3112922c64b782d1116145ae8b5827104ca212a8f0d1e504ca478491ec2db111d35461378d51247723cc1688878a473240c91bc2dd114548d601d81b8a3a7474c6c45233920a09bc4d351f5a3ea3a12916c26f1a4314a44834bf397e634828fcc35509d92fee1178bfa9f9747e47e5827110794866246863c909f4864132826f11dd01f6427855d00fa12fc25e91d9097a48dc0f5520b82460c2203ec07d2416157290cd2331205485e01f81b6a417486448188a300aa361659d81cb169501f6427855d00fa48b46c24f5d8076482a6c2c26f04ca23bc90c8d85097a13b490b8f5d03120ba42cd8330a45b15744278d7909da3616137922d120222dc1aa839d21f623ec2ad847b1b09213e427855ca45f35fc10c8d1c909f48d425e884f03d6487c917916aa46f487c917c2511a3d213e91a9091109d486625e91cb243e347e91792190432347c1ba8d1aa46b12f491a4d219a42085c602523584de0994138883d109607ac90f82512432156c10c8d1ea45f2d3410c8b3c97e708bc10c8bf2a4272f5478483771d9121ce2c6887309652eee5e88bbb17612f060b5921304ad23c65e08bdd06e22ee2197c12302320cba427c8f11086098442748f184c609b447842f585ea0a2a8dcd22f095940de0c29036a2d745ac42f503781be19fc87c4f5da3723d7481b523384c2252a8fcd1f91f96210a918c6b701f540de2a986710cde0dbc7c2800f206d46e62a991b89ebb154c338866f086a46ec00780971eb948be3b387650d6e3dec07d815501be04b4462522d831247f2915c58f054d48a62878d4ea44f19dc2c685d6a44b17a427652218cfe48360c284b28abb24b42ae92209a9348344974d479a8e35245a0522183e24882911c2d1123548866a8921d91c20b5c4455037807a3d7681b8f5d04ad46e68dd8367001e025c8dc903705f2095a905c2bb037123961f380d08abb486c25f84bd11ca48740f591d9034a1574166920aa43f0ebc01f836aa43b23942ad8b4b242348444454d798bd2) (ReplayFast.packedGroup 6 0x22ec49581850d02486c29b866b124a11ec7df87670ec61d9435b8f810e723dec95582cd255a034416892b50d32245c3f387eb12360a048ca8131205e055c0aa810701f2008405a817101220b24491819f206641ac126803313e50a060d0818508f61a047df87651ef64aac16692b512420b4448d87ed0fd2245c3b187390ece1d34204807d0cce0a3c14e83f1077e4adc87689230a9e152c2698595050232d2876c3370d02022483587a906fe040c08590eca56f06842ab8f410cd6404c03e86710cce19bc32f80d901c20b1c164892705023ecc52d92b709a546ce333919502060c1c376c51d23651a660b0815f25560b343408fbf0eca3dec3b187391f021d9c35b847b030a068403e86710cce19bc32f85370cd60b4448b87e90fda1f9c3f5891b058e0b240cf8fb3256a248414084d30a9614744918fa5011240cc835830b049a4654098902f00c23e4c0aa86ed01f2008434c52b582120c3c09652ad925622ec49289310d023efc3b2877708f60c742c8833101a23cd42ad8ccaa5571a047df87670e9a11ec0d085571e82102490d807d0ce2199c337865f0cd63f7492180df01c20c2c48d892705be3d4c92591db1f66487c52d83bf0f9a0fc428e8587060e4ab418b8920a2df061423c916ea553199c32f84970b3218f2204c92b030a24bc95a92ab08124aa424b818525724682954c92f1262163495452b5925e4aac95a892aa57706540cc82c4a56b22ec0be8409256a4ae62c392a98cfa4aa27e0cfc10bb14ad633e88bb02fa102495889310c820c2c95a46418cce197c2498640a5630c7495852b78a9646ea95ad243256711ac8d0524382fa3f843b387650d6e3dec92180faa56311f42c69285a50a3f82957c929091e4712955c92b125e4aac49252a38d02162c23c92a30bb219442ad8622a55b197c333863f12614aae0c2868109661d9c3d084090b1e4a9a954c4b30ece1e84953c50b0bb1486e2ab921aa54b0b5481b51a78a9e469a0d0c1a10a9224b27b6c1831ed90bc633582f0a54719dc2c585d6a54311ec2568fdb9fb603e294fc2f10fe2134a94ec31d11754a4e67c855b19ed0f5e1eb91c487a7163c8ae41a19256068444542f188860f4a0d0c07d2532068494982f10d021c3606f818505a243e2178c18523fa192c2a9866b0fda3b143b187390e1e1d9c3a989231236069416f929b23d60b24162892703e6036413d82811ff6482449081570ca20bc20d0c88b253224bc04f8245252606f40c292710ece1e8494b870d03414a6e0d282df24954a662a9854907794a5e0d281eaa52b069416f81eea1db11a44944aff8fd21fb426943d387a61fe621e843901de0daa3f8c34f069610e2386caff125d0686340827512361c3437b90ed00f21b7c0d047cd83320d3c2c184d28f971f2c3e684d28fdf1fbc3f884d28fef1fdc3fc84d2a4ab495419752938a9224b444588e100aa24ac16b92918d0241ca7eec1851fba3efa6b6cd6d06e63592947c3d30899480e2859202a51b07546be464b832e06548f545dd8aee16a22ecc5dd0c961762945c493234107861ad91c883bf07840ef9108a50f21741318948a3c7163433f9286a37b19fc425928b23c6253c2c691130ece4a143d0847908de46444a191bd128d4a2e33f91e3129e230c2c6911308fa4a12944c59107e14a1e25592858ece1d943d087770bae19447cf5193a32612b2941c18108f63f1a940c3250c7d1d5e21f8757087148be031820ca37346e4917527f830a037c934527d9ef6465293dc0892097039c82552758bfa042c894c6270f6604b2846d08d2251345e2c68d16a37b471c4a2504b86ba16ec8254c1b8896306c22651b9842a08a46e151b3841a018c05a503d81be40f287ac1d7037e2d6281ec67b207904061fb844080fb04041dd807ca00b143c1be4c1b87a2296a5f9c1e3039207546884af798362fca2b0c18515ee162c32890c284db11f423c846f106a215c8e3885a820343d403e826d108a152442e88310a8e0614333865f0a6e19ac42a884b01121584431900510ae04048dc88608203061433f82db24e2163c08087670ec61e8439c9275074d15860c286670a6e0c6c33d84b30ece1d8c3a68739074e0d6c1ae8859236621842b0885708f216448de83f105a20efc52d88508ac3197c33584430ac146f60c2867b09661d9c3a684790b2241cc1b983f2a3670d6c0c2867b09661d9c3d085d105b640dc2c688510bae49d485f865124ca113485e8835238e11bc42d50f580fa09b42a4927b237a098c4a6854904c6252444781830cce197c33590f52372253a87ac0510a92098c4a485471282021c0c186670a6e186418d867b24ca46cc88988c306fe1da479580ab045e43d44a38119091e119a8ded27b1256061c445826d0cce197c33591bd126224bc8dcc59b0bde18f431f82cd05be11ac24c830b237146f603e81870a8e1524260865f0a6e19ac33d8917010a248c49780512226432493287670ec60dfc45d86b70e720e9c1ad835d124e03f416682d10bde246c2758a5b1ea60e7c06291bca4f749ec03e4f6d80a23db293dc54924f2098c4479277129149e6445892b24ef0b6c028810080f71a4403d515da2ba175a92dc2db0cfe496a93ac3750bba49ce16681f0a4e319fc2594fc79f8e12b2937c7670e9a0fc2936c01700220272935cf7d095949a67ee84ac8f47)) (q (ReplayFast.packedGroup 6 0x19043a88329221e0efc88e412b850206840a78079134e4784469898b025626823f0c28103420f6c0a7819b00f2199c29b89a9134e478433b831b0fc21fd44d081850fe611bc1dc899b12fe471c94789928feb26a418d89a7131615844d047e19352269c469840913411f2e20d87c3817e03323d9d105089512be16d840887b70a040a7807912950a061dd819b80f206840cd82639062098c447419b850201e40d087b307b6098c42e807d0342098c3e1916b0f8e3f0c4318185033620d418d84af10ae0b6c2b044af8cce068403e87c322d61f1c7e1831b07ae216c2fe846f0b1a42f20cdc1850cee098c18f847d1fc21d8c3b2870f1ef61ddc82987e110a6216c0cd88570b1604c41178f3487b725240d087b30cce0b6c8de428180f2068403e916b0f660a041ed8801100a3f0c943867f0cce197c92d88c30932190c95491510616250c3e5893e87b70a0403c884a8503068403c87b304c6217403e81a104c61f0c8b587c71f861fdc41a87f505b6061433f858f050221641ed885b08da45bc25747f785b604ac3fad07510ad1ece4a6826310c11e7e23d92688e0305f433b858d243511461ad844085e312748f484508253061433f82f10ece3f8423585b70252161c8d046c58f6a0b1a153c5fd08ee042c3d9412982fa175c8ae87a50f3e055436287010252089c15347f38b1a19fc942419b8246066a3f7c47102161ea23f1c48722391f8623e867f231608bc86847d18cfe4ac2095c67f025508ae8f685d8829f068403c855723c201e40d082650fa2230c0a7822b03423e9c1e98acf16b608bc10c8c188fa301e40d082650fa224f4132894d206e25223e8c1a104ca01e44a6894904ca19f40958943030a155c18c924308d611c44a387fd128a038487c43d38a3a082a0a7c079034209944a78529029d08ae2ab91728257061423d848b1f7e3f74115876502aa3dec095428181c216d416d83d280f30a0403c854913410a060d080791346142c87d426f8452089c5f741c78e0246a20cdc4871ea901e603c88a500f21524451807900fa068413788790faa1f44762929711260b8c78f85b70a1619fc29b91ef038e39f42948181089a229c954886880f3152403c89a700f2066c94b896705a20a02325c9f308810a060c28681252e259c06f90f8833706842a4923280f301e42a4819b05020b3416a9250850301e42a48281206e2592140d297033701e42a481a124720ba4481819b245101e603e81a12532192c140818524e21d9c3a985510aa614dc3358079059a0b5492b880712b63b1428587411ffa14a4117895f0fc625a203cc185034249c43b387a10cfe14dc3f7850b0e82176403c8529045e161c3f089688fdf01f40d092990c964a5c14047eb88963c6a140c18524e21d9c3a9826f0aa2154c29b866b050223e428587411d8a3ff4916822f11fa1f8e3f187e18fc246823f1c5770b3211343fc47e18926113462f47dfa1fa310a245cfdd02aa3f221ebc48b07ad1f2e0c292710ec61c3c3b387a10e060b6c2c7922b0bae43e410a865121a90bc606f9230850309bc3ee41a18fd60a043f985450a8e150c0d0807d0cbe14dc33587f50f9624cc48c87f70112165c17885ef126a0b7c825891e8f9701f43f582810fea15142a385430342197c29b866b0fc617d42f784430b2e16743f087cb0fde1f7c3fd9223830a19ec94747e38a6e068414085450a8e1fcc3f587f500fa0b7c3f182f124f11f8e2a285470a8614dc33587ef0fbe1f8c93d87e108861fa494f47f58fea24aa57fc18300a24aaa3fac28107761fac32f866b111624943fa8aff0bea17bc2bc8595126219ec422844522363d4c9114aff8fe61fac16f8aff2223037c48d4aff8fd60b343fa81851dbe24c42ca92b324d11fd614085450a8601f457f47f3a2220eec14047e18fea1fcc7e147df8fc21f7c7e1511183420982867d0cf22214aae1ae80e120661cf435b80f8a43f13dc90f528f86ba4a3c2594281850224b293ec47b0306014425692a10eca055493e528fa18e40ca945c01306d549e648b8923124e49ec48d4f9f8992133c2aa47b3825a1ecc7cf521b81be16dc8ae51b38932476c88f516f8ece1adc3a687a101fa44a61f983770bb10f6e1ed84a4a1db12648d047eb85021fac1dd892ca1cf0b1c16280ed036d41d62cc928a9dbf19ec8b747e58cf611f492147e38fca1f8c7e147fd8cce0f4452d846109ee0e2c7bb47fb8ff61ff426949f3a51e10fa3f5c84524f224ba3f3c0a524c91a6623f9128881319dc20442818502222a204c18125610a0690d83b90342245c34c892b030a0a0434084b30ec61ce4204921b0a6e19ac491808920663fec1ad8927088610fc0b891ce8d3306842ab8f4124e61a62376c6670cbe439a34cc699034224ac0c285571e820a0434084b30ece1adc204921b0ce2199c337865f0cd603ec06c80df01c2246c49382df20260b1c1648fb31f4e0ee43da836b14b51a660d0892512560614140868109661d943bb87670e9a486c0c48667126211e42c883f1077e1a6418591dd0dda403234ccf99255d0a06495828103421a042ab8f410812197c33586990b3a1c3448d82df0bdd1a660d088bb030a1a0490d85370cd624c4198847d063a3f8492187630eca0b341688f811ef6245c48d919502ae042c084892912423b7c8d981f302c241d412642818342) (ReplayFast.packedGroup 6 0x9b6244863c8257162c23c90bc825301e4095907d00f22d6c09485470a6e09b425d88a7114a22643ea86770b1a223c450818722264a3c3b38763113a1e8439c903306b616c43fe8f1e8b63175c2db87fd112512ee13681290a8e14dc0c1864b0d3e25444d29173129225f416d858d066e128c02885d512ea0c442ff86cf06b60e9c39e873b0e861cfc35b87290f421c443bb86b10cb203fc1bc86271a2e02ac2d885b302aa12ec17746cf80f21a7c325826d05b604a42a3897d1eda264440f8b5b0ffa476234fc64b24ee09b2325c26d030601e40948b5b0a8e14dc41389a3135626044a9867b09661d8c39c83a706b62534621928f00a240fc4ca896701b2192a136c9f3106227cc03c92330252151c333853710c2218c42e81850ea209b42fdd16f0fe51756095915b00f114661918242825727cc095818b1fba01e411e904b00c6462a095c07902560c8c7ee4239832e08e2258c31d10c510260c286f0849b1ed452d412b825622844f981290a8e102409589a322e626942c6818305b623448af899112fa252440f881d0e02258c16d85370ffa01441ad80fd215640ca095c07913e604a42a38409042606f429b90750f4619fc3e888a7113221a444787d30f9e3b8c043847d0b1a3ea42588edd23921d9c3b187650f423e0439c8777074a189c2fd812b05a6175428a84f109ae1b3c28c869f049a00d601a818e8fa314dc4f981290a8e10243d1867f0fce1f443eb87d911862324042911305b6163481b87670ec623143d0873921e60e9c466835b0ff9192e32590be8fa327cc20487a305b61f42621cf1f1886151c29b91a90ffb42fc078864a8fa327cc20487a320ea1f443f3c67f24d2446a3d1d075114a23544d586f18fce47da204c85d246620d4431840910c104a603c87a320fa04a22b0c0e10de243ca094c9f30f46459c3fe81831f624784094922923ca471485885610fe611bc4c586670a6e266c8e38f66a38b01e43d1915b8642090a094c67f0306199c135922924e21d9c3b287a10eee0b6c2c69227254643cc2ec865122b647a42ad8623238e04a23fec0790f461ff483ec3270dd91ff64f980790f4648cc7d891e110c6459c333818504860c2c2b087f310ae11ac237885b238e47148f683bf20f91e8e3fe89f322ce1e8c7d882db23c2434488d47a393e6459c3fe9205245a3ec433e82db23c241cc05287a2a40b27cc3fe91671f6248a4954922ca25311fc09647fd93e6217c4f991d9255648cc8b39279106a44a47d892050cce197c8f0848b1ffa215c235847110b61ff431e91ed0b0e457a894d167246620d41858fb1240a4784956885720e211ec7df858f0ece1d343d09128a55b199c32f84930c854aae4f991671f62218c41a92a9863a478416d87e4a447488c428529f861e0c4446b4951810e02144a842a7863a0a9a94cc1f1057607aa943cf9f008216a2942d15b131549e60be8834a4d30b6c453525b88de233a92cc94f062224fa858c31112ed40f63bb86228f47061433f86670cbe49643d1846b0616190a7eac6710cde42c47ea81ba92cf26ac81e8966a4a316342ec5239818a0f8a3a8c8611096215442e8859011219fc3a8523390c20b6c41851ef85b647ba911d22312c948c63208440a45b234c915c26b118548a64d4826b129d488e135893ca40b19f442f51ff82fa48128f7c67f00a240fc0ac9000a3db47a442c51e1a3c221728f4c94504d6264a8f0d1e113413ec64308fb1134d459e4519167106147861358948a37b31541ba8c5ea31719c4337823d03e207ac17182bb231605e28dcc44b177546a616d8981134625344ca92231355462e17c915ca2e719dc4d2508d88fa423272fce5f0ab639722ead07510d2229c771858d08fa175432890bca2df0c2c121515d80ce412a7eec24300f13d9e86889a112963f744bb89a91326127425983370bfe16d47b3504da09a0dea157c0df055d443e27b836ea20b0ad40f550f98af20a2286ac977061e234a868c67f134132ce14c8cb2a16300ec0a7508b87aa10f283ac181030a21a271fcec9053238fa829cf1f0bed2e967518e8d06ee2e92825c51d04213ff634092429fbb26847d3c18511453cd627b83668ff705848ff4041897a1fea009c013001e00140d58f2700813b8e434831d114d27ce1dd8079047a14741dc89f29d6b235c238899e9b8b3b6c7808375179d347e7518e9306ea2e92621c82705b61f5260cc8270b1a20aa095c12b11492d9611e8243064208423d9c8a102fa2342325c44d089619ac32587b308820fdc2768fc296b7065c11e49f393e61552567c23f060a08424f9c4f903d51fee25f85548fef16848d0414f8ce2199c337865f029d1fd677183731d951f863d5839e8ea316d41ae83a70e7a1ce43a9876321164822320c03906d50f6e2da835d1d6a10aa181c51d04190a0613e90b083eb347c10a82291b8a37041ba8b648337019c0bc414f9f6606ea094c46f128d01e60d0812900f20a04181412b914e102443441298fc20a041ed814f033604a44d3812b23660684192897703ea0c2c4d081850cfe199c29b83b912fe4a3c93889930ec6471c3879025133504ae3f08129033646cc3f08129034201e419283d3089a46e2094c7e1050206840a780790256269c8f088d3134205f418c867f0252490c4b2846b08e2266c3fe899301c2457c07d85870d66)))) (q (q (q (ReplayFast.packedGroup 6 0x824031819a838307040e18b6896a32d446c84fed84d614fc3408fed22dd4806340906522dd319640e8a5a957f319466d4abb89c2136c2728f0e84bf065c12f4ab19e8e16e2539c5c3058d27ee7e1856a843327ec11e82189467029403b49fb946629cc4fd9201067a0ce48a58ab1157e145410c8213151a156c55d520194e601640df8a32951b138c4e889c894c7480436d421994e62afc10c89fb045e0cec48d833912420cf410584cf0412005c1468a8c84332afc5398a63245a086491c4a8d84fa2a3291cc33d122d48ce00b8007019948b602c824714c5486e2a0927aa0eb41d45f1521785a2488a4f2c59d233d1e764f2819c82ab0b4c13e85b70bfe05543ce922682ab1c1c3878154a14711d485152058b8210e258ec59f0b2e134a585c33d0aa219ca582cb0b163a0a6458251e9891a26c2090c12123d147de206844ca3e7048c81883e10c2a0c128f4c11d003911a60b58468a063048c81851df891a1182306c60d0c22134a8ecc49f094212744dd51c78946128424e838b135d471636e89c8a35b128c24f849d13612bae1f78aea950f1984543474784661d1a8d4c59114290e16251849f070942be24f849d215d0f2e24f84a10ada0f2a240c49f094215b41f58481235a0f2a240c49f093a186c1f584809fcb127c25083ed0ada3f943b050af8c3612027f2cfe507950e0e251849f0a2a0e0a1c2c05d0709421624c90ae835700440d58284871314541c449f589d227d2789c6df21b510ae8fe9085085536f62ca859b234d36ee19d85c30ce5068e2d7866b0346067c12e4b47807e2d1a6b6c5c10bdd358678981ba98cb31cc14c8ca896bf36ec6de837516bd315e6328c5706ea2c5a5a2cb451ac235b25a3c4ff06d52d165a58b4506e22d1a86bc2fb21ad464e8c98258a32b41a4143457f8afe15ec33951938126083a2b9c5750ae619ca8c8c60b061111ce2fe84730c4542ee06480cb1f993fa633d84790b2217fc85d84aa954302247f44a9f95422a7c0bc45bd8b7e16f4269518b8b82110c2f6517395063d0c1c34ff79fee3d6286cc18321b145be3409112a2bf1a0c31e443f8b8210fa3fcc53f010a3d123abc4bd09821fe43ab83e300220daa70dcb751c360ddc6fd50e3a1c6240a8aed28510ad451e1b38f3521eb13ec33950e391de09ac41e4effa13209742a98f348e7f0fa41f78efe84bf065412f422b8a1608ac39f50d1869a0d241cf478f897a0d6239fc67d0e7d0f6e29e867d0a16159c3c787950ea60f6a745ce8b1d3e0ddc5d14717899216a21edc71707b51576497855d134d42f6266928a8c8313243204c6198c23272858cdfd06ee2dda857c3270c8942ae24986448e8719f43a150a98cce196c2b546f5a0ce41ac38b86f4a0fb07544e44ee19e120dd47705075824e3242828c6810cf626a281bc47b08da233a4e2c8d1134a11dc4cc48db937e271423b88da982f305c48050338a1a158a08ac0c10229345657b8d149dcf14747734e0989d238227f7c18324f13f7633e90d09fb7170c94d4fa98a8240ca1eec5c507b9272627189c887af18341eb4f8b8b9a492a7b6c4ff242d0e4630883909e3b0c9487143c9868e0f221c9d0b707251f9e3f391fc946f13e451b4f118882112a6bfc1851fb5345668a8d7f1e3a08746174d1d9e2234745fc821f1825347611a8d1c9ecf26244658471130d1c763ae871c8de31bc46514c6199460fbc649495b92b6318277cc08f0169316627c81b492bf03844af45658d023fbc2b24bf397e63162773c4f923bd370e5e88b57038a2d226bfcd15043e3c723cfc1810f3d347611182371a312cf65bd81dd1a6d26ae59e89aa92b7256c68e822317fd2cf61118235167931866e18c61043a35fa1d7c4f7075e1552763cde31b4337641bb8b689b33015407f4d8587de0d4a589cb1306e22c62688c37706e63b9a030c061228d2f361f783e917992fce5f990f51b092d460ec8b5096b3139c7154b3b89ba3c3a0edcd1103b62d2c59d81cf1681076e6cc81db03822d626cccd99172d34466d081e5039a07646884da19b42342c0e88d4e9b4307740e18da09c13138426d8d889c0f137427184e91d9d36ce27c81b69b3307145a94d1796562cbc1f68b3898b3345c5bc8c59167d345e68b8f8b1a11345e0ee81c31b3133be5bc81db167d31660ee81c516a131167038b7506ea386a621c1812325305e4d0826912912c1e52d844a95b72b6c5bc8b6f06e22db256dce0906ea0ddc6fa49f396ea34c40ee8e1a93572c1c10f8b0492cf2c6c56d8b4c92b7087c60b495389c6135c6be43b387663dda4a8cec71e160fb477c489da3761cf400883e290e708d4808481d8b0648e210dc21b1b551ff657b81a084373c446d9821b1a6d1f9e3408fec8fa3431c83542d585aa256a080c44d0202112a3ddce85046a353a3d9c2d524351e8e83a87b28ea3312411a8d5a8e8747f42858fec8e7f142c2b3473d8cd613dc3fc8f348e7733bc1f68cd68e2b381c70d83711bf51c46085847123291c06469898b1336268408592828de31eec64c45d39bbe386c2e98e1e8d9f0dcc62c469f889a0f54225466f83f6045c19083068cb307ec191823a8c9717f4085847708b1175e76e871520a117561878f4f215242ba2d9cb9b014a31122d8c67f10e512ee33f91f323210ac6338866f0a3a08448ae806302f10556158815505d9) (ReplayFast.packedGroup 6 0x20941db880c801b033c40f867b001a006c40d812f102a01b440283370fde03843ea40cf80da201404280890f8e0ee4406401b903e0d341a79031247e202a006c81f030219ec1a6834f10260034818880b02120c5c2ff8698801b204c40f847d0302049430c801b069200341a5834f1036126c096881514b6201c3ea80cf01be337c66b8373254104b623e81810cf63fcc8418fe080db162c03687d9069e0d3409690311036042c415881f0cf60c740c08477233504b62c5806d101620ac3ec923f103d01b6036881309264342036c81f0b161f6423d85a30fda060403690d107761234412881b1f1e042c3b28f7b025916d62228a79088104b618c812c8b47162c3ec881f03020d241a6865910160e7c23592450eca3dec95a458b80da141e0c48ef88a070d241a68499073d134653e8a6889870af40dc44738d020f26085919c825f110c09742779b0e35041498d4c845b14f4822406d80da1524968412f8b821fc2095c34b069e16dc2da880714b62052082cdbb0b82201c40a80e71e9a12b2036c349069a01b41cf40d5a16e206a036c06d25a244ac24c882b103e1f1c0c387c9101a123c40d91150ed23cac3b287770bfa19ec24a8813104e162c0958473061603548ef87ec81ab08dc116907e80db4b4423592d30fb21f1c40f812f00da029489580d51056407c08240d589a2006c2618349001a0d3c24980d50b521bc4409410589a2130c30c85d7101607ec2d28c191b6901b6968881f0f8e061c3e4880d0fb249143b48f2b0ece1ca4235812f00e201b496982130aae021c12280b10fba06f489582770dee1bf43908fd30e4a209c40f87d9248a1d8c3ac87670e521dbc26884c306920d341a786851056041428185070792204c24d85a3089a162c227895107123baa1e4c46b0f7a0f9c243835310360de408585fd1e7a0e0422c83610791041625187bd067e0d2c1a7837b1fea0d8440a868b14b6041440386c90fa91f7696882130aae0d241a5834d0fba1bfc413850f200a2eec5e28bdb242a354a37fc6871fa504be96987d90f9220343e392d1103e061c043812f0fba014c0558f2b0ed212b2097c2130f9220340c38557010e09141a6834f037a44ac413867f20023f843b287691ef63cac83f82770dfe1e2480784b50c3204bc405903110363064890500f86920d2c80752d38fb21f2440687c725a2207c0c3808706920d2c1a6834f0fda01cc89588270cfe40047f087650ed23dec795831320fe202c818881b232e08b4807d00f18a51a662c886989d3f3a7c75483e91d1d4b463e483bca3bf0c4411f81fb101510a62c8862287871d0c41340e581ca0f0c2144f159d86206a780c18701623bd6795876922dd3b0e1a6834f0c12477a3e4c5530f912cbe40585fd2062206a326c35d0c9a40b23e4c34b069a026c1da47bf90261efc3e48b2f06920d2c2228edb1d860dc47804b2f965e0d2c1a78ef50b823c542204ef58f9213442618349069e168c2268ef51d860fb47824b2f8d0a190c333856a8f93207c85b846d10351efe409801b001a033c1dd87c906921efc0288b2f16660fa45954b2f869e2cba85bc119216d4b3e1ba8eb68c8f026c3235209854234fa213c4bd099227ea1d1c35d2412109c2598655077e1d8c231873907454b361db8b46a5974b2c1508a68a597320414b8c6ca593124c21152c78ce611741f152c587722d1a961c32d04850f8e2bf83e2a583452c1cf4c898642322295fc47d03023eba95ec6830bde17d42ce8444a573148417d8210a56f431c7d452b385a223ca1c9c48707254ac643c827310614abe2bb85aaa55b33ec63c829919594aae34185f4a553123406b52a392ca0b44451508b81d63e4a704c5c12115381e335865f0be9359e7038e091ace135c6b2529b8b2a166c2695285920a269c1398860a4e309cc47d5267863a25e290bc5cd05c9425e1a08029212d43c690b9166a1473d4425a4ff7892610927c9c5c108793c0e4a1826913152a7e2678a9e8edb1db44a5826710bd32d62a48128994f151c8874c2f811e0972576c27321252b568fe87670e5243c2558cb1d23151e4e28686811fed08c60c39270844b0c2c118822523a908c63c98d37046230ba41bc1a10ad520be558883700aa20ba558c05300a221d2554c5cd24cd2a7e0ff87a68dd32ac47e742798dd21be413c4a9587522d1a53ec2990542329a534cccf052a32d2520c1a504b91cd61e086532145088611085330e6a3e4a097c109062e04ba126c24d1ea5288625f84cf0b5527fe4ff8906940b3c042ad8f0293ff09cc4314173940a29f45768a41046a009c0b9805906720cf40df89c90da61b6c3bd86a9254629a48a58a5d15a905ce5768a051482138c19c928515520494196929b0652084c30c817302ea05940b6833b0a6628843c490c10dba2a544e4829113fe2a7a951c24703ed4a6e19c833d0a2e1454534914b15a94a2e94f88c6a50b288452083390676430414a8a94a5070fbc8da457382ce15ca836c4a720d91f8e1e887e298c30f9c0688c60a4f7152493cc6850ad549de07885cd1ea60b2c1ecc1a505d1047608e83d908c5054678b80d281670fa427491b4815b02b40a880b28d930cd406f86c8a4d33f841f9874b8e961d92925c2e90591116e7f0908308b548e65a390bea45b2df471483771c05364625e84c90b55055618881548337)) (q (ReplayFast.packedGroup 6 0xb405f840301a529f627b90f4801b003494d4427801a109a534c00d217129060068a9e93f7003455849f5801a2c72306c00d0c19274600689fa8243003409049cd801a42ea4d5c00d20f516f600685bc92df003481a4967801a36f2009c00d0025254600691a6905700348e14829801a449a413c00d214d2096006912482270034089481f801a3b1240dc00d1f851e9e00687a6902b00347c6414b801a052a409c00d1ef120360068f2690170034794401d801a0072269c00d09a5202618890c49003200460348078c3612d23fec251047a1ff2402c2270452314a400c227045231a23f8c19517e51fbe06b832c8fdb164423c862682df05b40b747c783021f1a22ac18108a91f9618592ca838306fc0e04793830a1e4a136c60904d91f7601589f4815700ac05547d9888638223ebc4e525051f56006824504be3f323e4c18123351f1e33d908c8f7f05f495047bd88ee49d23d4c18124c91dce0be9128891719fc2454315863a1f9211cc4f91fa9086e7f58d50842b08e43f482150332065c10d8fc510120c343d44241832a07aa10dc19704821ea40ca877304821ea40cb83151a3236e4114821a862b097c3d48197048e086a120c8290f52084c0cc8197063e0c5412087d68f6311dc86947a984721fa23c8c02914311dce6c78d0d043e368a12fc801032a065c8f5880104be0ef40ca81970f6d1dc68c88328862b1fa441483151011097e04d855304bd08560cb8771042a2fe410b8d18842b08541138c128ee3065c6d5476f809e03f2316ceab1ab20a6471b46258cf214a4312462b8c5a1924315435d86ba41da3b6c42d213107460e881dd1a1d10fe221843e8e83177c2f286728e3319ac32f85ec8dfb16fc28046f782c605ac0a246c983a2320a34ece2d1be51a6683a8c9c8d1706040bf885c8cb31db4871462981e217344b790be8c47262c93888568c034ac445145a38b462e741ba8e8e8b470dcc1b88ba88b1700342cb859f2249146622084448a071a048b644f59cc639ac1ba8b8c89d32e3c1b88b9689970dcc1bb8e70894f2da46f183751bb50d3e2dd834e88ab11ec95a445383822d42214c9ab12cd0f0e1bb8dbe8703170c164435f8c160c8c7dc434f878249721a6cbb3177a0dc45eb434998220d221a5c18724010d266d48d25043a307a19fc08f14810cce2a0928e85e314347ac42c584e63d1215fd03d0ec90ab61ae8fa882df05bc33942658b860b12120c117060104be74983711d4504b627489cc82571a8c39286cc82233d2423040e3a0b6038a082c02309c627440ce40d5884218ec20e40cf882e0e7a055c4e9033900d627a803480db321467d401b8bde0056332863e801b01b419f834906960d3c3de8805066e00344158015103e127406a87d90302041410980cf00360ee476180ab0776203440d882508e21a048fe91c9251e1ea4474876306be205406c873908820e942d785c107021dcc413860108a61d042858ec109c21a82082c00d10561fb478a806d100a041440680890a82207c06a87d90302127400a833706960d3c0858471095a1d8c39c8fa90d3a0d7406c88150776110441285c104ca0f0a082c3b9002903560068503105502ae006882b1d86206c00a8103021604443ec880b09320c9488f4015903e005441287c700da2014868846b21be003441580ab091a206a055c7c700da00547198825030e201429f846b0aca02ac3408fdf20ca003484984d7142a1d8c7c0879109e63e4428b875910561ef419f84990d421f64300871881571f1c0c38015104a1a0403688050a7e38cc042846b1fbe424c8e487691e560dd4058401580da20143e38085001a20ac19b834b069e1a1400d90d108d6126424687d91036207c0bf810b093e0edc40692450ec61da43b587390d3a3cac1d383a501b20d7440a84a7088216bc332866b020a209c33f877305e2114c405801500e614643f6401586920d3c0558373189d003686880d5002a00343ec84950b22204a06ac81f001a1f64235846f01a90056868881f0cf604bc3e381871fc21d9c35b876f0ec604ac39c881f0f8e061c0368805010a19ec24e800d0fb204b419b801509960d2c1a7801b091e1dc440d83b7101a0e94947881514b606ec40387d5057e1b2402882ad08aa2d52095c81f0cf604b409787c7030e3f843b287770c4e0c2c3b18f8100da201409588250a523e443f681f3048104be0978813103e19ec24e800d0fb204b40368805066e0d241a5834f0776209429f80cf091e206c1dc880d095623a43b387630ee61d3439c85af1ff6405c40a84410faa03640c2869d08aa0fc2097c00d0fb21254868412b903e19ec00687d9025a0d3485b881b08de04ac821862282570ccc409806d100a0cdc096881f00360d3400687d9216e206c23784290256209c09788150faa06148b8829d1f5d10a633d849d20821dca199c3e7103e00343ec834d216e206c2378333104a19ec09684ab0eca1ddc314830b0f7d0d3640f867b001a1f64096846b092a204c214846b103e19ec8214333903e4344235833300da201429f867b001a1f64096834907721254406881311d21ec4214433380da201429f85570f8e38cc0c38564801b003440f412d869a0d3c2ff8b2e801b006c00688270cee04ac0368805066e0d341a7849d030211f47f087630ed61dcc1998b2e803701b4402853f0a82) (ReplayFast.packedGroup 6 0x84c0f581f105be0ad415e8079189a07d478d8bbf0c720ca430586730c6e3ecc2078caa977f084c625832b05f62efa626c227109e07ac962916a8f6f089c8b5884f1896084c0f581f1033e44c402c81f50f6e3134897860b05e60b8c3418d530376003c6428303112a32aa626c22722d6084c42781eb226207d43db8ff297fb089c42781eb22d64b145db4bbf80f22c4e34486729623199417b82ca9537354c6b047eb833e016415e82df00f219ca31cc7fb239e06241928175033518ce319863884df458c0b1826e8fbf493c1ef47b7a2c6476c8e7818904df48bc2638d60844f1edc113826f04263f2c3ef91ea8f6f089c3db87df844e2efa367c5c70ce5153619e825904b600dc62642e798262792117d0b506d508a65888b1306ee1b3a113c22f0a9208a486e8c4b04260edc1138b4706d60da412e84c71552024c54d422984de08bc7e986870451089e87d82270a6108a61738f210fbd089e1138375239608a45fe422f842609bc7e5808f239e084c625854d0651089e113822f21f63574298454d842609bc7e58fd518960bcc17d854d0fd619ac1288ffb8ff60b2a3f5cff524ee1faa7fac6831b5515361378c4b1faa0bec170826f0426153419e87df100a3c841ce86831e361d0431e454d8aa215327f9c33118953cbe0168f2e9fab084c1378fcb011e473c625821306613f362168f349f87093c1654c4d9aa606e2588cc4d18a20dd458842178f06085a063c0c70039313e62788a08b9341b42e484d29f73133c1074fb3889a3c6a75bc44d1ada1112759c37706ea3acc75d83eb1d6d3e76431885d10c2216c23791e29f0b46f458a426f83d60694137854903e244ac1714f1180a22282236c46d08f2267a772c18510613ae62bf84228a9b091412f80790a9a3a260068ab099c3184c2694cdf867a29f47c24cd18d06301a31cc6390ce52fee249839e965b124c7dd4b2b94fa0daa57bcaf719b22cd41b98ce095ef2bdc1bb837116592bde595837519a1172e66f8cd706e62cca2e3c5cb0b8e134a456c24504be15442a689f50e3109c628f867284df0cf4625821303d607c457b87fd04e2201478d867121ae001c00b88ad04dd09c60f581a5033e2fec1384d7f9afe48325fdc1eb177e09440f8808f067a312c10991e7239e0cc41948f1b0c1619c25dfcfeb168e07d2402d0fb0a620ddc4028bfb23a52ede5a2822916bd09be1378be1045e31fa44ac5e10bce19ca138c2130aba3e7444a8270973f2d246be83771ac52afe55f832f06ee46c2138c2710a6a440406f885f0e161ae486c40f3802e03ca138c85104e225925b1c2f902f12d8617186718bc617ac33946638cc619c42b54b5f9dca3ae45db8371177d0f0e5af8b6307862d825b1c37106e62d8a34fc69f1e21168e2d18b9f1d11140628088129f5f2ac489544c389fa130a03ec6850ad601f403c881b0b2a2ac2757c3ef1d5d3e76418827111453e46341863e9f1b06e44d5880d02f13de622190989d2f199432d85ee973f3a5c1bb8b9e85070a0c2694f6f8b7a20527acd0b507793d362b984d29897312c8ea4f49856a44c27a2c0bd0039188630d86211be53cf62758401255d3ce60c4811702893ca634188130c793c9e26782869e3334e478c8e2a980330048778d32824304842324f17898e084278ace1f1a620a646e74ec5847a0be41214ec38fbe43f46f24eab9ede201a52cc02714b23a8e0138a829d2731ac14f8ca29ce308d428a8a8c826714540994dc184d2253a68dd14b223a455262dcda30511305668d8c1518b608746e04c15843e08d460a445f8a3e0e5a0b7c45f02dd088628b82209cd718342334e6384ce251271bc2a11945372614d82911b91346e5fe8d6f0446346a08fc11f023600726edcbc306ea3b52519c021146503a607480c69ab306246ac446989a231c21cac3950c2211a41da4205840a047c82a825a9a03376c0ea81d717b933ce17987b494c300ec01b8178818b03142c18a6099a710f407580d28e771cec6808cf307de334a680c3e907d6336a39dc73b1a0138ce03381789c13021c29e82c49bb734e471481dd16f9371e128904a9b7f389c0b3ce0106ee2dea01ec167007929f60b38a7c8e83059c3a04dbd82ce46526ddc167258d0f8e0b383e282a3059c0a8419b82ce066a585c167161536e60b391ae8aff059c2bf4db582ce451a6b0c1671ac136ae0b38dba99cb059c6724a7f82ce29fa6d1c16720d1363e0b390e89ab3059c83c425582ce09523ccc1670f31354e0b38fb2902b059c40a4d5182ce3ce268cc1671e2d19ce0b3867282f3059c0bc4cef859a442c0ef8cee9a1b099c42c4cfb82ce00f41b54a2d96aa15a24e1c027145915b62b689c2996710548754c85800a42b2641c21f13e1314e121823d04060cb2627c2d112c5307689a839e983303848b64c13892616747dd46278b2211fc31345bb8b764972608ccb318fd085e10b80eb0875301e30492188f63042c3d84bf997ea307414c8c308fe3379c69282991b8d090612087f10fb502be0c380ae978b2cfc8668b66977b0dd48cc4bb38a7e41125c7cca3191a0a64635403d807a46da5aac0690a4608325a8c18902892cbe31d8577249a3eaa531c10b0302116a2e2c1871f3909e611380a50046298c83e4217887242fc2e2828883ef085c13c81f6963b09345a38f8a956319ac32f85ee953f))) (q (q (ReplayFast.packedGroup 6 0x474c12091cb1c0e3e6c90e8841110620b41a788850d0e2bc46d585c110ee21fc32683b710f50d3e0c38f9b1c0e161c8b787670eca1da43a987770f16189444492ab0b3616747fa85af0b8216f443e887710fe40b42dd80e708560d3c43d83bf06b60e5444046258636189483248419f36381c2c38841120247548ca90450d0e36aa822c907063641128e9d1cb243a21e47cd8e070b0e24048ea91d323bf0c6c48351d59fea46528e9c3bb030a411603c8903120e47f42948765208a1ddc312c6530c49472e2f991cb206a2e4c8de88eb905e23ac1dd92031cf9472e2f99016a3870a4c69151bd80f2377a8dbc29f1a4d443e836828a9fab01e47ea4ef79cc2375a6b1c3751ded31a64d4846f133514068af91a10a0130de71f8d628fcb31a461b8c0488d31f9423449b98d0219e44dc413f8aa6443a09cc13f027205e28d7c3bb1e82068461751a78c1a11920fac66b03e946961458f9f1b7141b6060906ca33b170c2f6519b80f2222a8ccc0791249440688589f48ddf4404377519585ae4aca37ec1b10df9449e11e9127048546461708e92a2eb143447051718ad21ed287cd0f90af2401606180c1200a0a1a47ac2d705a223d285dd0bb1b5145ae68a82f31ab90b3e16b82cf1125458e34185ee9d273a4c64751478af216aa897d0171bbd146e2d58f9f0ae509c628d8270a25b06848048f408a3f146c28f867099130624644425596163d7412a5017a02e21e416d8904a2533fd4170512783f60cb2892c59b1029448683d828aa217148428e8894a21341ec8a15107919241ac46151018a1e434c4d346efa1a6240a367c33b0d9d09a613488d2851b0bf4377828ca1a307fc86850fda2aa1f8c8a550f58ce630bc95c50ef84e62172781cf0311f543a608b8d0aa1c7199432d85eca1bf148c1cf4efb87d23bea6fdce1f1bf60fbc70c50dd903e0972869c50d0a162412134c8b704d2230a868c1b109a53c6633582ca84373db427f821a9963332c14a8cb09003200478c4a6388e2298a866c47f2511189e18e862695ff150457f47ed8cf61fb22c5c2410b1539b60c280fa8f7301e43dc43179cda0c5a137c24f04dd320e2718c82965f0ff45974a69a25a29a241bc079106d290625f8a40a17700a48ba506580f24692412c24110491e9e12087a684eb01e413a47dd8b0241921cac54b0729081604982048fb301e43ee40eb81d61f62499c19f126542e633e91068dc301e43704a8d846a2a327f4c3111fd11fe613987f8843b31ac645821d17c5068603c81a085bb0b744304cc38542330a6d7cd291c0208d46114d5380f231ac650823517c5080e6a988e08237046c10146e79c3a37ec6d786e7185142de6e582991a5142b608490d2a14f41e44d24d4185420a5c6a0509391420b5c480508d858e4aec40645c7a51a2f42161c5c7032a0b0a841c23d20f608420e9c1d316e941ee11e82f3048541e618e88d0a0ef263c18e88ca977f2efc4d242a78f4626944688999054e268a4b7d2bb12dd035619187b501a941d616d898c840708541018306a0db030c0bc5069950641bc7b043dd920a23cc47b8155120d091e468830f12e907de12381f6860b0a141ee82868507412c007814e8407080c14183049d2b4a7c9334bd997b22e9a405c80b0879109e34284270ad6150c00687189a17019c1084c59856208f25eccea906ea3a525a9d2b904790afe33d82bf1fc11e665ec86850cc6448c2138faf0f3200322e4c5c90ce51f1e3438426862f4a7449841c9862e1f1a0e0c1c11a4a2d040e48d0a88a7152462c41c188a607040ea81d316a5419617b8286a0ab29840db504383c6075c5a45041889611341fd8a5aa07b0bdc6dc50379cc232426acc3311ab20caa7dfc67f0b1e3f047df4dc39f16249a1aec6670c8507466e181d11b4e070c6be40ff81c203fc1ae86b29a8b39746a281dd17151dc63b88330a06b352c73e81dd1725354e8f8892e926b067c0da893380b2354a48fd1c1206901ae8df80cb00d5246648c891f126a486c49950359eda445c1b34f399e720caa5aecdad06ee2d727b3d0371ecd01ae0b4806b101903ce0798178909f33944274cef99de442280bc2d705b22292807cd291c060a646e55005867205e2800c40d0b4d3fce5868b41046a2e627eacdd71a4a08cc6f243c384520f0c1118b5e9fa72d1c1b391c1222d3ece91c8aa89f3b2d1c5544eb99afa07945a44de99bde2dac1bb8de89cdb0c6418d88d69abb01e41128d27184208d46f84ce189b6135c7004b5989c62d622e3c5c7058d312e91087670f4249425dbd21708952d8e2e382ca91bb15cc75c460f8612183c67048d984a2079a427c08b0225201646e847d08de23623f5d1a1102907d633281f48c7339b45cc83731ce514c65b1819a84c716f42f6422788fa496a105c521041507d629285c6829b18549054079829a18e4342856b0a8a084c03c82410a8600348d0839d1009053642782270426053413086390d0e15ac2a186670482109c113821303d61fac90f800f041a07d20a6c227109e084c31c807904c207c4166856b18960c2c0f5865b076e2d1c0fa8bb716aa0e74298814d1f3a014413147eb83d607c43f581ba81e7003c0794c4d9ea64262105c2fb04152ff62bf878c977f16344d1484f877618e20b2c16502ea02d23dbca61036518e65fe87b70676089c8b5884f1896) (ReplayFast.packedGroup 6 0x34dc26b8d3497132e245a6829917bd2e167698b851ca235f25c2c42b05322e141ba8e449c973bcc6ba82991c95184688e8fa1041e18442304f099e12394614c8e509c9f393c78282991af53c9e83d8f272105409e81390ca846f08dc60151d586620ca4836c4930c16457a146c17920da0a3249bc8bd126d474e9498c9aa397472c0c1885ca39b47344765029a0520cb28e5cee511413ad642d885d08de218a054c1590151089e1138eb487ab005c1ea880a842f42fc10b51c580f224ba8e0c295191946f60d290b4a00b06847a5833d0ce53b960c38ee498b7401462d4e1787de0fa470b4cdf826a0332653ccdf04b903b63358aa9059603b465346c99a2e1b2468848b586320c3445a4bd597aa2e1414c8b48986b318c61a829917fd26be24e84a1094626ba7cbc267129934367cb832c9a1715246d94b0b801a16f458549ab926606ea063c9ab018d2136686884c81e70844685806301e542c606991372161384e70983ed1c4936be0eb81e3163d2f365948ccb03ba31c239fc73f1799087603c821c8dfb01e46d742d585aa2602146c067051915462a886fca1bb090486e503d8cb640f2178c68105e10c6e18d91dc84df05ac13747c7899a1f1a520c2411481094e28e82529e8b06647a240e38d02038a7c6c1951f1901ae0b8806aa07b199c81e46d18a7214ec368490f921e11c448951b780e602b249bc93b126e11dc45f4d3d9902425469e515387f60f8265bccb7024e2f9a46fc30f11bd25e618c830d118d0c6e186831b12f144c606580c9003936de6db892ca16302e42204e6f9c7639ba061c289050e030c7d2425384a648ba14bc2971a45333e13588529903333c5e5cbcb18e20a746404ccf996e330e6618c6e8b9319742e44bcb85360a7c6674baf975e2f2a08dc28902360a1a82acfb105b6459a822d06d050940d667b8b3106ea33720a7c2df03d609440a7502d9abe11a264acb23193e0dd464a49ff93fe26a2770cb7d16ee0fac5b94ed39dc22f5272ac1a71da535a623c9268960f0fec5834abb9caa2aec6b4500d9a6604b46fe500586720a1212bc1fd04ad22c64588c229f5b07ac1744f578c8244c2789c5e917752e0e1b88b82923f2aa448f4f0da452218a09ec13d0b4519067f586409dff3bfc04b809b06d13c1e92482e8987742c471046418c822d1c25e8c3a9dfb49dc1714bb997720a645c04efb97aa0fb45e44b4f97e60ad477d4a919a02362c5488b4e9df749545c74ef7814a2faa3eac1271995095e3ea82569da709444134ed1830212ca764d1db1ac13b066fc8e0307d637f275fc197035209447b74ebb83d60b7c8984877819621da75cc2b522a53abe84c8f47226125c64b8830f11951e9e15e82e287c310b41f046419fd62d1c3d3864104ad3aae235927e816f00cc05b4ea783760b7c0db4e99833e016274ac1eb05be3582746c8ad1d131f5412d480d93de034c40680bd0595399e74a928a883b1b943c1841c9cc3160c20d45558aaa19ca72ec4f31e2504f647882a1168904de09e813702f127be00389ee8aab24cc2aa479d89e61e722c0d0c10b5a16048064e5b901a0b2a72acabb1da515fe2bf8fac8e7f1cfc76083eb1da138d67578e8e979b3c3476583ed1df92ebe5e68baf07d62ee26f9ce3507de37ca71acefb1d91361e3058dbc9a83061c82d462d8c5a35046c382951ca9355e6ab8e35052e482271ace53052a36026abcea71c6a0a646ab45c98cca19ac33685c89c6740141444df387d63afa6f8d23d129934466828cf107da3362478c8f11a223aec1ba8ed09bdb05047dd4da7922e3ea44914bd1814a45ca5abcbab06e63a62391c8130c7d13d60318e3289d302f46dc44cb89ea132c27442dd85ba20f20e6c42f1b7507060f787230d0e09043e391230ad607342f7854313ea07041678f8b088907065ab81ef0e460eec0e080790ba247d441e887900a22e345cb8b41227a02aa5c5c445165611025abc72316ae09947c586870b8617bc2bc85f5048227442cf844496af07bc1678ec6813b004404e906c839f16fc0e74af18c621d02536ce5b17160ddc72e482d8482150c2a28e8885ff0bfc41649df86ee332a47acdf31be2186c6f648dd80a221e21f2c44311ba0f92391c72303de3c847c5844b039922c6616837716111c8e0f781cd03820eec22683e71d8e47d4458883d014a2e341a08723238a2d02258c4b1106923ae01489de91d3145c4ef488782c627340a2488591420b6c4d142d38c160ca20e6c1cd259a2eea0e6d12315e23d5c0e682d31f160b245dd83b72381220e2cc85a109a5220613282ce87bf15fc1ef42dd85ba20c243fc3ad013904be0978e8c90f70edc0f248778192209a420c4e31d560672167c2cf247514b6296819c905b148430b47bb926641523cac7bb188107965a381e4819f1064067464d9cc23bdc8db8df28c4b23a43ca45bb87fe0e7a0f2cf8b06ce470427d82c8839b07340f28b56839f17041b641cd839e07345e841e583ca07346d344fd9e0e29b45e9442b96920dd46b5439596f62cfc11a8b0885a70e5444382d310ed0e5616d88f483a7074c81a41d983b20e541018b93206a23aa1cac1d9202e46f21a7cf470b7210e421d84fd246907660ec834f1726352c73e882f06ee008c7b4809f1cce1b6c1cc86a91cea2a0c61f434fa37a0766677834e83a73ae40ec81d2869f)) (q (ReplayFast.packedGroup 6 0x22ea46dc4110bb5201640288da9caf07ac17048f58326458230fc8f50c3e445a71dce3b1cde3a0a71dce3b1cee0fb47344e3b9c760fac732452587aa199433585250b91088627082209ca7234c91588349c9b103c2264e23a29e0842600c079180230ac11a8e229433103c0684177805205da031c0631431293e02e8a4e8a6336447e8416d82d205b42984cdf8176337a724c14305d137560f681d897370eec6ea887896ff2e6c14c8b7e9c87050c0f847cb8f963fda19ac3351235271611389c49bab240c48088f9030a08b26cfc19f1f1502de01080b69a8710648444c39881a176a52fc02d081e42220dfcdd51cae39246cf8d43037e297c72183991cb230e4726855b1ce1297e7248d9f1a8606fc03c87d9025a0f9c7298e5914be44f2724cdd51cae39242ad8e589c9339646ea8e490732393428a8d431cae075c5468c389c93350c6ea8e5703ae137403c8e4301561b5c7a88f6106e2393454a8e488dab170c8b1468f93922a3436a84b70d1d421e8d78260a0eb1a147e5506f8f6a296c1824e37992238dc63550358bd2171a0a5c6730e82421c0a5502d80ba44ec8379062a04f3e2c7b6824c9f8341d444d4f4d9f823d327f8c81f20953f068a290849e2f0ba478b4fb99f82488200ac65d00293d3619383008d1b1a341b14f17a02e111c2fb4ec98b2a2742296c4e30a593b0630590909c2f3d2c5c7401385c6004c174471d8e3a0d4a3c8d06f0f21384e7608e171c25083e6f28c1f21763762104c20f0412131c28e833d10293ace74b863c9d33079452d4a55804e29542614e6d804e008c5844a19a1ae094c33949f1943241bc4f84e339e96386a35fc17f00e61afa701ce9903d5173e19885ce9ba307c40ec4d9982921fbc45d4d878f064474865456d868e15b26b0c64521ae457a6acc10b1fe1347e0d0912b1e9533260cf8059032a449260ec1a123761c525ecc5c321392e1606f82d11cd924560708d989227034464d491192221a0448a4911922219f44894b6787f644da290c5210ce52c4e1fd80d092f3002c00c80d292730a1414380171f7122064409016926f08f412182010659247e6ec8d251bc2379c1f7812c917b380c0968d3886bb197c1ae4581877620f2266c673057236f2261c02703390c0624c8148856337445b381dd1a4509be5d78eb30e7d08e653084c283371fec05a808f033506ae7b6891e828713340d58143028f12643224143899a090c0d581891df222f416f814323b6473c0f58ebb0562051c1378239098e132424785810602185c49b491d968e2eea0d5c4cd028622f416f82cd01a2090c1dc87fb03d635745a3843f111624740d5490fa1621112266c8bd12721a0c48781891df2050c09a814107720b7c8e784cd1d2a022c42784bd08be307249cc939117a0cac0a1890f028204d40c48ef907720b7c8e784cd03d63a54045826f109e12f426384c9226a16b41cf814d072d24e645e8143121e062477c8135239e0c84045823d1e2e3a52487c8bd028603441dc9233121e124c341845f12320b9a487c8bd065a050c06891d50772321491981eb047a243c83d8b472572053c49bc671170906ae1dd888b035624b2427c7fb23b6062442791ce899b133415849198816103c1cf48bd877207ac5a388bd089a357c5c248bd877207ac5a3814305c6357c5838b848a43148410648b59bb63ba23f7ccc9127233d2391c07912551c2e32a920e8a331a0c31f8d871f210ece27b83b28a070ad471942b19d9207aa157d2b7241906ae281892a80cf0adc033817882f717048cf414382f635740f5824323b6050c3fd81ab055e069c0d482b121c63e4418b91031a3d0ac62f5910305620c5c2d1839d07322f6445a892507ee118c49b42b18e460e7432242af83560b7c75d8af707720e74322831717b222d44928469087e409c45e8918835740b40f5417b8ff607ac0cf82cd0fde09ec6af82b50fba06ac158808f1df2473c6ac817b0652457c8b5846b1116246c157870b0ed612b449542b183d61fbc6af82b5018a1f740d58ebb05621fec8ed8519188a17ac54d81631ab2457c2038ada8a3331142f18518856306843389034835707ac6af823d056241ec19681ab23021a0c0a78da2921f08f40f581ff03f60cb48fc8ebe8fdf07ac1dc8b4719550ac611e87fb23b607ac1dd8189239e0c9c2838c890116243c1588f4d098e358474a82bd162518864bc87ee8c3f187c3108e2aa22f388c30e8e2485ff368c17f8672a043475c6494b6f88be2fea0c7c4f3031d00d601a8b6e8b9f0c5c5d2445f980e117c31e457b886e13ec2bd85ce9e9b3224810463f8cbe199c31f426389da098a439c4e310e62722766c5f3255616aa5a9c4eb0bce442c7a64a7d94fa0db21b7caa9222e0dba487c08b16a51c8e10a84ed0e4522e648788b89bfb37f4765855b1d991e3e1b48367000a1e3a896c05d071131961dd912c918331947a948b5916a11ec23c88c091bf304468348bf832a00fc00e48b5927611fc45f48b3916a237c459509f872e133c8bb42d38c7a0b4c3224717897a1c5a17ec615213e4472033c06705fa3ee488751d7993e0ddc59150438b3a42aa658d1d715b530562658b45053e23c24f9ccb118f91fbe490830f11751ee688e87ee88531ee421483751829171e4f990430b8d3bce7698d8909be362a769c4dd09b2135c6c64b5996b2) (ReplayFast.packedGroup 6 0x2a1e50e8a4b846a285251ec4a3149628f450a80791461292e2518235142a2b741ba89d8870b2b44560839915c22be45258a870da61c941c24ad195de27a42728ae315a22bd4574842d135e2b848c1872e935f10b41d489ae95eb27a427283ed0e5e0f2c570869707361c7c3eb8af495c70dc457c4ac387362ae2397c3850e5e46d2526c90104ce25224f4c9e91601284e03c8bd08cdb0e1c799866c93d329344f48a1315860ddc57e4a8b80f207540ce4a13942627a41cc8ae304f22a2a781c2cf14e6405a51dca3b1069188e7818623048a26327dcc05103061d9c3b486b71e5642ca7c6c15915113dbe53c85f29dc301e4749498d91360eec4a1898b1dc23f044c68507119603440be8989089a4a4c3854ee19312226c1dd898b0d0248343b386b70e1a257472c88fb05be236272cc05505ae03f2724c30f2159159603c85290ac938366ae8d98993b138c808819c985334c470e8c291c3204cc7064c99993a32641f584769c87068412d8f4a949306a45244ca598de11dc14c8ca49c1722ec0bf884499db33d423b83eb19d9341627a90d68fbb0ad43ee49cf939e2dda02cc0591a091ede02c87b69c0701647f844a980b212a253fc05914fd370602c8e429b7b016472444f580b213d20a5c0590295050e02c81428a33016428c44cd80b2133253ec05914f9019e02c8066833701640cd484f80b2213a17fc05905fd1fae02c87ea96a701645a94dbb80b244026dcc05920890a3602c828c81e70164079457f80b215fa2aac0590aa904de02c8136839b01640e6442580b21092274c05909d12bc602c8af087bf01641ef43e580b20f925c5c05917151eee02c87ba97fb01645fe4db580b2443a09cc0590271147e02c851e9b4701648854d8f80b24692138c05904e1354602c90f48c6701643194b6180b22d82595c05916552a6e02c8a9a912b016444a467180b219c268cc0591edd298602c8a6099f701647c64ce580b233ea01ec05900791d0602c8740999701646de4cc780b236ea1f1c05907c5054602c815098ff01646dc457380b215ca638c0591b692fa602c8ce4979b01646d14b7d80b2363a40ac05910292ca602c8d5095f7016468c467380b219ca0bcc05902f12bce206904e95bf0a7c23b409d80b2469400b809c95470c3c3614a9982e248c2544c183209129c60618fc49493464c86e4a2f8716191a514c81f201128966e08906943705f4850470b8e86142c3854257800e095a3cec4dd0f39283e2cd859509f5236684d81a511b230ba12bc01704ad230622188c093c7110c2e08fe693bf142c7dc451b80b2146a34ccd5d0d3239624eac5492095273e2358b7d1dc20fbc5ba8b2316da00b45b348bfa4be2cd23ecca9515b51dfe8a5823e8efb0e2c1da4771903644aa075d09901d622fa361cccb199a1dc45e68c71199a1b0c6638515151a2fa2361c6c3073233123b8c55b19211b0e4ef8b288d830fbc23b4663805a4252106c05904191486462831d12d102a60bf81310d821b0c35b8f2b015203e226dc02709c627c219ecc7f18d6156c63e433b8886481219cc3751c150b560f881eb1e921dc210cc05904a614820e5d13509823ed20b9c2d511310166701805882cb1a2c7f7886880b30cf402c81650cc6196202cca1b145e27545388059228a0a64544405980b2289410c8377139d016654c833d06722a8c8a58a2500b2072c03c821909b60cec17185d102e617a43be8a0f14922b7c52a812d145204947b18af28efb289402c81cb00f213cc10c84db0ab614443bf877d0dba3d443ec89e2954701640cf833d03d608f48434a9980b2067c19e81ef0382059432c4a3b861e214a227c44f22f9278e7b08a3a8f231384111879113c5291e09683e721d5289651289d515322bec523817311b60a445514afb948e2bec51289d505322a62093c12711752fbe2bb8fb48bbb10042ee4127999a2fbc0938cfea00317a4800421b869e086a85dc0a51c4d42c62c08842a14701e45b550698ab602948345091929e241c1338862a07b13840bb47d597da327c67e80790faa22ea3dbc2bb0f6d3b463b58ed09b93375c3268d271b9245e46484ff185be1f7433848f5993e31ac0ee8b22892f179c3444491892e124440e4347a1163d1c1444175868e23d2099c4e30265018e0ba80629d7f00b48b2416d82d605b26acc1971fe119b62708f6088eb11d46ac42398cda08e21eac00907a939be23c8e6e850709441414e959dca472a334c66920792e2e53c8b8a884b3a540f843e587ca1092071c18701c5053e0a781f092f30cf475f480d92f220320e6c1cd17f93aee75d81f08edf0b5c3b7505d832e434222bc5fd08de115a7e8c00d22bd3b662ce915e9cef079485f4e6f830a4172106c4f50419378e85482410d0a18f42cc89d09a0f00b42018fd69a0b050c1704ceb935211f44694cdb8dde378a219c4331dfd32de2168efe994732dc65e45c98b9216f42254bf183de405a412c08f21b913ee0478824887b10f421d84fb06d52ce69198f4490e708d409644779672336c5f88b38826701744e481330a2a08d452a847710e52fc66518bf11a0a341c2ad84d7014a008403c906919d511fe27080a500f2075483e8ce3025a1b5c23f90a299b7336c1bb8d0499d70e646754e69848a3aba732c39b0c8d358e14881be94ff151c53f4bc99db2358c5e44e598292))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5048d090e50122083c7e590750ad5083e8728925043a051c0a090e5139e02444174063828e43940488619024a0c941ff80630d0641d41018d251bce379460f802709ce136c6d48fa11bba293c79b406387fe439490e809121ca087419281411f76018c09d8125234207641078261081e3ada130cec704c20e7c22fcfeb0126117a107c1d915f6096c4578261041e379c6f083ef1bb1018e0a0813b1f42018c57d81d9115e0e7a1ffc21d02823eec7619163202d08761ff80791d26087434182e8843b126410e848107fe01e40a390e5234218f42418460843b08741ff4483971e0ad4749448187fe01e48c844618cca082c031825c87ff439404883ff087b3f2c83a8836887742a46d543ffa1ca23d4470419b8f6a1bc2048c49923660c940488f4d0312473c8ed819b011e0234045814507fe44c48a28d15005a3eec6e088e117e6171c7b6890e87ff473c046808b0312476c0a28091005a3d147a68019070622bc75f8f14812312640c491cf0122023c73c8327064a066c1dd839f06fe34544958917125a222c49186810fa248321e5cc130b3a458a1c2d1db16a10e0e03c87e886c73a0c6a682991c5d0d4e1d88178867733543608cf4858b112c0ec41f789e236520c6c079108a0eec8cd817d031a0b3403c872308f612b43b2892d1ef63ff48ed8125061601e418b845512423eac15a81eb235d0636166807923361c8c888879e82b710f41b441538d0e166c1208ec881570ad449a403380f228ca012c033004a289c1bb89ca804b054c055803306a20094068848f073d00960a980ab004a128424e8417080a104423084630cca05a47f3899082a7127c24e8998817f1c5c1b540ab831a0e6c01284a3093e12741a9815b136207dc4b580ab1152054c2e0915701a20dac8dd81191b22035c34180bf198d02ae24e815b094607dc4b58025058a236c45482d1153a02ac55242c580662b2c1b989dc82a7127425189b3004a161c0a9864f0f6507de1a981f7004a3d4c16288db217d0b161a9815b03ee3e720adc353004a127c24e83a902b60e2c7928a5b12d9056e012815b07163c920adc3a907360d4c19d838b004a195c24f815302b6193c24e83b9076e236c43289bf058a07c4486433b804a161c24f81530c9e127421c9205087619940b4846506c506361cd80250b0e127c0a9864f093a101420883531e8e06341d4833b087210ec332816908ca25b41b1c9c10f6622aa1a9d1c723b107de012839b22f21b9424f84a1093a07dc88e91ad0752296c4dd41f7804a3c941c5818d894612744be40ab86e200ce019818d073200948a28a1d145602ac50b418d957a0d4c5598ac1156e06340198a750ab6274c1ba80a503c62abc1d48a95135e295c01884f303ee1b8453282451a350d4e803818d958200cc1cd8a35156602ae25183870e4a1e0439b86dd0d56195c0a9815b0c9e138c11a89c91d460b147b04033804a27ac019914513f900ce4e383771419009601989eb006602ac5018a11004a27a41ce8481141102ae01989ed00660094201802d142227a424f849d07320e745008a090706186c399875f0532120c4fb8125230d00960128033138d0096055803313fa00cc4f4802507de2822012c02513d213940198a1114121c7485740ab80660e6c5088a010a2a0e0c392878113d600cc50389ed006628444f48747248e27e2019c9e9070a137c055803300523f941a9872f0e3e1d7c857818d15a60e6c572418d815600cc4f4838509be1cbc250849d031a0e6c50e83ff15ae26dc21689d8831b00a426f83530e3e1d7c857871b0ef62914150829915562a5c3da8cf305d629bc535403386c606341ce839915b20f2c50e840300662b5a1e5c18d06c602ac1c289e9096e2b4c1e587450eba42bc1ce8ad8896f0e640c6c363156602ac1c289e9146a063455a8481158506361cd8ab9215e1d7c3c282a1031a0a645538a6519e62a3a1b1c0ab13d20e1426f86570946054c0ad864f0a2a0e1c39b87250d561b743c08363146a08d475189c9058a14ba1b1c39d09460e1c399875f215e1a5c1e58ae5148a128c1c387370d56009c11a8a5d1446049468340ab870a27a42518363096e02ac5758ab9073229143938ad8815712dc1c289e901560e744da839b156526d62518a350e4f137c11a91a88157195c251815302b6193c014872707362b5c1c391730cda1cdc16286dd0156290a393c235148512de4f4838509be12dc39389e1136a128c1cd8ab3142a01e453a49b58e4e27844da83e713d20e140148fe5137a287c5098ac906e6276a50fc42d076210d450f813701a126f624f84a1093a26f424689ba94271c9c4f083e7088a10b41c2839b13d2137c2518a1300f228544ecc9d906e62b1a509c4a314f6292c51849b58946127c24e91e91369278625b836313d20e1455c80291fca2b944f0802909460dcc5668a81135e284c56c47278b2227a225bc9e90b220e144f484df06c6128c1ce8399148a292c56c436387ce27a41c284df0946186c1f783eb06c600cc55a8399147e292c569436387de186c26f84a3156e0e645218a4b15ad00ce1c289e90c3611ac26f84a300660d8c25b8a1707322a1a25bc4a3073244d42608fb51472292c5634363955e26bc1cf40338c36137c51e8a350c36009c11a8a7513a641f439384a3094200cc0ea8363096e327251ec3991479) (ReplayFast.packedGroup 6 0xbcc191809d0c7618dc31881990b42107404882e31baa28a44d540d581aa07d412d82c1057202745f885f681ab07d412d82c10572058c04e857905ea18ec31b863101aa02442ee80d71baa0c9c191828b002229f41dd81ed03a6371480b88b91cfa142c48140d583ea15e42d4825b05820ae404e8dd5013a0c8c8bc80d483eb058c04e86370af218c40fa820f05aa0c8c17481a1225d0b56335828b0022030410e924a841f15e40cc801310523c5a0fad10503e1058e2e6825b013a3d1c3da857902c616a427583230342386a0b1c09d1e8e1ed41918579217e173412d819902c633cc17a85a1105225440f282d505d1028e2258ed9088902763188637041e028c31b863b013a0eec10786310af206640fa8951103e0e3476c85e9088a07941268f8b118224cc7bb8568871b112c226848503ca2d1c7d640a39b56028a107ca5105e63454107840d0b3a16841f3857914a20c8c17982eb0c6e18c46a4809d051200440cc82e314523dfc4d581e718c9083e2bc828900221e0c8e886370c6202741dc8b8a813b02740fac5a10b36113204ec0910c760e7c31b86310af2066404e820f03ea0e346d541f5833215e431886370c7602441cf809d041e07d41c6c81b077907d6051809d812218ec1cf85790c6e18c40cc86190dca29441448d8705e6005c3d5825b0e8202741c685c8813b0e7c00b801116560e5c28984c705c63c7c1de81c116060d242ab81b91a8e18e40de852c812315e4048828b00122bcc04e857901220a1c1e9825b058218dc31884cd1b5618ec00681ed03b6062c80b8db5075a0ffa04ec57901220a1c1e9825b058213ac31b863103321b3c0fa800d013a2904194409d831602721e9c1f507a50ffe6a58e7b1cfe30fc0998e7483eb15e4275863703322742048c1f5001213ac1ac81f504fe0c8c17984eb001a06642c3859d081a00241cc85251a2a382c6a4809087a715e4275819907fd07d61e9857909d606640fa83ff92a20ef20fac57905120bcc275819903e90f4e2bc828905e613ac0cc881b03eb096c1cc81f4864b2db40968b3e843b24cc0db420f92a20e343674091924e24ac25d892e80fb090440d4013848a097c40f400d801a439403e81d905d2004c048860b064a2252048c00d21ca01f40ec82e90d06083c7b58091002609042138fcb0b3a178419286730c5e0872192c6ed041f003404890e500fa076417480130482109c2f0825b12ce0ef203ec00d21ca004c04882411af2083c192807d07a60ef41ff896715e10ffe80b8cda87a733bc93d927907a620b480b834911c101f6120807c841f004c0068d7921ca0244120820f00fb01f47e5420f802600346bc90e501220ffc80b8fd5041d0ffe34183ff09323b021ffc00d002635e43418f6b0b3a43946e48973093234cc14d8de08147112c2e6825a804b0094051435d804a4292180c0250d950576012815c84b718dc3188672828f1c2c497400d801a49e40a38499001a004c0a486370c620254339414783e24394009800d012209048a288db04b6166c2f0889503d6205487b81a9028d096e8f38e32843b38644b98dea828f3d2c622409583e207ac44a87a6801b004c120800d0a9e152c441814713de126404a84a5228a1f8204ac013048215dc4a8855321ca058c78e83d309d6025482387e082c712448a887b4828f0904009800d12ce051c0f58d5f03e1051e0098241001a153c2a5888312ce154c8728f1d07a6068468a91fb191e06840a3400d83e212640098091001a16846f183bc801b1264872800d02c6413c009416383d606843ec839e801b12641ae90e50342199c32f866b00260244120800903d624cc0a38ebf026a04ec1cf8271001a019417141478bb6326a0a2cc91238231aa04ccf452119018e8548f728027004c0f8806281271a0c759403d9f9e329a009c09901260c9c01e801300c612648d0814502c6355412e4145828a35545e04099812600f4171809101320c9c7a58013090607ac0314099a1da49e2049c013060100f6031803d0bc6087404984990482096c0f54093a1da018c16f868301321304143814709aa087493d80931e9a00f42f18013037a02443198b8f024a46c41ff8fa100f224b42ad87e51822392c52a8d8c87ff1bdc721421da1da02440498f4d00c61a0c04c82df002644ac6658e168127421401e85e30d0602640318091048248940498d1f034219c440a86050c0e2922049c03d244a178c0318241043a1264049825b83521faa10ec6830132018c10e8eb903d508760098b8e8127468412c825d0126358204cc60b250100f68cf84991f75004e10e8013233e00f2032c06514c207aa01ec499002642148d0806301220b8c93c81eb23ce3d2c15a8f148027096c726849904b60b8c0a3813502760c9410e8241073e0ffc002800f007a29840098b671cb60264252909e87ff02440a38499073e096c17181350276018c032d1e7253205e4032887e84b7018c24c91a12256051c048813502760c94842825b115e103c5be83bd0136109425e913484b71a0c8d0912b073e3e8412d8d1f077a09861d48ada84b7468422f825a843b37b400a420f905e2da2031d0e5043a018c0a3813b028246841078d1505c20ba47fa86831a0a0aec230420f843a051c0a091a100c64394048820f01920b841748ff50d0610ec334882f1f962f12107c21d028e)) (q (ReplayFast.packedGroup 6 0x466a365c4bd099216fc76646ab81a206240a8467d8aee1f7a33dc2d306610d8e275857900f909de13b83628707112c25242a58a92151c93641178cf6036408b814d80a2444c3b48f2b151205646bf41178cf6061406c8117059a4874168891b108a05348fe87631f02495c48b82a50772248a152caa10666067c6e14117829a21140c291fd0ec61ce43b386b7022e24bc18a88bb0cf61864152892908de03f460c927f2422249c48d83b905be079446084a4854b0464247911f065645b4805856902b240e449141178cf603642c682db13be045c0a6c92d0776211208bcfb92225036603c80d90e46045c16d86770d55045e1dd8079125a036416d858d00f2277c49540d9a38a19f403c8723030a19ec36786cb07760e54496891723fa1d9c3a680d9059a0b4448d86d52332211c23c83f1077e0ee44918e990666249a06cc67d0e461b3c3658383109e19f430c814d0636045c391818500f21b3c36583bb125a47f43b187390ece1d3435b83952332211c23c8edf07e603f406c83730952369a0a6c67d0e46061403c86cf0d960eec49691fd0eca1ddc3b3870303120e543709199108e3fa47cc82a5124224a413d814c8dc319f439186cf0d961b561c1884e8d9f19ec0c681a100f2027c847891b05be170c84e8d1e8cfb01e445d818d0e4649cc18a455d8d9e0e540c6867d0aba466c16f869901be1c8c1668079125a1a0481f46cf872a1b2e03c88448cfb0e5439182cd00f219f48cd86aba236211229ac76b22290e561ca919b03421aac617819f077601e44968535125d0e5603c888b072a06340d08c2f0352402412086c11b76050a360c1f103190e560478395031a1aac0d08c2f0352402412086c10d962d4c0a146cb85a21282360cc2f07722d1c57b46ab8342063419f869980f2246a33ec67d12590bb62ff827d06220bb234bcb3119aa1a3e1bb8cf68cd3306c5dd46578b1a4a9a327cb3f06ea34aa31cc2430d3108de271868e8467090c0c6411d846608da088c11d022118d62bc80910b5517760168d42849313ac2ee415d82ba1bcc124462d81a21282303c44d094918162d3843c84ef0b3425d8276853b0a7423b45f791360b444ae44a5894a2e4a2e4c1251fad129673e8e7f09ae377c03c85c91cea129461f45c986ee3dc22d9ca2f077916162c285b3014a30cc14c8bf68b0b2dfc5a0454f826a04ec0bc414d891e05347d18a2c8a970344361452f9e5a2a22136c68304d914b679c81488a4b090c0c686988a2708d469643b1938627220adc3b102b5140e10e8bf289eb405c36a82ce81d30ad407444f18bd61a2217bc67305ee31fa272c0110f19137e150847683db050c0f644d5a2520ba225dc29f1ac512de0d482e082d705ac44344a389c608d452a44a18942128c1ce8cb88947128c65f44a5804241a2250ccbf094232e4251c377164d12866378c8f197e075c5f38cbd198204cc1cc8cba893f18dc2b9446985e6329221ec59108ed080e2348f630c59063603c8203077624b403c892b00f223848cd81850d0247f43b386b7093e063410183bb1e8209144c6919b235e3194127807900aa473c83888ba831b01e4470843d233606342218915124d127e03c921c887b0ba403c8cef11c106360ec82e9087a080c1dd8f41048a027c0ec8079235e319412791cf117606344c683b9073a0b9c5a385c7239a371221ec203235e0ee448e4203887a080c0d0912b1f95080e03c88e100f2080c8e2850f093a222c625892a893b01e449844998bc2096c2ca859b103d0a5e150829689232c7c56f8b26890b36bc45f448187020b3a230c0e124a5117e31786350ce505f60be82db01f5110693c87f71bc51096526885c883b02f455643ff8ec61da43878f2b05de055c05843d39cca0ef21cbc7fd02510e568e780d0871b46ec2b5432784860c1e11e832102824b0217ac32d20f60cc216ac0912319049e03c82430292049a15cc2431c1905be0e68bfd07c639ac217816e851b2f34890428b96aa3edc29190830b090a2622083b1153109fe54a839e843301e41ca420f962a2f0c5a48bd302662f3a106cf4719e63d4a0fac4e51b09074e2cd8595103e3fd20ccc81d165d058e7cb890481af22dc18788f680cf019c2cd80c280cf02442bc80670c1645e414582872302005c4129061047e074c061406780ce035c048800d0776066412180c30b3a368c44a80d116160ebc0d08c9481af1a0c061cd5f1f59019e033815f012215e40618307047e0ad48bc81d31f59019e03390f9056e476c0bc406780ce0244121406782d60034048857900ce030c7d282b522f2035c16f8bf311661b0a06bc2b51f59019e0b880670af2035c5aa820d1b4615e45fd85a880cf15e406b80911aba019a06bc825011e140a033c0910af2058c03391d105c60a3427a86830bc2090c10c406782c60adc27a82b9001a198c04882431176019c10c868301ad074e2f482df18ca326a0b1c00d012208ec45d857901860ad433180d705be2fcc47040d7812215e42d48413081a1fba06acf5b1905027600b827f0421024604e863b0122166c31b863101aa36ac0b1800d1db2035a0b1c57905e629dc00b8d5881af08f40d0891281ab02442cd863b0c623b6404e85790c6e1b948e882890f063e4c004801114fa0d649034091813a15e406a80910b520b8c82940918af20354144801114a2) (ReplayFast.packedGroup 6 0xddc93445018c5e126a0f1cb3d03c6075c5a644818902405a26ccefb176112fe25f835886870d0c26c914889ef168c5a2829b099513a61d4839e803b00740d38a6884ab16747c842398472095208ec11d0ea10a5e14b8e2c87fb0c743d8419987fa066226ac8c1217d133e1208a2887ab05a43db429d853a330a136c59d04d9072e1fb81ca82db008c545415f82be05b200cc01907a90a961dd82a4897701e4039817f1ee912de24987ca893b2d3c6774209a30a47520cbc197041111a611189f0889301e435f42fd82460bf212ac2550f7510ee1668880886b07143ce43dd832e2d4a1ecce6310990d4e0cb8dba85ef11a464042c198b60b0417b431f852631b2183c5730b550aee67e8cd907d233c2146c1bf218211da131c5350e25083664280091671060618f818108fa14a42b28653257d05e6195800d0651002610980bf005a0aec1a980090486098c9238179041a318445e828d018642da146c12d0499098e05f802d1c3508360de82e882f30aec0048f0702f1002605f802d0012386a0bcc243005a0c1a004c2bb048608f405f802d000e00142f585e300124ae46588672801302fc01680051962090c15d820d224e04ec09a85eb0bc608f4004828d04c63bfc21a8179049e03c472b4263817e00b456d420d857608f41a980bf005a002c003800d07b207fc1318f63244a08342f191a11a323bfc2a884b70a01098e15d8353047a001c01680bf07b207fc005868304c50f661218323047a4ae482586711c350d4e05f802d05760af646d8e1a857707c4132c02d017e0024763824d057602fc0168adb1d8e0994626888084cb02fc0168ec71e4202fc01680091d8e2b6c15e82cf189a099215ec24d057744842bc829f24590a2e3f884bb238634e2126cd29167e0ddc69a414f8576093c0bc40f182e23f0a05fc0f10776053c05f849d005a001c0028243047a0f7415d82bd056a10ec1ec8327257209340d6839724f20a2c0c5832d04fa2eec76283531f650f66002814f01e20f7421d83d9017d10ee3e386ff1d4d0f7624e80f1029e00b40f583dd064e1bfc17443dd87ba07ac24e8243029e02fc17a912715520ba424e8243047a001c95c80f1017e00b400285c30d0e1f1c53e828b17750f7624e823d048603c405f80070d0a0c8c1ee89d508750f760f5824d85d2053a078c49d048603c412683dd216a053c05f8f070b861274893814f005a002c00384990d06467c0688f6316dd0f7624e80f1005a053c1269127047a090c05f800b057a1ff412d84ed036206940ff8d1905d109360a7849d005a08f412180bf0012001c00292b904de09341ee821d1b663db426a84f117750f760a780bf000e127401680f10012090c137824d057a08f495c82df035a034413e828b17763d1c54a85ba8517053c016800711b62c4c7b184ed05160e7a13ed099237109361268ffb0b863eb2137d121099e420a126c1eb0cb1083622180d0829f07c405f849d029e170c10680f101a209341cd826f1db2167474b426f8486449c17a86590ff60b1a126c919019e17ca106c1f1005a00140e087c70dfe06da0a7c0bf029e21ec24e8243017e00b45dd820d01a21124190824c841b2c1c05f414f83e2405c01684cb01e207c480b849d047a090c05f802d03ca0ea41cf83831ec6083205fc0bf05c609ba05fc49d047a02fc137849d005a001c002814f04fa3aec5dd86712572090a13ec0bf03d6127401681fb049e09f4068858b048613b436a832c84fb02fc002814f225603c2137c1f1017d009606f8024817f0b8405f41b98d0618c42cd8b0a817f0b3c25281b9093a08f40168009059e160c2dc81db04de19640fd90b5050a02fc2c28843107620e48fa827d0ab638c205fc49d0486001420880bf0bbe0dac27b825b1b2109be24e802d04de13a20dcc49d047a00b400282e10382114c0dc81b324f2077c3e381fb07b9160e167802d099513a624e823d01a2476c121802d08160fec3dc839f02df0ee48aa40f1893a00b4078826f02dd03c627480f1093a00b419391bd077913a624e802d04dd03c624e802d01e209be283832681e3002c00380052262188c006849d005a27fc2c880f1048643ac1cf826f07520ef2137c02d11e200b407ac8db177503c6300849d005a002407880f503be132c5a2829b052220f42d180510642450c5c0813797062e1a07ac02d182903c60058007000a44c4311800d13fe16443008659093a00b400481e50c823bfc04d855303f603c47a98137228613a48bb85830e7e38ec5d7867506ee424c07a8d6882df1274121816f0cb200b40058007000a44c417082cf0c46003425284cb1dfe10b40a08135027609bc85a8ce51b2238ea137c2e10b721b820b7c49d03d6090c0a0849d0642002c0038005226206f40048285093a01e4016801f0016001c00281f1047a0b8c6e38e23073e359c2e881a9152a2eec5a28b5f11b617ac912816f033a23c41378299025a44f472046e1859e132a36ac1ff12f1173e00680d0893b12740c6802d03e207ac2e783950286236c2028eaf1775173e0c681f10342173c7838f4b0d9f49e406c45cf831a07c416f81eb033e0b3403c849d019622ec016919b0d9e173c4f286990b5e286c06f88fe8d9f06340f881eb093a032c016840b0886426436784410abb15747a546cf862e0cc42d1449d81a2003406cc49d01b2))) (q (q (ReplayFast.packedGroup 6 0x7c61c8dbd0bd601d41ce808f042635748e7867a80eb007c1ce83b9025601dc03a808f0482141c3fd823d0486449c0ff81ab234202dc12e82e1168e0ad465541ab881a06e422640b7811e468412e8b47016d01d6095801f00ae0eec3fd824300ea13ac61c840d0c6a33bc7818cbf1206156c64740758256090c11e839d070a007c1dc83bb035636f422e82e10bd601d415a907b05ea363c8d080171aa106ae18f82f509ea1282095c3bb125a0d4403b88e11116143402a837d0e561da4495818523f902de7dd80930201008e011801e80ef007c0f880239872370200fc0b703ba01dc02b839d07320ee40db8005000e007c01680230256074417082b90bce178404f81e30a5a1864318849904b62cac181895b0355078e2f083bb070a07ac11e8ee7112a0bec3ae41d185c601da095c023036e0d5c05b807707720eec09581d10b4e179c3f0851a83a3084c01181b7003e02dc03b805707320ee404f861900ce3ecc3c781ab92a622d479b87870f121aa436e8a83162a2ffc7b48c5e8257008c0db802d06ae007c05b8057073a0e641dc809f1e36366429686350c6218dc7d9867d18e204ac7c24075835632aa011c07700b20e740db802d1b7a438c8af8143255a008c15a8074836f02dc03b904f1b7a06dc05b835900ee413c1ce83990772438c26084bd00b2170c0e887df19da455c40686ab011e3a9a0e8cf471f6645c43ab41b7816e0d6425e8077209e050c1dc898d048a07445a381b7036a004415a80d31955074603b80b7209e050c0e888fa83bb002c2628358816f09041cc839d00ee09d417383bb004602dc0a191450802476c4278463064d02de1f3807700ae0e741cc83b9013e0b8403a8b47056a077405b8027046a04ae6e288b5179214540958a82816f35ec6b88b491ad634fc6bb805d016d07762018401255901d603b82e10552015c4a9839d07320eec04f81d1041e240c01081dd1ae235f4687805d0ab213cc86d86e30d521a6c54180750712477c1e4890083bb08d44e48a590da63ba472e8da48047015c4a98077073a0e641dc83bb162a2ffc62f81dd00460dd40f18b47181613cc0f582e112060aa486d86df0da634840ce427580ee0ba403b8143228a0e6402b8cf717d6339c64d85db166101de03b84a483db3bac7828c630266360203bc1f100ee0b3a0f1cc551daa3b6c0998d6a80ef07c40ec80770be645142e183b91cee4af41ce87fb070a090c17a8a7280ef07c480b40578772015c166807703c63c7c0f284fc83c701dc02b82cd0772112c22683f71d323c7a03bc07700ae0b343f585f280ef078c02b82cd073a0e641dc807709d60d5474b844523b607c4233923b03ca13520b6cbb3045a250203bcf2f00ae49cc02b82cd077201dc0f282ce80ef303459b405787320ee41dd809f03da078c48187f102da36246028d75100a008402e837500f2157c03b8d6f0d4a2d1c34986f91a2600c413a805682db1fc40f683bb03c6240c3f783b9013e1fdc7698375100a157c0b686d70df609d40f681e310f109d647c8901055e09d2402c3b917351fde0f681e30fde0e641dc809f1e1e319c77784e714b201e45cd47f183c61fbc1cc809f17be2c6c5a68bc709ce086452c409d8ff608f44128b63013a44823f7c7ef228a12823f7cc390fd7451467c41ed83da45140f88c3919f107b61dc814317323a141ba81ed168e39ca3f0c507224d14b6296833083c7078c88647d9885635f23e8d05d185d1e5637787948c1b246422641218c1a04823e5c1f112091efe89383308aff17cc1fd8ab11ada15fa3dbc8dd107918167ff90c71fbd176e26b802100f241a22e2c08504d617122c7c079124514d673386c2897f18bc30586310efe0e7a193d1d3100a33d215dc3e701a23d2c4f78009064e12fc5b2416585763c340068e5302ca176c7d890550b1e47847df91e11fba11ec29a90708bb70aec786800d1ca60f9c32c91e108f646ac63d86050bb607c2302c4772342024c32282991c0632ba15dc59108ee0f9c30286191e96478474a87b720a211e4188926919ea0efc3d583510bd20aec25090f1077e44741f38cff0ab63ef483d8f528f77182c1918f908f6f11e42c8926f1cdd1ece00491368f63294c84582848f5724fc66789768ca71a0c32947a790d21e7e16888c48f3b21a416d88d48f1b229c445818110d11e160048b288f0700dc378476ba02e0e0a3afc96704b5194e7dd85f08c9306143f345678c92194c2b3475d84b60cb22b4c56920320ca2272c3f7085a13923a8c377184503a62dc876d01d111762f18bb6839b073422e91888e97188430583168c0b18643024747859a124456f8c7506e631ca00dc68300351d160458b648e7f1cfc02a805310651cfe41f805110f91cce5f98904826f04dc1b983771c8d0a961528cca862316442ff831121851cbe76e874b21991c9e002800f035e25ba38fc53d0d02432238ec0bf21110a9614282a51b711c5e2ad871380f224b2381c4e316751bde16f844a8de70b3c25246f18a9e3212272c36706d2132427246d58daa1292376c6d51f76104425046d5965a1b5480b46e1a28a474a36ac66b0cca025235fc1851fc21a167be8e48863f329423b829f063d194665a927884bf091412f882904b516ee1df90cc8b0723b4473811710e915963df81590b8911d60ac87be88c311d432884608a6b) (ReplayFast.packedGroup 6 0x42ac8428dc11b7a1a0c3dd805901a2002c1dd86c301ae43544b8850d1a2220741ef83e31f660b2c0748af680eb000c00680750c5a0ee400f90ab07060c8c58e830501b6128406ec0030ff6124c7dd800b17f6007c00480cd096e1a7c54a81ee81b70eec05ac6ef1d0e38c414c8d4e80eb22840068dbd0286007c068890100af01542428b22803f09b4341800b0772124c5b791a1002e48cc1f2400380ae007c00583bb0006268406d80b50772124c03a9233073e040c06e83cb110903764be853d092624ac06e83491ac245547d089a30fc60f6c4c841038776000c4d083b912fa14f406d801f092602d402b82cd01ba19141048dbc81bb161c2ce822b1345036e00f800d01b5000e00f800b0776000c44588a30d020ee444c853d0206045c44d800d0f4621a418c847b01ba1f2208bc3bb0006228c1dc88990a7a015c00f800d022d040e1dd800311460ee444c853d00ae007c08180b5022f1e8c3a180231149040e2e7801e81bb2bdc0ab81e0804708248214003803e0034001801f0d06008c23582d30b3a036e068807580ae01be0059020804701bc001802300ea061402b801f0c323e3c3b387630e9a3e0439c80db06161d2c1868319042a3e4412a8ff51196161c4b381d307e623240b688c3220e088483340db8006007c06d826d01a2123406e8cf481b706140378f8f0ece1adc01180030b86007c06d80dd1ec6040c8b182cd05be3ff407e8055116d040e2ce914d0d85037600f868300160b4c79f8cfd19ae0ddc59940db803e015c70c80db0b3a45342a540db8d064672037c185077601bc4cd80b51b6e234c388847124d502d6006801e80df007c00683bb0006007c136898b004618247fa800b1b6e234c068854b08f60ca409183b9091a4aa48d58fcd0b95000e03a801f00160eec05a91e5104620844d38fdd24421d9c3b286b71ef6040c4cd800d1b6e234c245817d01fa47fc60c898b01b60374010806f1326000c1e887490fc60f341948e8a820702d400f83bb134e3f7400683bb1b6e0f2446940b5804601d40c2801f23fa1d9c3b286b71ef602d408182cd001a0b6c3ce83b906321c440f280f9133a038460d8e771329040e94880b5877206148fe87651ef6008c03a801f001602d4166800d05b607943ce83190e2219a44ce40b580aa06148fe87630e72015c3858981120a14f43f383751f524a5c4a64023830a015c00583bb016a0b8c78f81030772008c29e8da10fcd040e4d392a512c902d602b801f016a01642ce85e9001a244a05ac075003e02d408184a5001a0b443cf811701a2257424691aa820702d403a801f00160eec095800d05a21e7c951811701a2257418c868108f61f2408192a9091a111421685ca825704ac00f411787760034168879f2546258418c8472816b007c2ce8683001a124c1694075877624b434080750e1a246a03ac3bb125a061402b801f016a170c8fe87670ec61d943a687391ef6045c48b853f0fce01d409782df0f262382097d1630b3a04ae006862c80eb1fa4166800d22c622ec2c3859d0b361654492847b07e61154490860b00ea25441b88da6822f02d408b92952439045e05a83bb125a015c08b85370c924a548ba4117877624b4340833f242241ca05ac3bb125a061402b91fb028d01d68fd82d11fea246a02bc079077624b41ca87230d02466c90687630e72007c006870d0772163c0c2800b122e246c6d3833306b6249c85f8a5b16262bda00fc0d900160eec05a82cd003e045c03a812b189e26841dc81e500ad04ae1dc83bb20a201d40c482cd077604ac95188a31f4e25fc9068ef90ec6252c7c080890a820ccc1258d9f132504ae00585290256226429e862520c904ae0c28ef902d901d60c482cd00160eec4d288a707720b4482889831df225a4906894f03ca1d8c7c0906703e60f0a02bc52916bd007e08b8317066202d4166800b0776007c62789a513420ee429481e516ae3a4200fc31706621e8c05a82cd00160eec828801f02564a8c45189a919d6152c1dc920d00ae1f241e4897f03ca1d9c4bb8103133604bc3a987e300e904ae00f8331016a0b3400581810f1a0b441dc896903ca13da00fc3bb11a6007c46b40b5a3b61fec00583bb077202d408b8adb1c3642f45a382251bd20cc419584f117d2213c59589e71622016208bc88b1262045c49540b78016099401740b580163b1a051c00b1c3501de512847d04d101d61dd8993088a038424383a2803f14a400f405783923b743b28f7b08fa0c4c11185d6803f1e8c1dc801f00ae0604116898280af08b4491401f845a2322005c01f001600b45b387fb003e0e640058919088a29e479784bd077216d454c836b239e1eb2011c3bb02e625fc3858980801701d468a8075004601dc005801f081a11342f28af3000e13ac183821307720eec12983031dce07c476180b519de0acc91d400b803e103422685e514f22bcc0058007000a13ac10980570772165405181970c16052c00983028147347421491bb04b501de03a80a300ee3452051c023190101de03b808f239e008c03a8213073a14b4051865b0cf5028e1ce801f07720eec8af80a3089a0fdc74c81f11e421e5203bc02300ea084c1ce815f16a244cc18f402380ea084c00f8057073a0e6461c8dbd004601dc8ed8c011aba08644008d1516a2186c105915f08ce21b402a890680ef)) (q (ReplayFast.packedGroup 6 0x3704167404b80ae0e6c3d1805708d6007c1dd806f20a23f843b28f7b0ec61ce4033804b090e023c05183b90ff6000c02f899f11ae260c388870d0616148482c894f06663ea44cb835b087e18a202fc05700ce002c037801f0096121c3d1846b077641447f087630eb20f9c0018213013e01dc04e88cf077e0fd42fe845908ae2fac67c8cd500be425a04ec7a300ae11ac00f83bb00de41447f087630e72019c051800b07721fec00180771192027446181fb0c822bda04ec3331f521144466407780ae019c047806f0f4611ac00f83bb20a23f843b28f7b0096121c05187fb00061c341fe84af062a25844ce82cd20f629ca037c0570016019c0258487011e0ee43d1801f0776266485389a112fa23444d283fd054e19e435e87bd0e721d642c3864b077e10842218991055a01dc4a4404b80ae019c047801f014611ac00182130776027c24d82fd077e012c4c490a7134223444d2859125121d3c3a686c70d761ebc3b981311cb218ac19e81070761012e3d1805708d6007c1dd90511fc21d947bd87630e72019c037808f077202744c69077119625ec408880f131e3ea43e48131205e1ea41b0810700961a44019409d80ae019c047846b003e126c05182fd077e0ee43d1801f077641447f087670e9a1adc5c2928911ae396404e40a3865a14d204ec01f00161cbc1f8890712d2161c0a184a103ca1d1a047c7a308d6007c1dd8ee3114e21a445188a10d8619e47f08473065a1d9c44f874d090e40c42dd889a80ef000c00f912680df01bc033c05701a2000c00480cd1ec60064642800b07720da45dd405780160e7c02b800300ce473c283874480cf01dc033800b09d9019e02b801f00060eec121823d224e24dc19692b902de023c0f881eb092e019c740408f800608f40b7801f04860cb488e82f5126e449c95c83bb011e0ba417088951ff60eac773408f803e000c12182f50ff602dc7819139094101de02b801f0006028c26480e900d205bc03b85ab011e027405a82cf02064b0a06dcd4501b5040e88e83f9094902d602b87fb00060b0c164820d09fe02d204ec01f099216940b7806900062d6c2f382e1013a13e40d88e810421023e264801f0b4a015c00184fb042218540f881eb09f2225203bcdc101d205bc03480a300ae007c00583bb00ee01646de8103036213fc1088615011e2eea081c0a301d201a40b7807700b2132402b800316b6027203bc4c9003e000c109800b0776040c6c382cf022e20946778903123e305c03b8276822f002c167801f000613e408b902b065a399c53641178366321418f410380ae1fec00183bb05860b2410681b104220bcc81b82691796328a074c23d000502d60058af68147015c0018b5b23b6007c26980a30aee469c0b78d0d047d028e02b800316b6134c8ed801f0016028c7aa816f047e0cb430787cd041a108a051c0570ff6007c001800b07760344121823d05ea449c49b92b9063e01646de81430596023c19d8623171d023e278867100cf0eac2aa40578006002c86f823c803f019c0058e1b00ae023c17482e3003e173437b401f803e000c05a808f014611340018057011e007c17482e301d206b40ca88830a3a08f2051c067014503a602b8fad011f015c00f80030b361654047801f001603a431d839f01d2007c02b85e104b617a400583bb07662eea074c683000603a41cd86430c161dfa074c215003e015c2f085950b36037422f8951003e00342ce80d100ae178422f85e90b2a002c246889d15ed0376005839e80cf015c00f80670bd2002c06e8bbb00060eec07483af0766368c1cf863b047d03a60018057003e019c00580dd097e225206ec01f00ce16542cd80570006023e50784cf00261f441704067803e015c03382e305d2023c19f81a50ff63c62047c01f00ae0ba40018129011e02d612d8242811f015c00f82e300ce002c2e6844b17760ee47e94057811e07c402b90170006439431680b50dda1b5205ac00321ca015c0f89017092618b2047c003016a090404781f100ae405c872801f001618b42cc85a104be20a486e823b0fa216e426540db9206035c72f40b5803e036c12d80b481b7015c0f8801f01b6405c25084110949036e1dd83b9250d015e02b866b025e007c2ca859b00ae004c33581f100060eec1678075257602444b387fb04763b9c2404075859e19ac87384f90875015e00f81f100ae170c2ef86f280af000c872801f0b3a16542cd868303e2002c12d867304761824305850125821f44167812e803f000c02b801f202e0b3406d87fb00ea00340058493215603747dd842306461b1200fc075001a007a06dc07500ae003400f8f1e80eb01d405ac243000501d602b800d01a20b34001800b064601d478f8fc10ff602d47dd86c50e7502d602b807500063c7c166901711b21fec7e083bb23ca0c8c00680d1001602d42e6844723a502d631982c70252066a03ac07500ae0b345588f6f0c6501d602b82cd0125015e1dc80030776370484280db0646015c00f8dbd07062c7418280b480af000c8428dc101a201d447d8057113501d603a8003210a036c185862d1b7a1a0c6038f6707761c0434080590b8603441918dc1001603a4319871915ee2d1c7e686c911ee22dc35f887881d31a0c8d0839f22be1cec19d82710399036e0019085215618b400191db0ff61914246863f002a) (ReplayFast.packedGroup 6 0xdc37f85810812293200bd1230d0e001c2f790a90dfe005c343856b000e1c6489185ef059a151c01b85812152110c205840f1e6a457c5af822911e2016405280a70142186c484888901fe242a00bc0bf0e3a034c8ab80b905c2087416540078d0e15ac2a1818d0dfe1f1c105800713de2d940684007831a1bfc343856b0a861f1c1058017006e448c05581df21ce001c5b2923b0c59005e84180172211077e3e386870ad6150c10591230dfe02ac87381b5209e0702055c0370b0217a477b8b30806f1a1c0c686ff215215ac5f980db0a8600ec01b81df01561214008800f000a1bc4066823f21d22b3a194c13104ce223a193d01705d21bbc1828b9681330024413801701310c5e4b886c2862b0a54654431395ce3ae2186c06d0f6a4ab2120cfeb032d040e12087708007000c081430784821d7a037c24100dd012e120804a82430904090430580061eda15dc0030575059600181648607000c2ae401d8482007217ec0031a3d05ae120816a85f7000c1e942dd800616ca16ac2410931074e12081d28593000c21242c78006382a161c0031475019600180648583000c39f42b980063d62159c00321210abe00190b0855b09047e8411f8482047a153c0031ca50a2600189fe84fb090472d4277800643c213ac2411e5109c60018e9484d3000c75a426580063b9212fc0032009096e120913084ab000c1ec425380063c32125c003096108ee00182dc8473000c87742318482202a116c241084d01ae120806a8457000c345422580064a12110c0031e9508560018600842309044fd420b848227d2100c241139907be12085bc83c709044b341e1800619620eec003244507560018fee83a3000c8ae41cd800647b20e4c00322cd06e600191e0836f000c7d841b1848225420d5c2411055044e120811283370904409419780060ef20c5c0030315065600187c48313000c3e04185800620f20c0c003109105f6001884482e7000c429416f8482134a0afc0031095057600188548297000c42b41478006217a0a1c00310a104de00188348263000c418412f80062162095c00310b904a600188608247000c431411d8006216a08bc681059a09cc45b922b00f2041c46a850b0462483c85c87670b6e1ca43d088c50cae46f443488c900a247bc38f902d06f9041e16f88c5211e21a2081ce5315461eaa074c7990ca102ce2e985f30e6502365d58b6b011e156c03c84d7011a2e74587839d07322e9c5d085151ec21e0439286cd17462a7c361408d9686428c0818351161e023c07486db0dba1c842d18ba5011a2e9c1cd8bab012a2e82046cb0f0fae02cc083402b8056186c1f7808c820f2eb43618bef1745040e0478b4303ae2daa074c4dd1ed2130c58740dd89d610342d440dba152140a06ac3bb0849031e09b8e411c7a0dd45c040b78926110205ac8d112fa021c35640a383421b3a04fcd9b1b3a186c6cb409d9c4e38a430d8e20811f3124756811d1ab6023c754809d1d1e37bc121818d073606f474e89c90dba0252047c6c308d602747478ead1ab604745d4808f03aa37ba04ecdef07323a746248ba91d5a09e46ad409589c21cdc3c4800a811f0d446ad8ea9025a38d474f8ba517de168a046c0d50ec1022e09c839e80ef13ac16a406f8232278c1c981612075019e19b815c80b30d343fa8377259d015e3268e93051602f4160404b8bc2179c20984eb08be15cc5108d9109a501062738702805f3c9c11e820113ad007e7f087651ef61d9c35b805124c1002e80d8003808219ac3328003012a3702001c0410cd61994001801f00ae002c2e187410de5002e0018041003e015c67783bb1206161c2d79017120a244479887a5116e3b4448040038096010433586650cba000c00591cf0a0e1fec5ad8243047a022c0468321229603740a0802f018e332c26685c30b9a1daa00fc00b09da010400f800300ce170c02c8cef0fb6314c2de40678f46010433585af003e000c1dd82e9202e33bc0338903120a40ac83d828b182e16c45124067803e399c19683bb1b7a405c06d8dd680970104005804b086e10bc5dd404b80ce01bc0258dbd0ed501be02580671b7a010400581ef00de173413e406f801615ec78f84ca80cf012c6e0804b0082170c02c865d0afe017e16784a080af19ac33285e1012a0ba2025c01f0082012c1fc86650cba002c5dd83b9086e31c2025c66b0cca169c2f087410b8602543794041a3b61fec0258be90952141c0c48057003e002c1dd8495091e017c32f86671f3e01048dd85ab00ce050c11c80591b7a0b2c2f6881d0b69019e75b8bba80bf012c02b848f092a007c1dd805f00ce1a24037881d0096015c0c4849523b61fec5f484a9003e01dc5a38ce506de364402c86ca80ef002c5dd406f8096476c3fd8be9239e002c0ad8bba80cf017c02580030ce6456c0258057091e476c3fd8be90952007c00586eb06d62eea02fc04b00ae123c24a91db0ff62fa425480030a0e007c1dd844d088a017c339806719121abc375851b06d617bc02c906f1d4e0b2a033c04b00ae000c0a0824280bf012c02b8495088a000c8e7808b23b61fec5f485070cb6017c0048f4502821ecc56784c70511017e00590210096015c24a844523b61fec254844d0bd6000c6448b1d0bca141c00f83bb00be2d1c5f981eb1202240c47b86231fd2289202fc00b0996)))) (q (q (q (ReplayFast.packedGroup 6 0x1f400981b10a6e18ec235859d0b0e1864044830f016a12b43b387630d6e1d4c3a687390eb22e141f883bf0286252c49f893d128218148d1837f06b640c452d894708c225120a1c3bf095a1d8c39c80d1010a050c135800303ba25fc1d3906b06b60dfc52d90311f79050e042852f095902d600680670b3616540d8801301c6018c4a4824712fa12340cc80b5059a313c57f8e99132102d6009807d037206c405a408983aa234415384ad0ece1d8c3b4874d0e723cac1f988c911a6230c0b6910720fe0d2c816406381c616542cd806700fa004c0d8853708d602e4006858703aa04ac0a382c302be057434084ad0e1a02243b38763028647243a6873906b60fc41d283bf06fe40c452d80630239038e09885950b36019c03e8013036214dc235800d01c621bc438886710d6061c34085c51fda02140aa40e38b2a166c033807d114605fc18783190b2a166c03380130c7611ac071415586ea472208dc0072102240a085c6810299038e4508131111e1f3c3e988970d02038a073c00d0b3a0342033c62f0d0619cc2df8741112a36ac31d85950b361674006806702360344316828f1959019e2cd862f0d0619cc0f785c1112a36ac31d80b90b2a1674006862114e207cc291820723e60bf403383190f4e18b2033c8bb122e0cd40be82c71236249c494808501ce042c18080670eb61cd205cc1550d06056c2ce8dab0bee05540ad88950171056e2ce85950b3601f44c589890d02004c0e8814b029a226a071c0e31fc10556006859d0c1618c40688316829f13ac20685aa8293065c24a84e8823f3c44095411185be2f6207fc239120101be221806e807305c401c40f182c20f5206ac0070449034e0a487d4807300e40ad40cd843e136a063d2cd03d502be77a80ae8177042c2388c428117094c2c681b680c70f04097405f8836198c20f403d8012034a01dd18b18e100de8b88110802f08cc003818d002e00dc00683210076099c1598173025205540a1803d002e00ec003826702520b6417483828077063401b8321001a005c01d815e807b0ba4813403b800e0ba46f88163056624fc194858d0cee05540278183127a15848138254806f078400b830b000e063401b826700760c8c4618163127e04241648fc9016e250a01dc017006e099c4618017006e099c003803b12b2224420489548077005c01b830b000e0acc174805f007600f43d2405f84ce017c49e858d05b23d4c01e827b0e0a1e942ec81d70545017e16c85b7007a1e94913403d8d72099c3b7888e8077095433b858d05b243ca01bc131000e005c09482d700aa143c1748b96802f005c0c688b7001a0c840038905120e405c17488f702aa0e0c81388f2802f005c0f08125000e241418582c90cfe21e480b84af2486129448384a108d63cfc031401785d2001e00381e1031a090c0038017007a00ec01b8bbb1dfe065c85a809b07520d947ae808a807b005c0c6803d00be449a04cc5750c2605ba02fc2d5048500f60c69127046600f401d8037000e06341918ff7061a188a01ec0ab002e00ec01b8bbb007a017c27f821b06a6034202fc017007a178401d8037177602fc0c682570462017c45687ad027d017e0c6825903f61d74121403d807600dc5dd818d0e32017c01e86e90d06026412c405f80761c6487180371776063485a8feb0b7207ec7fa805e815702fc3e1403d8bda438c38c85c1007900ee0c6803b000e005c2f185e9042a0b8405d8241015607f45f9849d035e096a05dc2e1001a0a240c68623087a02fc38e823d01a603c45be82428157001c01d800d0512240c33c8017059a110c4808c1911f9028614c80c68077005c2f18007031a00ec05f820d019a48cc170827d048202ec0c5814e8077005c2f48037014200ec7c18abe814300dc57b409983f6017a01bc017000e08541668271006e240c48091fd0ece1adc18280fc806f005c01b8007206a127454885c7081e2864311800d0b220a2201bc2e1002f001c05080170b720ae200bc017015600dc206840101423d1c77f4017802e00dc05585970b3e004c3a0818d01aa0b3c2e1872701321a5a06ac017006e02ac2cb859f002602e63a084a48157028401b80ab094202fc84480d122ae034c00680b91b2229cc2dc822e8157001c3118215002e00dc16b82cf03a60a244808185031a0c4420488f70cde22da050c017006e02843a087fd0075029e70385f50a9a07fc0f740a1806e2eec0038cef0dc2240a01dc0070571005e00382b9000e065c0c68feb03fe07ec01b85750076185c0fe809b1f36001c05080a7000e188c14482150cb617e42c3818d0a62090c18590c3002e424c25040a79ef20b72050c18d1fd607ec01d805fa586063201dcf9b0cce199401b8007001a33242cd90f71e7e08542a89195094100de558818d0076096412e81fb02e20e0416780a7218200da01dc03b031a2ac42e18727013200de67780368077017c167818d1d2e2ac405f80a10076029e67785850309028633781fb190a3a2408f80bd061100ee142828700222a4a01bc3050921005e05f854f027600ec67d4007802e448c34380070bde0b342b58719006e16042a386ff01420034477887911f20acc0428183087a23ec221830501fe23f2050c6870ad6001c01b85432152063437f87c710f21e8c45b80a1120e0ab406a835f08d623dc34284ac8143) (ReplayFast.packedGroup 6 0xe646ed403383d642a4343912b05be0a0c0198321031500ce14182f91535009e0f890fb0aae06f4019805d004e39c402c80570082451468140578aae06f4019805d004e39c402b8a58804f00cc02e802700c201640de855721f60e647768eef1082272477886d71ea212d430c90011dd1017602c805d0732317202ec0331632319c0de85570a2a43ec082403398062d2c03080590aae36246c183991ae6017428a80631de6362c30d852b0f0e1aa40198d3480c701648a28c7c80c30e7402cc1bd0aae01640308ecf18a23af428a8a8d1ac9018603082430aae01641cf81bd03d64b345af822917762d1454692470a2a2cd41b98ed680c3016405180610aae06f47138e0f0a2a2a3469a4061814630b202cc3b700ce01b4031839b00b20184114405980e200a41098557037a07ac9668bbb168a016423f884117ba236c57b40718426155c0de8bb518a23b2c01081eb1aca4b344208bbb11e2236c66c406d80c22b6a033d0fb0736028c6ff80630aae386c56d80671b6245540348b55196e1842033cc2d00521e44474812511ca327a031cb5f00c32a540f54057a1762f6a028cb99168233bc5868051171a01845c8813300ad018602883991719015e1ce8b9480a32e641a8805106a22c345a081c103b6272436984cb0e4a065c1d083a9070e2e42028cb0d16823fcc5c68029172e33bc8bd86d30e4a132c54a8b47150a2e42021c021008601ea012c6b10d762a240ac90d880372ef48d14015801a009406880150036000c3418c0700a2000c341817b0e320f7c036889a80a3000c00a919f073a3eea012c2e7002b005400dc025003600341738912804b015c012401b8d06001c028822d003620da028c05100c2001c11081a102221a6406f871300f200340ea80130d060b440bc80f70c161acc12f87070b82068c493809b0eaa248a030c057037201440cb80130646001c00680030d06026c2a991bd1996062c3c2832e80af015c030805116e9015e00681d500061a0c0318057045a234c3408117211e17c42e188c480c7004c1858051001a0754001868300ce03f488d86b50d6e1a047bd87670e2212b4235863d00c642a44cd406780260c2c00182cd012611ac93184ac80c3009400a805100ae00343d18003016a01841668fae80c31bfc3568087010a0edc4a04025802a0094006818b00ae0144009830b00c20b34356807f02ae112449587851645018600a8683004a015c028800d0f46004c1858003012611ac7b180a9094211dc03982931256301c2498323133226242ea8974804b015c009830b00f2001c495832312ea009416f806101d206e2030c00705be3f6c1e58444804b258c6278024802b228402b800d0f46004c03e80150646004c185889b112e09b4084889f08e23f1a00ac06700c201f402b800d0f46004c18580030d060b4c23584ad0ed23cac038826d1116005444f407191f6249402991b680cf015c00687a3000601e4033847b095a1d947bd92b50111019e05b919b1146019c031889e80cf45bc3b1870f00260c8c1858897203e4092030c057001a1e8c009830b00fa02dc03380a7114604248b786811e021d8c3b287690d2a020c040870f1ef63cac03180ad113e01c4238860308b64094817834500c2064439840b7816e226a03ec057001a1e8c009830b00061a0c23d84ad0eca1da47bd8f2b256a1c4425d88970f7601f205ac013061649f40a686811316110c1368993133603847fc8710814f015c009830b0006029c93e814d0d0225dc836898a814f019c02b8013114645bc3b48f2b015a01cc4458323112d019e02888a300260c2c001868322de1d8c38780670c7a024c305860905be227c44990c5112d019e02b80130616000c235900300ce022644b87bb111501f6603892880cf11ac8b787651ef6015c00687a300260c2c7f140638006334202bc00d0f46004c18580030d06186403188bb0646019c09b88c700fa0224469916f0d021da479580a7116e041c049846b00ae0144434405791a604dc3d185c51e46230c46482b90aa6015a053c7690f163cac3b3872900a6143481980ad06fa159c270802908d20ffa044c07d00ce003409b87a300061a0c37f88c3010a022445b805301623cac3b484ad08d642a431e408980ce003400180890f3101f6033800d0006001c03e80e9011342a416682df22be2314755886880fb003409b80670f46004c00188d3054e045c049819705f6154c219863280cf00344684063801a23443418003001a084c169846b00f21e8c09b84ad0ece1da435b8f2b10d201447c680f88037004c191800d00061a0c93c87990dfe468416f80b7073a062c22284ed054a06ac2188c58802b01cc05d40138026006c0018645002a467c006846b05be1464101401b8006006a009c0032156000c006800701a238da001c0030bd207c407380630b2a166c34180670c861d04048801300ea1282033c0030bd207c467780e7001a18c430580d70d85000e073806300ce18c4292859b00ce066c305863101ce054c031800d03d606a4001863880cf039c0a9806301721a0c321807d011206f40f881eb00ce178444a8933060e3ddc6144089800e039c64d407d80c61a0c321859b03a60b540f880a71ba1019e0b281c880c716542cd810300c618bc31d839d032e078c3a08ba480c7018c071800d03aa02e42ca859b00ce)) (q (ReplayFast.packedGroup 6 0x387a011c00d0046017c01b806101862e3a02fc0370d823a4a01bc037081e37440028037081e100c249800d0606017c78a4037800a124c01b92c90836018c1818027000a0c0c1264063801a42ac10480372592124c20d8919000a065c1d480472082009c78f8d24806f00dc0318067800a0c0c8104063806e3fdc0318443204200340394063806e3fdc1e5844a806f2fec2498037001a0fec031865300ce3d94039828a80cf0fec006806d0156019a036c0050752065a033c2170515018e03083fb17f601741d4871480c30014181403789121914002806300e20c0c01b806100ce01b2038c26d00c60034038807380f247ec05584a080e305e4175806307ce00dc030806707f61b9a036c17905d60fec1f386e680c71224031406789122a7c031d11d02f1018624486450c1212242b4803709122b14034861107f63c5201bc489171e00dc1c5805d800a065a024c397093d011e0688919075a02fc0c58b28806703ec06f895e80630a5c34e802b852a06fa013c021004e00c42c3829f054200cc5848bf9183e308452f9247184630ac1f7802b025a303c0e1841d181100ce018802705320084271803314be0ac450c812514aa0e646e6403380620a6414f8ec7006606f45f98f87056100ce01380311cda00844e486d71ea21b643ba86db0e420a842c384e315b637a49238c3b0c36201c0fa879b1bfe403c25c850b22a6384c2c940318042011c018922d1a020e641ce8e1102663892018c8db228a008467789c90dba009c0188b6d16f20c9456d8bef16e60fa45bb839b012a00ca018c005004233bc4e486dd03e2240c013803110e60ddc56d8bef1c2a0fa4710839b012a383a018c02113921b5c7a886d30e4a104427180311bee14542518133225a14cc092844f1bf900c66ff8dd90dbe0dd46fa8a95075207946c986e50062063c1558dca808f011c6184027804208d40138801008f456445840278b0e008487f8219046a2fe452f875080432dec65080211c024514715802d1a6e387420782992112374a010c3771c4d003e0078a6104f900160108027000a0124031805d008e005c7b690411889011e023805d8092008403080050a9249e43b590170f7e01443038ec3076e12540b5921120ae2c72023c0050042009c7b6801700ba0184749804700ee1c5202ec049000a00847a9876a80930084013800505ca3c842dc8051009200842ab8cef191e0abc052805c8093001401082e51e420e0c3038051004e114c03080670366012476188772421019e0778782809349ec3df404780da2b6a013c021004e005c03181c1008e01b41cc80050c1a3a4a013c04700c607041ce8067000a009c79d816b0899011e03181c107320e7401081db00ce084c2ab820f055e30a400b80a5048a01240238c5f17fe10d4605406d800a47da033c063000a008416281d903823e2c2268f21081a103c028921106920c7c17b893880c7001401082e880c3018400280210aae35741218bf3076e063448282af11ce238c33f92110d290186002802104860edc0c68b4700c20e746228e4d0c710186010818d15b5015e07a8af6800b1a1c002856a80773c4c478403586ee023a002c0210aae019c1578549076e001c3438015000a093456d8dbf116208d45a3858303820184170400580ce150c2a28667076e00840038687073a00d45958367000a0044108904f0e3213944578c9911f500d6010855700ce0abc00a8549000e311401a8faf094e0d8c03a4035873a019c01080070ba2155c800890716b2027430f8057013e00ec28887790dbe00d415482e0806b436c01a40578a920084003845300ae03c403140678a920edc01080070d0e2fcc06d8b4700222b6c62288af1929018e3c1848280c3008451b838d01da003c008826e80ab061402a813080bb30f41ba8c4080b7020c05840599a6e349c30e8d3880af008468540339bee0ddc5b84021804207c437f9248804f49ec8934021804e00cc0108b7b018e0ce2010c057004e008401981bd0aae031c02c83751c0a39c4695405996e239c459f40578066009c5848375018e309201dc4f303ed00861cc81f1006642a4013855719c2015c1bf8261073630ec4588adb1c36059c54a805900b61f1c28f85e9055a00ec9168e131286186c01086f51359016e226844b07ce008487e8b5c8043088c02d85171ebe23ac3c08b6d1bf2364c3bd86df004200c4533817509e607e41548dcb0ada0bac528828c80b33f34216912b0895015e0198e1b0066009c0b388b1037a155c02b83e700b20ddc4398b3e80b306f46fb8e710499015e02b8033215229fc22687c706d6455c810405795b600ce019802700ae17440de855700b22d7c11482371689016675d8057814607c402b8243047a452c19082f905c6062c032405780b2268c02b81f105c609c4019839f059a32d42b5867524f22efc08f85611322031c314405980ae09c4019839f08d607c41668cb50ad619d493c805900ba1fcc920812880bb490409140598616090c051405780660e7c23581f1196a466c4508271059a49e445285fb114d00ce0f880c7006500ee8548687007500ce05191232152090c11e80330ca2015c7c28101089a112c2188169081e101c8df8c5708ca271202bc0a3048608f4019805725320b8a02bc079014600cc89180270aae040421584fd09ba198436b8f511ec2) (ReplayFast.packedGroup 6 0x1441138fe10eca3dec00d83fd1135006e01280a300521e8c02882271fc21d8c3ac901506fe01143b48f2b0e7201b400380af000a016482d801b1132223c323835b00aa2b5200dc01b0d290016003804f0aca11d40024045805204dc01280a30f4601441138fe10ec61d6408e8123202a0dfc03a87690f161d947bd806d000e02bc03c805d07420bc4819815f0c8e0d6c56a804d22e6092c8cb4029824a0144012806d000e02bc03c8029016e09a4236916f0a1a014c3b387691e021ca4795878b01020df403e903d206500a60928051004a028c0368007015e01e425587670ed21ca43a98f2b0f1601fc032899f023a205c40c850d00e2061c0298e09008a01f43f38f0115aa0df432a853b010200a40bb906300f61a8c072868c80ff00941328025014612ac3b4878b1e5604940368007015e000403e807505e2057c02a80af00ea009456a835b01922c5a03ec0530159000601280a309561da479587630eb21d9c394806d000e02bc03c800100ea00e402985fd1e4602c403e807f02ae0214040845b08b2020c1bf8553076a0d6c1bd83790a1219b40bb83ed057d000601280a309561da43c587630eb201b400380af00f2143417890330fce14f404481950312048c000815f02ba01c435187250da20e1c22b83bf078e0f14097814b216a110c1a740898a1a1f9c29c853d09561da43c585670ece1ca40298f0106fa055c040845b20c63d0c27740718a0a149c2b1405180aa0142034c0a30072048c4a78d4122dd01460388025014601b400380890d2a061c03480af09661da479580b100fe026c03988c915aa154c028409b80da001c03881190176017424780c7203a1db45ba4071804a02240c38069014601b400380af013601742598f950ed2199c79580b100fe02143be80710105026e03988c3010a3c02044c025014602bc03a808902be1e4c0984089804a02bc03a850d04e241341ad80c680d3009405180af045601a403a81231dba1da43c5850d209a0bc41ad80c702bd01a601280a300da001c34a822b015e12cc3b48f2b0162021403480391306253c1c5864700e30d6c286904c80d308ac0368007004a028c25987691e5602c4042807f0d2a01c4057850d004a01e4065923f00fa020c82f806880e3009423e806d000e028c11584b30ed23cac058808500fe02bc34a8071209a01461ad805080e314dc576807d0aa6020a028c77d00b90096036812b002a2694012812520f202bc11580710cf238244be87f91292154c04d805300f224ac814808c804b01c403c892b00da234487289a50cf204ac4508183015e1fe44a490930a1a013c0038051004a1cb43cb837b06fa40cc1ad835101922f5c30d803a80db02bc044807500da02d402980d6811302bc07a80ab01fe09cc053808900aa08ec83940f584e203d44d18129114a47f480b8fb881eb02bc16c82e900a20156057805300a9035e1748050815f02bc2e880e2815f240406b80f7120e19e407a404382ae043408780af00863c0207bc905002a061207ac18510f202ac0a640f383da3c2a073c5d101cd03be1bb8cd481d316342c486a680b703a40a84045808a016a073c50f01cd01e603c80ee81e3009c12640ef8dfa08641bb90fa80f301e401080f11e360e7460080ef2002200430d839901e6354c207802d2112009c54f80d11a4634bc09283eb079d03ce03c8513184d03c603c8037228a354a077c21301de03c40768dd081e303bc03c84a101e231ac148829b191a024436140f19dc203be1098d5300470034007802281db003479f802380460342074c23d049e07aa073d0d301ad0016002811a8117001404540e3800a0c9a070c0050481037e00282ba81b700144c540d7800a240a06ac0050e2d033e00287128197001449640c9800a0bea063c00505b902ee00282b88173001413b40b7800a31a205ac005246d02ae00280d48153001411040a7800a0852051c00520a1027e00281dc813b00140e84095800a0732049c005039102260028fdc810700144a5407d800a25fa03ac005028d01ce00288d280db00144d34069800a25da032c0051335017e002895680b300144514039800a26a2007c00f01a2236c20c8417080a016470d839f00722a541d481eb0e7a097400b4059883203d2007c05f0832236c00780611c35003e02f80cb0192090c190823d221204d409d80650bc201a4170800f00b2096a034c0051b46017c2f084050832236c16f806901e6052421c40698402162a032c243027604d402f841708320b8c174806380ca0e7a02fc05f000a00342d385e111b60b3405f913919a6018c185814106060c8403480050b4e001c16f82cd00da01c482889931832228a038c005134101b61388587059a01b44c888a11f121ad44b181c712e901b60368a0508f2229a036c00520a20b3460c8a0508f2265a034c005131626e44c4889b18322612031c24300c1017e8a282bc80b301a40674037806e01640138e9280b317cc2e98cef0f9500de6988d35006e34bc74981cb0c9d00de1ce8d331a720fac74981f1081e0b0459f401d9aba090c00e80371c6e001445d831d125a03440118181111a042c49d403780c234f405f829c803b0014121800d00b200dc0c681a100be34ec14e8221063602f405f82050039017e121805900c200da02cc00d0486357449840379c6e008402c861d004e))) (q (q (ReplayFast.packedGroup 6 0x6f400e802309d607ac03c8b0322f61b4c36b87251ea2009c0d480990016001444a91e6801701e426e802117c60e640058c96805f00346e7402b803a008c0f5823d004e4a5c0d4825107ba0b8a013c01d16620074011803b03d60dd47578cdc804b07ac00683751d5e3912011c00d255900760f5801d000e008c2b8800704fe2bda011c00d157d007600381bd187201e4581917b0dae3d4400688df171e11dc2ad829917ca08dc2c684b48037003404682951649004e0068bd51c7e0ddc728921280230034150802a801b0004008800d003613ac2ee80130826010200dc079001a004412180cb037a0074047801b005a001c8448415004d006e71b855b1999004600681f103d6008c00d87dd056a15e42758003012201dc8c785ab0bce225400888ad1355008e00681f103d60ad401680bd000e107484480231d1a030a00dc1f103d60ad40de80791606006c369877b005e05e401282eb00c200d2017c03703e207ac06282b5005e08f483d81ff049e460414284c10182357c4bc832d0272107c67691d301b500e61cc80f2806f01e40f881bd1606006c369877b03d60ad40148179004a0bac01a81a11c06357a01ac021191629bc5f14029856a1f74017823d04a22d82001c14f00060372013cea1073200a2012c2f31271005e1429169050d00360008039002e003c012800d252e294482c8066802f0004012800d252e07ac0d38017000e4304102801d1e8a02fc6f54025804a0002009d0e10026451a012c039001a07ac7a480570279005e26f8cc5006a0232006c017006e003486082f301c1005e01b800d002e395c011c5ad099243040dd81150f05005e01b800d0b5a1b9400381f1099206d400b80b2801b000401b8007004600340a08025237a06940f382b7004e153c89f8097183a0962012c0370046282c0a0800d024a06f403c800703e2003c55d819d0db21dd40138025015244fc6fd900d025a22f40748dad019a308a013c00f000e02f40138e610079008e01b81f1041a008c17a4037800200dc01c804303d61f7406181eb231e004415a80c50af2179c44a8347135604fc5dd4043806e00e42f480c2807307c40004037808600dc3478b30806f01e4021803920422bdc01b8f490fba0ad43fe8b60806f2bdc0228377008e00dc096404787ce0f846884045966a011409681c5164101161f383e11a2d010e66a80391926336457b804303d61f7415a921f16c1010e07380aa8083090c31c812701aa034a01dc24900063cf201ccadf0941007e18a86c2802b2524020894902be020c34081870076010c185888f002a253c01c8321118611f400f4015802a057a021c243007500e603c894f007224fc91f88c28073057c0418039128611e47ef87650eee24fc2ff92590fd900e60c38039127e00048b787670ec61c243878759092a4964021804d008a011c4a3846f204a3d3c81181f304f60dfc0358a72808f0e441eb81e9035a082c8fc816e808b24fc022893d0172011a026c93f00020b3416f8045127a011e03782811289010e49f88030ffe45bc3b1870f024a000402382df127a223c02182ec808f125449f88030ffe45bc3b1870f030e04942ff8001111e010c176911905de24f413d81f30b86404c1ae8a73010e05a40b0806b12820e3c0894045927a24fc4a38263101101066f8815f008219fc88d888e8083017c34088912236057a01cc039129d00ce16d80328073057c4a680830072061c6f8870a807701e448b4039810645bc3b387a10a1618640458df10bb100de63e8c8703862cd2019c4a5000e1282013d07b22ed006e020819c800f001c01380ed01b1001e00381f1059a001c013803705be07ac138819f003600e4049809f088600cc8678094803707ac2f585e3004e02fc5b3800f0352069c00d840f08163de40709225024209d401d8b4504a20bfc050401b81a2006c09d8242806f00dc013840f1e0e00e201bc24305c608f401b813b004e02fc66f924700c6001a01bc027017e337c9238b6714321ee41cf804722a9001e013800705d2009c677800701c5009e0138045009a00dc126404da2b20932022c00f004201140138fd91a722d640268079049a297c1cc8bf51a4634b40c9856f068a145450a86a106860e842798d2b168e3422026c0271a6901161ce80f08073037c04e40299d363a940998c46804b02a4010401b8012016a002c7fd03d50006000806d002600343d1830b004a01e4002807502fa04dc8fe83230eca05cc7bd8455029609b4388811c800b01b400a8001804a02bc0288029008a0004467899f113e013c3d44001800200e401280a300521e8c02882271fc201cc3b28f7b07fa0162000c00507ce011401280a300521e8c02882271fc21da43c58f2b0ec61d643b3872900da001c057801b1c1201f4819850d00a60df41a080010e3645fc80a401b808a009401487a3015e0134057802500d200a446b80a30f4601441138fe10ed201b400380450f1638241ad80a31306191c1bf8a630a1a159a002c045004a028c01487a300a2089c7f087691e5601b4057801b11ae263c00288a6803700a4028802501461e8c1138fe10ed202bc03680070f161d943bb801b00ca233c4c3850d0ace189a026c05315a9006e0228025014600a4028822700da001c057807900361e8c7f080730ed23cac044807c8037009405180290f46) (ReplayFast.packedGroup 4 0xc61228312805f001463c402d9dfa0052015c2451d75009e0028b9e804b001463b4023800a2f8200fc245015100760028b44803707f400a401384a20052008c0051a61003e0028c6a801b07ec00a400b93de455c89a802d153e073c25e823106d9001600081f1000a002c00689f3011e003c008400b8026006c0078abb000e01e40de800d0016007c3f2801d001a2e240528a590736392a00ec01b001e007c006801d1711007e00d81bd0026001c007800b017e003400f8bb9160a21cc1f3913709b1007e0de80790026006c003800f003a291c0068c36803b006c0de8013000e003c00580bf157601e40068e3f186a393c09680a51be60f9c2e48ce28037004c0028c9f03d62cd46818bed04f22bdc54a8ce8802700140098007001e00347844013800a00348d88c9f03d633dc001c5e920020124001400b801a3c52002c00d000a002c009800d003e0ddc00d4013800e003c6ab400b800a0034121800b001e00c400880d51c720a64758400b800a090c006814509a202a406a81a1024e012c8f34005803a0014005800f0025002e002801d01de2cc2002c00500160a64007801d037a32cc01c400b803a00bc030801d000a003c011802d03d600840054023801a2f52010c23d049e39545be818b15f5002e00e8005153e0092002c02b02f2)) (q (ReplayFast.packedGroup 3 0x1a62002c011000e003a001c001048600240018007000900260f58003000e00240138a9f1cd20052001c1f10016003400181eb000a00fc84c8013255a00ec734802c802708f415a907b00420a1c00b857d0031000e006824303e2003c0f5800300450036017824303e207ac00e8a95073e15c4011400b8002009400281f1004a0034014800b00120b7c0f5802b1eae006c075400d804a0014014802503e20b7c0f5802b1eae426427f800d00261ec41ee92ac8053009c012c1f105be4504011c007048607ac0148b8f195646c446f8023065e2a542ed802480430a14018800c802b008400a4005800a1f6201ac1110029) (ReplayFast.packedGroup 0 0x4001800500c2000c00280cf0342007c8cd87230d0200cc38691c5006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27908 : (runProg 6 (evenMask 217) (s27908,get4 s27908 0) p27908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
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
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h26 h32 h36 h44 h68 h70 h76 h82 h88 h90 h96 h100 h102 h104 h112 h116 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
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
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27908 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4326 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1057,(R Z6071 u70 70),Z1057,Z1057⟩,⟨Z2170,(R (R Z6913 u70 70) u82 82),Z2170,Z2170⟩,⟨(R u63 Z3136 63),(R (R Z7529 u88 88) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4932 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1274,(R Z6387 u88 88),Z1274,Z1274⟩,⟨(R Z2369 u38 38),(R (R Z7052 u10 10) u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3272 63),(R Z7681 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R (R (R Z5264 u32 32) u96 96) u112 112),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1494,(R Z6711 u118 118),Z1494,Z1494⟩,⟨(R Z2645 u116 116),(R Z7169 u10 10),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3564,(R (R Z7843 u44 44) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5730 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1885,(R Z6808 u68 68),Z1885,Z1885⟩,⟨(R u113 Z2956 113),(R (R Z7286 u44 44) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4541 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1085,(R (R Z6150 u10 10) u44 44),Z1085,Z1085⟩,⟨Z2186,(R (R Z6948 u70 70) u88 88),Z2186,Z2186⟩,⟨Z3197,(R (R Z7561 u88 88) u116 116),Z3197,Z3197⟩⟩,⟨⟨Z356,(R (R (R (R Z5008 u32 32) u76 76) u96 96) u112 112),Z356,Z356⟩,⟨(R u26 Z1306 26),(R Z6476 u44 44),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7093 u10 10) u88 88) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,(R Z7723 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5352 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1534,(R (R Z6732 u10 10) u68 68),Z1534,Z1534⟩,⟨(R u113 Z2744 113),(R (R Z7200 u82 82) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3639⟩,⟨⟨Z940,(R (R (R Z5747 u32 32) u96 96) u112 112),Z940,Z940⟩,⟨Z1977,(R Z6831 u68 68),Z1977,Z1977⟩,⟨Z3008,(R Z7340 u116 116),Z3008,Z3008⟩,Z3860⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4780 u112 112),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u118 118),(R (R Z6214 u44 44) u82 82),(R (R (R Z1127 u70 70) u82 82) u118 118),(R (R (R Z1127 u70 70) u82 82) u118 118)⟩,⟨Z2241,(R (R Z6979 u70 70) u116 116),Z2241,Z2241⟩,⟨Z3226,(R Z7594 u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u65 Z446 65),Z5087,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R Z6563 u118 118),Z1382,Z1382⟩,⟨(R u113 Z2527 113),(R (R Z7116 u10 10) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3454,(R Z7756 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z716,(R (R Z5456 u32 32) u96 96),Z716,Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6752 u68 68) u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2826 63),(R Z7223 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3686⟩,⟨⟨Z972,(R Z5864 u112 112),Z972,Z972⟩,⟨Z2084,(R Z6855 u68 68),Z2084,Z2084⟩,⟨(R u127 Z3050 127),(R Z7459 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4005 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4857 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1183,(R Z6294 u88 88),Z1183,Z1183⟩,⟨Z2342,(R (R (R Z7029 u44 44) u70 70) u118 118),Z2342,Z2342⟩,⟨(R u127 Z3251 127),Z7642,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5197 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6623 u118 118),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2547 49),(R (R Z7142 u10 10) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3501,(R Z7790 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5603 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1772 36),(R Z6784 u68 68),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2880 u40 40),(R Z7248 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3756⟩,⟨⟨Z988,(R Z6015 u68 68),Z988,Z988⟩,⟨Z2133,(R (R (R Z6884 u10 10) u70 70) u82 82),Z2133,Z2133⟩,⟨Z3101,(R Z7508 u88 88),Z3101,Z3101⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4470 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,(R Z6087 u70 70),Z1070,Z1070⟩,⟨Z2174,(R (R Z6918 u70 70) u88 88),Z2174,Z2174⟩,⟨(R u127 Z3153 127),(R (R Z7536 u88 88) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4936 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),(R Z6398 u88 88),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2380,(R Z7067 u10 10),Z2380,Z2380⟩,⟨(R (R Z3316 u96 96) u112 112),Z7688,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u15 Z621 15),Z5291,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,(R (R (R Z6717 u68 68) u70 70) u88 88),Z1499,Z1499⟩,⟨(R u36 Z2663 36),(R (R Z7174 u82 82) u88 88),(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3575,(R (R Z7847 u44 44) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5734 u32 32) u96 96) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1896 u38 38),(R (R Z6816 u68 68) u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u26 Z2972 26),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4550 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1089,(R (R Z6162 u10 10) u118 118),Z1089,Z1089⟩,⟨(R Z2212 u44 44),(R (R (R Z6954 u44 44) u70 70) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3201,(R (R Z7565 u88 88) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z374,(R (R Z5032 u76 76) u112 112),Z374,Z374⟩,⟨Z1341,(R Z6514 u44 44),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7097 u10 10),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,(R Z7727 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z5368 u32 32) u96 96),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z6737 u10 10) u68 68),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2768,(R (R Z7205 u82 82) u88 88),Z2768,Z2768⟩,Z3654⟩,⟨⟨Z950,(R (R Z5751 u32 32) u96 96),Z950,Z950⟩,⟨(R u104 Z2004 104),(R (R Z6836 u68 68) u116 116),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3015 u90 90),(R Z7399 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z3868⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4798,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z1153,(R (R Z6226 u82 82) u118 118),Z1153,Z1153⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z6989 u70 70) u116 116),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u63 Z3232 63),Z7604,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z492,(R (R Z5140 u32 32) u96 96),Z492,Z492⟩,⟨Z1392,Z6579,Z1392,Z1392⟩,⟨(R u113 Z2531 113),(R (R Z7123 u10 10) u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R Z7762 u44 44),Z3460,Z3460⟩⟩,⟨⟨(R Z722 u70 70),(R (R (R Z5460 u32 32) u96 96) u112 112),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6759 u44 44) u68 68) u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2841 127),(R Z7229 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3706⟩,⟨⟨Z976,(R (R Z5958 u10 10) u68 68),Z976,Z976⟩,⟨Z2102,(R (R Z6869 u44 44) u68 68),Z2102,Z2102⟩,⟨(R u127 Z3061 127),(R Z7490 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1189,(R Z6330 u44 44),Z1189,Z1189⟩,⟨Z2347,(R (R Z7036 u70 70) u118 118),Z2347,Z2347⟩,⟨(R u127 Z3256 127),Z7648,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5205,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6667 u118 118),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2551 49),(R (R Z7149 u10 10) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3519,(R (R Z7809 u44 44) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5607 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),(R (R Z6794 u68 68) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2885 u40 40),(R Z7256 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3761⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z6027 u68 68),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2141,(R (R Z6890 u10 10) u70 70),Z2141,Z2141⟩,⟨Z3113,(R Z7512 u88 88),Z3113,Z3113⟩,(R (R Z4270 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4527 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1075,(R (R Z6095 u70 70) u118 118),Z1075,Z1075⟩,⟨Z2178,(R Z6934 u70 70),Z2178,Z2178⟩,⟨(R u127 Z3164 127),(R Z7545 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4964 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1290 26),Z6414,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2384,(R (R Z7084 u10 10) u88 88),Z2384,Z2384⟩,⟨Z3321,(R Z7695 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z634 15),(R Z5307 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1507 26),(R (R Z6721 u68 68) u70 70),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2669,(R (R Z7185 u82 82) u116 116),Z2669,Z2669⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5739 u32 32) u96 96) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1905 102),(R Z6821 u68 68),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u26 Z2984 26),(R Z7308 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1093,(R (R Z6179 u82 82) u88 88),Z1093,Z1093⟩,⟨Z2219,(R (R Z6958 u70 70) u88 88),Z2219,Z2219⟩,⟨Z3210,(R Z7575 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R Z378 u40 40),(R Z5054 u76 76),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1364,Z6538,Z1364,Z1364⟩,⟨(R Z2478 u40 40),(R (R Z7104 u10 10) u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3399,(R Z7732 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z5372 u32 32) u96 96),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R (R Z6743 u10 10) u44 44) u68 68),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2777 u38 38),(R (R (R Z7210 u44 44) u82 82) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3665⟩,⟨⟨Z961,(R Z5828 u112 112),Z961,Z961⟩,⟨(R u104 Z2010 104),(R (R Z6843 u44 44) u68 68),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3019 63),(R (R Z7408 u88 88) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4827 u32 32) u96 96),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1168,Z6242,Z1168,Z1168⟩,⟨Z2300,(R (R Z6998 u70 70) u116 116),Z2300,Z2300⟩,⟨(R u63 Z3237 63),(R (R Z7624 u44 44) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z5144 u32 32) u96 96) u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1397 26),(R Z6595 u118 118),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2537 113),(R Z7128 u10 10),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3467,(R Z7767 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z728 15),(R Z5484 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,(R (R Z6765 u68 68) u88 88),Z1712,Z1712⟩,⟨(R u127 Z2850 127),(R (R Z7236 u82 82) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3716⟩,⟨⟨Z980,(R Z5990 u68 68),Z980,Z980⟩,⟨Z2110,(R (R (R Z6875 u44 44) u68 68) u116 116),Z2110,Z2110⟩,⟨Z3071,(R (R Z7498 u88 88) u116 116),Z3071,Z3071⟩,(R (R (R Z4078 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z258,(R Z4918 u76 76),Z258,Z258⟩,⟨Z1198,(R Z6350 u88 88),Z1198,Z1198⟩,⟨Z2352,(R (R Z7042 u10 10) u82 82),Z2352,Z2352⟩,⟨(R u127 Z3261 127),(R Z7657 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z557 79),Z5219,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1473,(R Z6690 u116 116),Z1473,Z1473⟩,⟨(R u49 Z2597 49),(R (R Z7160 u10 10) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3536,(R Z7816 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5656 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1821 36),(R (R Z6798 u68 68) u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2932 49),(R (R Z7267 u44 44) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3765⟩,⟨⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R Z6042 u70 70),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R (R Z2159 u10 10) u44 44),(R (R Z6900 u10 10) u70 70),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨Z3120,(R (R Z7520 u88 88) u118 118),Z3120,Z3120⟩,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4535 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1080,(R Z6106 u10 10),Z1080,Z1080⟩,⟨Z2182,(R (R Z6943 u70 70) u116 116),Z2182,Z2182⟩,⟨Z3177,(R (R Z7557 u44 44) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1297 26),(R Z6438 u116 116),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u102 Z2394 102),(R (R Z7089 u10 10) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3325,(R Z7703 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),(R Z5323 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1517 26),(R (R (R Z6728 u68 68) u70 70) u116 116),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2719 49),(R Z7191 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5743 u32 32) u96 96) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z6827 u68 68) u118 118),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2997,(R (R Z7317 u88 88) u116 116),Z2997,Z2997⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4771,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z6199 u82 82),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2236,(R Z6970 u70 70),Z2236,Z2236⟩,⟨Z3219,(R Z7586 u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z434 65),Z5071,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,Z6555,Z1371,Z1371⟩,⟨(R u49 Z2518 49),(R Z7108 u10 10),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3437,(R Z7739 u118 118),Z3437,Z3437⟩⟩,⟨⟨Z707,Z5411,Z707,Z707⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6747 u10 10) u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2808 63),(R (R Z7214 u82 82) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3680⟩,⟨⟨Z967,(R Z5849 u112 112),Z967,Z967⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6847 u68 68),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z3031 63),(R Z7442 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3884⟩⟩,⟨⟨⟨Z194,(R (R Z4853 u32 32) u96 96),Z194,Z194⟩,⟨(R Z1177 u88 88),Z6262,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2318,(R (R Z7006 u70 70) u116 116),Z2318,Z2318⟩,⟨(R u63 Z3247 63),(R Z7632 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z512,Z5184,Z512,Z512⟩,⟨(R u26 Z1409 26),Z6615,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2543 49),(R (R Z7134 u10 10) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3493,(R Z7782 u44 44),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z735 15),Z5508,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1762 u100 100),(R (R Z6776 u68 68) u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2870,(R Z7244 u82 82),Z2870,Z2870⟩,Z3733⟩,⟨⟨Z984,(R Z5999 u68 68),Z984,Z984⟩,⟨Z2116,(R Z6880 u68 68),Z2116,Z2116⟩,⟨(R Z3095 u44 44),(R Z7502 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R (R Z4148 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R (R (R Z4926 u32 32) u76 76) u96 96),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1205,(R Z6370 u88 88),Z1205,Z1205⟩,⟨Z2360,(R (R (R Z7048 u10 10) u44 44) u82 82),Z2360,Z2360⟩,⟨(R u63 Z3266 63),Z7677,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R (R Z5260 u32 32) u96 96),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1481,(R (R Z6703 u116 116) u118 118),Z1481,Z1481⟩,⟨(R u113 Z2633 113),(R (R (R Z7165 u10 10) u44 44) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3546,(R (R Z7835 u44 44) u118 118),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5662 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R Z6803 u68 68) u88 88) u116 116),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u113 Z2947 113),(R (R Z7281 u82 82) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3793⟩,⟨⟨Z1048,(R Z6059 u70 70),Z1048,Z1048⟩,⟨Z2165,(R (R Z6906 u70 70) u82 82),Z2165,Z2165⟩,⟨Z3124,(R Z7525 u88 88),Z3124,Z3124⟩,(R Z4300 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4327 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1058,(R Z6079 u70 70),Z1058,Z1058⟩,⟨Z2171,(R (R (R Z6914 u70 70) u82 82) u116 116),Z2171,Z2171⟩,⟨(R u63 Z3140 63),(R Z7530 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4933 u76 76) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1280,(R (R Z6390 u88 88) u116 116),Z1280,Z1280⟩,⟨(R Z2372 u38 38),(R Z7058 u10 10),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3291 127),Z7684,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z618,(R (R Z5265 u32 32) u96 96),Z618,Z618⟩,⟨Z1495,(R (R (R Z6713 u10 10) u68 68) u70 70),Z1495,Z1495⟩,⟨(R u36 Z2655 36),(R (R (R Z7170 u10 10) u116 116) u118 118),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3566,(R (R Z7844 u44 44) u118 118),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5731 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1892 u38 38),(R Z6809 u68 68),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2958 113),(R (R Z7287 u82 82) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4543 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1086,(R Z6155 u10 10),Z1086,Z1086⟩,⟨Z2187,(R (R Z6949 u70 70) u88 88),Z2187,Z2187⟩,⟨Z3198,(R (R Z7562 u88 88) u118 118),Z3198,Z3198⟩⟩,⟨⟨Z359,(R (R (R Z5009 u32 32) u76 76) u96 96),Z359,Z359⟩,⟨(R u26 Z1310 26),(R Z6482 u116 116),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7094 u10 10) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3372,(R (R Z7724 u44 44) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5365 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1535,(R (R (R Z6734 u10 10) u68 68) u88 88),Z1535,Z1535⟩,⟨(R u113 Z2745 113),(R (R Z7202 u82 82) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3641⟩,⟨⟨Z941,(R (R (R Z5748 u32 32) u96 96) u112 112),Z941,Z941⟩,⟨(R Z1998 u40 40),(R Z6833 u68 68),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3012,(R Z7351 u118 118),Z3012,Z3012⟩,Z3861⟩⟩,⟨⟨⟨Z146,Z4781,Z146,Z146⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R Z6215 u44 44) u82 82),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2271,(R (R Z6980 u70 70) u118 118),Z2271,Z2271⟩,⟨(R Z3227 u118 118),Z7596,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5091 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,Z6567,Z1388,Z1388⟩,⟨(R u113 Z2528 113),(R Z7117 u10 10),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3455,(R Z7759 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z5457 u32 32) u96 96),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6753 u68 68) u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2834 127),(R Z7226 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3688⟩,⟨⟨Z973,Z5867,Z973,Z973⟩,⟨Z2087,(R (R Z6858 u44 44) u68 68),Z2087,Z2087⟩,⟨(R u127 Z3051 127),(R (R Z7481 u44 44) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4006 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4858 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1185,Z6310,Z1185,Z1185⟩,⟨Z2343,(R (R Z7030 u44 44) u70 70),Z2343,Z2343⟩,⟨(R u127 Z3252 127),Z7643,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z524 15),Z5200,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6627,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2548 49),(R (R Z7143 u10 10) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3505,(R Z7791 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5604 u32 32) u96 96) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,(R (R Z6790 u68 68) u116 116),Z1791,Z1791⟩,⟨(R Z2882 u40 40),(R (R Z7252 u44 44) u82 82),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3758⟩,⟨⟨Z989,(R (R Z6018 u68 68) u116 116),Z989,Z989⟩,⟨Z2134,(R (R (R Z6887 u10 10) u70 70) u88 88),Z2134,Z2134⟩,⟨Z3107,(R (R Z7509 u88 88) u116 116),Z3107,Z3107⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4472 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1071,(R (R Z6090 u70 70) u116 116),Z1071,Z1071⟩,⟨Z2175,(R (R Z6927 u44 44) u70 70),Z2175,Z2175⟩,⟨(R u127 Z3154 127),(R (R Z7537 u88 88) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4941 u32 32) u76 76) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1286 u90 90),(R Z6399 u88 88),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2381,(R (R Z7068 u10 10) u88 88),Z2381,Z2381⟩,⟨Z3317,Z7691,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z622 15),Z5302,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,(R (R Z6718 u68 68) u70 70),Z1500,Z1500⟩,⟨(R u36 Z2664 36),(R Z7176 u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3578,(R (R Z7848 u44 44) u118 118),Z3578,Z3578⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z5735 u32 32) u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u102 Z1899 102),(R Z6818 u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2977,(R (R Z7291 u82 82) u116 116),Z2977,Z2977⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4552 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1090,(R (R Z6163 u10 10) u118 118),Z1090,Z1090⟩,⟨(R Z2214 u44 44),(R (R Z6955 u70 70) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3202,(R (R Z7566 u88 88) u118 118),Z3202,Z3202⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z5047 u76 76) u112 112),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1343,Z6519,Z1343,Z1343⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7098 u10 10),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3380,Z7729,Z3380,Z3380⟩⟩,⟨⟨(R Z693 u10 10),(R (R (R Z5369 u32 32) u96 96) u112 112),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z6738 u10 10) u68 68),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2774 u38 38),(R (R Z7206 u82 82) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3656⟩,⟨⟨Z951,(R (R Z5752 u32 32) u96 96),Z951,Z951⟩,⟨(R u104 Z2006 104),(R (R Z6837 u68 68) u118 118),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3016 u90 90),(R Z7400 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z3874⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4802 u32 32) u96 96),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1154,(R (R Z6227 u82 82) u118 118),Z1154,Z1154⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R Z6990 u70 70) u118 118),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3233 63),(R Z7610 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z503,(R (R Z5141 u32 32) u96 96),Z503,Z503⟩,⟨Z1393,(R Z6583 u44 44),Z1393,Z1393⟩,⟨(R u113 Z2532 113),(R (R Z7125 u10 10) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3462,(R Z7763 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z5461 u32 32) u96 96),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2846 127),(R (R Z7233 u44 44) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3708⟩,⟨⟨Z977,(R (R Z5959 u10 10) u68 68),Z977,Z977⟩,⟨Z2104,(R Z6870 u68 68),Z2104,Z2104⟩,⟨(R u127 Z3062 127),(R Z7491 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z4913 u76 76),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1192,Z6335,Z1192,Z1192⟩,⟨Z2348,(R (R (R Z7039 u10 10) u82 82) u88 88),Z2348,Z2348⟩,⟨(R u127 Z3257 127),(R Z7649 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z551 79),Z5206,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,(R Z6675 u44 44),Z1447,Z1447⟩,⟨(R u113 Z2575 113),(R Z7151 u10 10),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3521,(R Z7811 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z748 79),(R Z5628 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),(R (R Z6795 u68 68) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z7260 u44 44) u82 82),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z3762⟩,⟨⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R Z6031 u10 10) u70 70),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2142,(R (R (R Z6896 u10 10) u44 44) u70 70),Z2142,Z2142⟩,⟨Z3116,(R (R Z7517 u44 44) u88 88),Z3116,Z3116⟩,(R (R Z4271 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4528 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R Z6099 u70 70),Z1076,Z1076⟩,⟨Z2179,(R Z6935 u70 70),Z2179,Z2179⟩,⟨(R u127 Z3165 127),(R Z7553 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1292 26),Z6418,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u102 Z2391 102),(R (R Z7085 u10 10) u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3322,(R Z7700 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z645 79),(R Z5308 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1508,(R (R Z6722 u68 68) u70 70),Z1508,Z1508⟩,⟨Z2700,(R (R Z7186 u82 82) u118 118),Z2700,Z2700⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5740 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1906 102),(R (R Z6824 u44 44) u68 68),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2986,(R Z7310 u88 88),Z2986,Z2986⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4744 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1094,(R Z6194 u82 82),Z1094,Z1094⟩,⟨Z2223,(R Z6959 u70 70),Z2223,Z2223⟩,⟨Z3213,Z7577,Z3213,Z3213⟩⟩,⟨⟨(R Z379 u40 40),Z5057,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1366,Z6539,Z1366,Z1366⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7105 u10 10) u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3432,Z7735,Z3432,Z3432⟩⟩,⟨⟨(R Z697 u10 10),(R Z5393 u112 112),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6744 u10 10) u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2778 u38 38),(R (R Z7211 u82 82) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3666⟩,⟨⟨Z964,(R Z5833 u112 112),Z964,Z964⟩,⟨Z2015,(R Z6844 u68 68),Z2015,Z2015⟩,⟨(R u63 Z3023 63),(R (R Z7409 u88 88) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4838 u32 32) u96 96),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1171,Z6246,Z1171,Z1171⟩,⟨Z2312,(R (R Z6999 u70 70) u118 118),Z2312,Z2312⟩,⟨(R u63 Z3238 63),(R Z7626 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5145 u32 32) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1398 26),Z6607,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2540 113),(R Z7131 u10 10),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,(R Z7768 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z730 15),Z5486,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1737 u38 38),(R Z6767 u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2852 127),(R Z7237 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3719⟩,⟨⟨Z981,(R Z5991 u68 68),Z981,Z981⟩,⟨Z2112,(R (R (R Z6876 u44 44) u68 68) u118 118),Z2112,Z2112⟩,⟨Z3086,(R (R Z7499 u88 88) u118 118),Z3086,Z3086⟩,(R (R (R Z4079 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z261,(R Z4920 u76 76),Z261,Z261⟩,⟨Z1201,(R Z6362 u88 88),Z1201,Z1201⟩,⟨Z2354,(R (R Z7043 u10 10) u82 82),Z2354,Z2354⟩,⟨(R u127 Z3263 127),(R Z7658 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5236 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1478,(R Z6694 u118 118),Z1478,Z1478⟩,⟨(R u49 Z2598 49),(R Z7162 u10 10),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3540,(R Z7817 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5658 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1822 36),(R (R Z6800 u68 68) u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2940 113),(R (R Z7269 u82 82) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3769⟩,⟨⟨Z1023,(R (R Z6046 u70 70) u88 88),Z1023,Z1023⟩,⟨(R (R Z2162 u10 10) u44 44),(R (R Z6902 u70 70) u82 82),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨(R Z3121 u116 116),(R Z7521 u88 88),(R Z3121 u116 116),(R Z3121 u116 116)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4536 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1081,(R (R Z6114 u10 10) u88 88),Z1081,Z1081⟩,⟨Z2183,(R (R Z6944 u70 70) u118 118),Z2183,Z2183⟩,⟨Z3194,(R (R (R Z7558 u44 44) u88 88) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1299 26),(R Z6442 u118 118),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2397 u112 112),(R (R (R Z7090 u10 10) u44 44) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3326,(R Z7707 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5341 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1518 26),(R (R (R Z6729 u68 68) u70 70) u118 118),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2738 113),(R Z7193 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3632⟩,⟨⟨(R u26 Z875 26),(R (R Z5744 u32 32) u96 96),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6828 u68 68),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3002,(R (R Z7318 u88 88) u118 118),Z3002,Z3002⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4772,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z6202 u82 82),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2237,(R Z6972 u70 70),Z2237,Z2237⟩,⟨Z3222,Z7587,Z3222,Z3222⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5077 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,(R Z6558 u116 116),Z1375,Z1375⟩,⟨(R u49 Z2524 49),(R Z7110 u10 10),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3439,Z7740,Z3439,Z3439⟩⟩,⟨⟨Z709,(R Z5414 u112 112),Z709,Z709⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6748 u68 68) u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2811 63),(R Z7215 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3682⟩,⟨⟨Z969,(R Z5853 u112 112),Z969,Z969⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z6851 u44 44) u68 68),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z3037 63),Z7444,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4854 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1179 u88 88),(R Z6282 u116 116),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2319,(R (R Z7007 u70 70) u118 118),Z2319,Z2319⟩,⟨(R u127 Z3248 127),Z7633,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z5187 u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1410 26),(R Z6618 u116 116),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2544 49),(R Z7136 u10 10),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3495,(R Z7787 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5600 u32 32) u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1765,(R (R Z6777 u68 68) u118 118),Z1765,Z1765⟩,⟨Z2872,(R (R Z7245 u82 82) u116 116),Z2872,Z2872⟩,Z3735⟩,⟨⟨Z985,(R Z6007 u68 68),Z985,Z985⟩,⟨Z2121,(R (R (R Z6881 u68 68) u116 116) u118 118),Z2121,Z2121⟩,⟨(R Z3096 u44 44),(R Z7503 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4210 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4929 u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1235,(R Z6371 u88 88),Z1235,Z1235⟩,⟨Z2361,(R (R Z7049 u10 10) u82 82),Z2361,Z2361⟩,⟨(R u63 Z3267 63),(R Z7678 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z5261 u32 32) u96 96),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1482,(R Z6706 u116 116),Z1482,Z1482⟩,⟨(R u113 Z2634 113),(R (R Z7166 u10 10) u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3547,(R Z7836 u44 44),Z3547,Z3547⟩⟩,⟨⟨Z758,(R (R Z5725 u32 32) u96 96),Z758,Z758⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R Z6804 u68 68) u88 88) u118 118),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u113 Z2952 113),(R (R Z7283 u44 44) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3794⟩,⟨⟨Z1051,(R Z6062 u70 70),Z1051,Z1051⟩,⟨Z2166,(R (R Z6907 u70 70) u82 82),Z2166,Z2166⟩,⟨(R u63 Z3125 63),(R (R Z7526 u44 44) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4328 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1063,(R (R Z6082 u44 44) u70 70),Z1063,Z1063⟩,⟨Z2172,(R (R (R Z6915 u70 70) u82 82) u118 118),Z2172,Z2172⟩,⟨(R u127 Z3151 127),(R Z7531 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4934 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1282 u90 90),(R (R Z6394 u88 88) u118 118),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2373 u38 38),(R Z7062 u10 10),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3292 127),(R (R Z7685 u116 116) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5266 u32 32) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1496,(R (R (R Z6714 u68 68) u70 70) u82 82),Z1496,Z1496⟩,⟨Z2660,(R (R Z7171 u10 10) u116 116),Z2660,Z2660⟩,⟨Z3569,(R Z7845 u44 44),Z3569,Z3569⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5732 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1893 u38 38),(R (R Z6813 u44 44) u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2961,(R (R Z7288 u82 82) u118 118),Z2961,Z2961⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4544 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1087,(R (R Z6158 u10 10) u116 116),Z1087,Z1087⟩,⟨Z2188,(R (R Z6950 u70 70) u88 88),Z2188,Z2188⟩,⟨Z3199,(R Z7563 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z365,(R (R (R Z5010 u32 32) u76 76) u96 96),Z365,Z365⟩,⟨(R u26 (R Z1311 u10 10) 26),(R Z6483 u116 116),(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7095 u10 10),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3373,(R (R Z7725 u44 44) u118 118),Z3373,Z3373⟩⟩,⟨⟨Z671,(R (R Z5366 u32 32) u96 96),Z671,Z671⟩,⟨Z1536,(R (R Z6735 u10 10) u68 68),Z1536,Z1536⟩,⟨(R Z2750 u118 118),(R (R Z7203 u82 82) u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3642⟩,⟨⟨Z948,(R (R (R Z5749 u32 32) u96 96) u112 112),Z948,Z948⟩,⟨(R Z2001 u40 40),(R (R Z6834 u44 44) u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3013 u90 90),(R Z7372 u44 44),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3863⟩⟩,⟨⟨⟨Z147,(R (R Z4788 u32 32) u96 96),Z147,Z147⟩,⟨Z1129,(R Z6219 u82 82),Z1129,Z1129⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6981 u70 70),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R Z3228 u118 118),(R Z7600 u44 44),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5116 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,Z6570,Z1389,Z1389⟩,⟨(R u113 Z2529 113),(R Z7118 u10 10),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,(R (R Z7760 u44 44) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z5458 u32 32) u96 96),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6754 u68 68) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2837 127),(R Z7227 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3701⟩,⟨⟨Z974,(R Z5870 u112 112),Z974,Z974⟩,⟨Z2089,(R (R Z6860 u68 68) u116 116),Z2089,Z2089⟩,⟨(R u127 Z3056 127),(R (R Z7486 u116 116) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4007 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4894 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1186,Z6311,Z1186,Z1186⟩,⟨Z2344,(R (R Z7031 u70 70) u116 116),Z2344,Z2344⟩,⟨(R u127 Z3253 127),Z7646,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z525 15),Z5201,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6659,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2549 49),(R Z7144 u10 10),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,(R (R Z7794 u116 116) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5605 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,(R (R Z6791 u68 68) u118 118),Z1808,Z1808⟩,⟨(R Z2883 u40 40),(R (R Z7254 u82 82) u116 116),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3759⟩,⟨⟨Z990,(R (R Z6022 u68 68) u118 118),Z990,Z990⟩,⟨Z2135,(R (R Z6888 u10 10) u70 70),Z2135,Z2135⟩,⟨Z3109,(R (R Z7510 u88 88) u118 118),Z3109,Z3109⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4524 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1072,(R (R Z6091 u70 70) u116 116),Z1072,Z1072⟩,⟨Z2176,(R (R Z6930 u70 70) u118 118),Z2176,Z2176⟩,⟨(R u127 Z3162 127),(R (R Z7541 u44 44) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4951 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,Z6410,Z1287,Z1287⟩,⟨(R u102 Z2382 102),(R (R Z7082 u10 10) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3318,(R Z7692 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z630 15),(R Z5303 u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u26 Z1505 26),(R (R Z6719 u68 68) u70 70),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u36 Z2666 36),(R Z7177 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3579,(R Z7850 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5736 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1900 102),(R Z6819 u68 68),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u26 Z2978 26),(R (R Z7292 u82 82) u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4734 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1091,(R Z6170 u82 82),Z1091,Z1091⟩,⟨Z2217,(R (R (R Z6956 u70 70) u88 88) u116 116),Z2217,Z2217⟩,⟨Z3203,Z7567,Z3203,Z3203⟩⟩,⟨⟨(R Z376 u40 40),(R Z5050 u76 76),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1350,Z6534,Z1350,Z1350⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z7102 u10 10) u44 44),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3394,(R (R Z7730 u116 116) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z5370 u32 32) u96 96),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6739 u10 10) u68 68),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2775,(R (R Z7207 u82 82) u88 88),Z2775,Z2775⟩,Z3660⟩,⟨⟨Z952,Z5822,Z952,Z952⟩,⟨(R u104 Z2007 104),(R Z6838 u68 68),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3017 u90 90),(R Z7401 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z3875⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4807,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1155,(R Z6231 u82 82),Z1155,Z1155⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6992 u70 70),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3234 63),Z7611,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5142 u32 32) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1394,Z6587,Z1394,Z1394⟩,⟨(R u113 Z2533 113),(R (R Z7126 u10 10) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3463,(R Z7764 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5462 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2847 127),(R Z7234 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3710⟩,⟨⟨Z978,(R (R Z5962 u68 68) u82 82),Z978,Z978⟩,⟨Z2105,(R Z6873 u68 68),Z2105,Z2105⟩,⟨(R u127 Z3063 127),(R Z7493 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨Z249,(R Z4916 u76 76),Z249,Z249⟩,⟨Z1194,(R Z6338 u116 116),Z1194,Z1194⟩,⟨Z2349,(R (R Z7040 u10 10) u82 82),Z2349,Z2349⟩,⟨(R u127 Z3259 127),(R Z7650 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z555 79),Z5207,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,(R (R Z6682 u44 44) u118 118),Z1470,Z1470⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R Z7158 u10 10) u44 44),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3524,(R Z7812 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z749 79),(R Z5643 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),(R (R Z6796 u68 68) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2920 49),(R (R Z7262 u82 82) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3763⟩,⟨⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R Z6035 u70 70) u82 82),(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z2144,(R (R (R Z6898 u10 10) u70 70) u116 116),Z2144,Z2144⟩,⟨(R Z3118 u116 116),(R Z7518 u88 88),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R (R Z4272 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4532 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,(R (R Z6102 u10 10) u82 82),Z1077,Z1077⟩,⟨Z2180,(R Z6937 u70 70),Z2180,Z2180⟩,⟨(R u127 Z3166 127),(R (R Z7554 u88 88) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4988 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1293 26),(R Z6430 u44 44),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u102 Z2392 102),(R (R Z7086 u10 10) u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3323,Z7701,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z646 79),Z5310,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1509,(R (R (R Z6726 u44 44) u68 68) u70 70),Z1509,Z1509⟩,⟨(R u49 Z2706 49),(R (R Z7188 u82 82) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5741 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,(R Z6825 u68 68),Z1911,Z1911⟩,⟨Z2992,(R Z7311 u88 88),Z2992,Z2992⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4757 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,(R Z6195 u82 82),Z1095,Z1095⟩,⟨Z2224,(R (R Z6966 u44 44) u70 70),Z2224,Z2224⟩,⟨Z3215,(R Z7583 u44 44),Z3215,Z3215⟩⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),Z5061,(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨Z1369,Z6547,Z1369,Z1369⟩,⟨(R u49 Z2510 49),(R Z7106 u10 10),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3433,(R Z7736 u44 44),Z3433,Z3433⟩⟩,⟨⟨Z703,(R Z5404 u112 112),Z703,Z703⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6745 u10 10) u68 68) u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2779 u38 38),(R (R (R Z7212 u82 82) u88 88) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3668⟩,⟨⟨Z965,(R Z5834 u112 112),Z965,Z965⟩,⟨Z2029,(R (R Z6845 u68 68) u116 116),Z2029,Z2029⟩,⟨(R u63 Z3024 63),(R Z7410 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4851 u32 32) u96 96),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1174,Z6250,Z1174,Z1174⟩,⟨Z2313,(R (R Z7004 u44 44) u70 70),Z2313,Z2313⟩,⟨(R u63 Z3241 63),Z7629,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5146 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1404,(R Z6610 u44 44),Z1404,Z1404⟩,⟨Z2541,(R (R Z7132 u10 10) u44 44),Z2541,Z2541⟩,⟨Z3489,(R Z7771 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z731 15),(R Z5504 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1755 102),(R Z6773 u68 68),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2855,(R Z7239 u82 82),Z2855,Z2855⟩,Z3721⟩,⟨⟨Z982,(R Z5994 u68 68),Z982,Z982⟩,⟨Z2113,(R (R Z6877 u44 44) u68 68),Z2113,Z2113⟩,⟨(R Z3092 u44 44),(R Z7500 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R (R (R Z4080 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4921 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1203 u32 32),(R Z6363 u88 88),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2355,(R (R Z7044 u10 10) u82 82),Z2355,Z2355⟩,⟨Z3264,(R Z7662 u44 44),Z3264,Z3264⟩⟩,⟨⟨Z582,Z5245,Z582,Z582⟩,⟨Z1479,(R Z6695 u118 118),Z1479,Z1479⟩,⟨(R u49 Z2610 49),(R (R Z7163 u10 10) u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3542,(R Z7833 u44 44),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5659 u32 32) u96 96) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1828 36),(R (R (R Z6801 u44 44) u68 68) u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2943 113),(R (R Z7270 u82 82) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3773⟩,⟨⟨Z1025,(R Z6050 u70 70),Z1025,Z1025⟩,⟨Z2163,(R (R (R Z6903 u70 70) u82 82) u88 88),Z2163,Z2163⟩,⟨(R Z3122 u116 116),(R Z7522 u88 88),(R Z3122 u116 116),(R Z3122 u116 116)⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4538 u32 32) u96 96) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R Z6139 u10 10),Z1082,Z1082⟩,⟨Z2184,(R (R Z6946 u70 70) u88 88),Z2184,Z2184⟩,⟨Z3195,(R (R (R Z7559 u44 44) u88 88) u118 118),Z3195,Z3195⟩⟩,⟨⟨Z349,(R (R (R Z5006 u32 32) u76 76) u96 96),Z349,Z349⟩,⟨(R u26 Z1301 26),Z6459,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7091 u10 10) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3327,(R Z7709 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),Z5346,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1519 26),(R (R Z6730 u68 68) u70 70),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2739 113),(R (R Z7197 u44 44) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3635⟩,⟨⟨Z887,(R (R Z5745 u32 32) u96 96),Z887,Z887⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6829 u68 68),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3003,(R Z7319 u88 88),Z3003,Z3003⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4773 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R Z6203 u82 82),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2238,(R Z6973 u70 70),Z2238,Z2238⟩,⟨(R Z3224 u118 118),Z7588,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z440 65),Z5083,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,(R Z6559 u116 116),Z1376,Z1376⟩,⟨(R u113 Z2525 113),(R Z7114 u10 10),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,(R Z7745 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z710,(R (R Z5432 u32 32) u96 96),Z710,Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6749 u68 68) u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2814 63),(R Z7216 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3683⟩,⟨⟨Z970,(R Z5859 u112 112),Z970,Z970⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z6852 u68 68),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u127 Z3045 127),(R Z7450 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z3930 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4855 u32 32) u96 96) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1180 u88 88),(R Z6286 u118 118),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2338,(R (R Z7013 u70 70) u116 116),Z2338,Z2338⟩,⟨(R u127 Z3249 127),(R Z7640 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z517 15),Z5191,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1414,(R Z6619 u116 116),Z1414,Z1414⟩,⟨(R u49 Z2545 49),(R (R Z7140 u10 10) u44 44),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3496,(R (R Z7788 u44 44) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5601 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1770 36),(R (R Z6779 u68 68) u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2874,(R (R Z7246 u82 82) u118 118),Z2874,Z2874⟩,Z3745⟩,⟨⟨Z986,(R (R Z6011 u44 44) u68 68),Z986,Z986⟩,⟨Z2125,(R (R Z6882 u68 68) u116 116),Z2125,Z2125⟩,⟨(R Z3097 u44 44),(R Z7504 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z4212 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z273 u38 38),(R Z4930 u76 76),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 Z1236 26),(R (R Z6382 u44 44) u88 88),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2364,(R (R (R Z7050 u10 10) u82 82) u116 116),Z2364,Z2364⟩,⟨(R u63 Z3269 63),(R (R Z7679 u44 44) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z5262 u32 32) u96 96),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1490,(R Z6707 u116 116),Z1490,Z1490⟩,⟨(R u113 Z2635 113),(R (R Z7167 u10 10) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3550,(R Z7837 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5728 u32 32) u96 96) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R Z6805 u68 68) u88 88),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u113 Z2953 113),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3795⟩,⟨⟨Z1052,(R Z6063 u70 70),Z1052,Z1052⟩,⟨Z2168,(R (R Z6908 u70 70) u82 82),Z2168,Z2168⟩,⟨(R u63 Z3127 63),(R Z7527 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4428 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1064,(R (R Z6083 u44 44) u70 70),Z1064,Z1064⟩,⟨Z2173,(R (R Z6916 u70 70) u82 82),Z2173,Z2173⟩,⟨(R u127 Z3152 127),(R (R Z7534 u44 44) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4935 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1283 u90 90),(R (R Z6395 u88 88) u118 118),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u102 Z2379 102),(R (R Z7065 u10 10) u116 116),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3295 127),(R Z7686 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5267 u32 32) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1497,(R (R Z6716 u68 68) u70 70),Z1497,Z1497⟩,⟨(R u36 Z2661 36),(R (R Z7172 u10 10) u118 118),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3572,(R (R (R Z7846 u44 44) u116 116) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5733 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1894 u38 38),(R (R Z6815 u68 68) u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2965,(R Z7289 u82 82),Z2965,Z2965⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4548 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R (R Z6159 u10 10) u116 116),Z1088,Z1088⟩,⟨(R Z2211 u44 44),(R (R Z6951 u70 70) u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3200,(R (R (R Z7564 u88 88) u116 116) u118 118),Z3200,Z3200⟩⟩,⟨⟨Z367,(R (R (R Z5011 u32 32) u76 76) u96 96),Z367,Z367⟩,⟨(R u26 (R Z1314 u10 10) 26),Z6495,(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7096 u10 10),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3375,(R Z7726 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z691,(R (R Z5367 u32 32) u96 96),Z691,Z691⟩,⟨Z1546,(R (R Z6736 u10 10) u68 68),Z1546,Z1546⟩,⟨Z2764,(R (R Z7204 u82 82) u88 88),Z2764,Z2764⟩,Z3649⟩,⟨⟨Z949,(R (R Z5750 u32 32) u96 96),Z949,Z949⟩,⟨(R Z2002 u40 40),(R Z6835 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3014 u90 90),(R (R Z7389 u44 44) u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z3866⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4796,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1130,(R (R Z6222 u82 82) u116 116),Z1130,Z1130⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z6987 u44 44) u70 70),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R Z3229 u118 118),(R Z7602 u116 116),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z455,(R (R Z5127 u32 32) u96 96),Z455,Z455⟩,⟨Z1390,Z6571,Z1390,Z1390⟩,⟨(R u113 Z2530 113),(R Z7120 u10 10),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R (R Z7761 u44 44) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z5459 u32 32) u96 96),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6755 u68 68) u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2840 127),(R Z7228 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3703⟩,⟨⟨Z975,(R (R Z5955 u68 68) u70 70),Z975,Z975⟩,⟨Z2095,(R (R Z6861 u68 68) u118 118),Z2095,Z2095⟩,⟨(R u127 Z3057 127),(R Z7489 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4008 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4906 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1188,Z6314,Z1188,Z1188⟩,⟨Z2345,(R (R (R Z7034 u70 70) u116 116) u118 118),Z2345,Z2345⟩,⟨(R u127 Z3254 127),(R Z7647 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5204 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6662 u116 116),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2550 49),(R (R Z7147 u10 10) u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,(R Z7795 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5606 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1812 u100 100),(R (R Z6793 u68 68) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2884 u40 40),(R (R Z7255 u82 82) u118 118),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3760⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z6026 u68 68),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2136,(R (R Z6889 u10 10) u70 70),Z2136,Z2136⟩,⟨Z3110,(R Z7511 u88 88),Z3110,Z3110⟩,(R (R Z4269 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4525 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1074,(R (R Z6094 u70 70) u118 118),Z1074,Z1074⟩,⟨Z2177,(R (R Z6932 u70 70) u88 88),Z2177,Z2177⟩,⟨(R u127 Z3163 127),(R (R Z7543 u88 88) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1289 26),Z6411,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u102 Z2383 102),(R (R Z7083 u10 10) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3320,(R Z7694 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z632 15),Z5305,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u26 Z1506 26),(R (R Z6720 u68 68) u70 70),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u36 Z2667 36),(R (R Z7183 u44 44) u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3589,(R (R Z7852 u116 116) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5737 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1901 102),(R Z6820 u68 68),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u26 Z2981 26),Z7296,(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3828⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),(R Z4735 u76 76),(R (R (R Z87 u68 68) u70 70) u82 82),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨Z1092,(R (R Z6178 u82 82) u88 88),Z1092,Z1092⟩,⟨Z2218,(R (R (R Z6957 u70 70) u88 88) u118 118),Z2218,Z2218⟩,⟨Z3209,Z7574,Z3209,Z3209⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z5053 u76 76) u112 112),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1362,Z6535,Z1362,Z1362⟩,⟨(R Z2477 u44 44),(R Z7103 u10 10),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3395,(R Z7731 u116 116),Z3395,Z3395⟩⟩,⟨⟨Z695,(R (R Z5371 u32 32) u96 96),Z695,Z695⟩,⟨(R Z1551 u90 90),(R (R Z6742 u10 10) u68 68),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R Z2776 u38 38),(R (R Z7209 u82 82) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3661⟩,⟨⟨Z960,(R Z5824 u112 112),Z960,Z960⟩,⟨(R u104 Z2009 104),(R Z6842 u68 68),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3018,(R (R Z7406 u44 44) u88 88),Z3018,Z3018⟩,Z3876⟩⟩,⟨⟨⟨Z158,Z4810,Z158,Z158⟩,⟨Z1167,Z6234,Z1167,Z1167⟩,⟨Z2295,(R Z6995 u70 70),Z2295,Z2295⟩,⟨(R u63 Z3235 63),(R Z7623 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5143 u32 32) u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u26 Z1396 26),(R Z6590 u116 116),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2534 113),(R Z7127 u10 10),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3464,(R (R Z7766 u116 116) u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5463 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6763 u68 68) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2849 127),(R (R Z7235 u82 82) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3715⟩,⟨⟨Z979,(R (R Z5974 u68 68) u88 88),Z979,Z979⟩,⟨Z2108,(R (R Z6874 u44 44) u68 68),Z2108,Z2108⟩,⟨Z3068,(R (R Z7496 u44 44) u88 88),Z3068,Z3068⟩,(R (R (R Z4077 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z255,(R (R Z4917 u76 76) u112 112),Z255,Z255⟩,⟨Z1195,(R Z6342 u118 118),Z1195,Z1195⟩,⟨Z2351,(R (R Z7041 u10 10) u82 82),Z2351,Z2351⟩,⟨(R u127 Z3260 127),Z7651,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5211 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,(R (R Z6683 u44 44) u118 118),Z1471,Z1471⟩,⟨Z2594,(R Z7159 u10 10),Z2594,Z2594⟩,⟨Z3525,(R (R Z7815 u116 116) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z750 79),Z5650,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R (R Z6797 u68 68) u88 88),Z1817,Z1817⟩,⟨(R u49 Z2921 49),(R (R Z7263 u82 82) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3764⟩,⟨⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z6038 u70 70),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2153,(R (R (R Z6899 u10 10) u70 70) u118 118),Z2153,Z2153⟩,⟨(R Z3119 u116 116),(R (R Z7519 u88 88) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4533 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R (R Z6103 u10 10) u82 82),Z1079,Z1079⟩,⟨Z2181,(R (R Z6941 u44 44) u70 70),Z2181,Z2181⟩,⟨Z3175,(R Z7556 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1295 26),Z6435,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2393,(R (R Z7087 u10 10) u88 88),Z2393,Z2393⟩,⟨Z3324,(R Z7702 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5316 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,(R (R Z6727 u68 68) u70 70),Z1510,Z1510⟩,⟨(R u49 Z2707 49),(R Z7190 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5742 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R (R Z6826 u68 68) u116 116),Z1923,Z1923⟩,⟨Z2994,(R Z7316 u88 88),Z2994,Z2994⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4768,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,(R Z6198 u82 82),Z1096,Z1096⟩,⟨Z2229,(R (R Z6969 u70 70) u118 118),Z2229,Z2229⟩,⟨Z3216,Z7584,Z3216,Z3216⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5062 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,(R Z6551 u44 44),Z1370,Z1370⟩,⟨(R u49 Z2514 49),(R Z7107 u10 10),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3434,Z7737,Z3434,Z3434⟩⟩,⟨⟨Z704,(R Z5408 u112 112),Z704,Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6746 u10 10) u68 68) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2806,(R (R (R Z7213 u82 82) u88 88) u118 118),Z2806,Z2806⟩,Z3670⟩,⟨⟨Z966,(R Z5839 u112 112),Z966,Z966⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z6846 u68 68) u118 118),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z3025 63),(R Z7441 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3881⟩⟩,⟨⟨⟨Z162,(R (R Z4852 u32 32) u96 96),Z162,Z162⟩,⟨(R Z1176 u88 88),Z6255,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2316,(R Z7005 u70 70),Z2316,Z2316⟩,⟨(R u63 Z3244 63),(R Z7631 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5147 u32 32) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1408 26),(R Z6611 u44 44),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2542 49),(R Z7133 u10 10),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3491,(R Z7773 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z732 15),Z5506,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1757 102),(R (R Z6774 u44 44) u68 68),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2859,(R (R Z7243 u44 44) u82 82),Z2859,Z2859⟩,Z3724⟩,⟨⟨Z983,(R Z5998 u68 68),Z983,Z983⟩,⟨Z2115,(R (R Z6878 u68 68) u116 116),Z2115,Z2115⟩,⟨(R Z3094 u44 44),(R Z7501 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4146 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4924 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1204 u32 32),(R Z6366 u88 88),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2358,(R (R Z7045 u10 10) u82 82),Z2358,Z2358⟩,⟨(R u63 Z3265 63),Z7674,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z586 u10 10),(R (R Z5247 u32 32) u96 96),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1480,(R (R Z6702 u116 116) u118 118),Z1480,Z1480⟩,⟨(R u113 Z2632 113),(R (R (R Z7164 u10 10) u44 44) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3545,(R (R Z7834 u44 44) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5660 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1834 36),(R (R Z6802 u68 68) u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2946 113),(R (R Z7278 u44 44) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3774⟩,⟨⟨Z1046,(R Z6051 u70 70),Z1046,Z1046⟩,⟨Z2164,(R (R Z6905 u70 70) u82 82),Z2164,Z2164⟩,⟨(R Z3123 u116 116),(R Z7523 u88 88),(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R Z4298 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4540 u32 32) u96 96) u112 112),Z35,Z35⟩,⟨Z1083,(R Z6147 u10 10),Z1083,Z1083⟩,⟨Z2185,(R (R Z6947 u70 70) u88 88),Z2185,Z2185⟩,⟨Z3196,(R (R Z7560 u44 44) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z353,(R (R (R Z5007 u32 32) u76 76) u96 96),Z353,Z353⟩,⟨(R u26 Z1303 26),(R Z6474 u44 44),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7092 u10 10) u88 88) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3328,(R Z7720 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z658 79),(R Z5348 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1520,(R (R (R Z6731 u10 10) u68 68) u82 82),Z1520,Z1520⟩,⟨(R u113 Z2743 113),(R (R Z7199 u82 82) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3637⟩,⟨⟨Z917,(R (R Z5746 u32 32) u96 96),Z917,Z917⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z6830 u68 68),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨Z3005,Z7331,Z3005,Z3005⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4777,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R Z6211 u82 82),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2240,(R (R Z6977 u44 44) u70 70),Z2240,Z2240⟩,⟨(R Z3225 u118 118),(R Z7592 u44 44),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5084 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R Z6562 u118 118),Z1381,Z1381⟩,⟨(R u113 Z2526 113),(R (R Z7115 u10 10) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,(R Z7754 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z713,(R (R Z5443 u32 32) u96 96),Z713,Z713⟩,⟨Z1659,(R (R (R Z6750 u68 68) u82 82) u88 88),Z1659,Z1659⟩,⟨(R u63 Z2815 63),(R (R Z7222 u44 44) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3684⟩,⟨⟨Z971,(R Z5863 u112 112),Z971,Z971⟩,⟨Z2083,(R (R Z6854 u68 68) u118 118),Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z7458 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4856 u32 32) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1181,Z6290,Z1181,Z1181⟩,⟨Z2340,(R (R (R Z7028 u44 44) u70 70) u116 116),Z2340,Z2340⟩,⟨(R u127 Z3250 127),(R Z7641 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z518 15),Z5196,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1429,(R Z6622 u118 118),Z1429,Z1429⟩,⟨(R u49 Z2546 49),(R Z7141 u10 10),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3498,(R (R Z7789 u44 44) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5602 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1771 36),(R Z6783 u68 68),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2877,(R Z7247 u82 82),Z2877,Z2877⟩,Z3746⟩,⟨⟨Z987,(R Z6014 u68 68),Z987,Z987⟩,⟨Z2130,(R (R Z6883 u68 68) u118 118),Z2130,Z2130⟩,⟨Z3100,(R (R Z7507 u44 44) u88 88),Z3100,Z3100⟩,Z4254⟩⟩,⟨⟨⟨Z300,(R Z4931 u76 76),Z300,Z300⟩,⟨Z1273,(R Z6386 u88 88),Z1273,Z1273⟩,⟨Z2367,(R (R (R Z7051 u10 10) u82 82) u118 118),Z2367,Z2367⟩,⟨(R u63 Z3270 63),(R (R Z7680 u44 44) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5263 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1491,(R Z6710 u118 118),Z1491,Z1491⟩,⟨(R u113 Z2636 113),(R (R Z7168 u10 10) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3551,(R Z7841 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5729 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,(R Z6806 u68 68),Z1871,Z1871⟩,⟨(R u113 Z2955 113),(R (R (R Z7285 u44 44) u82 82) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3800⟩,⟨⟨Z1053,(R Z6070 u70 70),Z1053,Z1053⟩,⟨Z2169,(R (R (R Z6912 u44 44) u70 70) u82 82),Z2169,Z2169⟩,⟨(R u63 Z3128 63),(R (R Z7528 u88 88) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4325 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27908 ok27908)
