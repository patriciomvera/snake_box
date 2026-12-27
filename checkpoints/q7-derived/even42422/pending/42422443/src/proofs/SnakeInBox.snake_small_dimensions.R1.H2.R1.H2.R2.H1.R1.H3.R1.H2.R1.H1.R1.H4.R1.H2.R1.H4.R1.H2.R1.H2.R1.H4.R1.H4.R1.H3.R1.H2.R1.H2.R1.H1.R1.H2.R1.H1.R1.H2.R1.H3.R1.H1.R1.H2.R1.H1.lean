import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s37636 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 828743699055116308) (lf 57349)) (node (lf 12886220956) (lf 100062001020944) (lf 891813888537444408) (lf 12886220956)) (node (lf 15369674949) (lf 117659287879766) (lf 15369674949) (lf 15369674949)) (node (lf 1639378441600868452) (lf 945860937054306354) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9195012228) (lf 138549404860432) (lf 118758396182564) (lf 9195012228)) (node (lf 12617883818) (lf 11543511064) (lf 12617883818) (lf 12617883818)) (node (lf 8781650092566125265038) (lf 864793391090106426) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1693423836756623416) (lf 122610312216668) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14161240211) (lf 138550009159804) (lf 990907372917112868) (lf 14161240211)) (node (lf 303125) (lf 94568469757980) (lf 303125) (lf 303125)) (node (lf 14564376788) (lf 1135026961187274842) (lf 14564376788) (lf 14564376788)) (node (lf 8658034753) (lf 990866690986606600) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569869) (lf 10939727968) (lf 990893079265738800) (lf 51131384569869)) (node (lf 7010609527555859234970) (lf 819747497601056808) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 105014500835364) (lf 942183) (lf 942183)) (node (lf 3178801) (lf 990868890009763852) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597575) (lf 3539313) (lf 972875385979420692) (lf 1597575)) (node (lf 100617059377319) (lf 113257751363600) (lf 936857586761252924) (lf 100617059377319)) (node (lf 22012280900) (lf 819750797746552878) (lf 22012280900) (lf 22012280900)) (node (lf 8855513644349823500462) (lf 891820491177246788) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 119859854393368) (lf 14495907876) (lf 11476787339)) (node (lf 855780147877691534) (lf 1080963973643681816) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605092909203) (lf 954868680561950784) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615725) (lf 8117197971152999383048) (lf 8389615725) (lf 8389615725))) (node (node (lf 85771907383428) (lf 954870335600754742) (lf 936849888703348774) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 837755300651417628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 1004423672310235144) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211529) (lf 7231970428395444469768) (lf 3211529) (lf 3211529))) (node (node (lf 121508719763613) (lf 6442647568) (lf 114362765885488) (lf 121508719763613)) (node (lf 106115557187757) (lf 954855488033030184) (lf 106115557187757) (lf 106115557187757)) (node (lf 1597603) (lf 111063492804644) (lf 1597603) (lf 1597603)) (node (lf 3375425) (lf 936846588423585804) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 7748479269057321205780) (lf 4630683653)) (node (lf 31338833174537) (lf 131949449314320) (lf 972892981386952772) (lf 31338833174537)) (node (lf 14027415749) (lf 7896161322331974303790) (lf 14027415749) (lf 14027415749)) (node (lf 8255332435) (lf 909835982755938374) (lf 8255332435) (lf 8255332435))) (node (node (lf 11611119757) (lf 85769960316956) (lf 945857082320945188) (lf 11611119757)) (node (lf 11216124835161333678120) (lf 1135020364117164056) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 121510599237843) (lf 9298239982621621616704) (lf 121510599237843) (lf 121510599237843)) (node (lf 1056887) (lf 765686706262540296) (lf 1056887) (lf 1056887))) (node (node (lf 14429642887) (lf 954870336271843392) (lf 114360618188842) (lf 14429642887)) (node (lf 4362543145) (lf 9298113862040845713436) (lf 4362543145) (lf 4362543145)) (node (lf 53332555767837) (lf 945832893937762316) (lf 53332555767837) (lf 53332555767837)) (node (lf 3490073) (lf 118761215557640) (lf 3490073) (lf 3490073))) (node (node (lf 778267) (lf 94569274605584) (lf 936849889508655154) (lf 778267)) (node (lf 516155) (lf 95669055127598) (lf 516155) (lf 516155)) (node (lf 1892519) (lf 1004423674323501094) (lf 1892519) (lf 1892519)) (node (lf 3162443) (lf 936857583540027404) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208351879) (lf 95668450738192) (lf 118761215655956) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 819747494782369816) (lf 972892981789605962) (lf 10994736881380117200906)) (node (lf 61028197556295) (lf 7822284278442500816950) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172049240148) (lf 1004423676739420234) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 26940249612297) (lf 107214867365946) (lf 990899676335603748) (lf 26940249612297)) (node (lf 4094107699) (lf 774711505353768988) (lf 4094107699) (lf 4094107699)) (node (lf 1761367) (lf 116556286394452) (lf 1761367) (lf 1761367)) (node (lf 2056431) (lf 7231871349203642138632) (lf 2056431) (lf 2056431))) (node (node (lf 6107389979) (lf 113262784872526) (lf 118761215836202) (lf 6107389979)) (node (lf 1531963) (lf 954857690277511208) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 882810540257738772) (lf 16980353181) (lf 16980353181)) (node (lf 3260709) (lf 936830095748923404) (lf 3260709) (lf 3260709))) (node (node (lf 1826967) (lf 117659287601168) (lf 114361155551282) (lf 1826967)) (node (lf 1153027620231151800) (lf 954868685662224448) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742795) (lf 105015977410608) (lf 7315742795) (lf 7315742795)) (node (lf 3473751) (lf 891794094777729044) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 155659) (lf 3342691) (lf 909808493555744788) (lf 155659)) (node (lf 417827) (lf 864793387331960848) (lf 990906279579582520) (lf 417827)) (node (lf 5839118407) (lf 119858311135322) (lf 5839118407) (lf 5839118407)) (node (lf 7584211023) (lf 122607492759602) (lf 7584211023) (lf 7584211023))) (node (node (lf 11275411588) (lf 11544059928) (lf 882798990016725028) (lf 11275411588)) (node (lf 1433647) (lf 819750793317302296) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 8855392020763685584954) (lf 1728595) (lf 1728595)) (node (lf 8255135803) (lf 122610311331932) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677893651) (lf 864786796906020910) (lf 120953527566372) (lf 1677893651)) (node (lf 30239992635415) (lf 6715398554930970476572) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 1135039055815180400) (lf 1794139) (lf 1794139)) (node (lf 17249050865) (lf 7231925392399170682888) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663781805736280076) (lf 131954482544752) (lf 118759872757808) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 837761896110571560) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 12818186276) (lf 1925349) (lf 1925349)) (node (lf 3162419) (lf 7748380185467472363532) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335443) (lf 3375481) (lf 7231952420594004721684) (lf 1335443)) (node (lf 100617059360903) (lf 1080980466318344208) (lf 990906279848017980) (lf 100617059360903)) (node (lf 50033081278475) (lf 8855274920576303972398) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657395039200723052) (lf 909834883244310596) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1155085) (lf 10939727896) (lf 846774590507466788) (lf 1155085)) (node (lf 8781505959233624260750) (lf 1080966172666970136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206032956583854226) (lf 963875879816708160) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389369917) (lf 666607514862911496) (lf 8389369917) (lf 8389369917))) (node (node (lf 954848892909928580) (lf 107214598504502) (lf 7453367402570055188518) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 7896071240443822080028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 76972189581324) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3244301) (lf 8117414143935113560072) (lf 3244301) (lf 3244301))) (node (node (lf 121508719730829) (lf 756690501989793808) (lf 14497218608) (lf 121508719730829)) (node (lf 139100906021037) (lf 981877085797302312) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315693637) (lf 14496292900) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 936849886958518284) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 7453367392674450538516) (lf 13221568645)) (node (lf 31339370061833) (lf 94568469200920) (lf 118760410021956) (lf 31339370061833)) (node (lf 13624713357) (lf 9298113871936450363438) (lf 13624713357) (lf 13624713357)) (node (lf 16846315731) (lf 122610043633734) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 94569275613224) (lf 882808885621522468) (lf 5301739535)) (node (lf 3959873587) (lf 1080980466318344216) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785941) (lf 9298140911126400680014) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007727) (lf 846751500763168776) (lf 1007727) (lf 1007727))) (node (node (lf 84626873552489231146975240) (lf 105564055797824) (lf 6936777505910978658346) (lf 84626873552489231146975240)) (node (lf 8120639529) (lf 981870488727535644) (lf 8120639529) (lf 8120639529)) (node (lf 12839366271999406669852) (lf 76973062479884) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3440925) (lf 8117513223126915891208) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614215221262) (lf 864783491727163408) (lf 936852088531943474) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 864791195556511798) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 860290894329774122) (lf 16577781927) (lf 16577781927)) (node (lf 3342667) (lf 945870280353005580) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13356032135) (lf 107214866432016) (lf 8117513229723985657876) (lf 13356032135)) (node (lf 102815948431499) (lf 92365419511832) (lf 990907380701823058) (lf 102815948431499)) (node (lf 114912858300615) (lf 8855392018564662329398) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147479) (lf 122609641062482) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 107215270019136) (lf 990900775847247908) (lf 1204243)) (node (lf 4094058533) (lf 756690505747988508) (lf 4094058533) (lf 4094058533)) (node (lf 119311441748167) (lf 1135023662652391508) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023647) (lf 747672312182259720) (lf 2023647) (lf 2023647))) (node (node (lf 14698127515) (lf 116561319559252) (lf 846774590507466800) (lf 14698127515)) (node (lf 94905178124558541550665770) (lf 94569275260968) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778327) (lf 909808494965243924) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 666609717912698892) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 11543707664) (lf 936852088934596664) (lf 1318945)) (node (lf 1597507) (lf 105564659974208) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 14966980656) (lf 16040943787) (lf 16040943787)) (node (lf 3178845) (lf 118757188206612) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 990873288056373268) (lf 1106053)) (node (lf 2751766533) (lf 1135009369000722448) (lf 990910677626093624) (lf 2751766533)) (node (lf 127008023109831) (lf 138550008840288) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194343) (lf 122610043519032) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 100066497314840) (lf 97859890708516) (lf 2885787659)) (node (lf 61026049810471) (lf 981880382318559256) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438002440724053245970) (lf 102262635233338) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980598971) (lf 6272523563778688778248) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677893637) (lf 107214061436974) (lf 882796790993518630) (lf 1677893637)) (node (lf 93696104730989123407757334) (lf 783712105122873372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961290) (lf 860288693024784392) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162371) (lf 6936804508817045258248) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186389) (lf 92361661284368) (lf 114362363183152) (lf 103914386186389)) (node (lf 68723839311931) (lf 7822284270745919422504) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 105015708942372) (lf 1925351) (lf 1925351)) (node (lf 3506487) (lf 828739301008605196) (lf 3506487) (lf 3506487)))) (node (node (node (lf 872488965) (lf 3506553) (lf 7748461254658811691028) (lf 872488965)) (node (lf 8486322021408760414342) (lf 1135024762163740688) (lf 936857587298123844) (lf 8486322021408760414342)) (node (lf 12175328519691862294538) (lf 7896071250339426730030) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200706608) (lf 945863680263340100) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 1206973497100812292) (lf 94568940011548) (lf 118759201587236) (lf 1206973497100812292)) (node (lf 35737416622097) (lf 954868679756480536) (lf 35737416622097) (lf 35737416622097)) (node (lf 6241820755) (lf 981890278326222912) (lf 6241820755) (lf 6241820755)) (node (lf 141304224522429) (lf 7231790284410349322248) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3691192343) (lf 954870335869190202) (lf 8117477210822571278374) (lf 3691192343)) (node (lf 3825655833) (lf 864776898415689756) (lf 3825655833) (lf 3825655833)) (node (lf 1810525) (lf 801717705861644300) (lf 1810525) (lf 1810525)) (node (lf 3440913) (lf 7748515291257270468616) (lf 3440913) (lf 3440913))) (node (node (lf 8117414157133615939724) (lf 837755296490422288) (lf 990907372917112880) (lf 8117414157133615939724)) (node (lf 139101174472861) (lf 1080956277599633448) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778560549) (lf 122610311200804) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 828739304498331660) (lf 3293509) (lf 3293509)))) (node (node (node (lf 882786900221427845) (lf 2349006864) (lf 8117450179329202356244) (lf 882786900221427845)) (node (lf 12416524455) (lf 954848888546885656) (lf 990906280519106630) (lf 12416524455)) (node (lf 14832771213) (lf 1080959575597514798) (lf 14832771213) (lf 14832771213)) (node (lf 8389550165) (lf 122608834936902) (lf 8389550165) (lf 8389550165))) (node (node (lf 13892706443) (lf 927848736896958504) (lf 118759872757796) (lf 13892706443)) (node (lf 133603213631667) (lf 119854821228568) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311307415701) (lf 1135020364117508174) (lf 119311307415701) (lf 119311307415701)) (node (lf 909407) (lf 114358336389128) (lf 909407) (lf 909407))) (node (node (lf 10330428900450345598984) (lf 105564055994432) (lf 972878685990748202) (lf 10330428900450345598984)) (node (lf 66524816023577) (lf 1134992876326617116) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766869) (lf 860278798225293332) (lf 139103053766869) (lf 139103053766869)) (node (lf 3359007) (lf 666609713080860684) (lf 3359007) (lf 3359007))) (node (node (lf 1564833) (lf 92367030124560) (lf 972885283597484082) (lf 1564833)) (node (lf 35738222010417) (lf 100067101835318) (lf 35738222010417) (lf 35738222010417)) (node (lf 16108011748) (lf 909832139498405930) (lf 16108011748) (lf 16108011748)) (node (lf 3490127) (lf 118756651925516) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1677795335) (lf 116561319460880) (lf 990873289130475540) (lf 1677795335)) (node (lf 129205167055019) (lf 95669054717976) (lf 120960238583900) (lf 129205167055019)) (node (lf 114912858267791) (lf 1080963973644025910) (lf 114912858267791) (lf 114912858267791)) (node (lf 113038991888536552793096246) (lf 122610312151132) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5570453523) (lf 119859855065178) (lf 118760812396580) (lf 5570453523)) (node (lf 417813) (lf 783720903631814684) (lf 417813) (lf 417813)) (node (lf 135804116164807) (lf 1135024762163822678) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445859000902036996286) (lf 7748398197666958622728) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111115) (lf 117660831187030) (lf 990889780730806320) (lf 14698111115)) (node (lf 103916399648939) (lf 7084333443002902364200) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 1004418175557320724) (lf 1827023) (lf 1827023)) (node (lf 3162411) (lf 828739301008506892) (lf 3162411) (lf 3162411))) (node (node (lf 6509830173) (lf 864786790262095888) (lf 936856486981173304) (lf 6509830173)) (node (lf 680003) (lf 113261241368654) (lf 680003) (lf 680003)) (node (lf 1126030764498567338) (lf 860288695843356722) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3318163) (lf 6789149498030877360148) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 7231925398996240449556) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 105559559241744) (lf 7748515319844572790844) (lf 88858040197222780681601030)) (node (lf 1035941177349128326) (lf 7084369475098456277038) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943791) (lf 122610043551804) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 107215269134360) (lf 108856349163556) (lf 9597722763)) (node (lf 96218744414351) (lf 1135002771930857496) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211795902611) (lf 927847082797678656) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846250171) (lf 7231754255613330292744) (lf 16846250171) (lf 16846250171))) (node (node (lf 5704491029) (lf 878304194132918326) (lf 6936777503711955402790) (lf 5704491029)) (node (lf 101717107859607) (lf 819740902141902876) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 114358336610312) (lf 121510733439179) (lf 121510733439179)) (node (lf 3285391) (lf 7748461248061741924360) (lf 3285391) (lf 3285391))) (node (node (lf 88521223348365) (lf 102258473893904) (lf 107759387836464) (lf 88521223348365)) (node (lf 4362575901) (lf 9298023796645367906344) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 107758515421220) (lf 1990891) (lf 1990891)) (node (lf 3440955) (lf 945832893065068556) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 7231970434992514236436) (lf 1409392645)) (node (lf 31338833174565) (lf 1135026961187029008) (lf 945870284111102020) (lf 31338833174565)) (node (lf 13893197963) (lf 9298023799943902789678) (lf 13893197963) (lf 13893197963)) (node (lf 1990771) (lf 990899676537126980) (lf 1990771) (lf 1990771))) (node (node (lf 10537246859) (lf 927848736091652124) (lf 882806686598234148) (lf 10537246859)) (node (lf 62126769446953) (lf 1080969471201902616) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933397) (lf 1080969471202164800) (lf 5704933397) (lf 5704933397)) (node (lf 1153060609606779068) (lf 972858892499451912) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5838921751) (lf 102262634995770) (lf 828755793683021866) (lf 5838921751)) (node (lf 66524816023607) (lf 8043735265026314502172) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 882782499154460684) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326229) (lf 8117459179931387346952) (lf 3326229) (lf 3326229))) (node (node (lf 270359) (lf 85768349646864) (lf 120953527566384) (lf 270359)) (node (lf 1135012671898730652) (lf 837765199745728558) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6912794663) (lf 1004400584578973734) (lf 6912794663) (lf 6912794663)) (node (lf 3375433) (lf 936856484028383244) (lf 3375433) (lf 3375433)))) (node (node (node (lf 9597689991) (lf 107212852920336) (lf 936859783100186644) (lf 9597689991)) (node (lf 1400875) (lf 85769960259608) (lf 118760544239686) (lf 1400875)) (node (lf 120960239353996) (lf 9298239972726016966702) (lf 120960239353996) (lf 120960239353996)) (node (lf 1024121) (lf 118760812568650) (lf 1024121) (lf 1024121))) (node (node (lf 927837190347636870) (lf 95669055676462) (lf 909834881834975268) (lf 927837190347636870)) (node (lf 1089973376620322978) (lf 138546787385368) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 990910679573217428) (lf 9298122900026426048596) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2105583) (lf 74774038741000) (lf 2105583) (lf 2105583))) (node (node (lf 1946378251) (lf 954876383787122766) (lf 936857585553293354) (lf 1946378251)) (node (lf 105565532897448) (lf 783720904437121064) (lf 105565532897448) (lf 105565532897448)) (node (lf 139103053766813) (lf 860285395295158292) (lf 139103053766813) (lf 139103053766813)) (node (lf 3522847) (lf 6936642381429482881036) (lf 3522847) (lf 3522847))) (node (node (lf 1564827) (lf 102266124582928) (lf 972886383109128242) (lf 1564827)) (node (lf 96718788228421268019740704) (lf 1080966176693944378) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16107995304) (lf 1004423674591936554) (lf 16107995304) (lf 16107995304)) (node (lf 3293523) (lf 801722100888141844) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2751602697) (lf 13087014928) (lf 882796790993436708) (lf 2751602697)) (node (lf 8633913990596238000266) (lf 113261241024536) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532684431) (lf 9298239977124063477814) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577781943) (lf 990907373118521426) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 11543707683) (lf 14497218596) (lf 14161191059)) (node (lf 466965) (lf 927836091707932700) (lf 466965) (lf 466965)) (node (lf 9076798002144061472918) (lf 119854821277786) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8658067553) (lf 846751500763267080) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129505521677) (lf 119859854639194) (lf 909828284765110320) (lf 51129505521677)) (node (lf 138001394393259) (lf 8855220874082240544808) (lf 138001394393259) (lf 138001394393259)) (node (lf 1585337444088922144) (lf 1004423673115541524) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3326251) (lf 909804095509135372) (lf 3326251) (lf 3326251))) (node (node (lf 4362346513) (lf 1080959575597105168) (lf 882806689282687032) (lf 4362346513)) (node (lf 1728707) (lf 116559776251988) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 1004410480989077554) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473761) (lf 765693303735009300) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90117) (lf 3228003) (lf 846758097833033748) (lf 90117)) (node (lf 303139) (lf 1080963973643681808) (lf 936859785516105784) (lf 303139)) (node (lf 14295801989) (lf 1135024765385277526) (lf 14295801989) (lf 14295801989)) (node (lf 1957999) (lf 118760075051058) (lf 1957999) (lf 1957999))) (node (node (lf 92368171745412) (lf 138551552344080) (lf 990883183660941348) (lf 92368171745412)) (node (lf 11611226252) (lf 131952938975256) (lf 11611226252) (lf 11611226252)) (node (lf 8781650092016033906830) (lf 9298023806540972556346) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056315) (lf 14496399455) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 138551552737404) (lf 115455969345572) (lf 14161436819)) (node (lf 1499191) (lf 1080958479038808092) (lf 1499191) (lf 1499191)) (node (lf 14564376788) (lf 131949449314400) (lf 14564376788) (lf 14564376788)) (node (lf 8657969249) (lf 74774038839304) (lf 8657969249) (lf 8657969249))) (node (node (lf 85835946946058649289785356) (lf 8053850179) (lf 101162317971504) (lf 85835946946058649289785356)) (node (lf 9224227824150620029098) (lf 819747499211669544) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 91265840758820) (lf 942187) (lf 942187)) (node (lf 3211569) (lf 76973061996556) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3277173) (lf 8117369114535909539860) (lf 1204363)) (node (lf 96218610196615) (lf 1135020364117164048) (lf 972886383780216892) (lf 96218610196615)) (node (lf 22012280840) (lf 9297978763947629002798) (lf 22012280840) (lf 22012280840)) (node (lf 1974385) (lf 891820484734795844) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 10939531288) (lf 120952453464100) (lf 11476885643)) (node (lf 1071961176664260774) (lf 100063611633688) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056162730178) (lf 8855392024062220468288) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8658067565) (lf 630578721870413832) (lf 8658067565) (lf 8658067565))) (node (node (lf 954848892909928580) (lf 981891933365026870) (lf 972878685722312742) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 9297996768450533867548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 74774039224328) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293449) (lf 7453331357280361742344) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 131948911722512) (lf 118760812396592) (lf 103914386137229)) (node (lf 106115557187741) (lf 9298113868637915480104) (lf 106115557187741) (lf 106115557187741)) (node (lf 8929278100447367282850) (lf 111057050353700) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440961) (lf 972875385442549772) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 972880883537641492) (lf 4630814725)) (node (lf 31339370061861) (lf 1135039055815114768) (lf 8117513256112264724548) (lf 31339370061861)) (node (lf 14832771275) (lf 954858784957300782) (lf 14832771275) (lf 14832771275)) (node (lf 7718199347) (lf 1004413780866187334) (lf 7718199347) (lf 7718199347))) (node (node (lf 774704907278172292) (lf 85769960579100) (lf 118759604289572) (lf 774704907278172292)) (node (lf 11216124826914795094032) (lf 963886874261880856) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311307530437) (lf 1135012667536113728) (lf 119311307530437) (lf 119311307530437)) (node (lf 1056879) (lf 74770012209160) (lf 1056879) (lf 1056879))) (node (node (lf 14429905047) (lf 963875884313002048) (lf 945849385739485226) (lf 14429905047)) (node (lf 4362543129) (lf 963856090218020892) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057693) (lf 118756651819020) (lf 68725987057693) (lf 68725987057693)) (node (lf 3522841) (lf 990906276358357000) (lf 3522841) (lf 3522841))) (node (node (lf 188431) (lf 783718697226534928) (lf 972878686527619122) (lf 188431)) (node (lf 516151) (lf 1080959579624177710) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 91266713640998) (lf 16040911047) (lf 16040911047)) (node (lf 3244363) (lf 972886380558991372) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355835527) (lf 107214061027344) (lf 990906277163663380) (lf 13355835527)) (node (lf 102816082665643) (lf 837761893560287256) (lf 990910678834053194) (lf 102816082665643)) (node (lf 12322920488879339946054) (lf 8855301946572114755638) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2023543) (lf 111057922941002) (lf 2023543) (lf 2023543))) (node (node (lf 10035172900632860393480) (lf 105564659515427) (lf 107759387836452) (lf 10035172900632860393480)) (node (lf 3825623077) (lf 6420223628153316507676) (lf 3825623077) (lf 3825623077)) (node (lf 65426781003799) (lf 1135023662652194900) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056415) (lf 936839991085285384) (lf 2056415) (lf 2056415))) (node (node (lf 10537361555) (lf 1135020368882270286) (lf 990906278640058410) (lf 10537361555)) (node (lf 33539064487979) (lf 963864889532268584) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135028616763703452) (lf 882786897200971796) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3309861) (lf 7748299120674179547148) (lf 3309861) (lf 3309861))) (node (node (lf 1564815) (lf 119858310889488) (lf 990910677223440434) (lf 1564815)) (node (lf 9445602264933595545760) (lf 981890283426496576) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742763) (lf 107764957872176) (lf 7315742763) (lf 7315742763)) (node (lf 3359067) (lf 909808493555646484) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3178861) (lf 114359141793812) (lf 548875)) (node (lf 1368227) (lf 102261024309264) (lf 114361558204472) (lf 1368227)) (node (lf 6912860231) (lf 1135026964408533082) (lf 6912860231) (lf 6912860231)) (node (lf 7584210991) (lf 882810542673657912) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 13087637528) (lf 114360618139684) (lf 1138699)) (node (lf 26941189349415) (lf 837765192095219736) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033618231379) (lf 954865383637680186) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599027) (lf 5460866824533992112136) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946329107) (lf 878307492130979886) (lf 936842192121839654) (lf 1946329107)) (node (lf 93694038668630720082395158) (lf 7084333436405832597532) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398278219) (lf 105012487553032) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050817) (lf 936846588155150344) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663780156267462668) (lf 1135039060579942512) (lf 990895278289027120) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 8855274917277769089064) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 105015306240036) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 972868788372684812) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3424633) (lf 7305739396888977145876) (lf 1597587)) (node (lf 6715398561535624495238) (lf 116556286296080) (lf 114361826639932) (lf 6715398561535624495238)) (node (lf 12175328519692063694914) (lf 837765196256067630) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1657386792662171696) (lf 114362364190788) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 15944059559947) (lf 13087211544) (lf 882803388063301668) (lf 15944059559947)) (node (lf 35737416622121) (lf 102262634922008) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929206034056095482002) (lf 8855401031261475225664) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68726792364093) (lf 6567707497755597504520) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 116558702747780) (lf 1135014320695902262) (lf 936856485773213734) (lf 116558702747780)) (node (lf 1515577) (lf 8043645193033766928412) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 1004393985764278284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293453) (lf 846751503984590856) (lf 3293453) (lf 3293453))) (node (node (lf 6936696433977169445004) (lf 94568469200912) (lf 120960238452784) (lf 6936696433977169445004)) (node (lf 139100906021021) (lf 1080956277062631464) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693605) (lf 14967046180) (lf 7315693605) (lf 7315693605)) (node (lf 3178821) (lf 7748461250260765179916) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 936856484565254164) (lf 10000375941)) (node (lf 10920688686960707141640) (lf 783712100156669976) (lf 990899677409542212) (lf 10920688686960707141640)) (node (lf 14832722061) (lf 8855401021365870575662) (lf 14832722061) (lf 14832722061)) (node (lf 16846315699) (lf 990900776048754758) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239499) (lf 107213927809064) (lf 891816085010481188) (lf 3154239499)) (node (lf 7718002739) (lf 116556286296088) (lf 7718002739) (lf 7718002739)) (node (lf 117112149942421) (lf 113257751511118) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007711) (lf 882780298319003656) (lf 1007711) (lf 1007711))) (node (node (lf 10330320810210796666888) (lf 107215269396544) (lf 7231952432688632627242) (lf 10330320810210796666888)) (node (lf 8120639513) (lf 9298140883638609985564) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861148) (lf 105013292859412) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3473693) (lf 990910674404868104) (lf 3473693) (lf 3473693))) (node (node (lf 1319067) (lf 954855485616750608) (lf 972880885550907442) (lf 1319067)) (node (lf 1564855) (lf 954863188104085558) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 882810541734133802) (lf 15503777959) (lf 15503777959)) (node (lf 3359055) (lf 118761215590412) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7305658333200028598407) (lf 105564055535632) (lf 945837292856688660) (lf 7305658333200028598407)) (node (lf 129205167038635) (lf 1080956277062172696) (lf 115462680445010) (lf 129205167038635)) (node (lf 131405666967755) (lf 9298122883533751631926) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121147447) (lf 14497218655) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 113262785298510) (lf 108858899480612) (lf 1543675923)) (node (lf 499763) (lf 8855193845887406506012) (lf 499763) (lf 499763)) (node (lf 135804250415315) (lf 981902372954128470) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023615) (lf 6789167505832317108232) (lf 2023615) (lf 2023615))) (node (node (lf 12550627475) (lf 1080980471888609364) (lf 882803388063301680) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 1135001675372658728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 1004413777510744084) (lf 778319) (lf 778319)) (node (lf 3227943) (lf 747674506507878412) (lf 3227943) (lf 3227943))) (node (node (lf 2214830105) (lf 138550008840208) (lf 972880885953560632) (lf 2214830105)) (node (lf 565315) (lf 1135012670757371968) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 120952655151152) (lf 16846250187) (lf 16846250187)) (node (lf 3244381) (lf 990873288056274964) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 81371108605972) (lf 1138821)) (node (lf 10773348921001831055364) (lf 954868679756480528) (lf 118759604715576) (lf 10773348921001831055364)) (node (lf 118211393151111) (lf 131952939040880) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194319) (lf 882810542942093372) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 107214597963800) (lf 101158828245028) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 95663954444312) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438020455122562727954) (lf 1135009369001033786) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315739) (lf 630578717843881992) (lf 16846315739) (lf 16846315739))) (node (node (lf 5704458261) (lf 1080971124630487086) (lf 114360349753382) (lf 5704458261)) (node (lf 101717107957927) (lf 9297942725255005323292) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 882810539452432392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3187075) (lf 7231952413996934955016) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 11542921232) (lf 945863679390810160) (lf 121506572230805)) (node (lf 4094124061) (lf 864783493874843688) (lf 4094124061) (lf 4094124061)) (node (lf 1990887) (lf 105015977410596) (lf 1990887) (lf 1990887)) (node (lf 3522871) (lf 846753699786522636) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 972878684514353172) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 119853210615824) (lf 936859786321412164) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 864786792409727022) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194321) (lf 118760409915460) (lf 16175194321) (lf 16175194321))) (node (node (lf 1206980094371930122) (lf 783715955829489692) (lf 990889780730806308) (lf 1206980094371930122)) (node (lf 62126769446959) (lf 963875879145439256) (lf 62126769446959) (lf 62126769446959)) (node (lf 51132995624981) (lf 8855419045659984740416) (lf 51132995624981) (lf 51132995624981)) (node (lf 140754468946140) (lf 7453151213295266594824) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 5838675991) (lf 981891933633462330) (lf 118761215803430) (lf 5838675991)) (node (lf 8120639543) (lf 9298023790048298139676) (lf 8120639543) (lf 8120639543)) (node (lf 53332555817045) (lf 860290892316508172) (lf 53332555817045) (lf 53332555817045)) (node (lf 3457297) (lf 972885280778911752) (lf 3457297) (lf 3457297))) (node (node (lf 8117414155484147122316) (lf 864776894657298448) (lf 115455969345584) (lf 8117414155484147122316)) (node (lf 139100905906333) (lf 9298239969427482083368) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876165) (lf 12818677796) (lf 1876165) (lf 1876165)) (node (lf 3342661) (lf 936852085981806604) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 10938941456) (lf 882786898073387028) (lf 2617319431)) (node (lf 11342766217) (lf 981870486713761816) (lf 114362497728582) (lf 11342766217)) (node (lf 14832672909) (lf 95665565466670) (lf 14832672909) (lf 14832672909)) (node (lf 1024115) (lf 114362766057546) (lf 1024115) (lf 1024115))) (node (node (lf 11745222791) (lf 963877533915988008) (lf 990895278289027108) (lf 11745222791)) (node (lf 133602945163411) (lf 1135026961187029016) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510330671253) (lf 8043744303011894837332) (lf 121510330671253) (lf 121510330671253)) (node (lf 115457138689183988937637950) (lf 945830694041714696) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330428900450345582600) (lf 105561169879104) (lf 7453367404769078444074) (lf 10330428900450345582600)) (node (lf 66524279021593) (lf 1080949680529866780) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733455517) (lf 1004393986301149204) (lf 121510733455517) (lf 121510733455517)) (node (lf 3408159) (lf 666609713886167052) (lf 3408159) (lf 3408159))) (node (node (lf 1826977) (lf 1134999473395925008) (lf 8117450195821876772914) (lf 1826977)) (node (lf 35738221944865) (lf 1135007173199233078) (lf 35738221944865) (lf 35738221944865)) (node (lf 131956832239784) (lf 122610043404330) (lf 131956832239784) (lf 131956832239784)) (node (lf 3162451) (lf 990868891083964428) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1677795333) (lf 117658683621392) (lf 91262686642212) (lf 1677795333)) (node (lf 6862972516324592599178) (lf 100067101294616) (lf 990910679370924114) (lf 6862972516324592599178)) (node (lf 131405666967695) (lf 100063611977782) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880279) (lf 13959528543) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 11544060000) (lf 990902974870536228) (lf 10134659219)) (node (lf 499769) (lf 819749700650844188) (lf 499769) (lf 499769)) (node (lf 9076798002144061571270) (lf 1080981566367072342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105473) (lf 765686710691774472) (lf 2105473) (lf 2105473))) (node (node (lf 14698373275) (lf 117660831383638) (lf 846777889042399280) (lf 14698373275)) (node (lf 103916399648923) (lf 7600842277067709333544) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585320401457348640) (lf 118760074805268) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195179) (lf 846753699786424332) (lf 3195179) (lf 3195179))) (node (node (lf 2214797329) (lf 954858784151683088) (lf 7748515317645549535288) (lf 2214797329)) (node (lf 1614019) (lf 981901278542774356) (lf 1614019) (lf 1614019)) (node (lf 68727060930667) (lf 1004406082942500914) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375457) (lf 6936723450620822208532) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 7305712375291212873748) (lf 1138823)) (node (lf 88859811120685952419553314) (lf 1080969471201902608) (lf 972885284268572732) (lf 88859811120685952419553314)) (node (lf 1035945575395639430) (lf 7822239238048180518958) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911055) (lf 990895278490615868) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 113262784528408) (lf 111055640854564) (lf 10403029131)) (node (lf 131403384971431) (lf 837769590141796376) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361361107) (lf 927847084408291392) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846119099) (lf 936825697433911304) (lf 16846119099) (lf 16846119099))) (node (node (lf 83418980732527781374738436) (lf 864791194952532022) (lf 936846590168416294) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 9297978754052024352796) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 114358336872456) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293443) (lf 972878683709046792) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638229) (lf 105557411430416) (lf 114362497417264) (lf 103914654638229)) (node (lf 8389140541) (lf 927833888658145320) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 108864469516324) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 118756651433996) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 7305757411287486660628) (lf 2483134469)) (node (lf 22542605918217) (lf 131948912312336) (lf 118761216049220) (lf 22542605918217)) (node (lf 15772377291) (lf 7822347324439237607470) (lf 15772377291) (lf 15772377291)) (node (lf 942163) (lf 1004423676336767044) (lf 942163) (lf 942163))) (node (node (lf 11610988683) (lf 963877533110681628) (lf 891813885987192868) (lf 11610988683)) (node (lf 62125695639569) (lf 105561169854488) (lf 62125695639569) (lf 62125695639569)) (node (lf 6241820741) (lf 105561170116672) (lf 6241820741) (lf 6241820741)) (node (lf 139104999932092) (lf 8117233999950018412552) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 12282159251) (lf 107214866939962) (lf 846770192460939306) (lf 12282159251)) (node (lf 31339772715033) (lf 954848889352650780) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398294557) (lf 1004411577950584844) (lf 51133398294557) (lf 51133398294557)) (node (lf 3375385) (lf 936859782294880264) (lf 3375385) (lf 3375385))) (node (node (lf 778273) (lf 1080949679992307728) (lf 6936804531906789441586) (lf 778273)) (node (lf 1135011022429847708) (lf 864786797510000686) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1958119) (lf 860288695038050342) (lf 1958119) (lf 1958119)) (node (lf 3424585) (lf 972885281047347212) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10134560903) (lf 107213658325008) (lf 8117477200926966628372) (lf 10134560903)) (node (lf 58827831894059) (lf 1134992876326060056) (lf 990900776921169990) (lf 58827831894059)) (node (lf 120959836651660) (lf 1135002771931463726) (lf 120959836651660) (lf 120959836651660)) (node (lf 991317) (lf 122610043666506) (lf 991317) (lf 991317))) (node (node (lf 26939175854093) (lf 100067102187574) (lf 114362363183140) (lf 26939175854093)) (node (lf 1089971177395601554) (lf 131949449314328) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 972894631594852500) (lf 981901273442500692) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2105567) (lf 747672308155727880) (lf 2105567) (lf 2105567))) (node (node (lf 3959660571) (lf 963883583041880142) (lf 936859784576581674) (lf 3959660571)) (node (lf 12886417590) (lf 819749701456150568) (lf 12886417590) (lf 12886417590)) (node (lf 16980353237) (lf 1004400583371014164) (lf 16980353237) (lf 16980353237)) (node (lf 3178789) (lf 7231790286609372577804) (lf 3178789) (lf 3178789))) (node (node (lf 1826971) (lf 105564659515408) (lf 8117459203021131530290) (lf 1826971)) (node (lf 106115557171361) (lf 102266125090874) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925227) (lf 105014769844266) (lf 1925227) (lf 1925227)) (node (lf 3342675) (lf 828743699055018004) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2751668233) (lf 131954482479120) (lf 909818389160312868) (lf 2751668233)) (node (lf 8633913991695749628042) (lf 116559775957016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125297862) (lf 1135007169977974838) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577650871) (lf 115455969452114) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 11544060024) (lf 120960238452772) (lf 12013723795)) (node (lf 4093943829) (lf 954857689472204828) (lf 4093943829) (lf 4093943829)) (node (lf 9076798001593970114710) (lf 1135026961187078234) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067521) (lf 882780298319101960) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537050976269) (lf 1135026965952036954) (lf 114361557778480) (lf 33537050976269)) (node (lf 138001394393243) (lf 783718702192640040) (lf 138001394393243) (lf 138001394393243)) (node (lf 876645) (lf 105013293449236) (lf 876645) (lf 876645)) (node (lf 3359023) (lf 114358604824588) (lf 3359023) (lf 3359023))) (node (node (lf 6509830161) (lf 95665565057040) (lf 936857586492817464) (lf 6509830161)) (node (lf 1613893) (lf 1135023665873649748) (lf 1613893) (lf 1613893)) (node (lf 1639371844329750628) (lf 1004411580500721714) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3490145) (lf 6936741465019331723284) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3260771) (lf 882786895388868628) (lf 155653)) (node (lf 319523) (lf 100063611633680) (lf 972888582535069752) (lf 319523)) (node (lf 1026937276495052932) (lf 119858310938714) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211051) (lf 122610043469874) (lf 7584211051) (lf 7584211051))) (node (node (lf 92368171745412) (lf 89620666875928) (lf 91266713174052) (lf 92368171745412)) (node (lf 103365704237196) (lf 11543707672) (lf 103365704237196) (lf 103365704237196)) (node (lf 16174948559) (lf 927843785873408058) (lf 16174948559) (lf 16174948559)) (node (lf 8389615707) (lf 14967046252) (lf 8389615707) (lf 8389615707))) (node (node (lf 7748434236364146507923) (lf 819750800632234030) (lf 120960775323684) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 94568469954588) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777878) (lf 1135039055815114848) (lf 1777878) (lf 1777878)) (node (lf 8657969217) (lf 6789203534629336137736) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127537679366701088780) (lf 13087211616) (lf 882808885621522480) (lf 85837127537679366701088780)) (node (lf 9224227824150620029082) (lf 9297978760649094119464) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106994141370981130044981282) (lf 122606686879780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244337) (lf 6789149493632830849036) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3252619) (lf 801722104780570644) (lf 1335435)) (node (lf 127005338443943) (lf 981901273039798288) (lf 936859785784541244) (lf 127005338443943)) (node (lf 22012264456) (lf 7084387489496965791790) (lf 22012264456) (lf 22012264456)) (node (lf 62129856946225) (lf 1004411581708681284) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13624500363) (lf 13087014936) (lf 7248150564) (lf 13624500363)) (node (lf 1071961176664260750) (lf 1135007169977434136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8043744303020015894674) (lf 954868682172563520) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389501021) (lf 666607514057605128) (lf 8389501021) (lf 8389501021))) (node (node (lf 116558702747794) (lf 107214598307894) (lf 8117396146029278461990) (lf 116558702747794)) (node (lf 9076653869361651925142) (lf 7600923335263932383260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407790235) (lf 666609717040283660) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178765) (lf 936852085713371144) (lf 3178765) (lf 3178765))) (node (node (lf 121506572181645) (lf 8053260304) (lf 990902974870536240) (lf 121506572181645)) (node (lf 139101174472891) (lf 9298122875837170237480) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 13959421988) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 7231952416195958210572) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 8117414150532183326740) (lf 9463472261)) (node (lf 26940786647049) (lf 138546787581968) (lf 945863681135755332) (lf 26940786647049)) (node (lf 14027415693) (lf 8855392014166615818286) (lf 14027415693) (lf 14027415693)) (node (lf 16577880275) (lf 122609506762822) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 107212853674012) (lf 990893079265738788) (lf 1171471)) (node (lf 11216124835161333628944) (lf 981901273039798296) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 119311307530389) (lf 954876377143345230) (lf 119311307530389) (lf 119311307530389)) (node (lf 1056863) (lf 801715503818375176) (lf 1056863) (lf 1056863))) (node (node (lf 963870385950048390) (lf 963877535526600768) (lf 118758664699946) (lf 963870385950048390)) (node (lf 8120705081) (lf 981870487116922908) (lf 8120705081) (lf 8120705081)) (node (lf 68725718556701) (lf 990868890211549196) (lf 68725718556701) (lf 68725718556701)) (node (lf 3375389) (lf 114358336978952) (lf 3375389) (lf 3375389))) (node (node (lf 778263) (lf 819747494782369808) (lf 8117396152626348228658) (lf 778263)) (node (lf 516143) (lf 95669055324206) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 105014769352746) (lf 16040911015) (lf 16040911015)) (node (lf 3260747) (lf 891789699281633292) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208417415) (lf 100066497314832) (lf 114359142285332) (lf 11208417415)) (node (lf 96218878664843) (lf 864783491727163416) (lf 118760812675146) (lf 96218878664843)) (node (lf 12322920488879339945998) (lf 864791192066850870) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147507) (lf 122609103372362) (lf 8121147507) (lf 8121147507))) (node (node (lf 10035244966473436872716) (lf 105564660326464) (lf 114362497417252) (lf 10035244966473436872716)) (node (lf 3825623061) (lf 7084306414808068325404) (lf 3825623061) (lf 3825623061)) (node (lf 12618104422856248672278) (lf 1080980466855444564) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056383) (lf 972868788104249352) (lf 2056383) (lf 2056383))) (node (node (lf 10537361547) (lf 963886881576763476) (lf 114360618680362) (lf 10537361547)) (node (lf 67623924949035) (lf 94569275064360) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 1004411578487455764) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 972858892767887372) (lf 3326245) (lf 3326245))) (node (node (lf 1826959) (lf 11543511056) (lf 118759202062386) (lf 1826959)) (node (lf 1153027620231151776) (lf 105564659777600) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181262891) (lf 107758515421232) (lf 7181262891) (lf 7181262891)) (node (lf 3391835) (lf 114359141695508) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3244397) (lf 945837291111579668) (lf 286739)) (node (lf 1400995) (lf 1080966172666970128) (lf 972892980581646392) (lf 1400995)) (node (lf 5302181895) (lf 131952938975328) (lf 5302181895) (lf 5302181895)) (node (lf 7449731119) (lf 1004411580903374904) (lf 7449731119) (lf 7449731119))) (node (node (lf 1006739467) (lf 95668450738200) (lf 118758664650788) (lf 1006739467)) (node (lf 26941189349391) (lf 864786790262095896) (lf 26941189349391) (lf 26941189349391)) (node (lf 102158438020456222141603906) (lf 963872582892437562) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980599019) (lf 630578717038575624) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946361877) (lf 981880387217866798) (lf 828753594659766310) (lf 1946361877)) (node (lf 93696104730989123407855654) (lf 783712103512260636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398212635) (lf 74773166325768) (lf 51133398212635) (lf 51133398212635)) (node (lf 17248952513) (lf 972875385174114312) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736230924) (lf 138551552344184) (lf 103361341259824) (lf 85837127663781805736230924)) (node (lf 4362575931) (lf 837761897721184296) (lf 4362575931) (lf 4362575931)) (node (lf 1876163) (lf 122607492284452) (lf 1876163) (lf 1876163)) (node (lf 3408183) (lf 765688905688498188) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7453313349478921994260) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 1135023662652096528) (lf 990910677894529084) (lf 8486322024707362447522)) (node (lf 12175256455500754599946) (lf 9297996778346138517550) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577380161132323242032) (lf 114362363404356) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 15944059559941) (lf 138551552344088) (lf 891810587452260388) (lf 15944059559941)) (node (lf 26941189333009) (lf 1135009369000722456) (lf 26941189333009) (lf 26941189333009)) (node (lf 1744981) (lf 963875881427320896) (lf 1744981) (lf 1744981)) (node (lf 114852675792889672121417788) (lf 6789068426640514777096) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237015) (lf 878307492936286266) (lf 8117450189224807006246) (lf 1237015)) (node (lf 4362543159) (lf 864776896805077020) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956933029609626) (lf 105012756086796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326221) (lf 7453367386077380771848) (lf 3326221) (lf 3326221))) (node (node (lf 8117288054694580748428) (lf 783712100156669968) (lf 13959528496) (lf 8117288054694580748428)) (node (lf 106115557073053) (lf 92367030583336) (lf 106115557073053) (lf 106115557073053)) (node (lf 827461) (lf 120959097602084) (lf 827461) (lf 827461)) (node (lf 3227973) (lf 972878683977482252) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 7748515297854340235284) (lf 13221601413)) (node (lf 10920724719606218145800) (lf 819740897712504856) (lf 972888583474593862) (lf 10920724719606218145800)) (node (lf 14832771269) (lf 981880382721572910) (lf 14832771269) (lf 14832771269)) (node (lf 16309182643) (lf 1004423676470984774) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 878304193193394216) (lf 909830483788398628) (lf 5301985295)) (node (lf 92487031319406406267060242) (lf 1135023662652096536) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 121510599237829) (lf 1135020364117311566) (lf 121510599237829) (lf 121510599237829)) (node (lf 974959) (lf 891787497707962376) (lf 974959) (lf 974959))) (node (node (lf 10330428900450345598996) (lf 1080971125838446656) (lf 7453313361573549899818) (lf 10330428900450345598996)) (node (lf 35737953443865) (lf 1080949679992864796) (lf 35737953443865) (lf 35737953443865)) (node (lf 12839492372788973043740) (lf 81370236092436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3490077) (lf 118756383490056) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 92365419511824) (lf 8117414167024857743410) (lf 1319063)) (node (lf 1564847) (lf 100067101638710) (lf 1564847) (lf 1564847)) (node (lf 16175128745) (lf 882798991828877354) (lf 16175128745) (lf 16175128745)) (node (lf 3440975) (lf 114358605414412) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1122313) (lf 107215269134352) (lf 990910675210174484) (lf 1122313)) (node (lf 129204227498123) (lf 92367030124568) (lf 120960776274012) (lf 129204227498123)) (node (lf 114912858300559) (lf 981884780768084022) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986798647) (lf 14967046352) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422724115) (lf 116561320181844) (lf 114362765885476) (lf 3422724115)) (node (lf 3422855189) (lf 756690507358601244) (lf 3422855189) (lf 3422855189)) (node (lf 135804250415303) (lf 9298140915524447191126) (lf 135804250415303) (lf 135804250415303)) (node (lf 1958111) (lf 7231889363602151653384) (lf 1958111) (lf 1958111))) (node (node (lf 14698111123) (lf 116561319755860) (lf 114361155076144) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 6715398561528040243240) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 114359142178836) (lf 1827035) (lf 1827035)) (node (lf 3309863) (lf 76969035464716) (lf 3309863) (lf 3309863))) (node (node (lf 2214830097) (lf 819750793317302288) (lf 7305793459875714990136) (lf 2214830097)) (node (lf 581699) (lf 113261241172046) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 122610311200816) (lf 16846250155) (lf 16846250155)) (node (lf 3277149) (lf 81371108507668) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 6789203541226405904404) (lf 1204357)) (node (lf 1368103) (lf 963875879145439248) (lf 7453367414664683094076) (lf 1368103)) (node (lf 1035945575865442498) (lf 1135039059036438640) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194287) (lf 882808887433527356) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885804043) (lf 107214866432024) (lf 103358119936036) (lf 2885804043)) (node (lf 91277957943850287122137102) (lf 1080959575597105176) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410953392339) (lf 1080966173204283450) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315707) (lf 6789032397843495747592) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946329093) (lf 107214061633582) (lf 118758396264486) (lf 1946329093)) (node (lf 101717107957911) (lf 819740900531290140) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 882780300131205128) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227907) (lf 7453313342881852227592) (lf 3227907) (lf 3227907))) (node (node (lf 103914386186381) (lf 95660598820880) (lf 118760409694256) (lf 103914386186381)) (node (lf 8389107771) (lf 8855301938875533361192) (lf 8389107771) (lf 8389107771)) (node (lf 1892547) (lf 122608163455012) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 882782497342357516) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 8117396136133673811988) (lf 2483101701)) (node (lf 1384489) (lf 1080983764853276688) (lf 972888583340376132) (lf 1384489)) (node (lf 14698537163) (lf 8855301942174068244526) (lf 14698537163) (lf 14698537163)) (node (lf 17248952529) (lf 122610043617348) (lf 17248952529) (lf 17248952529))) (node (node (lf 1206980094170578948) (lf 878301993364799516) (lf 97863783039012) (lf 1206980094170578948)) (node (lf 62125695688721) (lf 981890277923356696) (lf 62125695688721) (lf 62125695688721)) (node (lf 5704933445) (lf 981890279936835648) (lf 5704933445) (lf 5704933445)) (node (lf 140754468946108) (lf 936830095480487944) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 3691175955) (lf 107214866743354) (lf 114360350244902) (lf 3691175955)) (node (lf 35737953558569) (lf 927827293198991388) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057755) (lf 846753702135431180) (lf 68725987057755) (lf 68725987057755)) (node (lf 3490065) (lf 8117450172732132589576) (lf 3490065) (lf 3490065))) (node (node (lf 8117414157133615890572) (lf 954848888546885648) (lf 120960775323696) (lf 8117414157133615890572)) (node (lf 864795044787617948) (lf 1134999473396580392) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892455) (lf 7248535588) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 972880883000770572) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 4496490512) (lf 936857584076898324) (lf 4764803079)) (node (lf 12416524425) (lf 85768349646872) (lf 972892981521170502) (lf 12416524425)) (node (lf 120960239354052) (lf 1135002771931267118) (lf 120960239354052) (lf 120960239354052)) (node (lf 8389599333) (lf 945866978798223434) (lf 8389599333) (lf 8389599333))) (node (node (lf 13892706439) (lf 107213658980392) (lf 103361341259812) (lf 13892706439)) (node (lf 133603213598867) (lf 131948912312344) (lf 133603213598867) (lf 133603213598867)) (node (lf 990910679573217476) (lf 963886874932985940) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2105595) (lf 118756382900232) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 107215269593152) (lf 936856486041649194) (lf 1269787)) (node (lf 106115288719529) (lf 9298239962830412316700) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353243) (lf 1004396185324437524) (lf 16980353243) (lf 16980353243)) (node (lf 3440927) (lf 6567707499954620760076) (lf 3440927) (lf 3440927))) (node (node (lf 1269911) (lf 95669054717968) (lf 882803390747803698) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 864793394579767354) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15436906664) (lf 990896932791222314) (lf 15436906664) (lf 15436906664)) (node (lf 3227987) (lf 747678904554389524) (lf 3227987) (lf 3227987)))) (node (node (node (lf 22541666230281) (lf 117660831105040) (lf 828753594659684388) (lf 22541666230281)) (node (lf 8633913991695816810658) (lf 102266124582936) (lf 120960775454812) (lf 8633913991695816810658)) (node (lf 131405532717255) (lf 1135007169977778230) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880247) (lf 122610043732050) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 13087637600) (lf 111057922768932) (lf 10403094675)) (node (lf 3825508373) (lf 837764099160358940) (lf 3825508373) (lf 3825508373)) (node (lf 8191327264458147414166) (lf 1135024762164019286) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8658067577) (lf 801715503818473480) (lf 8658067577) (lf 8658067577))) (node (node (lf 8043618171440365453450) (lf 119859854442586) (lf 882806686598234160) (lf 8043618171440365453450)) (node (lf 138001394393267) (lf 7822203205952626606120) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450695200) (lf 122610043224084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3244331) (lf 882782497342259212) (lf 3244331) (lf 3244331))) (node (node (lf 4362346521) (lf 963865983540641808) (lf 972885284000137272) (lf 4362346521)) (node (lf 1630403) (lf 116559776055380) (lf 1630403) (lf 1630403)) (node (lf 68727060930661) (lf 882810542271004722) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408225) (lf 7231871355800711905300) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 7453286327881157722132) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 105561169854480) (lf 8117450201319434911804) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 819750796135940142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 105015977803836) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 117658683621400) (lf 13959036964) (lf 11476770955)) (node (lf 131403384971407) (lf 864791188308672536) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410819158163) (lf 9298086860234290741312) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298289549712696230074) (lf 7748263089678137262088) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 117108525670547) (lf 878307492667850806) (lf 6936804525309719674918) (lf 117108525670547)) (node (lf 100617327796375) (lf 7084387479601361141788) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139083) (lf 122610043125768) (lf 138003542139083) (lf 138003542139083)) (node (lf 3318163) (lf 8117396129536604045320) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682645) (lf 116553869885456) (lf 118760543928368) (lf 121506840682645)) (node (lf 68723839311901) (lf 954855486422417448) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 108858027065380) (lf 1990851) (lf 1990851)) (node (lf 3522875) (lf 990868890009862156) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 7453331363877431509012) (lf 4630618117)) (node (lf 31339370061863) (lf 8053850128) (lf 990906280384888900) (lf 31339370061863)) (node (lf 14698504331) (lf 927837187193028654) (lf 14698504331) (lf 14698504331)) (node (lf 942131) (lf 107764958199876) (lf 942131) (lf 942131))) (node (node (lf 10537246853) (lf 107212853477404) (lf 909828284765110308) (lf 10537246853)) (node (lf 62126769446929) (lf 1135012667535654936) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241820693) (lf 1135012667535917120) (lf 6241820693) (lf 6241820693)) (node (lf 140754468700348) (lf 666607518889443336) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 14429642899) (lf 1135014320964337722) (lf 882798990016774186) (lf 14429642899)) (node (lf 66524279136297) (lf 8855392004271011168284) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 909804096918732812) (lf 68725718605853) (lf 68725718605853)) (node (lf 3408153) (lf 972888579313844232) (lf 3408153) (lf 3408153))) (node (node (lf 221207) (lf 85769960259600) (lf 7231952437086679138354) (lf 221207)) (node (lf 1135012671898615964) (lf 954858790057574446) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 2023655) (lf 1004403883113906214) (lf 2023655) (lf 2023655)) (node (lf 3457353) (lf 8117450174931155845132) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208302727) (lf 11544059920) (lf 909808495837659156) (lf 11208302727)) (node (lf 10994736881380318601250) (lf 94569274605592) (lf 118761216098378) (lf 10994736881380318601250)) (node (lf 120960239304844) (lf 837769592691966006) (lf 120960239304844) (lf 120960239304844)) (node (lf 1024101) (lf 990902981514461258) (lf 1024101) (lf 1024101))) (node (node (lf 26939175854089) (lf 107214598930486) (lf 945863679390810148) (lf 26939175854089)) (node (lf 1089973376418857106) (lf 1135039055815114776) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 990909030104334484) (lf 9298140914424935563348) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105535) (lf 6789149491433807593480) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 981897981551394894) (lf 8117477213021594533930) (lf 6107144219)) (node (lf 12416630952) (lf 864785697729937448) (lf 12416630952) (lf 12416630952)) (node (lf 14832803997) (lf 860288693830090772) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 7305577262904345001996) (lf 3195173) (lf 3195173))) (node (node (lf 1237135) (lf 113261241024528) (lf 8117477217419641045042) (lf 1237135)) (node (lf 141300197728441) (lf 1135009372222488634) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449976939) (lf 93465736896554) (lf 7449976939) (lf 7449976939)) (node (lf 3359063) (lf 846758097832935444) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79790579942186610048679940) (lf 10939727888) (lf 114360349671460) (lf 79790579942186610048679940)) (node (lf 103915460059277) (lf 117659287601176) (lf 103915460059277) (lf 103915460059277)) (node (lf 8191291231262545068174) (lf 864793389479493690) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1112522164304265398) (lf 122609640243282) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161207443) (lf 11543707715) (lf 13959528484) (lf 14161207443)) (node (lf 499749) (lf 963864888726962204) (lf 499749) (lf 499749)) (node (lf 14564376788) (lf 1080983765390327898) (lf 14564376788) (lf 14564376788)) (node (lf 8658034801) (lf 114358336487432) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237020685) (lf 131954482479200) (lf 945857082320945200) (lf 51129237020685)) (node (lf 138001260109995) (lf 9297942731852075089960) (lf 138001260109995) (lf 138001260109995)) (node (lf 942181) (lf 81371108990996) (lf 942181) (lf 942181)) (node (lf 3457327) (lf 945832893064970252) (lf 3457327) (lf 3457327))) (node (node (lf 6510092321) (lf 1135002771930857488) (lf 972886383511781432) (lf 6510092321)) (node (lf 5704818693) (lf 117659287683158) (lf 5704818693) (lf 5704818693)) (node (lf 1639378441600868458) (lf 1004413779524010034) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3514795) (lf 765693307761541140) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3309923) (lf 891794094777827348) (lf 286725)) (node (lf 352291) (lf 1135007169977434128) (lf 118761215950904) (lf 352291)) (node (lf 1630279) (lf 1080983768879988826) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 990889780932476978) (lf 7584211047) (lf 7584211047))) (node (node (lf 11275411590) (lf 107212852920344) (lf 93461709930532) (lf 11275411590)) (node (lf 12617883788) (lf 138550008840216) (lf 12617883788) (lf 12617883788)) (node (lf 16107839694) (lf 954865382027067450) (lf 16107839694) (lf 16107839694)) (node (lf 8389615675) (lf 120953527591004) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 837765199141748782) (lf 14496399396) (lf 1220629)) (node (lf 65424767508519) (lf 1135001674567352348) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777876) (lf 138546787582048) (lf 1777876) (lf 1777876)) (node (lf 8657838145) (lf 6936777487219280986120) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736280084) (lf 138551552344160) (lf 114361826246704) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 7084387486198430908456) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 105014769303588) (lf 1892581) (lf 1892581)) (node (lf 3326257) (lf 936839991353720844) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597579) (lf 3277175) (lf 6936804515414115024916) (lf 1597579)) (node (lf 100616656707719) (lf 116554675683344) (lf 118761215983676) (lf 100616656707719)) (node (lf 1663051) (lf 837765194645454894) (lf 1663051) (lf 1663051)) (node (lf 70926084186161) (lf 909834889686761540) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7453250302387237781643) (lf 131954482479128) (lf 828760191729549348) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 864793387331960856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929188018558074372242) (lf 9298113881832055013440) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389500989) (lf 6124985639985762959368) (lf 8389500989) (lf 8389500989))) (node (node (lf 116558232961156) (lf 100066497855542) (lf 936852087726637094) (lf 116558232961156)) (node (lf 9076653869361651826838) (lf 7822284264148849655836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 105012755988492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195149) (lf 972880882732335112) (lf 3195149) (lf 3195149))) (node (node (lf 121508719730837) (lf 138546786795536) (lf 115462680231984) (lf 121508719730837)) (node (lf 103916399599773) (lf 981877084186689576) (lf 103916399599773) (lf 103916399599773)) (node (lf 893029) (lf 14497079332) (lf 893029) (lf 893029)) (node (lf 3522881) (lf 7305739392490930634764) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 846758101054357524) (lf 10000343173)) (node (lf 31338833158153) (lf 756690501989793816) (lf 990910678431400004) (lf 31338833158153)) (node (lf 14832722117) (lf 954858786567913518) (lf 14832722117) (lf 14832722117)) (node (lf 16577880243) (lf 1004418178912763974) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 1135014318951071772) (lf 101162317971492) (lf 3154255887)) (node (lf 1466419) (lf 116554675683352) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 963883576398102606) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007735) (lf 828737101985251336) (lf 1007735) (lf 1007735))) (node (node (lf 31337759285257) (lf 981891934036115520) (lf 990885382684278826) (lf 31337759285257)) (node (lf 3825541145) (lf 8855419025868775440412) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861204) (lf 1004423672578670604) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3391773) (lf 972892977360420872) (lf 3391773) (lf 3391773))) (node (node (lf 778255) (lf 837761893560287248) (lf 7231970451485188653106) (lf 778255)) (node (lf 1581247) (lf 1135002775152721966) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 1004400584847409194) (lf 16577781959) (lf 16577781959)) (node (lf 3293515) (lf 8117477196528920117260) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355901063) (lf 107214597963792) (lf 972892978165727252) (lf 13355901063)) (node (lf 129204361732267) (lf 954855485616750616) (lf 118761350365266) (lf 129204361732267)) (node (lf 12322920488879339913230) (lf 954863183003811894) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147495) (lf 115462680338514) (lf 8121147495) (lf 8121147495))) (node (node (lf 10035244966473436872712) (lf 105564659540032) (lf 118760543928356) (lf 10035244966473436872712)) (node (lf 466995) (lf 7822176177757792567324) (lf 466995) (lf 466995)) (node (lf 12618104422856248573974) (lf 9298239993616737894484) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023663) (lf 8117315064743311228936) (lf 2023663) (lf 2023663))) (node (node (lf 12550643867) (lf 981901280086278228) (lf 828760191729549360) (lf 12550643867)) (node (lf 94902964506261946789871642) (lf 1080958479844114472) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778331) (lf 909832138022010900) (lf 778331) (lf 778331)) (node (lf 3162407) (lf 8117234002149041668108) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627507527822) (lf 131952938975248) (lf 7231970454783723536440) (lf 8191210140627507527822)) (node (lf 1153027620231119008) (lf 1080969475228827712) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 111063492804656) (lf 16040943819) (lf 16040943819)) (node (lf 3490139) (lf 945837291111481364) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260781) (lf 118757188304916) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 102262634922000) (lf 8117513249515194957880) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 11543707744) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194347) (lf 118760075100216) (lf 16175194347) (lf 16175194347))) (node (node (lf 1812045835) (lf 107214061027352) (lf 990885382684229668) (lf 1812045835)) (node (lf 25841409253391) (lf 954858784151683096) (lf 25841409253391) (lf 25841409253391)) (node (lf 102157552558725185994768402) (lf 981886981401952314) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980599003) (lf 6124949611188743929864) (lf 16980599003) (lf 16980599003))) (node (node (lf 46731190542357) (lf 95668451147822) (lf 846767993437683750) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 8855220867485170778140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072629275) (lf 105012487651336) (lf 67626072629275) (lf 67626072629275)) (node (lf 141304157569216) (lf 8117369107938839773192) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 86322065875085) (lf 85763786211344) (lf 909834881834975280) (lf 86322065875085)) (node (lf 35738222026781) (lf 9297996775047603634216) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876131) (lf 101159298072612) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 7748398199865981878284) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3473785) (lf 936849887495389204) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1080981565829988368) (lf 7453376426261984362564) (lf 8486285992611741450374)) (node (lf 12175328513094792527882) (lf 7822284274044454305838) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657395039200722992) (lf 945863686705791044) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 9887580933094851559428) (lf 878294296783290396) (lf 114361155076132) (lf 9887580933094851559428)) (node (lf 62125695688745) (lf 927847081589604376) (lf 62125695688745) (lf 62125695688745)) (node (lf 51132995625029) (lf 9298122889031309770816) (lf 51132995625029) (lf 51132995625029)) (node (lf 139105067049149) (lf 6936642379230459625480) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1677910023) (lf 927848738104918074) (lf 972886382303821862) (lf 1677910023)) (node (lf 3825655849) (lf 8855301932278463594524) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956382669815962) (lf 860285394758287372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375377) (lf 936856483759947784) (lf 3375377) (lf 3375377))) (node (node (lf 8117414157133615939732) (lf 819740897712504848) (lf 118761349333040) (lf 8117414157133615939732)) (node (lf 139101174472877) (lf 1134999473396383784) (lf 139101174472877) (lf 139101174472877)) (node (lf 827429) (lf 120952655151140) (lf 827429) (lf 827429)) (node (lf 3260741) (lf 8117396131735627300876) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 107215269134371) (lf 972885281584218132) (lf 13221666949)) (node (lf 101716168335497) (lf 864776894657298456) (lf 118761216065606) (lf 101716168335497)) (node (lf 14027366541) (lf 981880384332185646) (lf 14027366541) (lf 14027366541)) (node (lf 1126035163082014898) (lf 108858899685446) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 11745222795) (lf 878307491728326696) (lf 114361826246692) (lf 11745222795)) (node (lf 102816619585683) (lf 119853210615832) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510599237781) (lf 1080977168320561230) (lf 121510599237781) (lf 121510599237781)) (node (lf 974943) (lf 909801896485879816) (lf 974943) (lf 974943))) (node (node (lf 10330428896601853558792) (lf 105561169854499) (lf 936849888971784234) (lf 10330428896601853558792)) (node (lf 66524816023593) (lf 85769960816668) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832853205) (lf 122605478903828) (lf 14832853205) (lf 14832853205)) (node (lf 3522845) (lf 990866692060708872) (lf 3522845) (lf 3522845))) (node (node (lf 1319055) (lf 1080956277062172688) (lf 936856486578520114) (lf 1319055)) (node (lf 1581121) (lf 1080963977670688822) (lf 1581121) (lf 1581121)) (node (lf 16175112361) (lf 1004411579963850794) (lf 16175112361) (lf 16175112361)) (node (lf 3457359) (lf 990910674673303564) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13745036271623) (lf 113262784528400) (lf 118757188796436) (lf 13745036271623)) (node (lf 102816082649227) (lf 1134999473395925016) (lf 14497218668) (lf 102816082649227)) (node (lf 131405666967751) (lf 981884782378696758) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986667575) (lf 120960238477404) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 117660831809622) (lf 945866977925742628) (lf 5570207763)) (node (lf 417829) (lf 9297915703657241051164) (lf 417829) (lf 417829)) (node (lf 119311441649815) (lf 117655798022230) (lf 119311441649815) (lf 119311441649815)) (node (lf 1958079) (lf 936842190108573704) (lf 1958079) (lf 1958079))) (node (node (lf 12550627467) (lf 1135023667417153620) (lf 118759201587248) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 6862972514117985091624) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827031) (lf 945860935041040404) (lf 1827031) (lf 1827031)) (node (lf 3424553) (lf 801717702841630732) (lf 3424553) (lf 3424553))) (node (node (lf 4362346525) (lf 837765192095219728) (lf 7453367412465659838520) (lf 4362346525)) (node (lf 614467) (lf 1080977171810222158) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 12818677808) (lf 15772246187) (lf 15772246187)) (node (lf 3293533) (lf 747678905225494548) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 6936777493816350752788) (lf 1335429)) (node (lf 30239724216359) (lf 981890277923356688) (lf 936856487249608764) (lf 30239724216359)) (node (lf 963883583311200390) (lf 138550008840312) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943823) (lf 1004418178241675324) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 105564055535640) (lf 107756703318052) (lf 5033517067)) (node (lf 91277957943849737030778894) (lf 95665565057048) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605092925651) (lf 9298239979323086733370) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846250203) (lf 6936606350433440595976) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190509573) (lf 1135002774548742190) (lf 990883183661023270) (lf 46731190509573)) (node (lf 135802102669491) (lf 8855256896282189807644) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825607806998102042) (lf 909801897895477256) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3252619) (lf 936849886690082824) (lf 3252619) (lf 3252619))) (node (node (lf 121508719730843) (lf 100059182202896) (lf 990899676335603760) (lf 121508719730843)) (node (lf 68723570860061) (lf 864783495485456424) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 107764957872164) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 114358604922892) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 828743702544842772) (lf 4630585349)) (node (lf 26940786663461) (lf 119854821228560) (lf 8117477227315245695044) (lf 26940786663461)) (node (lf 15772278987) (lf 864786794020339758) (lf 15772278987) (lf 15772278987)) (node (lf 140753663541456) (lf 990899682979577924) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1206980094371930116) (lf 878307490923020316) (lf 846777889042399268) (lf 1206980094371930116)) (node (lf 35737416572945) (lf 105559559241752) (lf 35737416572945) (lf 35737416572945)) (node (lf 46734814781461) (lf 9298140903429819285568) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153060609606779068) (lf 7748299118475156291592) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3691175943) (lf 102262634922019) (lf 801734195516145706) (lf 3691175943)) (node (lf 35737953558553) (lf 9298086840443081441308) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555816989) (lf 882810539720867852) (lf 53332555816989) (lf 53332555816989)) (node (lf 3522833) (lf 882780301003620360) (lf 3522833) (lf 3522833))) (node (node (lf 270363) (lf 981870486713761808) (lf 14496399408) (lf 270363)) (node (lf 1135012671898730668) (lf 819750801236213806) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7986798631) (lf 860285396503117862) (lf 7986798631) (lf 7986798631)) (node (lf 3293511) (lf 8117414146134136815628) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4765048839) (lf 13086425104) (lf 972886381095862292) (lf 4765048839)) (node (lf 101166412513416) (lf 1080949679992307736) (lf 990910678565617734) (lf 101166412513416)) (node (lf 114362766885004) (lf 1080959576134516782) (lf 114362766885004) (lf 114362766885004)) (node (lf 8389599317) (lf 1004418179181199434) (lf 8389599317) (lf 8389599317))) (node (node (lf 13892968591) (lf 1135014319756378152) (lf 891820483057057828) (lf 13892968591)) (node (lf 837769598262853778) (lf 8053850136) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8117540287063797563540) (lf 8855401042256591503444) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2105591) (lf 990866690986508296) (lf 2105591) (lf 2105591))) (node (node (lf 1946378259) (lf 1135014321366990912) (lf 8117450191423830261802) (lf 1946378259)) (node (lf 105565532897448) (lf 1134992876326813724) (lf 105565532897448) (lf 105565532897448)) (node (lf 14832853149) (lf 105013292957716) (lf 14832853149) (lf 14832853149)) (node (lf 3490079) (lf 6789068428839538032652) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 100067101294608) (lf 936857586090164274) (lf 1269903)) (node (lf 96718788228421268288176160) (lf 102266124894266) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16108011688) (lf 990885382885965866) (lf 16108011688) (lf 16108011688)) (node (lf 3277139) (lf 81367081975828) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1677860873) (lf 119859854393360) (lf 846767993437601828) (lf 1677860873)) (node (lf 8633859947400709554314) (lf 105564659515416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 113813078204559) (lf 1080963974181027894) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781975) (lf 990907379560972370) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 131954482970736) (lf 115462680231972) (lf 12013707411)) (node (lf 466981) (lf 864785696924631068) (lf 466981) (lf 466981)) (node (lf 9076798002144061571222) (lf 1080983764853325914) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8658067569) (lf 828737101985349640) (lf 8658067569) (lf 8658067569))) (node (node (lf 1286173) (lf 119857707155546) (lf 891813885987192880) (lf 1286173)) (node (lf 103916399583387) (lf 783718700582027304) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450695200) (lf 990873288258060308) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3309867) (lf 891789696731217932) (lf 3309867) (lf 3309867))) (node (node (lf 6509830169) (lf 95663954444304) (lf 8117450199120411656248) (lf 6509830169)) (node (lf 1663171) (lf 1080980470345105492) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 882803389875388466) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440993) (lf 936839991890591764) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3506545) (lf 936846588960456724) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1135012667535654928) (lf 882808888305942588) (lf 88859811120682653817520134)) (node (lf 4765294601) (lf 8855256906177794457646) (lf 4765294601) (lf 4765294601)) (node (lf 16040714415) (lf 103361341546556) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 117660831105048) (lf 115454224236580) (lf 13624254603)) (node (lf 131403384938639) (lf 954863182198259736) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361377491) (lf 8043735284817523802176) (lf 133605361377491) (lf 133605361377491)) (node (lf 2072701) (lf 972854494452875272) (lf 2072701) (lf 2072701))) (node (node (lf 117108525670533) (lf 927848737836482614) (lf 7231952430489609371686) (lf 117108525670533)) (node (lf 135801968418983) (lf 8855274910680699322396) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139035) (lf 990866691188293640) (lf 138003542139035) (lf 138003542139035)) (node (lf 3326211) (lf 828737105475076104) (lf 3326211) (lf 3326211))) (node (node (lf 103914654638221) (lf 119852807421968) (lf 108858899480624) (lf 103914654638221)) (node (lf 8389107741) (lf 8855392010868080934952) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 122608834625572) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 6789203536828359393292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 936852086518677524) (lf 2483200005)) (node (lf 26940786663433) (lf 138546787385360) (lf 114362363510852) (lf 26940786663433)) (node (lf 8634058124478159274122) (lf 927837188803641390) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896979) (lf 107759388057668) (lf 7986896979) (lf 7986896979))) (node (node (lf 11610988677) (lf 1080971123422527516) (lf 114361557778468) (lf 11610988677)) (node (lf 11215908654132681310224) (lf 113257751363608) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5704818709) (lf 1080969471739166784) (lf 5704818709) (lf 5704818709)) (node (lf 1056891) (lf 747672307484622856) (lf 1056891) (lf 1056891))) (node (node (lf 12282159239) (lf 927848738507571264) (lf 909820588183650346) (lf 12282159239)) (node (lf 66524279136281) (lf 954848890963263516) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057749) (lf 114358605307916) (lf 68725987057749) (lf 68725987057749)) (node (lf 3424537) (lf 8117477194329896861704) (lf 3424537) (lf 3424537))) (node (node (lf 221199) (lf 1134992876326060048) (lf 7305739413381651562546) (lf 221199)) (node (lf 532543) (lf 981880387821846574) (lf 532543) (lf 532543)) (node (lf 1892551) (lf 122610043371558) (lf 1892551) (lf 1892551)) (node (lf 3539273) (lf 882782500026875916) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13355786375) (lf 13087637520) (lf 945870280889876500) (lf 13355786375)) (node (lf 10994736874783047434250) (lf 783718697226534936) (lf 114362766164042) (lf 10994736874783047434250)) (node (lf 1695823) (lf 837769594302578742) (lf 1695823) (lf 1695823)) (node (lf 1024085) (lf 990902975072010314) (lf 1024085) (lf 1024085))) (node (node (lf 26939175837705) (lf 102266125443130) (lf 118760409694244) (lf 26939175837705)) (node (lf 8929061901273685835922) (lf 138546787581976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 990910679573102740) (lf 1080980466318442580) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056439) (lf 6936723444023752441864) (lf 2056439) (lf 2056439))) (node (node (lf 3959644171) (lf 113262784675918) (lf 945870282366271530) (lf 3959644171)) (node (lf 12886417576) (lf 927836092513239080) (lf 12886417576) (lf 12886417576)) (node (lf 139103053717661) (lf 1004406080929234964) (lf 139103053717661) (lf 139103053717661)) (node (lf 3227941) (lf 7453151215494289850380) (lf 3227941) (lf 3227941))) (node (node (lf 1564823) (lf 116559775957008) (lf 118761215901746) (lf 1564823)) (node (lf 869299194305118368) (lf 927847087897952320) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8255283307) (lf 103358321360944) (lf 8255283307) (lf 8255283307)) (node (lf 3424599) (lf 882786895388770324) (lf 3424599) (lf 3424599)))) (node (node (node (lf 92368171745412) (lf 13087211536) (lf 945847186716147748) (lf 92368171745412)) (node (lf 103365704237196) (lf 119858310889496) (lf 103365704237196) (lf 103365704237196)) (node (lf 8781650092566125297806) (lf 8855301948771138011194) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147449) (lf 120960775348316) (lf 8121147449) (lf 8121147449))) (node (node (lf 12013756563) (lf 13087637624) (lf 118761349333028) (lf 12013756563)) (node (lf 499733) (lf 981879287236476956) (lf 499733) (lf 499733)) (node (lf 14564376788) (lf 9298239996915272777818) (lf 14564376788) (lf 14564376788)) (node (lf 8658034785) (lf 118756382998536) (lf 8658034785) (lf 8658034785))) (node (node (lf 51131384569877) (lf 8053850147) (lf 118759604289584) (lf 51131384569877)) (node (lf 138001260044443) (lf 7084369471799921393704) (lf 138001260044443) (lf 138001260044443)) (node (lf 876647) (lf 122605479493652) (lf 876647) (lf 876647)) (node (lf 3506479) (lf 118756651335692) (lf 3506479) (lf 3506479))) (node (node (lf 12953329821) (lf 864791188308672528) (lf 8117459206319666413624) (lf 12953329821)) (node (lf 11953940565910645915652) (lf 1080981569856733270) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639378441399517284) (lf 114361155444786) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3539297) (lf 801722100888240148) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p37636 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc2a0938d273307c43a7c7ff030e1ea43a7539782c21a242458512a72b1a441c145798aca15e2202c04908094e4e2e085d4a723184430785a2a71f1fdc415c82d10554e362b281f10a8215d29c4d389271a05fc0c08e8aa71b3aec0bd8ea0a71717042e953899d5e3a5c0be8f28a70f01749b253858dae1b7c35944a78c9a129a9c1c7090d69129e08184a691ab2354455807510fd2036384880d26e6168a9c0c3f70bde168a9bfcad7175a01d451e537d8b2a0084118438587920e123bcc79f0ef14dee07c84a8a6f30064010807ea6ef007403f537580ba08c29b9c5c90b8a1bc29b8c26307054dbe15a8c36a6db0fe407c84a6a6d71a441c2480d8e1220329b4c70b07c54d9e1fc84a68e471fc43915365808e02129b1c3f50b7e10629b0c20b0b8208b29afc0c705290e1e1e48386a6bb0f243488386a6b7059c0d853598bde029413c42a7879a0a9a9abc3c703fe0f7a9aac2a326a7187430c85a2a6a3081c0488260a56f0fbc2f292b726994d3e01e934aa69b081c04b8260a69716a41ff52e98b52178c1f58207012200f413092e907fd1ec63f887b08e731e7c39c53499e9212d479a53478b22164c34e53458b12162c34e529b8b964a6a9a1c119030d4d0638586b8a67f1c0c305933d8ff2207440d862e8527182c1e282b5018e0a4a99dc3b10e160f9299cc6fb07a94cde2b287030aed4aee2d392baa66b025c12f4789906a1e22999c2af057227c2998c5af0b4e438a83cc245047e41e2997d09704764442996c5a70b5a48fa995c10309550c3e1e1830ea60b0efc982532987ea018c06b841ca64f00b495082d306494c962b792a3005a058c0f3477b90861dea991c5650aee0614990c7f50d1b20f43a3468b8d1a1a2c2d15113a13a444c11d8efca63f179c310422f841608ba94dc20b25350f9e1e383e6a63b06fc072531b82ba145298cc60b055e18ba23fc57101ae11fa98bc693093614aa985c7a50ff71ff43fd5307875e1ad2982c1fd07b14bc6344816106d548361e48699101b183c37847718ada0f2434d86f0836b193408182da836706cc0e581b48e43161498585fe8e3b20dc39047178c2a18da389c58b0b1e1694861921304061c7498b82fd23d64c1c177931923861eac3d682dd0e261c5c1b083710ee220348a885e304ba17ec157917e8e3b1d8c38e87b1241a4bc48f5520d8ec61c743d8875f0e2e20342d991f507d6430c02192130b4a1a9c1ff85ff241a178490252f18b6647d490992f11f5a0fac86180430b4a4b941ff9033095a012c0d1930502514c662d991f524264bc47d683eb2186010c2d2830105fa0bbc81991eb238603dc02581a3025212b41ff53178b6647d486180430b4a084a98ac04b03460482989c6910de14c4638486b2a61f4bdc3af52eb8fba210c39d520d897e12ec25a90332422483407c92eaa61b1a942ff52eb8b1a162c25684b525d54c2e405883510014c262f085faa60f0c04177903301ee470a982c3eb25ca0ffc81984b501f24832981c5e30bf54c0635385fca5ff030c0c7819903cd4bf61bb81e6a5f717fc97cc7ad25ef209440652f5833e030a974d2e90ee14bce40585faa5e3430c01d82030b4a163c2c583eb25de0c048e1903305fa03dc16e91eb06c20dc48a880910bc609843b887130f56202c1ff865f0bfd4bbe17790c2a5db19ec0a18324a5d7483428c84a88f831f04974c8350f554b9e00d801301014b962d68041097e0ffa971c64b0d360b72970c67b028613da96fc1f1039215d43a888430fe54b763e088350e494b6e0be80b6a5b304cc334815125af1a043a087fd10614b5624292d38c2618da968c1cf039a0a9c3738326a59f185415352cd878604c433583110d021e2c421882882571a3c2954125825600540924089813a030a043c0890022021a300c5c104a20c6403282308bfb18042bd85fca5974b1c09052c98bc217fa963c0f501e6079a23fc61f08fd4b161e682a48d7b15c430f84828d771aec36a86bca58715c423f47b78fe21eda957d2af0ee14b0641a87c08f6b1c4c3da52bf906a1dc295ec0070006178c12f52bb8d4e17fa8a9c0c3004604823ebc5e30bc2454a38cc7190fad4ae63e188250fa94ade21792b58f8e1dda959c5ff25631f04957c83510154ab62ff85fb0dee18ba150c3cd05411f1e38e87c68ed31da441b8772a55713449544767906a1d9a954c3f308091dd64128774a54f03e42628128a54b1fe4399c81d0e654a8e09e814100594a8609f813b00590f961e383e4a53f1a3c0b4852aa53b031c15880e6a53701a41185299874607fc1f243d7877e0f5a94bc0f705b54a5694a8345065a0d045c15295a52a31941978b96a52b0ccc1a48b7e953b4a5494b834b06662a7294bd29518ca0cc455d5295868a0cb41a18aa2a5273ebc06f8f1ca52307340ea81b0a377073c0eb81b08427080c1094913a516244c8dd528b85e64a2a943c2f3250d4a3e36e86d502ce0e12489c2e705ee42a2431c863129a21b415a890a90c7218c48982b110f54a3684a82ef22d146ee8dd928b85d60bf4853528985660af44f7528785fa424a8ddd0b705de46ea942c343068a22aa431c2b3057a218a941c06100ca079a940c2b3057a27ea93fc6db0daa05cc295527d809604a293dd27924f600c401a8f50a4f749e4752803b1d1549e60198039007e3a3293bc1fd07a9) (ReplayFast.packedGroup 6 0xc9aa0cc7a5282f1fec2bc5415819a119aa09c2c70645504634d852ea81f055c0c3540d857a4f629ebc4270c124f5aa05c01505b5502634a816b05aa0e22a03c263258950160da852aa80705cc29647538d1a1d4aa00c1610d120db29ffc27b05054ef612c82829bd337a403a93bd1df94ff602e822ea7f7039c39987f90af14c7698e8188a7f3170411753f782d214b29fac07901cd4fce304862ea7e310d429653efa61e17fa9f6c439014d4fae21a847ea7d3070c0a453e7903e18ba9f2c43527c705cc34d852c8c630db412c92c48c5718c4361862a87af1c141eb53e18e6a1e929efc70707ad4f769908188a7b71fec3bf53d98e0e0f5c98593b6a7af032423253cda79a18ba9eac7a710414f4e346873ca79b4f342bc53d18e821e929e7c40908454f363fd881ea64f4c9c07353cb8c2a4b129e4c61f25894f1e2d985bf0ba94f160548282a787039c993862ea7831ccc3a553bf8e321eba9ded33900fe047c02281aca7771ab440a87f4a72f4a9407347798ef21d5a9b8c8030fe54d7e2678124a6ab1c7c3f9534b83fe0f9a99cc05900b6079a99ac169259e047c08e84c505ba14ac29486df087a4a8419253338e361d52997c1c9100d4c9e39b8820a6471a143f8531b82060b72986c5ad212d4bfe25a9004a5eb1854151479d8f3a1ffa96fc79506d54b6e081864d05b94b46008801d02514b3630a827d05454ade2d386ac901b082c406429f879a0a7a94ec04b25fd49de1e59326a0f3159496f422b841608aa426c3cd26a9212e0f89322909341e499745758dfe15d2423c03925b521162d3930c90870cfc96648418ace4e5a41ec097256d20ee1e2935e906f0f349b8483585764cca416c3bf267120961f5934a903b179499a47fd8e1a18da3f8c56726351f9e0e892d08f53011497a43d9877e0f6212ec20704b90986103826084bf081c12f443387de10ca217c1f925390c461e18310843f081410f421b840a086a10ec205043908661028218852b0f1414a436987de10ba186c3c306190c2e1e1830a859b0f041b44297878a0a5a104c209059912461df927687ab0efc1ea43ff87d60ffa1f8c3f10921103e1f6840e891b0fc4246448f87e2123a28ac5670a2911962b584648a23159c28847518f521d423d3c7a90f4d1e763d4879c8f271ea43c947438f521d0a39bc7a90e6d07263fe81c88e9b1ff43a647d18ffa1f423cfc7fd0fcd1cd63fe87348e831ff43a0400f8f3e003a3c3c79f0f0d1d963cf87648e5b1e7c396471b8fe21c6a3f7c7f10fdd1cae3f8872a8fb31fc43ec481b903a206a3e7c81d0f9d1ef640e87bc8efb20743be47df905a1f7a3ddc82d0f75205641e883a8fcb20f43f24797907a1e5a401c84310051c7e421871e8fc7210c3f147dd90861f723e5c8430f951e5642187948f17210c3c54671902a19c2411c81510451fb640a87ec8fd720943f547c3904a1f0a3c2c8250f091ca641287288f0720dc3c14759906a1d62388c8350e211f4e41a87d28da721243694827909a1b4a404c8450da5201e42586d2900b211c369480390821b4a338c8270ce1161640285849003200c2c24759900216123abc8090b091d56403858483931d5c0e447518eb207223a3c75503911c7e3a881c8801f1c7c007471b8e36003a38ac715001d1c46388800e8aef07c42b285770fea20f43a3815b030e1a1c3f988430f2a0bc41b553b9887e11a422e436f87820dba1b3c3c106cd0dae1e0836a86db0f041b645178ace145a289c5670a2513962b484e489cf15a427344638ad6118a233c56b08cd10b61f7842c88630fbc218442b87de10aa249c3f109254ede2b285748ae715942b953a583fa4e929cac3c9272910161f98404825715b40955369878e4da29bac20b26e94e061069380a6d70f249b5537b87f24dea9d4c5b321c54d360fd9336a60b1c1c982532b8bca4d3298bc64d26554b961f592e4a5c7083c97152f187824bc2967c56d262d4aae1e692cea53f16cc95545598ab24a7a151c3cd05450aa61e682a8890715c42414273841a09ca13bc20d04ed09d610682748a4f15b4293443f87ee10fa94bc20f252d11f62b8847c88f715c423d44818ae21202191c3cb06450c9e1e5832686530f2c19444a387f2128a1c4c3c907110e0e1e4838287030f241c04231841608c2116c20b045908ce105823284f3083413c42d7841e0b5a16dc20f05b512ae1fc84aa894b0fe4252441b87ea106a27dc56f09f513e62b784f889ef15bc27b432187960c82192c3cb06494a661e4929885bf083c16f42d9841e0b6216ec20f05b909ee106827a883b0fd420e441987ea106220ac3f50829105e1fa841689530fe425444f38ade13ca27ac56f09e90f861e383e087c70f1c1f143df878e0f7a297c56d0a5d14ae2b6852a8a5315b4294452d8ada14b29bec3f527514d6610693588b4316849be533b83fe4cea970c56f25c106d610781b4a5db0f2c9764601841618029dac14d0e7f1fdc152c82d0e7d08ae11582310b8a0a929d9c6a521454ec607c8128a75f079437847538ea607223b7c82d0edd1e3e416878ea75b059c0d553ab83fe0f9214fc6f1053e079a9d4c0690b9610729d3c0d3019e00b29d2c5650e0e15d29d1d011231605ec7ce5067a0ce12e425a904ea0cf419c25f9240894f0fe425353a183de0e3c9cfc15b030d4e7625c9242a737)) (q (ReplayFast.packedGroup 6 0x17cc336866f0eae3004a4b818d293304345425497878602ac056800f026e1c7c0aa815d181252562a784950a55056615d81f128861fd434687f7054a1be42a18577171a0564a49c32b06aa2aac62f9491821a04c40c6948181be05220acc6f90a8615dc15d8b8d03e2510c3fa868d255a05641f35463a792121a956c1bf01b606220acc6f90a8615dc15a8c2b0dae1b6493f8c5f03e2510c3fa868d0fee1eec9568158a793153c36c86d501ae10d415384830a4e089411193c8a55b1a1464782b518564ab406f948103194ab624380d7086a518a0acc54303e2510c3fa88150ca61fe4399868d0fee1e3c3dd87f30df215dc9dd92b70c4a17cc32f8158a4ff0884153826183ba0c9a0acc937127207c408585650786200c33687570eb21eac13080df031a062408ac11505f20bc40de8159001e014c1854261927207c4071934f0849092e1258b3116a626f495685310a7e14d459f8b4924fe0984582527f937a0f941ef927f06aa2bb452c943380ea021c77c527f8daa2c64a478b2102e650cc93f548f86c20b248b4948d85b20b5c07f92cea9170d1c52c53f58b9601a420d426183f61be41d08b2104c215e29e4c4950835197616382c916320884191460782be097a130c6870df21fcc3ca826115da50fc58893c903f61fe439993f484c31be413083e70c0b0d5452c8b19059704c4a4342618ff2206c39987f30f2a1a1c0fd88c311821be436c947f16220314072876f0e4a181413082ca8c0b1fe440d862d0c0a181c329865d0eb10b2e39292bf0ff2206c3f987950d0e17d42f9824d04be0b2c16652ad960a07ec37c93b70ca64ab4576943f16225104a44cb2129070e84a1c544183f61be49db87f910361fd440a87f30f2a230c460868727764adc2f9824d0ede4f2606480c50c3e2cd23b7c7f90e661fcc3ca876ea55b07ec37c93b70ca61fcc3ca93c907424ab459083e70d0e0d5458c865f05922cfc978836b169205542a792cf05b245c29e4d18b263b114414352ad8db207ec37c93b70ff2206c39987f5102a1fcc3ca88c311820e84a3f8b2116221a1c9dd92b70be60934062876f81ce0394018862b816a09860af809106d90936392872b0eb2204430392ac84971be40f88543288615dc3fb87f50ff21dbc346873310360984315824d13d2304c5b4943f27e62f145f8861f049509361268a1d141e0e841f2424da63a09341f2531d8ff2206c65f8c81172e50fc9f98c371936098c98cc0d7279109363fc881b0fee1dbc1f383a1065632545c6943f18564fcc64280d70c3e0a9c03c8215049918ae0f8854328861fd434686f90ff21ccc3fb876f0db24c644f48c1316d250fc3158bc4a6331a7c38786f903e2150ca2187f9103615dc98e8a41141e27441d09441263227eaa07c72d0f654c760f8854328861fd434687f90e664c74054828703e2510c3fc87330fea1a342a1869f0e1e1b643fb876f0df215dc1d08c95171a50fc615862b890e092e06b82a700f20854073824d049606fc17a818684c307c42a194430fea1a3408586f90aee18ac1308be913d20f9ca03c32b06aa2a143bbd42d17a109860f8944304c20f9450e8cbf19024cfca038c3684c3098450e83a1141d098637c81f10a86510c3fa868d0ff21ccc40d87f30ef64c7405580ad290632fc6408953129e501c61b80c70c160a4c073883b0c5a178c13080530e371c6c3bb410b8216503aa03ccbf280e521630f8486a80f07c4a2187f910361be4a0380d727e6326aa41c3e707420cac1aa8aab285a317a315c1f10a86510c3fa868d0c56520c8c58a85021a061c801815d024a153c60454838df2150c2bb862b17b61b7436d86d9290518ae2a1862b290a11448c5548383e2510c3fc881b0df2304ca3f8bc5290627a415392c504420ddc5e881e7025a2a14a43c33128555216143862b8d3e1c3c0f894430ff2206c39987f50d1a1be42a185770742283c64a947f185618aca41c0d7090d18ae98e80ad0db208d415382250c5552060868aaa8c5724dc49c8c950c5618bc2fa85f30c0e197c32987590ba21d6c3d585b304260ffc84b547f8c1618baa3ec69904d60e1aa3dc047267200b29f8c68f27e151760f8810f28ba4e329ecc1fd27b151e607b8126a80709dc13985ef280551ae134946aa8ef043c0c247e58fca1fd2a3ac74d0f4951ce06480e4a8e31c2438b5439a882098c1f281cb039e50e2a37c6e1280d51b63f98578a8d70b3c016535d84c64d72a1ac15b2869093e12782a6a8d313142835435872e50d2a33c13102a151960b481b0a8c7108c2038482a78701e49e1546182c604740d7545f8af2517639f8152a7af4f5c296545b8dae1b7c35c54598e5a204aa2bc6730de1515630684648c8f191c378545383fe514638683e4a89f07fc9ad543b82ce50eaa26c03d0169512e0608284a893017c04054478bda09eaa22c7bb0845510e2a186f9276d510613186d50db20e1c0eb9406a87f1fe440d9318a87b098c140533f856a4cfaa1dc2632873501ca1bc6e1070d50d6343836ca86706d41c246718ce21612a18c7bd0ff118c603b80e6818b03140df8630a85f05a49f8542d826250ae0fd8077285315e439f8150a84f1b5436c852d0a564d6424e93a72589509605e811f03594eee38193bb2699508e2138464a8430a84153861904f1507e1528730a83b50649ef541ba542) (q (ReplayFast.packedGroup 6 0xa9c241845b00d2172c201841b005a4a8c0b681e68613056c0f68c5f18e60b24184836a84b7056c34381ed0c4a096c629931904b20db4851879b0e9a0c040c3462d83da153c67c825b18a618b4243425b8c4a096a316c68702b64c6412c836d06131e6c3a683088c4b159c343898312fe1bdc0f68c5f18e60b24978879b0f2a1d3441c92ad0d5a189409b46079186181c29e8cf903da32440ad8687126e332c0648609127231cc3168c5f85760ad45d688f918a524e62b583c105920dac3cd81c902622b5a49bcc9127d6314c15a860b0c5b1a1c37b86a50c5a205c84e879505de0daa47ec52d03ae4b0a303c607118720ec41f91868c0f181c32e47578d0e1a1464746078dee07b44bf898319221a1c4618c530c0e332c2b580c90c1204dc63988f9175a19b615d93c2826f1a1c0ad83c10dee07b4164836b0f361e543cb874d039220e4404810b031204dc32986ad256e19b405580ad001e17cc3ab48f986aa0f9c36b86d924fd230e15a91ab0a9e096c67c483f8742303a41dc2b518a6520c60746718e9a1e6a32ec65f19c1096e0ad898312fe07b42b3825b0613061c0868ad684b7182c063868707821bdc3a2874d0ef61e543f1871f100620fc149883b06d6144c18485b70ca64adc12d84e30ce1181e9f58cf902b64c6423f8259084e19722bbc1151a05057ea0f80e282b30a943a3411582b2057c08a8b3116a626f42bb8b11056a461c1d08b048aef520c582411582be05640f8811514822874a2187f7054a50e48c383a113d104562a1815f02b21be42bb934d0ff2206c3038115186e230615a947e822b2fa42a1934d0fea1fe440d868d0fee0a940f886f904c623e498c8ca519360324304811518ca2304a02862e91834c6464d860904c22e5c15d862e8c0f150c9a687f503e21a343fc881b0fee0a9437c86071182461c1d0947f1789230615a88fd1789181ea418543269a1fcc3e5865f17f22304604869b0c0d23062a1934d0fea07c4346815d2932061a303c17327d6153c9eb8bf08aef150c0f8815f02b232fca2187f70fea0a943468c1329020e848c343078096030a0afc1590df2057c6408b310497150c2bb415f8df2092c5a989bd16421a1c0af85310a7e14d459f8b490c0e2c4406382b5060e230458c82c9291a45b2183c60b056a031c590815f0a6a2d2429f8b3f0a621a1c1e081fb0df215941f3917b0dae1b54461877b100620ec10a8937060e2c6249bc7f102aa4b3c295931b0645230e0fd86f928d9181e0fd8b2127d62cd4064860711822c6416488c3037a521c52c48c386d6505c3cd48c183f60d545768a590af20aec41ec075272d181e9f58b350c12032459081fb07ce1b5441e8b190592181ca36483d87ce1b6436b927f15da0aeca45917a8c0b0994962415f8d0e07ec46188c1269a057c9dd87f90bea17cc40d86532882093458880c70edd092e37c8543049615dc507451586da181428a424b8a861be41258577192920563ca87f106d60b2463b47f187821e5438f836b025a1dd616383248cbb0db43f886058f3e1e6a125c5430df24d342bb87f30ff21dec3f1881b04964fcc6428605234211fc41e82931855181621384352646323a125c543269a1fd434687f7054a1be42bb81f105762e34a4985430df215dc15a8c2b05762e341f386d70db249fc62f824b0cbe322a125c543269a1fd434681f10d92194c08586f90aee092c3428c8f0a9e482417b90fa849712b41e18543269a1fd440a87f30fc624dc49c86f90aca4eec95b88030be619b43378585191a1c641f8824b191e0574289424b8a9e12549344159849605645988b53137a0ad45888b05291226f45a982b505762bb437c815f0a7e14d459f8b490c0a2c44a3183e68c0f1e543e5836b08ca0554213852c82bf1a1c1e082bb15da07ec15a88c311821be42b293b70d924eec3f988030bea17cc3ca865302be0d5458c82c90cda0b3440087750c0e0daa0afc6631622230c46083e70cba1b641b582cd24fe057c12f8b190eea19b4400415984961be40f88543288615dc3fb82a502b2290450e8a0f287350e44f453e5a7ca121aa1cc1f107420f7ca1c832b13f60abc4e88355134a28140868131029905660f894430fea1a343fb82a50df2150c2bb824b02b232fc64a8c1329030e841ef94390656315c1568bb106aa2b6ca488c7682b3092c0f8854328861fd434692ad0fee0a9437c857705760ad4364815919022e5c5f48c3704c623e4652811518ca0984a02c32b157604340c3818d037a520247cc119278a0632130c22105460a843738260822b253c4a986f90a8615dc64081f128861fd440a86530d1a042c3fc87330fee1e3c3f9856506060f0ca0293bb256e200c47c85f30cda06340c480e3022a1d5aa02c6830d0a32d40b9854f280a0e2247cc0ad01560f0c4a789530a8607c437c856527764adc40185f30cda19bc3ab8cad001e04dc38f815502ba32d434d949482b3150c36482b5057607c4a2187f50d1a4ab43fb82a502b223f45b48bc511f20cac1aa8a8529222f4247cc3e711f2508e32f8bf891fb0ad415d83a107be50e41958b7b06aa2a5ca488c208d931b2431293ba91f31b5c36c927f17a21b540f894430fe61f2c47c8685181205cc2a793c90a5a508c5f848f9878623f447c854303e2510c3fa88150ca61a3408587f30df215949dd92b71006) (ReplayFast.packedGroup 6 0x61a338c2b5162104563a08790818b19c40c3406f822a031465f806f0cbe329241cc2dd25c61934295476f8c9614aa364c047010118ae150826f254101be2ae806f049a2fa22fad339010116de16793a68633119414ac7cf0ff1093606083a726b501be50e8cbb17d2320455d883906be0d6c1e58303046a0cac0fd85650d0e0f042ae86f7129e254c4a8895502ee0304364824d0a6a32d40b49425035a041c08e8319186e031c30585790fee1fcc3b782a50ef6200c3928153052a1d9c03785b7043d09360fd868727764d347ce85f50be61fdc3f987f9054a1e5440d8653049a18ac3b7803100724fa2364c3cb065615744a88955056a30dc11086c90a6a32d40b49425035a047418c46c9856a30dc0fd85650d0e0f042ae86f712a225549a686c90fee1fcc40182a50f2a198c41d82cd06d609640aa82a1284a06b408e93a690770b1c1788329025a053241ccbe910720304640855d129e254c0bb883b0a6a32d40b492cf035a047416e883f18ca2a741649166907f05a42ae92cf023a0b744a88955266a45fc8b782e3214120ee0fd868727764d348c085f50be61fcc3fc87951036194c12682e70ede06fc1b5483981822aec640855d0dee20e46328a9d285920e615a8c37079a0aec5cb895112aa0884130825904ca095c41c8535196a15b40b481ad023a51ea41cc5650d0e0f0437b934d0d921fcc40187950cc6504c16648278cbe28aa40bc2c925e118b609c862c818b0314a1183ad0ef9205607b82d68f3f050c27c4777856a2f12337c2bb16d118b62b483c10cde0b24127c30f0f26209a0b1c0c9018e30fa082cf03083e467a062c55d018a28f4520810507464d6c06089e8820b157408289e9075a03048c581b10a6a05a451b410593d2283c082887f10fa15741d680c107ca46ec0d881b30db205a40b18165023e28dc0168535026e27ec15789d106aa281416b82c9239904de153822304520d72082c3df075a27a2062c55d026e031412781050c5a0e8c9ad80c1181d1ab69d382a68c5b093c6078985130215741d680c107ca46ec94881b103661b5c36c816302ca047c016862d0d5a0d549bf8ef9270e0ca415382dd0b3209ec13f46ad99221e7c639462d85760ad45d686ad18a5041629a81048c330fe41fb8528820b15741e381050746059c94c935b251e06bca1286d5018202e4107811d070e23fc6049403259e0c6494b41058dee0f1c3bb8c09020a501c5b4855d02d2509447d88ff03f62a141ae8de90c320c645e2943f0af10c669d383188c3305a42ae811d093a06b42228528863315b40f392a1063218b437082a6820b15740b4942511f623fc1e382bb056a2da45e28355291a186408e849d0a5214ac08293590dc2077496246198ada4e9c0f388150dc21864316802d04f201941504815a58a0a9c9ac82230a5212540a247778aba0eb406083e5237606cc0d886d9023a047c0b4816515a225e44bb802d0eee20541aa9433175120566478c6f0f3f0b5c16491688eef0aec15a8ba9189e1ab611182a6849f03141ef83ad049e303a12dc0d7054d093e1f383df07460eb437b85350daa157447f88fb181205a4356942f284a509c3e58bf1178a205c30482b50c5d03162ae80c5049e462c41d8c5f181e324463980c1059206cc8e6811d05ad093e1d68c0e818b1bdc2ae80c50656093c12d918b0efa0aec5b483550eed096e19583ad285a2f441aa8b690576096a3bec0c1050d093e54283ad01820f948c58fb723761b6415d82b501be29b454b824f1e5103169a687f30f961e540fd85650aba0f7c1f383ad07461b5c36c8bdb0d0e1ab4604816125e20b9c164918117a20ad43f880c517891ab647d88ff0daa15740b4942f0a5a5094a138bf1084e2f140649454826f2b6c681813707ca0eb4609465d82a2070c073413783f61be42b2855d0dae1b5409b8cfd0a6a1a149db87f70fe60a9432e8c9507464d6c0608c128cbb1e540b092f105ce0b241788c77029a054c0e18075102a0d545d845778cde0c3a09bc16903f61574a17852d0a56333c2138489092a032467981330af21fdc3f987df0f9613943668464822b04545a78115147a04542bb8137197518b621e81710a59189602380810c0f00740904137826e1972184d3d30305096e0438f0100f201dc53641378c0e04dc298853d19f24f9409b853d19f214c430386f719221a1c24381ed1922056c12d8985130210d41848c53018e182c9e18bad0c5a18941ef8355291e31ca316c1ed07ce0cac1aa8ad718e6043403b813101ce507c0a4462599220f0436b86d507ba14b429381d502da126c24a82dd19de0c942b48c7309c704e4337932e861310d41e3931901ae187c153848300d2172c20d84950a4e14a436a869702e20f94312827884b726144c082bb056a317c5d68c53181e31cc12d8ccb019224e212dc3c7279218941f241378c0e04dc41d825b107e462a12dc83b06c2260c25686f703da1144226854f19f2159c0ae8685181e520c1d08c53230a377c7c9918d018e182c974934f05261eac3bf877d0fa61e7c3a681c90da6144c08584e30ca60fc209bcc910c5a121c6488687181e260c4bf898513020f1c37b81ed04b633e421a8309231637ac3128c53018e182c9e18137175a31cc1aa83e70dae1b54296852703aa05b424d82dd0649189621a85712632035c30f826504fa)))) (q (q (ReplayFast.packedGroup 6 0x132c98b4b418ada2d0466e853719c553ae2b6857129d302942f7843ea9cf006c06154e586e20edaa71c56f0ada34eaa70c0432865537e194835aa9bb013c2688126a9b72b6432c8ad694a7294ca6d8acf0a862b4aa6dc5370a7a2b62a6cd33d276d535e381933d26995356412940f29651ca63948714a33f1a248cf8816a9a706e42bc408580ba0212a68c28b0439533e07c84aaa62f15bc2b680f9094934ee1fc93169a5734ec9be8d2aa99b1e8ca65c82b0d0153265a08b398a6a2ce2a63c69b02e60e1aa16c5e114b716a4a164a5394a6296c52a53138e124c4aa62c0570439530e2e094aea9830c0c10c424f8cd6093aa5fc79706d53aae75582ef05e23a92755ceab06023b122c1c583092552f61b89358a9770c0476c54b98d1e149aa5bc0df296552d622f8368a967024c05854b182d214ba1b4c0930bc20da29a8c5e326a152be1898230a95b1a4435a54ab86260b6a6efc67b1bbd4ace04985e125660da274cc03b006a3a62a54c21d05861e143b554a7a77e0ffa6aec2370425356602185b107fd190e1708d6f0c8637d41768d608c870b846b786431aba12fc6ac4d5d85da50141718d5c9be309f49f946438b62010c6f88d5907fe1ecc3b294a681e303c432154a78b62010c1e583c704260b8c11a83591ab937c617685b100860f2c1e383ff0f661d9410982f5046a0d646f846438c86124aa4dcd6f05d237d26c8c5e30bfd0b866b782e1280a36426a5c4bf1a950b96285849285c3362c69382e51a96344418283c907960f341e382e11b26068c1da827d1b0e36241458c19068a3082a31c5bf28c50b961728d8a9adf35bca4d8d271b2e0f241e583cd078e0b5c40a82d90046352c2cc827b1b0e529ca5583b9035252a46d686a51b6552ae6cb8d4b0d3e52a66d985e32947528c40885fea94f352c17f8d92a94b1d9c10e549b9ade16b46cb4d6f8b5e526ca5083011add50b61ff92f90bf535bea168d6f096a355c0218d11046e50caa51c7b125c950cea198212a9430f241e58814a93f0ce41a88a88a93b0f241e6948ea86750cc3b1549b87920f2c40a83011ac1524e2f18844a913024c2858430a8e74c3c2fd4e379c6e1d6a94fc05d0d9138de96083689aa30ad415e8a8c9a2335441e583cd26c209446888e371b22526c6a54e379a2235441e583cd26c20944a498e371aba0bb46f84e3785ea527a715c6370ba134461e58d51079a4d84128825328e638ac17b8d109c5751cc2d783cb1aa20f349b08235006a084ca398035253e16bc6a883cb079a1704119801d00221d8c3d88e2b29420ffa715c75f25ee1d8c39580350b5e378c7158e371a6e037ca4480b09c6f11142288e3d1c4e38dc35292c8a53f51cc1e58d51079a4d8412885c10466004494f82f71c1d51ce6a883cb079a1704119801126c2094ca398d9b293a365c94f8da6a94312b4093549f85c6524c6ac549d883e342aa4dc2e52926362aa44c0910126372ca448e26a9330cfc1a88bc88e8f1e3c3a3549796b20ac45ae5495857a0ad4617549387920f2c1e6949185b20b5c2c9801d0465523e04e827aa91b0244058548b8b2208caa44c3c9079a521e2f780a504f5520631d83f0a8ff15ac06681c8a8e70f2c1e694678b9601a4119542f812650baa31c4e928ab017c20d5441812e1794218543f812602d2a1cc4e909fd50ce3d883fea85f1d8c39580b4a85b0f241e594298206193416f5427809e4a7aa11c5ab0bf5507e65f833f18c54fce1e483cd27e536065f4833717a135466a88d80a827516405a5407812202d26ddc023024d36de394875e9aa335446db82e31b7650161e583c706b5500e2d992a8a7f7011c9ee53f3813a09ca9f6c4e926d94fa627493e58b7e106a9f0c64327bf03c41f853dd81f2049a6a8c3c9079620541808d50a7af1a7c0bb83b8a7a7013c95453c38b6610129ddc39b105912862c9841909414dfe106820b0545128625084fa8c8f192c323430d8cd60b24199830ca6bb40bc18090be8c0b00b49d38604844b4b141538267044a168a3f0c0cd28a90c660fd80c9063215e23eec0c90fc21f743e787f308ce1b0c8dd535b82e61a6c295535583ee01dca2f5335a7c20f62991c15b0d0e0daa98dc67906514ade37c8535276d4ab638391baa5230eb41f2528f83f651ca8ddc1fb0af146ae2a18188a3431e3c3cc519f8f2e20225d1c543174503f607e802c86230c443c987fe8e97206c3a551858a7a14ec6714fb783e2057429b93dd276d33ce19f8cf286230cfc098866b06213e760bf81811ec937a66f48c0b0a6e2c1a6f4c5350a862bfa6efc14309f5296e29a8a5a99fb07dc0a84cf38262333a07ec10101fa079a670c0490109333e37f8ca583ee50a2647c53d086132360fa839b0df60d0c1ea4c8b82ce0e1a642c70d25a931be0b4843b0a5902f62ae80bd08061172632c07728cd317e30f80d7090105960b280d127d915de09c857695a3066c9634983902a244a4c0c1fd27bd25fe1d9877c8bb3059c9b545d78bae161c2ec4977a54a03924a9c16726b9253e0698229054d24e60fd93fa8e93011406141498aca04cc9aa857881b7056c1e081ed0e92060c06d80df0e8e0a940a447498e921d14152871f01ba05223b7c76f02da0b5a49bc053043d096e30f825a918701dc0a8476f836a1dbc16c483f8bda09e241dc187037a05223c8c10d03d6) (q (ReplayFast.packedGroup 6 0x56eaae2c34b1505570e37086d90cb619645fb957d182957060d1812480df300c30f806eab7f277c15e8be0ab7b4e949858490ab771c1ca0c8490ab733c7c06f8fb0ab6f2fa4adac2bd13d1545e1a289e8a1ab1b8436c8f7304420a6c86a86b30352030c1da80230136545a86ac29b0dc21bb436c86e7076e0ef40b3819f21aa0a7a9b8c68926e1300e3bb89e880df0f3c1c589e9150a2f445f8806f026215ac1d883a5160a300c5ed55b39f9a037c7a2406f80de305aad7cbfb0cb22fe2acfc1a322a5565601180c2ab231b8436c8be90cb2196cad3957d17c14356ac883889ee73dcc15a82b313b53dce5dd82bd13a9300e08680da870743541c186d90dc21ad41e9cc150cb2304a1c1c6d907060f8437086e70c4e3dcc35a86a717d6565415983d107a62f1c60b8c0318224336a7b8578980719a43358c0317a6050c11083269ee71b641c183e10dc242dc35a8f732b5e2faa7b9c5b321921b641f0959f0d4a434c86782bd08a23dcc01e8443219a52cc39687b3269e12b428390d0ab630d2c53b55af868a305aad6c11315f5562639594b2a9ab12b428343838dc21b6435a83832b121b8436c86b50706175c195862729aa0f941aa81e90d4e305c6088bd32b5302dc2bc54d58dc21b6435a83830d4e569aa65c66b0d0102de3fb866b299502ce05b800301650e0e37086d90d6a0e0a865c05f26c50e0e2d990c90706095476490cf090e11bc83bc41f21950e0e1c1959518290e0e1c18b671506279c03a80871d910e0e35290d30d4616cc86486d9219e53549d584511ee6021c76480df135627044f2824b047e27641c19076a9ab433cad486a521a6197c22884431ee6433401e94d4ab5756a44ed82b9138156a615d82bd16b9569e5f595a5857a27aaad1c82525f255faacacb6b057627aa86ad0d52b2a0bcc86355a186a629daa05c6e10db20f949d583550396030ca058384ab2b43542eb86e10db21ad42c595952b42568c60a86a90cbe0e748848bf70aba2c0aad1d0d50dc21b6435a85d70b165654ad082b3057a275430f848721f9565637086d907ca0d540e59595070a4a5c17f8fecab432facacfc65917d1206e3fc881b0c5156761cd8c14ab370ac45e15599ab320e6c1c68bdcab332f541ca8beaab2f2fa41a18a84ab2b435417582ff216a540c7f655938cbe196c60b559181f60b6aac7c1331949549602f84188707162c2c486e12a4a0e0c1c3831301fe0b6aac6c61f2ab1561e01e942caa4b16242c39586a95f0c4ca9294ae810b0114042558b856e2f9aac4c6a71829561e14d822f003609da1c1c6e107060e1414d80a304ed561608c884aab07162c2c38313295e007416f4605a6fe1812112d3530449517e0fb945e829307dc0a4413781a604da93bc59d24ed210629988408cc3169c33051ab83e246aa632c1f318c9092e1ca824aaaef55dc42e554783e2551a4bbc1fb12ed54e629b9538896700ec10942e589660b92989c3c92625560601e83feaaff16a4964547f878a51fa8c2c537230950ee1d3943aa84b1574a12557d8ab61acaa06c1fb281915d62b28574aaf71bfc42155798e1a0f9aaa9c13f2aa53a660218e98a6470e5c99153ed898a4fb24a9c3a912a531be2ab8c6ea88707c4a2153f18aaa4fc29a7c3eb269d2076103881c89231c1c24845598ada1562abbc2ad119155d604885e304bd55ce02381268f3f19ec3cf55718b7616f4378529183fe4a42ab4c5532ad155be335830ea98f098ca63556d813a0264962556ba76e0a542335569892a559e0b4852aa4ab495c92a850b249933f60248080867701ec19d8cfcaacb1b9c370864f2721558e2ca858d0ba155860338416aabf07540e681ac8943007409e84a0aabb179c21f555b84aa021aaacc5c30831555e37786e70ade050427c955580c6079aaa9c227064d55468d4954f9e82037c7e5554d86020bbc80f501b85de0c0480d4d0f9a2208ec11b8d0eaa97191c16e554983ea0532aa3c537276d227e44e889f0b4555163f587d4967f29640898b3e964f2c9c08c810d15612c9e5278113164d0ba676a8f0d05d23c9aaa1c1f303ee28f2aa0cc53018e28f2a9fd063060243ea30bc6170b4525de15a80c712ee4d32a85c3690bc2117ca8585faaa7b027413c553b8db21b84359553982ba54ca420c8410fca15caa9bc1f1030d54d60fd92b6aa6707c40c44d8d86020bc46c642e581de0b92a98c1a3013a09f4183552f9ba653ac72d54c9a9922ceaa96c6ff1f6d160e2858583291154ae1b892c48f6f1edc3b14d858ade15c46c2552981ee04a2a93c1a3060d549600e82da9c1b12b427f4dbd8ade15c4706937d1b7934ae2b785711a55548e04e8276aa43068c93e4ce180ba3382a8fc31305b154760d38124aa3703040925519818249f2a8bc2db071154561a193d1829a4f441ea4e659cca142c73e4cff99fe2d52330c6a50cc1544e32d8ce6aa23008c0944cff99fe14dc682550f81ee0482a86cc7f056a30926cfc1770d3e158a6c2cd8526fa367aa85c623090d542600a92a88f8f1cec0a84755819224e2006c50b07de52243e287c70e321d540068492a99f15bc2b694ceaa0f0bbc70255058ade1412a81c0f705b95406054845aa9ff501ca078824a9fb1a9451654fb83ee1bfca7cd3b729ef4e3c34054f5a76a4edaa79c7c1104953c60d486b4a9df1784285842aa9db) (ReplayFast.packedGroup 6 0x48ccad582572bb258c4a9e929928160c1c1b8954cac6358c4b2255ab8c3e0a6c11195592c8948ce14486d90b16169412c85e304ba17fc1b0869f2466095c1508355039e0b641f293a92a9948ce36c825107c20f9c0ff83ba811316cc14482350b1616242d285871e5e00d4109875b0ebe4afc3b392f724664554a9e809d0536095cad58089281548ce2d285e3103a17fc91986a5089648f2a0bc603282e521460186fd0c52207c3fd96491326539c4f25649856a46ec5e054178b125924a918c030dfa505c1288f45226a4594b03828b13a9505e36c860307ce07a47a286292c0e207ca0b89e4ac93162c2c485870c3e16ccb2482572bb216dc0449631281654f2b24c61f044655642dbc5b71e893bb601a80431dd94af64058813257e1d9495e8212a1ab195cad345b7a47e107c929421b843643545f389e705622f0c30f8bef13ce03240fc806d015216da86ac21b0bae3dcc12a90d4ac8707ec2bc94c5a54a038aa10d12123f6449e2dc94c4a1ab01142c586e10dce17d404092e7003a016411195530e9250840b382db0709086e10d8be713ce0ac45e189e7015220a630f8bef17ce2a0c06481f900ee16de07187330ff24ab4606421b843652147b9421b9ee6175c2c5821b04ae0884adb95e126ba590c02590d48437175c03796490b1256dc41485b31ee60a2411a858d0b4a161c37786ed06b60c0c893964327520224af5954d062a079c14e96452c960d842db802f04261d6c95f876704ba15fc10d564b876a0edc0d4953aac871b8436c964a90531bf41958f730dc207a40e581cd039e0a84a9e964d2c8620a4ae8564d8dc21b64373832906e2592e35a86592b4d20a633581310d0220c441488330e821e2c3d38c65061e276c16383d507160e12b24cf732c8f08841ad512785fa0c0489393a91fed59168aa9159083e3bbab21cbc9057a275ab20c0ff0c5558fe3c1875d042519463288758ac770e641ea548d8e0658ea6dbc03b1b6e5232b1ec03b016636de6db8212ac77206c2bc41b79e9a492420f92588317062c0db818cac7300fc1095637880e13e20dcc6ff28bd054e086945e829f054c0dc814ea73704649cd483b83da150ca2196350fee1fd406f82a50d1a20ea0c3c1bd030d58d62a1944326420632ad5d23122563cbc02a85b904395646ac88b6713ce0ab45e1558bab562d9cac589e6ac671be412556318b12161c310962f8832034c150558d86ee01a4ac6562da5ce121c30f8276ac57141c28284c109f558a685382f11fb5589eb13834b0666265ab13ca0506622692b12c34b1761588eb11834b06662a82b11cc7706622b6ab10c2f91fc9587e1a58a8cac3b01941184ebf849208f475f50ad9fc20bc4856559f8136567ab0dd2db065117d697380452b3e4b9c37786ed008a1ea42fa561980b613eab0bc499005958562aa86b286ef01a411740898c3e02241bb56139daa08fc84056118cd64b5c63255d9819e5762a66d4cd07a902269b180110111544e32c9512abd7075caf582a0a653019c277841a8c570dcc16e45b78b6e077431545b78dde1bb437381e70b6e0ca297ec1f702621bfcb08437786ee4bf499456118af21fdcb02c2a50f1e5842994c61f0dde1bb420e932900365812b08d56f05e205321bbc61f06ed4bf630f86ef0dda13bcaac801b01a64bf2b07d57d0a0d57e66098cf3179e094c19355f58abe1aca997c66b02624cbaae1c60103cd01be03795c3182557b67bd80df1da1579637f94e783ee15e21c1c01129cd098629886b280df0e0c2d286d900de579413083e7039e021c12992e70f5257b4b01861f0542508424383712be30b9c85755eda18e3dc485f848708d6117c30f90bd1806196495942618b161b9c2eb82532be257b4af08261064e0c8c1b8813b05b9579603785b32bca095cafa96030c3e121cafc560398060d2cb0055f98c3e088caac90e4abcb5794ac8861f090e572c76855e1abc22f441968be8abdf42e4af78ec6abdb57e41a595ecab3f06540615591ac060abc15d89d4a753012cacf406f80de09542eb406f870656441ed832b0bae0d54128806f0dfa4ea4b06d5ff0cd61a0441887412c160ad46328a70ac17264c4f281f72199581e15a807714e14ea69d494850b6616242c390e521b63b4401b96070c4211d432c865b2b4643b2b04d2f91049581e37786ed0c3e4d8c00d80d32c0b019c97ed42125fa0a829d4d3a91db2107c87e90eb08de121a1bbd559082a006c069955728420ddc15047698ed20872b01c9c1056a2d62ae5c0772b955646ac88382ab9f11bc0348418ab230cac1c595d12b9e0af4ac855cf93b607d4ae7560193260ad453855ff976e0ad44eb467f8cfe200aafec9ab13ca3edc4f155f5a1723b1c85f95f5090d57eea2287ccabf329dc1598a70abef3b5486f841f21cd439676890db083e4392af8cf730c3e57c2afac46f2bdd57b6af68be8abe701a49b155f1890e42faaf7c41f217557b61598bc4a86350c42bc55eb86ee028ca1055e98dfe4332af3c1f52b7557964c982bb14b9578e1a595d0abc30ccc1a28bc8abbf1bbc37682db05b20dccaeec0fb03cd576e0f890ccabb3027415055cf857a573a044c1cf033e022415055d7821a57569da8578aba7102427355d194ee0af44c955cfab762792ae6c3a505b9572e03d89c08cdf19bc4f455c9829a06f40c155c783fa))) (q (ReplayFast.packedGroup 6 0x1be429f93b69f6305acaee83849f430d4419b8c769f0f04cc74d92eb02a13cee2a1839d2b793bce09e84a89d3704cc74d484b837a212a776c1312add3a8e296852702da4d9a74dc4090cd2139a71bc7030af1346e80d90ac861307ac184814c9a330e64ae34bc39ee6279c414d59b17cd207e02183fe903719ac19f86808f9f07dca46415982b205323bdc0ff03cd1a863818ca48c53141c24a85048bf30e64ade446386023ac214bc04304261d8c3d883ff269212bc7a3406f883e01bc41240018b1e000210ec4e10a0902562dc840e81130a2c40e406f8976495a005c0431c6e084a000c06f0bae0004005861f01121b6437389e717860ac45f38a8300ee025410e83e7181a0734afc421d95060cac1aa8bcf18264bf460640958112279c36c861f17860ac45f38a8300ee031c22f82350b4a1b9c04a85b31d32304c109875b0ec64b043d8821d08de11ac14b83e7181a073437f845b2c8658ac1b48f3c852f2a0c03b8d1b06d23cb432d934e843b554454180770a0e12b44128f2e812b2a0c03b82350b4a025475182130ec61ec42d98f372b0253547a6400b890e002a065c143064d002e03785d70002022460985b317de16242c38621051208d42d2800b04aa094ca9280cb09661d6c3af87670f0a5084160818d86a22a0a065d5c51f51002e03785d7000202244f380c9051208d410185a50c0656cc74c82130eb61d8c3af87b10f0a4bdc1608701001656ac12b80cb01be3cbc412865f0bf9002e2f1800b0bf1032e68d882881131b6404482350dce18a431380cb00da095412983e7039a0c9c0c6861f180657fc33586a1056a264c19f960a831b16242d285870c4254942438289031a12cc3ad876705ee50820c6c2f71f51032e31485b30db202241e782350b4a180c3738e9904261d6c3af92c10f0a087414b845f0c3e11bc2358c03031a0da4231825707ce3bb410a81cd0fe6116c3bd962b0f9e032c15f47cfac0e3cf2231c61f08c5063630f8c0308d611bc36c86e708c60f841f38eed071607a40e681ff0fea116c34685312c561f3c4c989ab031a3a7c0a387128f9f581c74f44638c4e346214bc487043b169411a85b31d32084c3af87850ec61ec43ad92c1257e18a431386d901120f3c2c48603043a117c30f8c0308c60da468c825707ce08540f487cf057e27942bc87f30ef6032e10987630e5636dc05880cb052d1f3e15a96072aea3bbc79d843904ed1606267951c88c73a6c7dc841f08c63f0210ec5b30db20f3c11a85890b0e188414482bf043a037c797882525ca12b425d8eb51e863d049af951d2755087614485b31d363ee47e5821d04ae088c20f95591f8108762d98fb90fa61d9c11a858b0b0e0d541288f8700a608742c085b91f824d8c20a801d09c213a416d8fc91f4212d49ef46298b661b6404485890c0618a412a825307ce073c3e7962d090e0a842358c031dda1bf440d47cf85ee482a314c5b30db2022430187cf090e187c2358c030dfa18a440f87fb1a323bb637e83e72c9207a422d89e5103314c42b947cf8b4a16cc74c823504261d7c3c28089079e16242c38f452b6648fc15f841f0512494c310846388ea115a10dc41f1f8902267b9861f04360a2404482350b4a161ca9287cf0b66095412995b7103200ec259875b0ec64afc3b387b12aea3bcc2318f730c3e121c7b9861f08ae11748958eed22153bce7b9861f090e3dcc30f845708ba48c48ac8eed814a5574412855521a920667b9861f04360a2440c840d08163bb410e87670eb6084caf180431f493bb62438f8690333dcc30f84871f811f3e044806d046a1694301825504a656dc37e862910321eec21187cf0ece1d6c10995e300763ec23e7cf730c3e086c14484631ee6187c24391348da752943ad45ffaae617d600e808088c71034205821c812b00d401d8ea281133dcc30f84870111002e95f856b103a097c12e800b012a0f0434384650f9e1b4c33286670eb1022604485a5046a16cc74c95b71ee6187c144845708ba118cad59631014a55742aa854f2b4e195cadf446384261d8c3d8875b257e17fcaba8fb90cae2092044cf730c3e180cadb86fd0c52207c3e885b3090e022210dcbdf057a2772044c5b72b66115c20389dd084e118a000c5d700de086c2fa8089079e02a411a85a51506279c0f9807700022f0c0638c0d18263ba637f96429a372a0c03b81f306560d545e7875d8262057c0a847498e66038a000c9e70152180c144861f05822fbc3c087870f06032495f876710261d7407182130e5e00043e5846708ca102c40e821d26123bcc14d8ee88beb1b642fa92e727561d2233fc2c913b10226a0b86270db202a4370808908a2111433f8c031a320f841f3838b039607fc2968d1b056a57f268dcbc115e254b45df4d1986560d54b0646a194e233cc5e0467fa90a02222ffc5e3257a17fa044d417015208d42c485a50b0e022431095230b66300c33f91552c8a3bb410991610ec614143d884e907fe12d48af467f8c4e08d433f83552bfe1a844c989d50516210a350c5e3056a4af432c85fe8cff189c36c860307c20f9c1c581e9039607fc33f899313ca26acafe93f1086a27ac22a96350a9e043c4ef467f8bc6189c15a96072c924af468c8f171a361fcc2ff86a10cfd0226a0b86d9046a162c2c485a50c3e16cc044804304261d6c3af92bf25ee) (q (ReplayFast.packedGroup 6 0x183c3088c031356581c086850f2cbd300e3ee86d907ce07a40e581ff07c20e2c57d86110c26183c1a581cd0dfe000437086030dce19646019591074a2be457a83192aba4bf421387f315e61e5419282c72caa4bc42978afe9807494c5834afb86961bfc4f392531605143e2988537180504e63a781390db24eac1c5929926760cac37f85652ca61b84301850f2ce62a1c53a83550d0e29cc316866b14fa467cab48a7e8a1f4cec32c8afa82731d3c2878138a643072c1f241bf804e4e4209cc6ff0aca1f74b2980010dc21b64541899314e222244458a492ce6184c0fd80c727220d5453c8139092e06fc3f99443276e098454341bf878a180c37387cb282a06fc203871f025a13ea287c32b2ca6143c9ef83552b95143e19586ff0cb22bec99083550a1e56460869354a643043419596530dc21b64ac8835d26420e2c9ccc2612cbd4c86308860f021a07dc00086e128a2072c990965f276e0e4c3fb87f5054a1a340a7814d037a061406f89d92c96581a990c6e10a624d0257dc32b2ca64e641aa92fd17a51d3e3a7933b2cd21d3c99d96668e9f1b6457d83e707c207a41c5932113d22a145fc8c0f160a150408785730e9e1fd41d2868d182e062ca80c0df2909435609290d4a6432beca80812526420d2c86ac50720652beeb3a835506562bec4f48a8517f2303c5828bd103f604342a095b695f759d41aa966521aa196c57d50d5a1aa540632d8a7aa1ab0cac86a95010a1d59d6b299591000218442ea5673a8162972186c2c90fee1fcc3c78795061a0a2c1b356718832377a9a1c15b07264d0aa7ac1f7022614fca7a473f8e7e4edab37c1d5071157d637086d92be959b608682c9022b053408a956e8e8307dc09886fd021a1d040a654f983ee19ac37e854329f159ae0258120acd32fe432f8c16accf196432d8bfaaccb196c5fa56638aba06cab30c20b041e0c8ab2fc1eb276e1fdc3fa82a50d1a061e0c3814cac0716ec2e940c5a6460e5c0ad80c4abff55646ef546d8b76174296bc6230bad300e96789e291c74b5c0a647ddaca6300c37e86d90c4656447b996011062186caff835511c60f9c1f081ff07161f74b0181f724a604344f081332ba9186e19f92fc8c2f186c30b48e3aca61b6431195911ee6000437786e10dda1b9c1aa80cb26e617423eecaf1056a26aa360c1f311c5139e09980c908121f7423384e70f961b04a36414b8e7e052a82bd04f20ae107c75c4337866e2f4ab2ec39f15ed126e24d9566a7a307d49e841bf8dc2180c0df815502ba119453f8427093e14baaebc703026207dc19895d6acb70fe41fa88ef1bbe23729e8c10d07324f42b2cc2d10651595e27b84f302821062a4cc3f907ea13ca6c0d4991b01595610783f90c9a168ab29c6150c3a00042e8450f93d2139697e89d682731594370860314f229cc4c98a7d078604e433581fb019215e418c87f70fe6109c3ef88030e3e13942878155091223e62978a7e8fcf0d5447c82210fcd5946444888b0b45593e47d88ff0b45593647988f50b45592e1688384a76b0bc4858538d83ee043c9da938cac931a240b08512ac6316ac109562d892e141ab06d32114f60464524560ba54613e2b03c85f10ba168a337c66f182557f64f482b1178904be09789e4abf303640f35417a82e2d92aedc66b0dfe576a9efd3df15c14e669cc8b6aa037406c2b94ef389f23bcc27955e3814209daaeed13305164582aecc10d160a572e97e8af296372d5c97e8b1aab8b14bc0ea84fa867704c419d55bf83ee56de0989522ab670d44af355b18f1e0c3a5efc50517be141aad6c39b2b7956ae09886f9194956a61a295b0ab4f0e145eb559b8736571aa52c4c309f53e1e0f895a897bf12546ef48e78dfe4d52471c0771f0d04465e382b117d502d6097872906961bd408895e71776238c4738bdf0632494c03b80c701691ca653882b114ed04be5f282b11781044637a839b073e29dc5dd88e311ce2f7c5f28077018e0c6405ad64301260d2c03b81b928560444084812f0e5202d2000c0010b9e5292a10c10d2841557637f8578aa671e2ca99424f8696093a3a7cbf917b615040ad874f0ae55536011801d01b1093e60886f517da2f5c5e6856b0d0e0b24098824eaa671e54185828b0599548e9da8572aa0315040f9834b0dfe212c06f945c909704341a586ff10965752a52c0010c2a5294a4bd4972a02276c15589d4aa032704a4bd497056e0ab45dd54d582860ca2a52c6d9294a07fc1f3800126761854309860329aa4e6432c93f0a9ab0cac99d8a5d13822d645af8b6b16ca572c06386f926aa0c64089842716c2590c200855d2a0152960008615294a502c9ef8347021a572c9f881b9282d52960008615010e1b8436c8a5d15c2572c08686331d6a04949f8957d0cb22daaa42c10d073e510c2a187f70fea0a94346814b037a54daa10c39f2c69505e4f282ad1781502e4c982ad14e14fc65b489e9055a2f129efc9ab055a2bc29ccc9eb055a2f1a9a4c10d02262cf2990c10d2b594bae607833f1799494e0fb85790fea1a3408695d528be06f406f8182a33f0f0c8cf5233a7324eda8afc1f703e627328acd321276d442e37f8bb08613056c18450d597964bf45fa50adaa9a3f9417890aea0374c84a994fc9821a05327e2c659182120c64f282b517811d063a0883129952cfe0868b3e9f83) (ReplayFast.packedGroup 6 0x532c33486a518d52ace56b8345156d2abe37f8345155e2a3455980cd0f994c7e1a58343193632ec61b8cad263e330ab62c1b1099e06aaae2c6e10dce5712b61c2c9018958c601d9630ad834a8c05a462b8dde1bb4373832903ce18ac3bdc6ef0dda03ec3bd56bf8cb23412b5ec0a32d3d5aee2838712a86350c421156b9808600fc82756b7883611f21eac70107a93ec637786e10dda0a047d8969ea393433c17791c8a16b3fb417890b4ad43574cb50549f8566527ab5ac6ff0e0232e2b59cd0315b62d4c0ac8d08a04b0bbc81254cd8e025332b58c2b303ea07bc525515982b64562a0fc6e104fa0e14b4f4fa19f42507ab57c06526e5002e7a0923b24de497401a85e10016084c04b875f22c24bdc13e92bb244d5ab60fe81f103ee293ab55c71328d9495e9238f4b083e495ab54d5f71a363aac20f96a785de4742a6fc25129bd5a96035969304a22a7438956a38dde1bb496556a199820e7c597569f8bd209eab4ecf412476107c927569b828e4182b4cc5b328d94ffe00993fead2f1c0cb2f56958b861052b48d69115b55a4e00f801b0022089c950806aad232aec1598a96ad1f196cb46c65915992cae37384fb28da558c2c792a283171bfc9db87f30fea1e54346818b165532d62b987f30fea1e543468b2b2a72062c65a4b2b963a4bc4595568b80d25562b44cad5156e0acc54956878dce595c27c96552ab201a4a6f8256ad0b554c93b560ba932582ab41d28512aa0d2c44c568192aa19644ab567f871a0e641cd8b22acfb141405ac6e709f602d41fc9390acf7010ca165679821a0312b3bc283050e0e9c13d5675956e07ac5964ab596165054592418b8dfe062c7db810d156959ce1068282ace31b8436c85510d7158d60f896348c431bbc37086ed0db255c4a3685890c4159beade85312a7559a60f783991b0251d40c156678cb22d42ae9d5d3056659961cc839b1625574e1cc839b16a94dce37786e10dda1b649b947cd8cd21f32a69c6e127051f3620484670f9a1f2c3ef87f329a6574a04dc09b0132079a1b9c0ff06e60b5ab29c0630831592e07c9520a6e74dcc11951e585de4792b1dc659157958b626a960781f20482b02d65509b557f65ab8b192b562d3aafac02b01f203dcab255d98a9e149aae5c10f0a8a56de37c965eab5b1b8436c83a50d69569e00d8418aa6b1cec6325533825a0ca29b8c56526e2551a967c173259d53d62a7935aa2b3150c8ac91aaa8ff1fd40de868d0309238e334813311c54b3e2a792cea82f4cec44340b5816a13ea24dc55309354fc60989604a7bf557433494f6a75714c426e531f83ee1be414a4fc58dce554c97681432ab2595427d4ee39dc6091483e4295881215e414a94149b0307bcb1d4c038416095a5ebc49f0c9d2bee1228ee491eb14fcad645f9868a17e2477c7a703ea0f520c3c10d073207ac0c383d490772f845de82b113bd061e3d187a5054a1d340c348298ffe1e9c64647dd87f20fd46ef88ee8e9f1584a9d472987320e3457a462d8dc21b64abe44e58df253d20acc6f9021a150cb2f41498266056209cc6e10dce0b44b37832882231b8424a8ddf0a4e170c21a931e816b58b427c40018fba594c0008139025e06fc18780b513ce276c1a884e506a2571c0888149135504461a88d18816b594c09c81bf061e04bc0fb955d0fee20ac05a8d810222143c1588bc8816b56a4b2980b5061f1ca44c941bfabfa2fa20a4c38b071a06fc4ec411183ee55743fb82a518ca2eda05ad653025e093c0a4830f016a57d408840b5aca61f7441486130c0602d2187d6530fba20a4000862d061e0e2c0df430faca618b43a782b1061d1d3e5dc838d177518b6ad9830f8cb62f820dfc60f0dc2059c6458385041a09dc16881be849f1bfcac8414995ee0ac457841398fba594c00086d90dce1d3c09c93f1178a304c47d88ff13d22a1460780c70c1e184c308939103f60c3c1f383e1039a07fc1c58b0502922f445428331049d05265f883c52aa60c94163965505a22f6c0ad9671180204cc0a4947f0d7e1e6c1b5430f981e2a14b298bc50dc21b64301832b06aa2f44098824f26764eac94c8c1707162f6c37c8687059218b4a998c010fe655a4a9a8c08849f2a145e88131181e1f74609856503f6183cb2995d9160a0c345ed824f07160e9441d8c16849f1b641f281cb049d0c361c980da849f2c145428c0f2bb22f4409886e1070a0e1c0da8277014a14bc60485372a4504e6b29813913ca2a04a0b824f0db20f9c0ff8b0107c20e2c0e687dd181a184c5f6856b069604341868bcd02620c3a186c7dd181a184c5f6856b000223cc47a93910c22183c3739553064a59541688bd701b604ccb388bfc849f594c5e083c50fba30343098a810db2180c1aa830d26764a64127430d86aa2f343358a8102620cac3ee8c0d0c262fb42b596531782031c1e281f316020434186838b061f036c5eb83a51f890c3654081310dc21b641f281cb061a1cec0a6430d8f161c7c187815b058e569a09cc74f02720c32287c6ff29950c36287830d132523e624b84f6861b1f74541861314f2594c53880c70c22183c36c83e703fe29241f0838b039a072c0f486ff0aca000437086030dce0c642bc8659084e1fcc54383a514ea056c1868a73064a1fc4b2a868911f1143e36c83e107160f9c0ff81cb0dfe1f74000834b15f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2b6c9b7d6bf056a340e32c8c5495b744cc56d447388e62cae62982b51a0511ce24f800100ee02ec05f84731da20c0417e93550e065aca239d2a308e611bc035961716554c1e1958c6b031603f4899c6ff00ee50ac0e1964298630cac0008c3106aa44cc92b90cd2503196451f50cda266433456d52578dc21b6498350cd83ee1bfc866866b249f19645035133893e29044de8a3d2bae2812618c18b18d60cac37086d901fa141cabe8c311f0e3ec632c8a1e9f0f32e41598f3b1375002e00080c1001532e64fe82b3148532ae03b8f40986327c44fc89ad0e0a04349e881bd2cd128be4f889f9135a27b44fe96b10cd60e74a664309940a26f45078131021a0e4c1844a15986227d650a89f48317062c5174c3198620ad41588caa9897296456b8aab2c662b7a0c5ccb9057a062a618cc31057a312a517d4a91475285650a82b3145d3a8e62982b11975354655d82b1152d32e665c82b118a131ae6358d51197e0ac462b4d51a5024dba635d49914812b6e37f8ab903f615e43fb882b29962a8655082b515112ae637f898f1f0e265a24fcadb152e0ad44d240fd81fa35444cd82b3132911e650d8d811375062e15a8c3281fb2ae44d182b11529002e07e825104aa16ec000823503160d5400585cf0c6602ec23c969d08a611241f98633093e4e4431c90f924de44cc927925d24da080c2d585b90d4a0fb42f08720893f00a4107966b215911e630986e7082a1064b2b8fb1271e0e8424f400b8b76000431096990ba2117c2d2858b0b1e02ec05f800b0dce11bcb05847895ab2a4c56a82b5134111e637086d9088a114423786b318d6137c92b8ea314a5062e12a85bb0316173c307861308f200042dd82550316173c3198613017e03f420a969d07e64aa42e78251065600041688281071604e49c888a32b8e225a0c5c001017e02ec2dd85d10b1e558c07e832b01521b8436c86e706b64a84b48968929be5ab416395570d6a1acc2aa838b075214c4b37818aaaaf5a24b48963b2ba6571aa54c9f705662862a4cd28114393ec636c828107ca02749c740fd8dce3ec42dd80010db203f42e786330c1e184cb2b9655017602fca548355271e0f941d0849f01b25a8c856449f8dce526400f801d2aae4e4424f8174a95316ec12a85cf0c1e184c23cc35b02865a1a07ecfb1000211e41aa80bb017e03f49c7c6e7039607341ed84f7050206d4a0f44799f62000410080bb017e03f637394990b761bbc37686210ba2163c951960b09ee104c23c80fc9f6309540384c6bac5a0492626c0f909a90b461ad86d90dde1bb437095710dce08342f4809d2d3e168c168941f03aa537a59fcf2701be3ed223ac20b0dce012c0908023005600749c8927726e511ae1f381cd064d01c603786132d2a18cc282969d07e62cfc2e7860f000211ac1d080712ce60a0c9ff94872d3e4aa422c8023098e134cab282d706aa11d2038c06f0c265a5431985052d3a0fcc59f85cf0c460004373827d009a02ec038825704164e44b429373003a048423acf412d36481a038c50500e111ae0378633167e173c000847508d659cc30786130a0a180c7a09207263e051c1d4906127fe57d4090446b850659cc30996950c661414b4e860f08d6013c9ff8371215911ae2e783f327221b9c954862d077209a4235447580de184cb4a86330a0a5a741f985cf000209f402680bb2552313412b820b272218b423a83b8989b18cc3118071846a094403841398c5a04e2038cf41249e44ccaee807700e216e4a544b3f80de000430996950c661414b4e83f30b9e1b8436c828705020134106809d08a64e44b4f86b908ea51441f081cb039a073c128838500d60b540164475ad2a1414b4e83f30c061b9c98f920708d709441ad92a12cb104e61dc813906b501be23a806f0a0a000437786e10dda1b64ab8946d0c425a641438283167e0e842354b3fa90e5a7c00d80a12d6d11d6b4c80010c42117ca3685a500de141411a800bad3a43e423a800a88d70804b4e858b08364fd423c806704ae18ac1ad406fad3201bc243846f08d6117c282823528da16940db95f71d32084c3ad92c1167e31341b48e9f083e3f0a626cf3d083e493259fd23506d23eea3bdcd031a12150c5a94297947a29142a189bc80df121c237846b0a0a08d400086e10db21b9c228844f0ef62cfc1d08c4d06560f9c0e581cd28da14b42d2858b18d60c9496d9503036e57dcb5c82130ec61ec40378147052d31ae195946d0b16169412b82352c4e4dcc00e84ab2bee01dc14bc2971e653136000877b167e113c05f848708e61414b5583db06aa5a8c243846f08e61414a36858b2bbe5aa259fd46d0ef61b641f0835500020f940e580bb0502507c0da848708d61144370852d065607a49a0844f08de08d42d2858b252e141426b81b724ae57dcb5c82130ec61ec40379349167e31acb339185189931ae71b938f18d501be75c806f209d1dee00080bb017e121c23986e70402218c7d8832b04ae082c54e9553254200b43bd83249f6300047d88863040202ec05f848708e61414b55835b28da09442c5858f254218aa7d8c8630402000405d80bf090e11bc23985052d8e0cac1408fb104ae083401680652d4a51b2b63c8630402000405d80bf090e11bc239850505023ec4b55820d005a5a4c1ad4c4d946633dc15a8c4c98d71bfc0db9257219a) (ReplayFast.packedGroup 6 0x2cca4d8c399071a26c255eca9905622af261ec0c9018e30f29a0cea31479448603b814e989752546258ca2998707d40f589b2997332ac1588c5898970ac46224c1f821a5b0a598ca1314520acc4f94ad986962af256bc34503f60ac4b3295ba955f07ec15895bb27760e346164a9b83fa15e2526c1fd283207f4add93bb071a2842442ccb9143d1fc632c8741140d1d760fb86ff0dc21b64929875d109504e609c82bd183d1d76298838b0d71189e15895c7071a30aa2ddc1f70ae651fca91447596620ac45884309875e156c9a0415fa98a4eda037cc5b0562330a005c0a900021b64005815f25220f841f3838b07420ebc0f4862708ea16ec56c80a90db200040af929100160f841c583a107ce07a4313806f08ea16ec319912106960c222ddd54115ae2d3c648810d02b601dc0c193c101c511d603786d90016057c00083e1075e0e8494884750dfe312c3ae83330b761fc452645bb8c2618cc2e785bb00021b9cb309553157e306420c85052d3a0fcc55747f1954a092c54d475d8db2057c00583e700de173c23a8c4b0c66189c0f4800107c20ebc1d0838b25221b9c3f88887110a481c9c880bb017e5a143ae47f18dfe159431986e70cb246ec9838a99155a481c3f986c7018e056c3f8875c989711d431380a9293d11d631386d90016057c1f381e900020f841d783a12522312c23a8331224231eca0f8b18a24301bc005815f0db2000494886e72aa62afc60c807088eb01bc005815f0db200041f083af07424a4462586330b9e189c1f381e904fa453c23a8077240e57f455f850488eb02a40869421205e316c23a828b224101be31386d90016057c00083e1075e01bc9b7d36f165501be31386d90016057c00083e1075e0e8494880a900de527c9c7c6ff22b2196456e5159856a292c545824b15311f3e15a8c2080df1b640af849f0c4e002c1f381cd00020f841d783a107164a442dd86e70ba2162c03b87cf22b2554c192832718324b6ca81806f05f2377cae78eb4a2b34e3cb1147cfad661c0c15a92531621189e36c800b02be0f9c0f4800107c20ebc94880a922b24a0405486d90002057c948800b07c20ebc1f381e90c4e456431985cf039a0e841c586e70f9e537c193847526b9537e05486d90002057c948800b07c20e2c1d083af07ce07a431391590f9e0f3c11a8623058a1e1c409827d0eba430c8a8921327bf16ac9815159934a28f44de94211489189e36c800b02be0f9c0e6800107c20ebc1d092910c4d1f3e37f834b131e269c8ac89988c4f16ec30186e72d32174431387cf0696268c4d0898f134e266437e824a8f9f1f3c94050cd81ee59aa3e7c58b0e26433428383252a064b6c26e845126b9189e24f8a41147a26f45078a450f9e189c12552778dfe4f7a618c2b313592ace060966a955f4e44b3080bb017e49da517c1030951057e00586e702be554c3018a2f0c66184c55f94df18321414618920706962abc55954df8016057c5178abf0c66537a3e6c6ff0f99537ea6f94f9a9f228741a5899aa9f30d0c1a289a4a9bf14149034a2f815231ac0c58a2f01fa527e1a59132945f002c517815e996b0bdc8724c6387720a02517c18b0b7631ac05480010dc21b6407e834b03ee28bc282850725da0b1c6318659143e1acc35a85310abe15441c583a91969318e37086d92b660304abe95d2827304e4631415f82be18cc54e800b06131d74903415f953a002c2dd815f0612141a7e2cb2f1f430ad45854cab99820ad461c4c658cd60ce4a66409580ae0252618ccab1aa130660228080957f16ec2e7860f0c263f12517c7130ba10c260c580fd18d602a489983088ebb14142dd85cf0c261d7412b92e7008a54940408021003e5b023aec61304165a2cb57967c861300046358309031511ce4ff8c3114050c2637086d9018255f4517415f98d603f42e887131f42527c19f89ff02730ad460c400b8656095400584730b9e04e41aa8309000218cc2dd80a90a0e141455f875d02be319432c8c7498cb44cc32c8aa482bf19ac98380a902be2b6632c8ad882bf07cc03b8d0318ca031c0af475d8db20004948875d16322a8c63d8c7303da507e03b9484957f0ebca69475d8c26058c36c8001252202a455f83a1189607cc03b875c957f184c0b186d900024a44307860307ca0a04a0f81e9041a523c1fa840708324e4400e92cf2cd6537c56f8abf14a62b5c37c956aa9bf01dcafe810d1d690c2619583089573196432d8a2c86131b64000929101521b8428383091572265c4d78a0103ee19644258a07299714c4a54c3af26812ae636c9291157218b49404ab9a5fa2ae2184c9a52a8626f451e8309284256b452241398002030409c530783f657a2315c39b073226fa168c2b103f20f54525839d153104e6239800b00020804283850505a209f4309860f0b9e09442dd86e706b64c1c0a19653027218aa168c4730016000414082d107ea52a2168c5cf05a152a630785050b9e16ec3739306a83f1b64373828107ca02740e581cd283e52660da84faa71f0ad46298b112bae3082983c35b0286377cb2a94de9f0f1c0437e8a1a945f03f45178f87143626cc4ff94f9143d307e1588c1e98630acc4f64473800203042394adb882601aa310c1eb021a5722239c5bb0ba2163cab186210016094412a832b01520004618930706aa495c283850508e6)) (q (ReplayFast.packedGroup 6 0xac454540cd9f52037c78b40c5944230fc1588c9a80df01bc52240b7816e536c08882d1016e033408a800b0c2630f432c81f3169e071408680010dc21b64373832b06620f841f38c730742072c0e68c91064a0b1c96d80c50a6214f42958cf8838b184c665856b0db200041cf810d03e61b9c0e2835507c20f9c1d081cd19220c940ad8687061a0b1c96d836b026603143cd8cef0a7a1f443c68cf8838b184c665856b021a00046398131061a071464841158002184c6838b51199a0d2c2b5824b021a0d2c0f986e10db231d4098830d19260e841f281cb070a0b1c08a424b999a15ac5a886d9021a1b9c1aa955307c20f9c1d081cd19260c9418692db026657fc67840cd8eba02de16880cd016e196437c8001001629641258aab038b0e8414340b78bf21b6400081110c261b8430186e715be2b0437f91bb063202dc3f9842706560ccc3ca83e107ce071455240b78dfe1b6437086030dce46ec18c87f3084e1e5405b8aa506aa0f841f381c587160e840e581cd155a0c9416392db25e214bc56940b78dfe02dc8dd40cd838a19640e286ff019a07dc36c800105a2044430986e10c061b9caae862b0fe62cdc3ca83190696109c58d835507c20f9c1c583a1039607345918325058e4b6c978852f169518ae0e286ff019a0d2c086945f01be44ca0e2c0cd03ee1b6400082d10222184c37086030dce071437c84e716222cd42bc83190c561fcc213832b06621e541f083e716320e2c1d081cb039a2c8419282c725b64bc42978b488c57139c37c8613166a07dc3018077052a57f45a18355157d139e0fb877a838b184c0b186d900021b9c0e2832b06620f841f38c7b07420734aa9832525b6184c66881f70c0655646ef84e719e907165ab810d0c2633440fb860300ee053c39d82a50f961fdc23385730812150429b8cf519d2340424a878c819b00041688111038a196430989fd137e288c08680cd0db20d2c37f81f70c061b9caae92fd2baa1fcc503812d02661f2c1aa83251462119c1f0840707420a5e96d8dde838b07dc36c800105a21b9c4de8a45052e0e7c08695b70656589c1f083e7074207343ba81c485a318ac1688ea3093f196424f478d8c06119c2328407084e5712168c62b0f1a1e5c55e82d12c751f3e02b821e85a30d1415882d114961e943fd94428f332a7419586130c062afc98f47978c561e3456b86590dfe2b64ac88b328f1b5ab46a8847500de1deea8094208c5718ac3aed281147918aea7c862b0bf317e44d2462b8c56287c367c659143918ae31595e6893f32f41588c548383521c14141118002044423c86d90002044494881c118d6127c32c8cb88ce3002c1d38286893f1b6494882bd0cb232aa0e0c0010222070423cc3b30dc21b642b086b883831b640008111252231ac36c9291283d044600086e10db21b9c0e0811106aa0f841f3838b07420ebc0f481cb039a0c9416392db08f219c424f938f15a919c636786710f9e0ad432c8b548ce319c45a946cf8d9e1d74b5f834b0dfe494a3aec2b51a060d2c37e92528d9f2cac08686cf192a1dec68446cf856a1c0c615824b18b511e623c849f0bf319644d344798bf2071423c8a430f1a28ea2fcd47f137911e60e286fd0696043423c85310a564a040ac8537147111e6b2f8a3f018a282a0e2ca0f148a0a5cb3c4111822203f423c81c518d63f14086834b03165ad49aa4479838a03f4635811105622c3c0c583990e020d2c92941c581fa04440e282bd1f8a043463586fd0696062ca2f80df0eb9071607e811118d6071465c96a108f21b3c7e2447985621b3c58741c581fa31ac15e8cab0f2e3f12088cc6b03823e1c3cc94f9038a11e44dd87a50e9a044432d8a28822331ac07e94f91436043400085f9141a4e840c5853114363e1c29b93d1146a04cc08889f48bf3286c1d49671146a062c29b85f8838b1e64a7c80fd038a04343f886e10db2062c13096968fe307141cc838b18d61fc432d8a128fe31b8436c855b0d711e6607e8c6b110a1e644dd96a10d9d1e660e28797873e1b3e3c6818a838b30c44d941c18002180c239838b19860e841d787f10d9e070455083c30cd60ccc3cb8a5715522b7416486870dea07123cbc6fd22b22b520e0c1c10f2e2c5c63c878d18e11e5e15a8b09184630743c6c34b02b1070630183c3067e19ac3cc880916aa2c7c37a82c90d0e3bb43c6878f0f2e20140e0836a90131b2c32c8c968d970434098833f0d951e6615a87990f9f19645894799856a1964098833f185a0434365c2c902b60c3477686cb297e1e32367c49f0d9e1f3c63b46cf83e61b3c15a8b53192a342408682c90ef71dec06246cf82620cc46158b1118b60b240869323061a1e6436795b08fe3180cb138a050fe2268c4cb898f1332269c37e83c30cd60b2434381c5a6461e643cb878f10120714ab747f1940a589c9e08a03135e1fc450053c1940a589c9e0947f8cb226fa9e0c65903d604c4b368a10940b127c50289bd141e29140f5810d05920a5c0624cc388e60e2c0008c6b01fa04e4661947f075207cc098833f27823f14086814d0e761e2c77682c92a1951fe66180fd18d604e4239838b03e619649e08caa998703f409c8c6b08e60e2c000941f0752330c098833f278226ccb368a08a83f196444253c18cd60cfca6644738002002c1434139827211ca9ddc393072a) (q (ReplayFast.packedGroup 6 0x45de1808db48bcb013495444338ad6159c04b85e5086545660bb963c9aa338446a88eeca29b11dcb29513f8cbe4aca866c1a32199383e2b585671c1d41a6264937a9ddb159c2b28eeca0a3159c2b4863b091940c611a80869f63159c2b4863b09623ec4aa2848c9f8b06949af4fb18ace159435284b10a8d3ea602f8c189eef02740164edb8ace15a425a863b1db62092776c6a50a8d3b6e9df848c9d47026404f92c29c2315ac2b385e10855383e049842c9abb05f42a44d51a5821fa268cc70b07c134162f084309a0716c46ae4cf78a860e74a064779840e1de267ad283046533be677830105de406241fc379107d33be7ef82f1215533a630a92ab195732ac151496f8b2216242ea496d92da25bc32d898c92db197c32c896c99a3570c9554ccb8036033c11892aa998701d47554cbd88123322322c6490c8a1bc265cc6730de2192427d4caf89624372656c4b5220132ae06782788213042403e4ca9a6c616fcb2980692555326eb1f82c0993317041184c9784a24e4a64ac11d023e4e9a649ce111c1e079a640c3d903861e8c15288c298f707e463d4c7da9664b741b44c7ba66a039a24fc2bd093d230e0f988c28d4301ec3504c798e0646ea63bc6cd0c5d31ce7a882f11edd31c697791c2989706b40548642972b5a745bcc04d28052d6e5ad8b79139e0ac45ca4b3198962cc2637c5c70de130feab885d0987b2cb42eb41c18382116a616c63b00192f668c086a523052d6e5ad82bd0566270a5adcb71056a27225aad3f5054e187cb4a4b53a6fe00b49d3805d054d2d365cb89d1057a2ec25a1c3f707e6116a59bc063082d2cd637e862e96670fdc1f98454965b095c595c5c10ba12ca62c985d0964b277c5f082bd17ed2c8e2c9965294ab29548cb84bf20212c86041805900be120258fc4150836018c96141538dfe054a58dc55b0d752c6637e93cc962f050c3cf92e106ee586a23ac1fd08e92b7e37086d50c6d2b762e685cf0d152b6612885d695af0914b184ad5aaf2073c9554ac18e0607c4a6c4abf82fa06048014abd99ee341429e8b4c936306944d848f98ce623e255ac33f1dd9172e3069414894319cc250449b8d26126a065c67b01950dde2e58376955f1a5c63745d987561762556c05f2c311e363c68e3695570104a1645c58b8a5632554c4fb0a09052e0fb814a954f00549bb4a0380ba280a552c54715431fac3d64a59896a12fc7f349af8082010c7f24479935e11e252ac4bd09764012527c8130bf91de62f28779103929362f085e322990ce65ae8b6906722d6a51dcb5d14ba0d445b44a3596b62d9452e8cf316d128c625d83fe85a30b445f34a2f80ae4cca511c20d0501288681484b52061282e1a7833d179128161238eda940717141174a018b5e4c324fac4bf097247ca4d8c04b09924ec24d7c4b9097e464a4cbd0dd09723f7a3cbd1910f2e3bf2404ceff222a08ec8504805a33a465420f8efe8fe3377c28247d18bc244fa3cecf75083e3dda3ccc64d145d1e5e20f919a8eeb45d48bb841f1ded04160829198849f093c3ba478d8e064cf23bdc507294a14123bad6ad2ce91b060fa83510d7f19a4a6642d185a22c0a338c6e70b86595cb4a462d83fa07d4451462ba0d212d4828462782ba14dca9b449f8e0a0f6223cd2ff201911d6a0c930487af07f4383941c86334f541eb42d1871e2f62130c4cf0a0d093eb5681f503de2952125c507093214120b1c10309b5044613183a905010316a21879d286902de20f8fba816b1bbc37685e904f65af405081e680e332e415e8caa80df1544359400b800201c423c800100e21b64948824b00162af432c8d508017092c00080710db24a44037849f00de02dc12580010222002cb3986d900e24a441a5865903e655743f987cb0dfe184c3018c9d0192119c360942b080e02d465740b780de092c00080710db24a4424f806f049602dc127406f849607cc000811100e2002cb3986d92522184c301934100de03140b186f90af21fcc3ff87cb0f4e119c6468407186e1e6414a942b195a02d609685cf0169092e00080710db24a44a7c824b134e266cacd89a084971b640008071252253e41308fb10db20004038929129f2098494086d9000201c494894f9016e092a130d34100de28741cd95e6849f07ccaae87ff0f4e0d44557424b8e0229320e2c4fb128902de0388671000101c60058001016e01c408ac3af050d01c612580b700e235440e282d1022a056c1c98261068a093a130cab7273618b4558424f8562571c549407180e20d2c0008111063211d41c58071049607cc00596730c26180c1278261165a2c94aae86ff0d821fcca158b290f9604b43138ab484c30ac4ae38b0c849f0444000800b2ce6092c03882d1063211d41c586130c060434130824f18fa30f464c856b0d82448406d8ca90e7604b43e584670c4f101c05a44758222534c05b447387520a1a038c24b0002002c088860f0dce4d0423a82d127fe11cc1958a9d2aa6020455f807088e704343138c8100ee4d541c9815b029e1afc39d8795277a0db2125d4f9049626844c78d191335092e16894f9049626e44d989b12bcd092e05b94f904961b8436c810d08e60e2c1308a190dfe4e62130c0b70dc21b643808261030d0c662e7811085a3000405b83a908e5092e9a089bd143a0e64af341c5949e0ac45254115954e) (ReplayFast.packedGroup 6 0x148c0ba83b32689557617e82ff05d63f62aabc55b09b9551612d9559054d148637885212a6d550e96a90caaa8350b46d055378c8a12a2a91d48708b554465bb82b1172554361a295c6a75b0e9c9d645cbabf6172aa80c65915dd53de91d84bf20c148ce0f88537246553d62f6837904f5537e29084dca9b3026cafc54d594be0ad44c85429a8520f92a69cfe905de4082a66d5bd1399330652182b71981284e15c8a1294af4d2408c8a56a98b1b543274ac195823fa2a5fcb6516ba2b8479d8b6a937726ec1588b0ea55f4c0c957881c997f0eb49ab4b4d8662308250ecb4d197e0aec15c8a1c997f290415b8cbea95b2fa4ada8c12a94b28a45cf82b71945526e15d82bd1721320e1cf8c82a92b2dec15a89d0a8af19ec1ae54558e1652b2a22c4bf20dd3dde106805f07ea01147bb541f8ab6137a886d10d055a0aac509510d985e0adc4f94a1b8b32443241ac8351436507aa14c1cf054d286e15682ab1435507e4fc82b718694546891828b22a1507630a800aa8330a1c04e828095632944558541186ee4a6c98c92ed26f9503e96d92ec8a270574289540d9c6e51143fb540383f655729e6d3cd138201ec4c953cd80f201dc52e533d8cf6535299bc5190f314436133884c8aef0e541648817234215da3b9c7730f060b0a7c9c4692be53a26118936100c24b12740c469083139c628c84a89cc30bbc17e8301202d393611082a68e8f04c43a38ab48313056c1cb81889c7b184c2098480852f0a5c976451383e214dc99b87e50a2538ee12a92069c5f38bc4e982bd173138be15c82bb143d380e1459574963b59fc9dd8b1c9b4f12ecac04d739b4e0f241e5830105de35cc40a8e029c4f0ebc1f2478f8ade515a185c5930b161752166c2c90fee1fcc3c7879506d60b340de8259061608541514e21892a53d2709c64705bd382e256812514a90d9e0ad83669be307fc9e64dd9828619ec97683291b9708841af416d82da12742944c77a58e049a565cc770d011d461e181310ea12b0e6888d0b047e3622560c4bd220929465658a7b1b9629446ec8e0b159a1c2c5608ac9158e384c37f8df5065651440e68df114ce26740f693b70fee1eec93b8ac3158e141c03c93070846198cb1b4ac19c162b343858dd91be2299c6e58a51133a07b437e82bb158e0f841958e1315824edc36694f69c2714c429b8ac50d1e1ae2705cac71be2299c4ce8dcb14a2150c043850700f23d2c7a0844d0bae110c2288f330c463d3479e95871d3d37d638683e09bb30ebc6ec8acc9be32b1c6f88355153e19ac1959307133937c6b478de3875e34626ecc6591595372e565933b2d19365e11c823b1ded2816502910c9af30ad430587031a274cf463c4a2193ea28825dec6df09f52db62cb858f0ba127fea0780b284bb16442c485d0842f378c68889ff1a2608fc0298bbd1ade37d471e82171b96178c6bc8d970b5600d4109875b257e1d9c12e82c9043127fe4ff8de3042e35e41e483cd1bb209545b68b6e9bb3365c5de8d6f1bea0b8c7054b6d842e2ef46b78df51bc635e41e583cd05922db25dec217278a2ef26b0c469219534de06f80b0842f365c6f18d611a6e376406f8d1313fe085c1e683c9290e389c71e8d112c621d6c3b392c1224e0da4710845f219537666ec89ff9bc6344411b8d96842f378c68883cb078e37c415682ab042e27fa6f8c3cd0792521c7138e3d1ac234dc2f08de31bb20ad46cb8ded8b5651ccb184dd99ac234dc1e683c9290e389c71e8d972c6200ec6d8d5890ec535866cb8df11b62384a5dec3c91bc62ef46b08dd905620f3413a8599079609cc01182df1bea276416489d69bb30f1c5de83cb17920f245ea83cd04ea1664139802305be37b26b0c3cd177a0f2c5db83c904ea1664139802305be37d41648bb8977b378c1e483cb079a35e45dc8bb7177a20546f64bbd9bb2384c1e583cd176e0f245dc8d61177a37b61648df4977b1b941e486dd07960f341e394291c5e0edc1da84b90d66157c5de4dd9879a0f245dc83c717761b9436e838b07221ad45e34dc18046004c0904db18152526a6bccd110516372a6a3c1f503f2268255fcabf1ea605fc7c94085810a36c2517c205145d02166a380851c76113c7384d218ade15c49e84085810a393469040858b62010c6a385711ce211142438e610c4637b474485e10bf6204c3b282131a0608d40428dc09a8f35e471d940d0b6215c473884870c4638ec6a38e8908b64d3ca7587ad1bb24bdc9814d79a80634846bc8235009237b4041823700ba37026bcd4111c760c046bc94271d0150561298ce0a823351c01d85b104261d8c3d883ff281b12b42838e80a80750347309403088239c2a06c5af1a8e50341228deca81b024c01d82130ec61cac05880df1bd9500e71d8e4d8ade15c420f93d11c994c2e07784b90ed318ec249425f8ed2097a369c6d30425127e63c930b093d4ffe1d2936aa7ab07341f3461d879a187437853d18b7e10529ccc17127314f361d694509653162c59448fd886a23f29e0c1730d360e129dec5bf28a94e860c98122a73305b4016538f887657629bdc7090ba14dde19f9610a683075c297533582e65042349c6930d2e168a999c61325854c7e3b29630a61b51b42e885bf09014bfe0099510a5df16f433985a2a5bb1c2431b528380925122929c04f09964aa28cdc4bb1cfd)))) (q (q (ReplayFast.packedGroup 6 0x1ffc0c48751111506261fb83f902ba056c478933511c1057e18689030a6216742c6859b0b2a057c14f964d119656d447580c903da510c3fc87330312039a14fc30d119656d447580c90ad607b42ce858d0b36165406f964d0df2510c3fb87ff054a4de4b28829f04865174476854f11e205743a888dd2b1e1f7214fc3f51d9a102419d965a82bf232cada88eb0192240c0f6859d0b1a166c2ca964d0df2057c0c4c0751115009e055815506220c340bb802703120cacada859d0b1a166c2ca964d053e1f9c46e964f25fa594214fc5950b3616342ce964d11ee07b429888cb05760a7a0c4c177004e062214fc59d0b1a166c2ca88eb11ee594446580c9107a4d320c4c70b0b3a16342cd859507ee0fe41f383e103960e2c357852f11ee23c4b2696510e0605740869232804f009c2cd81892af237d40e783a504f24f2a0c4c59d0056166c14f87e705b6086c0c4429f8e16009c2cd83f707f216ec1f283a50d5e09e414f9341279516ee30a83cd039e074c3a392ab0de20c6c2d0431181561c2c1d78de307ca073c18892ab04a2055a188c0ab0e160ebc1f281cd1bc60caca418155061a07b429895b50b3a16342cd859507ea0fe442c80a90aaa156c4038565062203242dd88a1114e294444a88410d121c0c304934d07821a1a2ddc5bb12ce25ac498892102ba1c0c1e090788b77043c2dd480783da257c49a88a512d215ac06483c102b6201c3a9947690b30454055480787ea0fe40988133124a377c4b84687913e1fcc27d866310050c461fa83f9125e257c4ae889b12b22104087895b2b7e377c48f430d90f200842ca83f507f20c3442c81f1062221ec42f86871106378c1d7832b28a2073c95582510462377c43a927710fd1a1ea41963310d10c4643f87030a620c3442c81f12b6a21bc9db87fb0c1215ac1fa83f9062221a41e0885f0d0e201c335866910ce377c43a468787ee0fe434186870d12220c43b870b075e4c842974311a906217a186c87f26761964441415581560554ab1870d061a4a4442f430d90fe0c3442b87e710b60d4c1fa83f91bbe21d409988790dfe00ac1f9801910b24e3443881210a0a135a186c867061a21fc335956310f21bfcada886f0ad6167401583f507ee4cec23c885910ee14dc188838b2b9a0e9443482c9233e476c23091dc862321e437f9451039e215c95582150622551a186c8830cb221fa0aac0ab02aa4cec18646198c32261438189888c331bf437f897c861b22e430c95630b361c346f8830c91731864ad883cd0b3a0084013859b0b2a22e430a870d1be24a6413c869d19d24b14118831b275d22e6ada84871665186630c81ff07be0fcc1fb83f909ba068c22d484b83fe0ec49b44745931624f44b1897b131a22b449586090dfa0f040b0856b01921a240f9932e8c334cec4b6430da53206261288ce882ab02ac01380191686030c45c815502af16342ca85d482ab1f9c0f69483015256d40ab8189125e24640648155127a11e41868537126505562b294430fea1ffc34681550716186444a893302ba1d420aad1ab2a720552186c895109624ea0c4d483005616743f382df03da58cc1c981890a6e54e43a2868d0f2a1fd440b93b70dfe24a20c4c56503120c34495418988f2378c49188a106564bf44bc41578fce07b4a4180a9126a249448e898702ae06243a2879505924c8a48ec02b07ee0fe423c83af2cd625d4452810d0726566a45cc8b90fce22d4467c8bd118a186c44348b9ab6a22e40648b4301520fd41fc88af117a07ec03c888701c61cc415287bb06764f3c45a8ddf117518661fb83f90c32149c0e586d507c9226685982e721891e068b882ef21451d1e013859b0dc21a4413c92c4853f00ac01080270b361654674827902ea08c49e581cf03ca07741f3831b053d11e61fb83f92971055649981550c31108e2b5830d8592231c0158019115a0484098810d06620c347ff42c185921d1a10dc70b074a4c849b5415782ae196446241578a8604d632c89848157252c1fb83f3015621b422d80a92b6a24fc06495b71dd22552055d5bb015502b606088e8815714c44369585129607ec45b80ab0e2e51c437989572b8a4eda055c53110da114410d80ab01be5a0401583f300320fe42ad812908f22502055d585129621b40fd95b5127e22dc40c87f90e661fdc3dd82a50a62114410d80ad0156188c064884f05120fa41fa83f901ce226411a82c112aa1e0437f8423279e10344a287111bbe055c48e83c3026a41e244cc94b119e56d449f83f507f24f3c4a28ddf123a0cec44c421bab6a24fc4369585129607ec064821b119e01e407187330ff215ca10dd5b5127e07ec31180c9051208d44aa86ff2c864edc3fc8733251e0b043c38813043617f4ae1c69f2d01086e1f983f504363efaac2c86d129607ecae188b72b9256144ab94432b8b1fd4346854307e60fdc1fc95c508ad56164a6870307e60fdc22a84570a6215542ad80a9128e25040ae9584ab9356d424355c5815206244969335128e0e7ca9c55c391d203041f983f708b656ee2b0855d12ae197c4a055b780ee2262adac61f07ea0fdc06b8482a4e749cc25a9246ab67184c23d55b182d218624b2c48508f524861fa83f9026204cc49046bd81ae1af2490c9211bbe2592ad6c2fd2161566e81e90450a164102a5fca3b297d563624295f2aad7) (q (ReplayFast.packedGroup 6 0x135cb2789850e0e17644b080c9237616ec48a8953015a23122ecc157130a1c1c455887f03e656d448a85790b77055c43f82b1130a0f3c3ff87a72d064c122afc157130a0f3cb4195c689af055c1c6893a815b057429b80ac88470434313415782ae00ac211855f0b760fd41fc8ddf0dfe0fcc2ec8131067e135c08395568bb301dc43345bb8056055c1fa83f90846377cab1855f19e6057c43386ff07e60fdc48f855b08b6032405496428abf055c1fa83f90846377c42b860d11260ccc983433d867a4c1a26bc1f72ba9108e3a9859b0b2a108c2c6859d113e055c01583f307f201b4af287f7054a14142ad84d7020e0d2c0a74157884600ac4b888a507ea0fe46ef8925067e04c423c897510f207cca9a88790d0e159c3a2878b0e3e16ecab78161058e176449a40218abe137200cc0210032055a2ddc8bd0e8a21e40ae86870e3d055e282808102ad11e62a8847888470874206429f86960a9417f814c805700ac4c6840d115a14141a583f507f2377c49592fd130d06261d18422826b0e6c1a284908057062414f802b026a16ec0078659118a07fc1d694510eae26244c287cf12f207dc29a93b7267e21fa2ddc135053e16ec1cd8659100e231209ac29f0b760e7c0ac81348b770fdc1fc832b2d0619644558cbf130a231437c81f7073e150c08693b70fea1a3431387510b7500ae0159285004e223c1a58914805719644558915004e1bec01548078f9e25e44c285352b7900ae64687a50ff600ac46287cf130a25e429a93a4805700ac1f9801907f205dc0c3812127551f7609995488c1b16742c6859b0b2a0fd41fc86690cd6227c6ef8892852b183414a47cf8aa656c23abc6f70dea2622343c0c9018e1a1a3a8c397273d02b60f893b70ffe15941fa83f920f21d4409980ad12511d4e28281568e8f1c2c7134745877e0f1401389108e0b0a1c14183a104f518be38282b30c5d1a1e4af95b5122118261ce879128ea32322ddc93b266a25e22d0c1db0de108e611c8243047a420211cd0a104724452239c767022d119e15a912688531f041b4442382ce0e02206c1570042006404043e98b625382188c2ef23850716971852682af0fcc1fb81c5246a165492485e10b1a17443118157046a3ccc86f830d806a16aca39821285d30bd482742cd8b721b4a0e2c2e907ea0fcc0e295f7059a0c340aa8311083e3b9408b87670eb6340a188c30d07ea44bc1fb924d07e657dc2d882cd038a16342ca85d10c4606dc2f094731a050c362c68c9707e60fd4afb830d083e0bdc8fe430d87e60fd4afb82f71e350ba61fa83f30b3a0c0c01582db2bee0ba41778f0c85d30fd420f859d060600ac16d82ef23b10b3601b80431da907161f983f510090556b09823715f505462d88212822f16e43e740eb8dbe1ad2056cddf12e5003e4a595c312ae045c23c894701d602a4013800f129a242c43689770a6e02b445b411781d602a4007894d10da009c485853112ee252a075c94b168621b4007894d004e242c30588630a62535a007c027121621b406395c312ae0f141f983f507ee0fe40a881c50ac2155445b8947129607b40ae8567001e115c242893f10321fcc3e5871f08ce04b4204894509f6198c4aa86ff26e224b423988e8801f21b40e282cd1282188c054845102aa24fcae18957129615544a385670ac222dc0ae81ed0a620544013890b018e0f1442783e907e60fd440c87f30fea1fe43e5871f0d1a1ccc2338465030a038c206842901d6045c036800f149e16da0e2c2cd1282570c4ab8151004e242c43680c7078a0fcc1fa83f707f211e45a18455128e02a44a584850ace07ec299893f015a22dc2b9815d20361fcc1c587cb0e3e516c233812d08120712166d5c312ae1c24436855b08f22d0c4a380a9129607ec05688b702ba14dc80d838b0d721a441c9892c82bf12140aac3f507ee56ca0a8c02712160fd41fb86030c1618344a68965127d0526346879081571a349a1402781560554013814902a2057c181830d0a6256d41fb83f905d2520c65f933b25220cac36a86d929621d1432c8989130a24ec3ab934d072a0b32174d33b12060a7e32c88fe82bf0c340a888bf117a1c0c45e82cb110d054618188cf0e1a166c0ff8df1253255e467482510b41052601380ab02aa052414f9417029305240a8933b118905460a4830d03e614c41fa83f902be377c3f3933b117622bc1a5813300ea054415287f70aea22f20afd33b116905260a4815f0cb2240a0afc8ff0293520c0a4893d0cb224ea0a4c59d0056520c16e81490fce4de40af88c5131a23541d683951e0e0bbc764415f8b3a00aca4182dd061a052400c87e726f21964463842311ae07fc1d681a50326049c03a96c505d105262dd892a804f02ac0aa830d0b3a00ac00c8177004e057ca41829f06220b740908423029216ee32c8928829307b4ada83f507f2377c3f393790b7601d446a88d1119a234c1a5856b01920f040ad810d029116ee00c8177005604842ce82dd1d55108e49587e726f2330c46b4311853e057ca41830d2b6a00ac2ce830305be05dc1888963084624f2188c1ed0a620c44497856b01920e7c19885bb02ba24cc2a789352b9624c22ddc13107861d4c3c8431183da14c460f429f915a062632c88aa82bf0c340f695b50b3a16342cd859511d6240c2b580c902be1f9c46e964d2886) (ReplayFast.packedGroup 6 0x214e7b483011f051b0671d8f408d7f0ac415b8b768c5b0ddc3cf461981de12dc1f8459d911a04f427a453b8b3a18b443288cd003e005c29d835b01021afc33586190d82214c98388a28d8301dc42e4619841e00a400b86188d7f005c00f8081041e00a445488cf10f918b6448820b041e4cf4466801f002e0204012838b0c5a21ac43e88530d8221ca316c025071618b403b8897115222740fc86be8c5b060c45e82b112a2250c31692771291224600f801706aa22da432c20f0052007c00b88651176224404088cf80ee18667558619024122ee0c1892712360ac41ad88ba919b007c00b832b116d232e7b882ef1f3d23261809014918f1a3cb0a4881826654523a2c15d0e892176012865910ba2202462d33d06b522ee45d83450696225a30cc02507620eb430c48bfa2da0bbc84e48bd841e22d245dc20f1173424c1779166916f020460140e583f6039245acec305de3bd220ed33d083922ce6c892b1288121761d7885c915f0ad430594d6915b1fec63c48ab9ffe0bbc7eb46198c322402453c1d903a2312a452c0672aa9228642f81ac913f02942f7827691370bc4854489581aa00b2449c37708fe57ca447c0df006a36c456b488d89e61e7c33982da8ee71dccaba45978b2e17042df806b0059222e86f8ed5006e441ca1690f091134d6c2259334910f0a5caf980ca910707cc03b9327166921fe1d981b28d5b013c07c84cb024d170e2e18c6e801f003c356487b801e286a349c00f0d2521e600792ee90ef003c9cc4875801e2d4a438c00f192921be0078adc90db003ca0d4869801e51aa433c00f2d25185e007861690c7003cab24605801e1812112c00f04492186007935290bf003ca3d485b801e4e42406c00f10192136007884c90b3003c992468b801e1a2a42bc00f2541213e00792a2805b003c01645a3801e168a40bc55d04990e561ca881690831a942fe483d85360a0c0004819a61217f43529236900f0bc4848412b82560ee2148c29108ad16860ec85a08b77162c2dd407f83f201fa317c60b0c5d0cf6335833c8f9f08dc6cb406f8d1e01ba24fc1fd093d1d5e0218d0282a3010c0a847538e0e2a6a3a6cd0f15851d0606a8e3c8d9716b46d346c38e1a1c5a343c1fd1a8d0fce04e83f28c13003c1448183274d17de1c986ca8b77164cb02442f86961d021f2c33327e10f8e0f89484830f0d0c0c34159873e05621c6c1eb28410d962d592bc85830e349dd429188ba155c21f428f877e41cc84982411d850a362d485f6804b182401281238ac21aea03fc2b107b100965118025041e083430493950306082c09188df116223cc0ad81f105821b0c887836505220a3c16488db051a23941f1807f11910b06107820d0c124e542dd428d8aca060c1e2820f04161c1c4c087a50f42072434388028247060c012828d041e0834304939511be22c4479815b03e2159442e820f041a18249ca88df03060f14158957711ca0f8c46d82c111110096107820d0c124e540c183c5004a005c217870b07ca288c42e80c303d2222446f88b111e6031c0ad8565024655dc1f188db05830b0447d412391621824014820d002e44ec7c6818102f6451c7fc855b024510be107820d0c124e540c18a2311ca217421782b122751d1629e87908d87060c107820b041a45248b4828b223114ee105853b04ad18b6316894903ee225a343c6632a65189e01e94068c13182451186198cb223ea304ca2312010f8e107820b06aa0c8c19086d7039a0f8a2ecc1ff28c901fe00f820b002e4254887807f04763be22ddc8df072622c20c1c1830b1f4dfc106820b0dc21bb436c92f5079a163c61f459b8416083497a458d819231ea2afc54327b110be458838f11bd060e46c820d03060a020c4c10d00ea053a0c1d673085e245c054858d11661824483815b0716062448481ef0b361e943a6855f0305166e2dd838b03122424248890e885f163434f8917116606241dc85d9085e24322c6c90f0b1a0624484870710c20ecc48b859b0f4a1fec8dd460da1a60bbc8e64609841e08341d493948bb30624484815d0a7a182444645bb831224241a1888c8b3706244848c8d1119062646c8189122e0ebc511418991b2062445983ad0b1b0834a254189911a07ac2cd89050312241c2c68c1e8b37166c1aa859d8b1e165c2ea459b841e082c2cac32306421b5c9ea458d8a86243a2afc10d11190626107820d0312157c9ca891711660e7c1078029002e2234090810d1cc23f722afc3a111b110be0b9842e8a77005c00f808082af055c956450d8b82094c9ba44d789d24fd223cc6c925ce016c02c929c88eb14ec2a2854119f5119655f93a2885f083c106869b0711103641a8b5a87f3050c33d962b0f3d0fdea52949b1426272a1fac70708e90fce13e883e877f365c502415f8b7203bc5174157a54a10ba056c7ab25c902ae34883a9270500ae3539224804f1bf49bb401981561fd2007c00f0a0e1032007c157130a0fcc0ab802b0ab60fdc007845b015221fc0af89610d8602b40138915018e0f1445581f308f225e42b383f507f200646ef80771252038c098872f0e661c7c3e587f908ca14342b9415f801e057c30c400f82ae23fc015855b015a003c0ab847912f20fcc1fb83090d22116c49d80a9018223141c98fb6815b055c43f88ab005611e44bc859d0b1a166c2ca83bf0abe))) (q (ReplayFast.packedGroup 6 0x477a488c301207d243e32382da8b4317ac21f45238a461682486c6ab0bf9242e90491e90d56482a484c5a70d4a22ca483c6930a59057e1f6815e920b18ec1724801a36e46bc8d19115236a081435c47c3a5b64f8c69d46b98b4e17841f7850b0c7620042c287c30e321ae20afc63b0b4e024c01c85e102bd240e37486b307920ee2480c30129a523fe7b890c502fa3f6a47dc43d0a51020e2d988fb00922c84220848301aa020a47dc6132c0523de0188d3691e73c9c20f922291e3034424348ed83ee01eca0648eb8dfe07ec03c94309137398444d8fdc91d31b5c37385bd1c55239643c960a829305243fa48e1a702115a46fc495271d05be137816f286e4b1246ec37125b5236e30482a891b3019403081e691af040c32694aa8c3318ec30c48d5831e079a315c62b096212ec82646b78d220e9435b48d3909e047caaf48d192de09e2467c0a303cd229614d969e810b021445245c3810a170a450c085114111e60428478919b0214a6c4521810a148245ec0852a6d22de0428c76913b0214709461d810a1872448c08519712236042954a91030214668409b810a026a322c0850c8921f60428cf490e70214ab8485f810a4c4a323c0850c8d207e0428ad0901b021442f47dd810a4ce23b4c08510191d66042920c8e37021496546f1810a4b1a374c0850de1079e04281e68dc702140c792ca8db7021445284188ba7002400280b080bb017412993f88aef4c3c984456f8b2615ba0aec15d246515be2c585d287630eb41af41e19506186c5e74085aa0a02120e9c607034e15c2042c6db1aea15bc0e98085034e0ec4a8e857109a607843718e48876315bc1d881d3010a1b6c7028d7501ee069c2bb46db860236aa2b7c1d3010a15bc3748d950602357c36d8e188dd30bf417f8d4f03a602142b78dab0db7133c280460784a2530a2c1c091040e014c2c1448b86e20eea1d8c2eb058e0ec4245887c8b071c6c70145718022181a245c2ef03a602140d381d3010a4d7c6d543b1891636520fec4cf2ae5079696087d30b05074ea8281d283c315bc2b8841683b70a1c141826b0771074e0fe86db03a60ec41f386e903c20c9c54e81db03ca07840e98c9283fb07f42e0875904a6174411a86231d0a34746d5830d0bc2178ca97475983fa4e4a376c24506191b8e68e841f1c6915de023812087631b8c1d882512a0a1bb40f28577062620549b0952b112115dea8295070aed07f60fe85310b1616cc43946e3aa0a07f429884df076207f42008c968adb0c4c1ae449186060b6a245c2ef05fa37ca1d8c3b1092207f4245856d1a4235942688e488d73341400487688adb15bc2b893d11c49122e2bb81fd07f60ec429882ef0916541426a448b8ade15c4a7193d11bf50ec62bb84910ada54141f681fd0a621354439848929c618e41d885b905de36e21d8c5af03fa12b41d8881f05de37e21d8c5af04061eac3ac82ef076217842f1848b29d6371a2b6c1fd0ada35fc2688e848adb07f41f682030db61b8c29886b30ade15b42b885ab0d7213442618d531ae21a942dc863b0fba32f467647dd9ae2142c6b594eb0fba355235cc6db0dc614c435983ed0ada15c43528dbf1aea16e4a768e750c761ae465e888d29d6374c3eec5e30e411ae62b7856d19da22342208e6c8aef15bc2828daa8923041c24894e310f9124608381fd0a6215bc28284d8891715bc2b68dfd1a76395a1d8c56f0ada382469d8e7c849b1d940a84211937e26dc29a89b883fb1b6c37185310d6607f41268211168109362b68475049a14cc29c8b50849b15b423a8b4b0a7e2d12108c1fd0ada084459c8b3a842315b42a1853d19b507f61d881fd049a14e410885310dc61b6c0e981db035a03043598c10876308440fe848b07620ecc32d8c0e87634c5c0fe824d0a7208442b7889d0a0239d2126c21109160e2c29881d303b615b460280c1075a0ecc0d68cb10ada33ec37d81070ada15bc6758acf03ea2202108c1fd091615b429f85330422093460583ad196d09361d983b117c508460fe853309160e2c10883b32b8e15b41a18a7e842307f4299853f09160e2c2b695c706862b4a0fec48b071614c40e981db0ada08445f980c1075a06b464f81070ada336c38381fd0ade334c4408ac48423122c1c5853103a6076c108824d0aee2fec06083ad035a329c248834315991246653856f19b2041c24887a3054a1f7456645778a621b8c36d86b2849b2fd41d98ce28423122c1c581770a6215bc0e981db0a6a2fd466a80c1049a0eb40d68c8719421ae42bb8c67117a22dc2b7857126fa085498b88cd1c8e34ac722850b1c860944a758441173a36146e78e251ca20844a7f48cd8ade33542b88409198922f60f086e906520b1c97887950f42323456348bb84a20d7a45bc56f19aa15c466281e10dd20c9c10a84091b791ae61a18ac6891714c40e981db0ada06c406086b90916228c454cbfb0a6a2fca451c53f0a66302a245c1db0a62074c0d880c1114615bc2b68bfd180a122c5fa48a38d7214c40e981db035e4c5c0d880c11c2e39a445184451cca1aac60848a38ada301244ec56f0ada33c467d848b19c5225e512853f14711ae629886e30db61ae2448ce1905fa36aa446ce5b0a1639d243ecd8d1a9e0bbc6ad487389be533c26a486b975e19645d6451d8a3a537a432c6f92855217685a83012049) (q (ReplayFast.packedGroup 6 0x348613e8456939744344e548e18b32238268ed097060240125c8d1b7232a45149748f9a9397272c5c84add95ba4d724e5c9cb05622dd268dc457087e343e2a7845c8f23056c3c84d0385fa0bac8594cff864a598442b461d8c3a082c1904cf5850621b413d4cf184863bfa676cf17048a42fa436c28306e20a1a125c5050496377a297d66110d9131e29784c7120d33ae8fb91ff083e3c72671d1f51e36107c8fe4cd9953a481a669c3a904f50e1e85b9173048a3c4216ac02505aa0e1a07fc0ff03cd3346a599459261132c665891748ee70a2c3b944a185ae128416c4c838cb2314a16ac26b05aa0e12160c2c11905333642784f68147028c13d4ccb95363c0488b823b2145261e4c3939d0c5501ae42784e900d5331643786e8998756a4acb4cbd87ca1e8a65cd5f30b7e032c20a46778cee1ba2637cc6f2cba2faa3e7c3bf21263b1c11f9074877f0efc3e7824504863b72658d0b9046e447a653c37505b1327e64f917e8b8b17143cb4a9b95363b9c11b8ed69013055440449119222433a48bc5050a0e13146ef42398472245a650c3012001327e78d8245218532563899392872f0e5c5ea4c938d224e0a643c68f0dd131de38086fb182d31be1cd8399160d282e25f84b9243117c636f85f0866b282c5f4833517a1319e282867b0ef5312e6258be9069a2a12625c34f2b41307eab08c1e987f4cf41bb8dde983f0ddc98d84148c5b18b499e4ba38a72301243bc8770a512b9e5d18ae69817129c8334145828a079a577c5410a7e2bba55dc0411ea10d061a3834106922aea601c6730eb1280e30a8a0297fb425c177916a9697212477d45338a662d2a5ebc3f90a092d6e99e85048107020c10f4b53809e4aa4269845881074f1c041437f86fe1ba25a6ca65068a29b25a3ca6f06962ed25a1c01b26c52d06665827484e709d413985912b4d2cee7619099083e425a59cd0950602400a59acccd0fc23152599c0411fad2c86496832495f719ec2824add85ee5882569d2ff2a4d187633a832487e716f42e0861d07e64bd2568c1dd0c020a9a567c67506512b1e6ac8ec6958b07fcabc4a2b94560d2c5a64a2b94562a5a278c4f10dd12b0e2748a88957f295c12b4a9b848a08fc8414a5189b6419c5284a899a3633bc20f8eaa94af170443e4a4f8c8a136a05bce9f016e3f0a4a9ccff0a8614d45a3475987921ba43ac895289f31bac0ef84f88be317c443c4a258dbe2892517d1f91e3e107c9004a2da5ca4efc30c4a2b86662a22512c5f10ce9261628289850a0d051600d814494474bb49fa4a1b8c8a4d9a509c439258528169a48a57159126e6a0792e0936f092411e8ee492e31abc4b849b58dbe0dd4192498d80c208c23c7c01b0f1d262e03b89ce93130c6c374459d836a16724c3c4bf0c55254e34a85a28f1f00444a946778f1e19dc2d14901a9a624049da498589d613724c0c4ad0a0e22f4833497d945a19645154897912e14cc29a8a2c92f707dc4cd49798c8a137234cd40907121a642d14977a6b2116a4bac69317ad25cea74855508b925c635886e892db156c22d496b8342080233cc4bf097a491a33ac6790cea168a296c69310ee14b22f5c5eb0dd1052e0a594e692d351149244145804605124b3c0df18e525965228a3d02b226f24b1c64b0d392586242841892bf4bb4282495d9d2a3e9420f8fa692b7028406c4959819614124abc4cd08b125561258aa892a7007443a4889813a17bc9ac8889087d254612d8486929b087c12d894b84a6021a4a4c301204d0b5616a85a2928f4884792841f242d25166fa85d0928703dc01648078602201a4a0c941022604644c74941933a04344da493f8d161aca49ec6930b4124ee6fa957925ce1ea249ac59905b124ce43b852a926302ec22c80a5050518e631c8504925f1a4c293491d8a76215c193891d125b1b5c3738636921343ec87690f72116142c4844491860243f210fc49105f2087a495c17503cd247648e805b0101247619385bd0ba123a685082ef22dd1b064fb82ab14311246aad821f020e1244220935c8c7323a427d44918922505410f93c3219618e4360830121791b06360830120e91b062dc8205060212b486390c521861ae426190c08923087c9e184cd092118e618090ba89230c04861421f843e2474043825304aa08d49e190cb00da1b044958639095a113c226849120ea42ec7ed90c5218e08142dc84cb0d724302248c4911eae24b481b4491895a13442659213040624b47c28fa71f5612447d7492d8bc200ecb188ded0eb61d8c3af87670e564bdca598845056a47fc8939124925740b426892048d83110431cd02f09a21b022bed2c10eca34140018212843f0bdc9e1821f09a215f4878844121f115f69e1821f0996134c268808704a612b4865910521ce43fc8839081040a12462dc86b8843f021c12982352786432c2be844d08820bdc7f58fe11faa3f8c7f683ed00ae16e42f08205095a1a9442286b90b4e1c844058fe70c7218f43b38fd9043e040c2484929ac62249e98788408afb0bdc7f2457b8a1615ec2be948925721232247d2c10fa63414004848e924b0bdc7f44923909e13d2490c03b29652476043825527862474268891fa2fe0bdc850491d9fae0bdc800491b85ee3f5a48cc5e11bd920068ce91150b722002307c60f0c6d245e8bf90c3046e448a48ad0f905de) (ReplayFast.packedGroup 6 0x117429887cf04ae2b6a039d2070a0a032c28384ad06fe0e2c51a83e30c4609f406087cf04ae4bd48bd824f2416453c2f189c51cc247c40398a5a938b27244e88c6513892b6ea6689c886ff0dfc1438a3486ff095c1bf490b81aa2b6a1bfc90b12de28d45c08507095a1414319863507c6188c0608485088a02ec10087cf06fe3c4c78f8f152cf63b1a1bfc623050252741268a2f0b7e32a427686db06fe09ea126c24d217238f48f7424d8b5200dc1ff942d0f66093485e490ba40e188c28384ad241647c478b8037104a50b43d6920325ee112c48585fc9ceb0bf47634cbd932627a44f2861b13ad2e6e7898e952b0e3c521f1cdf5146a0f8c5c0870d07ce073c95592d504ae0f9c0ff81cd03d225bc1d083af0f9e0a0c382886b04b217ac00d8d5b08b64d8caf486632c550f8e6fa8a3507420ebc38683e703fe02a412b87cf045e291c28280cb10d60f8c4e8861b13890f8e8998077176a0f8c5764073808601cc763477381be1dca51acb810a0a032c12b87cf14692e0612b822e96ff00f452d458d8bc6296a072c0e5139a2eb45348b9b17261c0403b858c946b4f3451a40e587ea2e5c4e480e5280501fe1a08b7f139a2eb45bb8a6917262e04380807f22be32f25bfc34107ea2e5c532861b16fd39b6a8b89da9cd3073c43881ac9ccb1a441da4e5b823a063c042802c893b1274ab34c038a76521c60193809c0b07b44d04a6183f607c44c7432f865e2982146d2f905192dce29e8cf894a300dc0218ec6936f17bc052893d0ced039695280e5251e031c5b9481d9cc226422e4c3011d5916562d9939289b70bdc1738ec488d746f417790b8845f188c704896f136e0d041e78df50e1a55e41d081cf04824e4c2e085a50b66327c530846b09b606dc40295f7045e0a249e58c9b04fa3a62117ccbf0c4608bc00d85710e0a5ae472d821289b757cc9fa83770b923814976446b8d860ddcb4e424186160d0423582410b7a17542d98a6101961654a8192db103a294426d8c9586962e824dbcc951c120a3c6b9917f0e263c6c90991232186175401a80530b5616d42df86d30512454467192070c6a113c4398fad050e26dca7a48f391e6486a72dc75f25ee396a730ca650562297a72dc44508a24c242fe86a524c5395e2428cb8936f223c052920488d70d04235824114c109265cb82b116f509064db82408487090c1248ed09ca302fc0284e49823a1812723c615001d39162d993d29c8716ac493c927042538f62f0830c9c3317b434e4dfb9c3247026f9cdfb1be5385e2df84829bf31214aa84dd3a50e37e46e94cf199320a3a120d17f1dfe090488a4c9f993e33c464f82491c2d0dee285837a9c77120406a93f88ceb427477e824722f50a3e14787cf077e3afa066c0cd22f50c9e33a83269c6b187c71a49618706258271ac0d7055138ae2e08e888cfb2d4c22b45c38dd2170c33e4e27a7c61e62712c175010923f62a788fc97070bf48f44a61970629b41998a6097070d2c5c14e1985de42fa70bceff048e4282709c53d1465382648d93cd1e351726970929b09e613d42e4961c99e333c476a491b92360d1c1a48a849c0b237498c4dfd85ce42426fdc2f705e643424a4c949216d37e617b90949be7430c17e91ea9ba74a1c8b9432f868e0d241974dcf899e4e82299c4750a7e14ca6e3d04f21be0bb48e84d85a6b636120d0c1a1083529662ad845c932f29644cb4dbfad4e437a6decdb121c136e617791ce9b630bbc8e94dab85fa0bac855489baaba226a4b9c97308ad06869a385c2832f06840cb81e68d331a3c184416b82d61a620cfc6930a5506560cf819503cd28963738a2481ff0bfc7eb40fb81f603fa4c3d58b2556525a315c987097a18aa523ca4714d1298e3e184dc948f298c5234da7875a06ca531ca632c6629ba23dc28308f60a1a6cbc86d077136569f192da9acb35948034aa386024282197c32f15452e0e1a38331170524ae1e383db074224aa6c6cca722713616ab383b892372da41a58a5c88fb246c23e4d7fa9aa29aa6bac283050e0ea4a434c878e16321a2f5c89f0742521a2f3c5e70bd535c61d685d8829f04340a74d6b8a32129248dc2f91235359618090989943426c1809008969b0bac17e90ae8e7f053c0fb873e88fb3284849434186822d341a1834b172d11ee13183b882c703dc0b140b588fa11ec62f81cf03ba02d26afc86d05b9355684e88ab8602402a403c80711552e1e0218d5489f313e433b45259f9e05ec836451f8a4a147a062c0c5170d147e28f845a86734c649ac86bc866b0cd419c48e18b2216244704abb807a2aea6aac03b007e3d6a521d195097646d2520ca411aa90abe52182af057627f2521ca43055a31626adcaed175a2ed40628b8c9483290415782bb13f5290662b82ad14813556a4a8bb090c321841534c0b929e1812239d09920e611cc3d5481d895a302a1bdc81d256a5102080c37b0201354e2d58d90801f4dfc007487b8b1221ea2cdc59b10dd329e01e94fe8b7716642dd42258b1e0892426c58f109923ee3258ca691bf1a5c46f417182e223ea0b7c0cf02dd1ade38586b689c715a42714101820255aa440c3cd1101353e01d8c9a9a8f16a49574d37868e58923bcc3ef0ef12c5e33d8b1690d3083c4344c4b856e0fd25b0cbe116c20adc4ef4a3b989628ea16ac16b05a934ae92384bd209d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x322a3bbc777182546f632c8c0ea1673dec7b0c3011ec125ee0fd897a921f42cc4874fa383220482787d3cb131a0a8a786c9e313ca14d44f543ed87d60fb49174e2585de46f2676ced705de3c3a663cf0d05de3b52324cfa305de3dfa27cc8790c9213e233ac5650ad215ac66342438cea090c6764aef95de38945d751c1855a30da8d8c04b024d0b5601182d504f546ae0f980e2a33f0f8c8ca4145a33e46d2051c27b014602840a2519f9e96037c7e74dcf81be3d82683c4b52361321e14c895a8dc70764371498393062522430c0c11a0d163e07a8dce82d7163c4304029805205aa0b2c0b902c92d161d1944e893b154c24e487b878e321a2f4c3a528a9124e2c7887a853b17a414e4007806a00c401b8f7500da49ec7bd8e4509963df431d84ad000a11047bc84d31f02142c24987190006001c7c186b90afe1f142184943841e250a4c0c6d7130101ae008806a8be31b9c2f844c78d26131a35cc4b10d711b8e0e586e28b0700c42c144e387961c6a1e1c3c309c514cea648533168945ae17b91e6980b2ea429b8bac96e73044602853d16012d5e0348256969f45ac5434b4996e62d3c5ab8535169146765f595a51829462e4a4950f1225461e4a49297122545ce53085749f7b520c52041d5978e27ac15a8c14814f07540ee80a694cb29947de51719dae12ec765516f97760fd45e0516d81be225a8b5cc1717a6186c608411f823e04740164b7396e6150c29b8d00a2d32bc415a8b02a2cf28acb1182b52c4d457e57b8b011606127c4d5514f80020a8c5e1509193ca303415e8be494c307dc530429d853a578a175c2eb2121452611080ca8a5f253c11486e70a5d282615a8a089293252417b82f305f23f724a4c94905ff0bf417f8fda97072e0c17982f7219d2e0e5c190bea28f3c4c78cc4b51e3113c626484f0a28b31ac1a580fca1a3434417e82ff1fd144ee3e184d8a1a3410c18090d09c4f389c96d512f86023b0a30bc64d0206185a892ce8d06023a2a807c4bd0962417a7d0c2bd1f413fbe80784bd2369185e44a8617258538be7f7830120e533067178cc11765446693484b920c5445e8d884b920210a6e111829a944f088c3024897912e289a88ac6050465327607c89228fc330e43f08c9c8fe313143f8510f833606443ee45f5802a17d2324c64909e5443618b83750dd143fe44a8480a1ef0c0481c4db99b72436a869d0a307d2465a85dd19107d24272859c3c905ad42be1328a32942700b444a8a12a1532054a8781ff102d2a8e551900ea1330f743875079883e43a283acf0d23a2107c8ec407d806a01f2826cb2328cd298e53184fc949f35cc5275025855e2df45d982b513a5307e635865900e1221699e8c1e8957135462684aa80e301c44424b23a6322c8a5aacb5501a6035c20b484d909a50245194f079e0e141a591cb232be6161cb174f0985de3c2272dc1991cb5341e2ae8da6941f341c5078a3c830308fc11b8ed0816b521c05a417f82fe06047b04c4d989a137a7a3c4b51e8d40868c382fd213910762b895030839406ea808aec941f26f45229633141d341e2fc92810c36493a577caef15cd28ce30482a085370a6c302496592ca2692513ca33144d2dce5b98d069fcf0aec7f3501583e215e27d5cfab20213ffe5da8bad0a862bb2519ca3f0a7228ca7fccff905fe0bc48e54ff9a0420bac82144a38946419a7f3cb0f055a2baa7dbc2bb055a3142278c64509e13ebe0da88069f573aec06f8f669f3f464c25891969c93047c7244f8d83264b427c2c31329212c8e98c95f3109a2c8c1504501918a14027a8c1cf03552c7630492c485832c74b3f82c09e0f1414262841309f53a3e74784dc9dfb193426a4ef58a86291244ac0d111293b964889503169b2d348e44193833a064c0f34dbb802636ea278d0690a3613c47664edda1b644ac11d8f2e814f029c4274c8ba1920bbc8e3464b902a4a5c3258c8a995f215c1944cad995a12ec6574ecd8c8a4db2762ce8524e532b665690e09d0b12ec7424ae795ce2e72681c6d71a052d4693484b524792d165a885391689340e36f86e70ced1836681860c9d7f0bac7624e8f836a226a744ce8905d656b2744d1cb05de4342742c4b12481244648882fd05fe3f9273ed61f186d14ae295833106962f42730c1a7270938962a28ae88343068400d801d1c4938f606f8c7c9c334be442046db810a079c36d80d100593196b0485fc919f02844674bbd802a56525cdc5bd10bd2e0607b888c851b12ec352828c95b721bc988452189d61482532c0df1e690cde543833717d528d65f583f5182127161be8e1892174634352918a86ff050448542418bc21bb2117c07714c901ce12b824100e64a540658505045d09061bf80731bea1c341d082570481093603b8a5284830934120437f84ae0dfa3e7ce8f05163a42295ca7306662a121f1cf3301be3eea146c28d10490dfe0398e09049b1414065832e81cb2724ae389cc80ff176c5bf407386fe28d40728b810a0a032c28384ad00e612141c583e30c461f3c12b828312de271403f95b9049a110c05294e90c52388413d92ab1952075c0ee8bbd0a5509361268b9a80ff1dd4654807e938b272434389c481cb01cc242837f071628d41f180a904fa03045c087cf04ae4bd41278505019603944e28e61049244cca88407386fe0e2c1f18073019a) (ReplayFast.packedGroup 6 0x121a6cfc5431c253246a368e170ba1242e48586a923c53176648833f18b936366c6920f096a47da6c6c4bb096247ca371c1d70dc52cbe0d286ba93672cbc7d089b285c336344d88d9f042e02a4170874d1c0239de25a83e89c03367c05482e11ade0bbc7004d8d9cee02a46cf874d042e012c91684ad096a363273bcd9f042e1d3405484bb24591d3611a80870e99367ea138d729b1b4f7473b4515a91609ea0b0c1610a292e8e26881249147228c5d18c109a27028414e4d07954e0b6a681d309194b024ca09464b82ce192c1c04c8f9ee23a541228f90990303d47d14c4b85de3c12245c48b129120dea378836970f02a41434b398a12367a279cd0309e5236e011801304de236a583c001001d1c762e0828e8e23175c9c9807282130fbc01f82030126248439287270e221c740844b058b7e4fb42c585d08aef16ac2bb87569607011c9534b01ac6216ac2f080930e521d6c8ed92c1191d2bfe00082a295fb15c402c80110dc606643ee4af98e161c24ac54af7a5b64cf2250d2db1bbe128207fcb3905fa03fa57acaa7121d2bce46c8c9895e328ecae34ae1812655fca2c944c9543032c1bb8296949339f41a28343152d26ae9ed829281d71b5c075493995be4e0a251cef3094523b617e900e9163021c039486786b6219c1af431986320ffa432caa107fd20ae7cf84bb1a0d1de68c18f911b1a45d23b7ccc31d011da665c8dde8e5300eca1784b286cb0d946a9429d907e0a7437446c7a80e51646c8453d867e14f22ffc0470bfd161e2c58587295d14960d9852506751a860da935b0edd199612d8ca88c07514c2eb41818302444a28bc2bd15f10f66000955910090dbe129825a86770cec524436b8f560ffa19dc0e7160e196458242b98df221940e18938853f1be40fb857919021fda073cb0103ee180c14f8ae100f60ae44d583d915ee2c1490586ff06a623ac39495e92bca3294a2f840715fa198c36386670cca1fdc3f987f9038606f46ef887b10be1eec3ca87e30e66039c2448aff15ea1094156851705e216b43bc836e85732c0c5828b0103ee0a7c57087031c6e1ffc3d382b915ee1fdc152833b15e601ec3f9879511da101c1a987292bd21a84a2f8afd0d8e06f417883f90bd21aec57a838b06d51ca614f8ae106a62c040fb9276853f0a7c57b8b0103ee1ca458286ff2bca1fdc3fc882b0e66206c57987e7135648cc5784729960a1c2c1e38b0103ee180c458922f0c360d2c579927713561f9c57e916925da032c33d886f0b9e191c3b4429f960a0d0c58081f70ea6571c3fb829f15fa2e1c1e786030cf61ca442f915e853f1d4c3fb95c703ee04cc14f43d9869a312a15cc2b9069a0f62640c2a50266230a63dc0871dfd220e063860b056a220a57cc1f300ee1c041a88c8118f5180e5248b011356180c57c8b028c071c0c00086031a2548ce063863095f32c04000861315f22c144d586ff00ee1d52917c3551492186c579510b8dfe1be460b4b8787ca2bca55dcabb0e06442a55dcbab0dfa2eb2317c4c527b90c665c38aba856715841da425f85660c6431740918122097a916c21707d20b82912c26108b9488e1a591aea4434bac5405219a2ea0fa484951afa3ea0fa48615195a18a0fa48fb4e81a2ea424c8c08aef89760fa212fc5b904bd2b9e5778ae68d6b1c2435d86b508a22b7a738c0871c1113c62df8e8083a7556c8ca90a11ae6074c0a883e923521d7c40292f7148612d48d784f1095a12d48d780f9236e2ca473891a30cbe55fa278c6350c6613c20e9c8092432428417e88e903a6462290cd0a11ae60bf447491890c0e0c4c46b80f706e6004446c84d5033604a2906c56103650c3e25683e8837f06fc097920d19e60c3a906cbb71792055c4eb520b94922c045798b0500ee33ca904c02717a548069008c0c818b2b940628b9889df13bc282498984b6187c4c4488586ee2212901c0f7121d4806ae38be6a3ff1b5ca6250c98dfe432288cc70506b543de26784d108b53ed61d6828684ef17b413b4f9d883e4942292cfb51f3a14927dad0431f6a05f491650c98e06304a366c6cd2bd1403e87b90c892af255c22b4981a01e4462373c6e7130147ae22886baa3d3137c26e84e90f85478e35391b8938b191c4e286e884bf0a2c02b825e9167142c4594c2d8bc230b28efd1dd12d91f462f187d0a3bb231c2d086b2836315840d84ee38db21b8435a418183023b8a8edc5ab27de58c28ecd363100930166028aeca3a332d46fd51cd8b5a4cc28e5c20b00d200b28e4c43f0b32540a732c6b31cca1aea874cbf507ae2f8283ec87909f5415620f90549e17169ca514ebf85fa3afa77ad3e52d3938169f288049bd328bc63ac6a519d531b676882ef1e152c56845907d05164272154d3f5055238d4b4a412ba6b604aa29ecc75162a14f46364697a6b64d6413c86970a4d2dce8ed82ef21d12ade8f182ef220924d6436893519e925ee6f48b728d0f1a1c4bd4a198d0e2adc0f98a1897173bd451e4b6f83d638124e3cb8b16de0ad44e351c7862e217a8e1c75917011dc63b8831727810b4e16985a29dc3275c4f4866b1dc2264a55bc68712f62ada770c9e529f627a25a5cbe305622efa424cb4b10923b2c11b8ee0a25f008c24c8ccc8b3b1e7c2ce4e4d800239345e14faf8442096a754d12f1d5136ae7d784dc8eef1ddc4f44c8b9b56)) (q (ReplayFast.packedGroup 6 0x411c7ee8b01088240f2012c02504fe252c757402584fe3abcaad90031fe609fc7579027047a3f743ab875b0ece0d8c012903b022e0c0c182901705aa015c2c583811a0d0b568018fdd0eae1d6c81d9043204e08f43b3811706060c1480b85bd153a0f7c28281cd2931015e8018fdd0eae1d6c02b85b9204e08f43b394d11ff60e44143894505a90e468019027047a3f743ab875b0ece045c18290170606385c0da84ae85ab0e44823402584fe3abc7f99003204e08f47ee87570eb61d9c1b19047277a021c2df90cb0196117c16a828b1ff60e044a2802507233dcc44f857720790e062e7916685ab28ac8134025a0063f743ab875f25ee1d8c3d8875b2582010c13f8eaf208e0a0414394191eee00942ed85ef207a55fc412842b0a72396a012c0250b4609ec34a82d486c73fcc144825b224e432c81d427f84fe3f72159cc9311a109fe8018245207e05443ad92c105660d8c13f904486c7400c170c24515dd0ace8239003207e09140a8875f25ee188c50c903d08862bbc822427fa08e110c2288487207a52d47ac42759ff6227c81e4273809e543a10bc2631099078e30987e52b65077e8d68f97213a45040e8c03b0b561b1a0e0c2630702075c41b417b82f6344410a86ef03c607040e8940504ae4a0c10f81d98882120a0e8c6ef0dba18dc6b9817b03be1bac2d985d10b7e1dea0e0cd7302f6077c37593c70ef506c60be86c683570954041417b838205ec0d881ab03a237241e68d11078e085c37786dd17863dcc6c386370eae376c3af857725ee37442fe84430d5637520e8c3cd078e077c1e486ef0dba1baca4393f3178618dc242845b04e658ac6b941b182f6070410b83c9079a37846e294871bce06ac9f982751bde34b42ed85a907920f1c3a68d890e52476c1ce8396835706ac170828683572e1c321417b83620acc12c81c11a220f240e881d9079a0f1c32180a9035609fc19d817b05162ee45dd838f1c3906c6159825903820b8413f8def05c234441e481d103b20f341e3828b17722eec70e838f07220cec0d88bc68567070412c83cb05c20a1408382171a220f241e6874d08620a2c5dc82b31ade34cc1b18d2e85670f241e68d1105162ee41e38bbb0b5200f41f582b31b260e443634431842e36241f58d2c879709640e0821703a207641408643015206ac19d82b302f705ec6ab42b39a220f241e683c70516380c5dd8bb9257e0e3c3ad87571b2507060e085450566190c05483c9079a0a0ca4383cb239a1b948e686430152116c10b8d4b1af6189c68882170eae1d7c97b875b258212b41e683c7106a024c2f0872908622ce4abf46e58c8602a41e683c708ae20d410b831907d21eac6d98da1258252d424343cb8dca0f2c1e383591a22085445846e58c460f341e482b30c8602a41419487042e00f411a86e507d255046d946e59a22352c6bd85770c4f12fc6b342b38c8602a4313845b07920f1c1db83c9078e0aca313c3cd078e2f0c37786dd0c6e0f2422188a7076915160e08d57060236220e0c1c11bde085c0e08d890b621d341708d2d007a084c3af92f7020e0f241e683c707d63714a438de70e524f5cabf43eb8b6200f410987630f624d3c3af92f70e561d6c95f8db70a8a189a0e0c2e10dca0f2436e83cd078e0fac29886b303820eda2ffc4ad0bfd0fae17094a107d634bc1778d2687d7085c3a694a105c20fac688820507920f341e391cd0e96069c1da83b905061a7ca4388c11b1636cc6d0863d0bc255fc95980930e42204422f840b0e56366c47b90cb1a1523061f484ad2a391d2e37283c90dde1b7437583cd078e240c3598dad02ee0edc3948283290e39722a2c1ed260655d49a886271b22151437b87510e9623026bdc3011af512be8229041095e0fa27a7cf4f2372037c7e95113875e0d7a7e6c0df1f9902be06f80aea15301542dc823f29a1415606f8cd0a01f117422d848529d13f9e61c8b99055a287a0bdc17b1bc13e8e82a8eb49cb7411470bc451207d344e22690448d13385c7f280331da1007e00d801e82c31a240b04c8783c6344a57ec2e115f928662d493088ce70054897459f8b3e19ca23cc2e108f11a1e3438a1896df07c45b74b1f80c2321a1f6c3ef07d9030e02580c311ab066417088d4936f42a4a3c420d841a26da495c3ad125514860258e5a80d7148450d401f803e01aa30bc2351fcd06261a38188841f083c30b46738b2619ca3f2c5bf163d14460fd92b70fca1a1429a85109ae3155c0608d70992316cc4ba821f088232427cfc8e91de7037c3244ee5809e132c9d84e7d828614122e3c55d0a0d13d627b84f50b8e106271acdc11285385e01a803f1d69334e1438cd30505380622f848692eb121410f415797d62f1c0ab89ea83fb17d40fe46738ce625d229ecb490a7a294a5a1c1d7039e06b259bc11f0a0d2af643c850491132d0c49e417f871605fc0d9c1b306750aa69fa8e35166e0aa21bfc04b06fe454a406c505109e41f21bfce0109a2133c22a82e10332063c29d80b9023e23640258e5b0346518440684c50a0a1fc41bf884f111213ec32586731dc9254e4a98abc84574f2c11585cd0465384e9258f4f083e496a700ce010096008c09080b91c030b8429d8307023e063c0cc88d90096396ca93847909a2380403987f128a60d6a700c53b060e047c170818f0332236423c850506fe) (q (ReplayFast.packedGroup 6 0x394c2b583690f921cb40dd8e6700760c04a1f84ff1ad906ee0dd8e2d038e394c7d884471cdd071e2b583690f8a1c6428c9050837700f476d419d885a169c0ce81bb007a3b6c1ff87c10f5e1fb477681c71caa110c73c41c7833a06ec21685a70f82159c2b48565038e103c2218d690992396466d8cd50aae13a45818988881f00f42d383ff0f5e1fb477687ab257e36bc17e82ef1c36381c96d88dd06c24d446eb41c7885a06740dd803d0b4e0ffc18087af0fda3bb40e384431b5d071e2d383010f82368a0ddc1bb038e110420781070cb9103e0dd81c7089a110472f85491ad2132c2078e588cbb368c1808d688a93071c0dd819d085a152472a90510faa1fac776844d1cbd152622081c7837638a40ce842d1b32071c7188fb11435071e2218e391dda1fb440782fd29260bbc70a8dcd11ba37da0ddc19d085a169c368856b0376071c36285e106d21f24960872d0eca202c2a48d99124258c433685fa8a9311342b583690f8a1fb4776871920a239e46d7856b06d21f24396803b060250fc6bb84ff82ee3b920cec42d0ad615240ce84ff233638e422085191cbd13fe0ce842d09fe113432e84431c5119762b585198b4e44fa27fc6d10ad606ec0e386c5007a110c72c836918fa19743e4866d0eca05446d4419d885a169c3db865f12f206742b58443256638a20cec65f12f210b42d3856b007a3b6c25f84ff0886067428c44ff8ad6110c33a40958ad615a404a419d8cbe25e425684ff09d2067421684430b4e15ac95989899a2e107c72049798f6e1524256842d1c721d5401e8edb1cf203e44c4803d0ad6107c7258deb0b1e38f472f47b78cbe10b42d385490ad6113422092b31cbd1526256842d0b4e15ac35284bb096212f42a4840f1c62110433ad2b31ca9152625d86a50b4e15ac719844125663962207c42d0d4a14c42d380a90ad6103c2a486750882146233ac56b08824f4c2c593ed256639022a4ce230b1e116a207c6a50b4e15246b18d990d4a00ec6f293fb1a2a2b5c3db856b0ad20154122840f0afe23422a4c4410ad6391428cd2b31ad110b628c8e3f085a12b42268e87097a39146be442d8a3238fc2208e630b66024c28c8e3f0ad6159c21687c50e321fb48288e7b24a635f44bc844d1d0d146674185ad0a32393c2a48e7b09d2163c7318e0d0f81163e27484690ce915262d684b50f824144731871908861ebc3658e868a3300f42d685191cf612d4a5390508a33107c69185ad0a923a1c2608519097e35f40cecb030d92011c2c7819d0c4114662b385650f82336c28c8e628a93159c2b286cb09761ebc3f6854902ee05f45818d7c9437110c71c451b899e19143ee906909d6146c25749f3898a50e24c4d5731a3d25e62b385651ab925162b385650d9612ec55247c19c1e1f04ac047df9ab236923aac4bb097e35da35fc6bf17260ab4619465d86d24ac450c4579848a084a0f9c07703e61fdc3fc82a50e66197211ed41d0c6d060e6238a8f13e601dc0f989451876060c62189890a0e25e437f85790eaa33cc5ba87f70ffe507460d87df0f4e3a6c620879f0cf632e411e8355189204d461749c5810a4d8a4a2c945131331146238c4313e607ec547850700ee50342038989004e31043cf8c1a931327cc0fd834b24ed2516242894492f3311c62189f311d6101c19e8c1b00f207ec37f8a8f0a0e0d4c96c879f1881251662189450e1a4b4a4a2cc47185e5434617861325ba25124bbc343065a2a7a4b8c399067525161cd8c4892071e943fd875291b3544c672479187261e42468c5ab27de084a467d0a1236e3e6c8da8b012345233612b8e089123445c44884b1201923267528eb31d7a3a2c5808eba917b58a417788c8916f42147b5908320f641fc2d38c2c908f037c42348a797d229dc5f380271791228619d81ef03da276a44ec87d107d224625e911684570434012417b82f608aa446c17b221d21f60bd88ce89e705ec279487382f62bca42cc17b131121360bd89c4906f05ec55f481f82f644323f2c17b2385028e0bd80a28a4305ec29047dd82f63b323a6c17b1f19064e0bd819280d705ec035474b82f62e020d0c17b03411b6e0bd86da841b05ec10645c382f6170a390c17b143503ee0bd80fa832f05ec0cb419582f606522f3c17b0bcd19de0bd86768e3705ec4b846f182f625e2373c17b0dcd1bbe0bd8a568dd705ec46c408582f60212374c17b11411b960bd88cc8dbb05ec45e46cd82f622da35cc17b11391aae0bd88908d2b05ec446409b82f6026a322c17b0c89191e0bd887c8c8705ec439463182f6191a313c17b103d18860bd87dc8aef05ec42c454582f61c6a299c17b0de112be0bd86e883cf05ec0f34475857a0f5a232c533230a11d466e854319b510c61f482e305ea40621f5d53d12ed0f360f9863087972d74ade8b6482d732ac0b543c9886a1af21e3c2b713d50e5e35c8ed287231b3458c42d580260b521c0c35107a90d8e1c98620860b08f41dc42d5804642ba14eca27001d09fe0bd870d0c2a4aaca1480cf053909d61aa8de2847b05ec3848cc4836711940d941c18582070463740578c26317c71d4025804a40e402b844f207d015e7ee80252072411c7ac80571d5e087c041845f20060a1c11a8253129a58c47f9875b257e4b04701836904e9015e81f8fdd00ae09148014057804a40e468980252072) (ReplayFast.packedGroup 6 0x1c24163853b15b621bca7845478ac24e1206ac0d502460eac2b0897f06f60b1c99d854708b64d64a9d853b04a22b6c1518bc303a5151e2b0933b01aa25fc09183ab058e54ec29d825115b616cc12e8b292a0605ac5e188e881ab509c2b0933b06b6048c0c8819b0756151c1bd853b08b615242b280110036021437588670c5e32bc06a8559239115962b0837b08ba116c99d835b0a9713c448b4549911a1b222a3ce6101d513fe02d86c889af489c17e90f8877f4f3445a42c789ae048c163837b12fe4cec34f817707560efc57c8a3b2126460c7c8803b0b5e074489c935922f2329496443bf92fe4cec51d933b12fe0b1c1bd83ab034e4e14a9d874b0d6613fc0c8819b02ee54ec9c280871c12151c0ee8325284e0efca4b845b2632033c8ee43bf810e424c7408873077d151e0438e090a664b14a6e94970ef2460425d917489ff069c0cd9359190e20fc299801b26ca3824a6e845a89af4cec1af440f900e0c4c23e42c7858e25fc207933b02460e2c578841793ca0adc5b242c792fe4cec09183ab07162f944ed8bd5082e0b1c96d855917c64bc43cd87fb28062fa220bd33b12fe28ec1af88bc881f4cec1af847c86f7068c597433fa18a0bbc8e242779a5619e425d906c8363264c0fb8131067e06c413b87f70aea14c432c89eb26760cec086814d0e761e2c35b867f156909de0fb83e48363276c0fb83e50fee1d4a00fc4f5082d000e31a801f0bc206c400190e1232e188c37695431e69000e00f81b10bc216fc31a862300064b54a9293d12be61384274884904ee43742858cad091e202c8e685fa84ef17842d586ed0bf63cc440588130a1615f2001c5e104ee202c40992c10eca425c2d585bf06f6464c28594ef1a0a117c00195252be62124109437b89ae518c888819d1df509de3119423212d06c62df86330c6a14ec31185b3284e113c4ba93c7046a4b549b193d12be632a4008801b09c213a427692a9095e1d6449f84ad288e09dc0d8837b081e024c2f084ff0e5a204c42244ff89fe23dc8a144ff8062501c47b817d20190dee311837b1f123e647c786a5051627f403b8a9886f7142c247880b108106c60d88e931d221f3c1bd8e9c8363103c75b8ef10b4e1a9401c81b0881f1784285857b091e4bca13bc4e90bc20fbc13b8ed7211e440485190831fd63e04077858284ef37b41868ea0803f007c2df86330c6a188c96a93632a4a4f44af98ca9003613b42578277089e463c91b8f2d225208fc86c85ab061a06743eb875f29ea4bdc486921484ef18cc31a92d527a213b42579363003632a4af985bf2a4a007c203853b0c46116c2d99427278e1d643458693046a09dca23840f09fe10843dc87bd0f961fe459a87530fc2369c52995e5169113fe352840e84ef14ec2df93d109da12bc3459363003632a4af9952504ee13fa207c40f1e7d13fe311836b081e10ce352842d93d601dc543440f9f8e4694898877322b90dae76783011d65007e2df84070c6618d429d844109e235842348f930036018c9e88ca9003e13b425785e7109224f42d085cf26b6111413d8283279a2d7c2e58b58838f288c82641bb80ce0074025818f03321b6a0cec0350476084a057d5f31bbd02b601880ae812b13b42574041833a06ec0208095015a11346a240ad833a02540568d251a9201040dd84bd1aa2110469e40ad812a06740568d411a9201040dd844d1f623512056c19d012a34a40ce8095008206ec265804f1a92159c2b28441089a34f46a28e110d4a1f143f682ef0a9634c40bb9528812b010422781ba808306740e38041095a025469c8e39097a358c6cc82fd2b82385204ac041095a071c0ce84bb0eaa35146d782fd2b82386a020c1c7012a010401b84ff015a06ec222836b1d0e103c72f436b8b5a0ffc3d787ed0f564b042b38565085a151c73186a90866387ca988ddc815b071c04a8041006e02b41b5841f0fa641442a4917686d7025402080370b5a0daa056cd77085a35f204ac1c70376067469c8e3f015a38e2020c1c7037606740208d391c7e38e404a80ad9aa211147144095808234540e38e39033a34e425e84b11c66358c04a8e308083071c2b58041097612d43aa919b1a3e39e404ac6c91606016c02c88d4808315ac0e381bb00823a1c6d78043081e15a2020c56b0b1e01042168d23008210b44a58dc3008a512472780950f6a02b22c7c56b0b1e36d46a68d0d1dda1b2494f87e900be360c3da80951b39163e021842d1afa348c57e86c88ad7071c0ce8d45097613fc0218d288ad3111472f442d8b5a10b22a4c5ad07fe1ebc3f681bb081e3bb473c8e5f1c96163c73f44ff8b5a06746a48d45085b2194776440fa9e638420e3c1bb033a11442218d491a7234f42f08e1125821eac40592e51a4a06746a1819d1a924aec2c08d348377067469f81bb038e103c733842d1c5a12fc4d88d6c885b067469f84530375103e25a840e838f06ec0ce8d3f038e103e2298e2c838f06ec73985a7033a34fc6d2804307fe1eac9608e110896394a0ddce731cde06ec0e38e2d1dda1fb43d787de838f067469f8e6f037639cc2248d511ca506ee25d84bd1c5a39aca138d6c833b067473981bb1cde36940e383011ad9071e35289451c5a509c73541bb833a39cc0dd8e671cd613046d281c71c5a103c729933705de37fa207c5a70ad614643e041c7888e)))) (q (q (ReplayFast.packedGroup 6 0x5ee29d870d158a37d4abc83a1039a073c6e0857102f60a0c45287fd0e964bb4119826720fa3e4c22d417ba19a54c4976817a836f152c22d41ad81320a0c283941d0132509c2e785cd099e116c22e900f270218d4318859f0a09030e1bf80b9977a49f204cc0c30132173c64b8253046a12b40db81ad03ee083caa88f930171083e4f48993095a08d491141f7846a188c04e95f3235e37e46428e6c835b06dc2e78253192e02642e682350a76494c2698adb035a0b1c4978b53044a1214af981f7060a2b1466141f793c632f44ee925525c210244f041ad809e0854220892d2aa2264c4f489e52af6442c0fb89d70442089c97081ad13aa278421c829513b906de2e78253192e026425685cd046a0a1c141820f27ea0b04135870d158a55e46f183a11b82072c0e688a50e961ff423285ef0c3a06dcb134465895a14ec311809d098e134c112846524c63f3c8829275111e46d2232ca5306962d22182c24d028909ae2e78253192e02642e6820f27ea0b041418287095a08d429d8a9d044e53e4aa880b90c6a18cc02784d325aa11042968adb028a089458f807714a60e9c31386951f3d089674f8f3d1daa3d345808f4a841f0a0c143820f044a09ac54e82c1a42645fc7d68f1b218647f4447841f240a481c22091f4844b083c5629579074207340e78dc10ae223e4112851484d714ec9fa95f300d2184c10794671c92099c13188790609083e97088dd25d906de22080b9abee0fa48cf4099817215c404c409d900a06dcafb83e91e66090491a409981324fd405c85cf192e094c2e6809d041e097622284492d39083e183804b0a7600b411a8623041e08cc0c9817b039e55e454e92131e36430c526830c83270a6413e81930a65083e025853b005a03d40798307044206b436b8a2525aa09f437281939bea080204ec023017259aa04cc04b0b9e325c2e6853b013207340e7819304ba027404f817b0be21e7c97092ed1972083c30986350fc90976025853b005a03e427a8ccd04ba121499941938172012c2e78c9704a614ec00d806907062394b058923125a494c22884450be209f41358adb1bea0b0447940998096173c64b85cd0dc6012c29d86eb0326026404e809b028605ea0c9c6eb109e250c01681e725da03e432380d709e902e60cc818f0dd614ec05c811f0187391412982350c4613e4a0e856b0c6a1214af981b72bee16ac0c987dd0ad2030c74c80b704261d8c3af87b125ee3b149a78841248d030e2b581930ad2094c72284f9283a18d43ee84852be657dc2e78c970b9a08d429d8445125e030c2ba857b017211922bdc04b1c8a250ca93928b11e515d62e685cf0a76111449782350182119656d84651d8a0fa492341938ad61214af982531c8a13e4a0e85cd0a76064c2ba80c38036007403280612a32030a2bac04b0f3e08ccab68c9d005915ae1298e4509f2507429d892d2d3a4fd4af9806903263a8c0258ccd01f200b227cd1a92b1a20120c9ce4504a613e48d4969d08ae08f4af9870d0e1210d423b845d0a62158c0c981a702860a1c54e954f1dc113e612985cf0b9a08d429d86230c6a18cc24295f3036e57dc2d58e9904261d7c97b85fb0bb613e42d145698c6a4b54af9844308a218cc7228253046a188c27e87dd036e57dc2b385e1246a39dc9304567816e06dc6f695f68acb06440cd85650dd621f41328e7d046515960c8819b0dd62cda2b0ccbb056228f22accaad1831035602292e72b3e1ea406a45498b5a28c22a3cfa11861092612482b7238113b6122823f1fa910469b1824a87d74be46a943b380460b3c13d43ab862e0c7c12b432d86762f2c5f98be117ea0cb429b95bc86f713b42e142c7a18648449098fad1602481212ec879086e13d206dc53b10b5010602080da839301040e441df80821c7a0b2c0411005048e661921881ab188460c40d181a22ccc84b40d1808600fc802402192fe158406880d500420b1c29d933b0d764e14a9d8559178611f2068c0d10d760eac1bd80d52676048c5e1869f02ee121c0ef40d18d76066c0c8837b058e0084a9d938501aa05ac12e883704ae17041d980d102ca21f421c84830286106a1d9c2c70042035435d938502d64cec0918bc3046a06b4027876e84bb14ec12e85f50dd109760b284ff10f906b64a18cfe82d7066c0c8888d2aa620da091c2c70a762b6a06ac5612a761584163812301aa166c98841238ac20084163938524fd0356010897f0ac24cec091838b07562a7412e80d5090e45ec65e9201057a229a06ad31904b60fac2d98b2a804300842a483b302d60354163933b0ac254ec0d681cf2c8e0a9a0d6c1ad2c8e57aa010c561004215242a383b3075605ac99d8bc30d3e05dc0efc45926b2077a010c54926760d6c2a383b317860eac1c580d5100e4b6c18b8315004215847f784d921d100862a380d50a0e0084243877b0a0a100420885d08a8f151c2a482c70a761d3c2acc71b15b515260b580d5241905ae06a82c72676152409183b3075606a4a9d856525b615640b58b250c56113c4c0416b978613742008251165209740b5455982460eac2b292db0ab2152406a85670042355424392db0352224406b847108da3e1428388008acf113c6aa456581aa201c2ac81230766152406a933b1786035c24390ac8ab3048c1d9854901aa0b1c99d819506b60c5472688068a93) (q (ReplayFast.packedGroup 6 0x2de495482e5002a18d4319806a801b14ec2988adb02fe022ca1385cf0b9a188c28384ad001a113c224892f2016038411e905f20ca416438686a51082142c65b8cfb101634041a29277091d003628384ad0a7614c456d817f0116509c1fd85cf0b9a0b942208485125e037480690131ea6402431d80030d4a169c2f0850b001a401c2058cc881bb17342e785310a7624bc56d942707f6188c06f80dd1ed23d8c7af80030d4a21042858f5d101634046648cfb091e11843e642e59b9e402a0bfd42700b6173c0bf844f0bca1124261829505ca3adc1808ed285cb18ec311884110161f4c75a830105ca3b3a0bfd42700b605fc14ad4bb1d7905fe311805b02fe509c11a8841052a204c98f8ea4852b188c02d817f02fa509c93d84bd0d4a169c42086c710221cac3f7943f0a9a0c0476785091d82110411394e883cb0794392943e82ff509c11a8e8b0b4e210440987652c723a32045c5cd0b9e0a5429d853115b6022c32c817e87ab0cac34383d4811714ec2988adb01160fec5228a3f0dfe10943de87f929ce269a218c305042105fe298853b171628f44de8535146e1a4cab3408b852a14c42e785cd0a76022c56d817f08621a9429d853115b60a54a1383fb0b9e1734522843b0882000c4978305147e0844aaf89a718ce186c503443b8a7618dc38b860f10c627ac4988cf482ff14ec2988adb052a173c2e684310c6a141c20182950a62509c22c817f044f10e4113417f8c6a1b6436a86d70a7614c456d85cf0b9a05fc21d8933060a0844aaf86388877006c00e826d05060a74071417f8a6218d438686d50dae016c2e785cd26c632a4af9801b01c6095c141832b02fe2794ae389da81170a54045406b80d61c8436e890709d6148a045d427011614c42e785cd0a762b6c42984318a6214ec224892f060a08440608f0c860b367c51c8537147d022ea1385cf0b9a08d4018843b0962022c077817d01661c943e98304841b1384a40408b846a119405486231fda16bc6db84b31ffa1d8c3af872b0f0a02c449082c3011610c41448441041911968098301214910eea13910320d605f42d7963c886343d4180905c87f3427c06f8f7c865b3eac18082d2860b18ec10e83f085a73e0406f90a2858318c46af4227844e0a562618506844f4b4c384870d00b6173c2e68227050609b414a825106b614ec5ad85070a0a255c2018741086e0b4c016429599860332136c9e904d719644f54227a84e173c113825b192e2b72113c5cf0b9a083656f892d01c6255c28340e3913e4e042f78cf50c9d016e02d892d04a609542e7853b25ce038c022891d0a0e14142ac84c5092e216c3fe8a9d036a22f2071c25501c6252402d81f7a84e4892071c5f501c607a602386c9037f223409040e380b6095456e405b8a0a18d431985f504a60954065890f00b606fc49d847901c506fe28384ad04a60954065805b0c6618d44ba823503d22a740df921883d317d40658ac50a5607da02dc6330c6a25d412982550b9e173411a92e70bea016c14185070a0a12b40658227090a083487b80e315aa1c142ed81e904d648620f4c62305ee33bc6398b7f2169038e54e88bc80b7141460c805b0a76114456d86330bea011414e8fa90c6a25d412982550b9e173435585a3018217d4065890f18322bf402c805b01524b9c036853b0a0e261426e88df0eb212240ba81e703d222f45159627018e038c39787330fc61fe413682950a7a500c5a442958ae631741a5964919f109b6529857329b509ae141941d0bea14140658227117a011c130829d1806116a113c86d0d7106fe12a863504a650740df8ac50bea141406581f78c4a243c45e41bf84aa25d431a8253283a173c2e681f700da4b9c2fa85070a0a032c0df82a304b64aac43a820d03ae073ca12896d035907de03686c900be1e3c28387f1037d029e053807f2be600a412982350c46111413b809c814f114403fc07f2be618d4a0e80290b9e094c2e682350a76188c2b385db0b4618c4480407f80fe57cc31a80290b9e325c12985cd0a762b6ca0e80a70a7614144c28759052d029e22d941d0a0a029c1068282814f2d3c2958de880ff00a412980512be650742e78c970b9a14ec283850507f2110c4b6855d00fe1b7cb158065014e04f488a81ac80ff141c2ae844312da12b4af9850507f2507431a80290b9e325c129853b095e19dc2f8807f035b14ac24588bc80ff176c11a862304ce09b449a807f2c4e3aac2188966833f0cb4af08a2082f7037c3ce4123a1c6107c76c407f92ba28bc6f695ee80530264014807f01370dfc283407f8132141c0148099284e173c64b82530b9a14ec2678adb0a0a1314267809b08b601fc22e84851f261da46f48b4e80ff133c26284ad020e116c29d862308ba12147c987692bc248845a78cbd158a37d4abc833b071607342a1963520fa299403f8e12813712b411a853b21a6026c562957912f6072c0cf409b895a08d409140298132509c2e78c970b9a08d429d81f704c2141c28284ad098a2b6c0bd8029035a4862014c4ad046a0304100809b01764864a0e8029032715c411940298182012c11186051286064c0148c6283ef0264a1385cf192e173429d82610a0e14142628adb02f607dc060820101362a72107c43b125d026e025822702864bb404d894283ef141429d82870506159454e8d9725d9) (ReplayFast.packedGroup 6 0x173c0018235033a0034074823d0e1a1c242e7800301da4184aa7806d080a4b9c129845708ba096c2138435086e158cb3b812f10762d2c91d8157096e1442076c0e9047a1c244be800d01d208f4384941d0b9e000c0bf845725861014076417f846a10d444b926f21f23f2c93685ab22b2158a076c003125a05fc2e785cd0c4608d40ee84f701da5954480417f801a03a411e87090b9e173400181e3086a225c0bf969d088e49b20bfc41b0022007495484a520cd00360bf800d094e000c480400d840e03a411a80030b9a05fc20a821f21f249bc2d5862303de49ec109875f25ee4c2492e84470b9e4aa400985fb0bb610fc11e870d0e122b7c6c2800c840f17340bf841500065a742e6817f082a07bc22e8457000608d42fa8d6b21f2418491d9267096e0fa20f7c0e9047a1c342e78003172a4b9caad8253008a247466c417f8b9e1734001823502fe06762f2923b21f253dc1f4417f925a595c0bf864d120105fe29d86230b4603b62ed80ec82eb0804091c17503cd03b693790f91bda3f2a074c0031545038607080e387d243c48838aab1fd1038617490de814f222c1f492352492090479940978c460fa47dd92491252491a04ac28705060e9c0d39522811f0ee443683bc80b7016c035c0030132095c11a8623236e428477f81d3006a39142698e432369016e0018255123d00ce7bf8f8b1fa23a7c7e185ab00a60b32014c003014d00360018009850e1492002c53b24060eac3f24003812e188c02d800d000600240198095283a47340028ed921d612ec01b83ff0f561f4c87e8003097617342428029082a43d427084e9220618ec285848c800b188c0018033011e188c02d800d0006002401991cd00d6001204bc62300b600340018009006647340358097083e00168b88841101620443e987b107fe4b940028ea528d214141068ed2812f016c00680090245025676190a5011f00dc42092f90a9100ce001805b001201ac76b90790006003402d800900d63b5c01b90a3283a44242e6862300661214014841521e613a4656942c806701ac87d40298b9e173429d8635090a1054444809480130384001c00d00060024829830121c50026006800321c6016c79b8035233208d42838505095a131427091cd248a084c31d875b0ec61f4c39593e107e20bf48ea8009243e433447b8fbe800701ac006805b046a14ec0478adb239a000c01485070a0a12b426284e10066188c17e80971e6a4874921912d061a18ec0ce85e30ec6455c3ec93e1091a474c28490cd201d025e72180351d323c248668f208067188c8708ecb21ba1a94420863b085a202c40887d30e560fc400480e911ee2acc7ba4003801a14ec035808f283a173c2e68003006618d404b85a30bda261425740978de2141a019c003001a4734035805b046a188c22a845d0066038c3af92f7012e09f49ac837119dd025e2fe86a526024872019c00d21b5000e00691cd00d6016c11a8623000600cc409876501c6436a019d3030bfa1a948ab400382fe00348e6806b00b608d43118003088a0fb440c880b10264bdc95f876501c643847658fdf2112435c86c80330d4a081c02a88b3012e4cac86e871506c203b496d90aa82ff14ec035808f283a00342e785cd08ba116c31a85070de2168c4c285e681c7084cb1c80351d61023e006909700b63bec01a85ab00d6465c11a8623124d01fe3228d8480d7003402d82350c46141c267806b00fe023c8e68451088649ec109875f25ee0c0482993092091038628384ad016308d41f4408f80fe141c256800d046a010c8e6943280ff003428384c1099e12b403f80d1212e42947eb909f104a1eac3e9821d0c3101fe035844300d618d40068507239a130426784ad00b608d431192d508a249ec03f80e107fe1eac3d987ad0ece1f4c396878725ee023c7c190f5296e3b62047d27b285a296c2fe8ecf21de3f8c7bc907b0afe177c2ee86a30c32037c058808f011a02cc49b82c503de0f0a070cecb21c6436482a8f7480d7003403590db001a141c267808b00d7141c256823507d21734035800d15be24b428391cd0982133c256805b0b9e08d4311868921fa50b4876858d01c2112c8458289014a038a070c3ff08961eccaf687870585022e180904a80d7141c2678d54801b0034a13805b046a188c035808b01c2113c220927b02fe3b5c75089191e7d05fe0bf90111ece416c4478fea82ff08d4311815f8b4e057c18090f282bf1784984830d10220b4cac48f8082373aec7508f3f1e923b9c0af8f3881c3003404594272a7d037606e8f4f089e49c206ec453089a03847a2406b801a509c035907101171334283406b801a141c266830122110036006806b089e1244045817f00ee1a942e7806b0bca130c2988449089e2b7c293853b15b6294c0608a8680d7003425e853b0a622b6c0bf808b00d6038435280dd098601dc56640dd811605fc03580e10d4a14c422c8227001a14ec56d805b0c460c0406e82f9019a09442fe880b0fa64c2c28494e925ea0a0c58a8bc681c33f348d640dd82fe0034045830107f101ae006817f0a7614c404585cf0b9a18d4319806b06020fe410e800d01de18ec045817f0a7617342e785310c6a18cc0358441125e12f456d83f10fb61ce4126803302ee01dc08d406b89865424035400d82fe022c29894270b9e173429d800d0986))) (q (ReplayFast.packedGroup 6 0x3cec20b41db856e52fa0ddca3b16c24f340dd8b5d13822da452e8c77082e571ca2f91330716041c05496628377067432c81b1878e2faa0cec9e9056e2fa20cccb5d13822da45b28b6303f249da09ac7ff0f4e04d20c7c087279a28ec1af8f1682ff0bf4175416b807a00dc0218e8c82af055c17b85c882af3b1c17c8ea4825f09fc97a411d89da3a9411b8ea6801b121caf9800c82131a9c93840ed80060cac562834081d3000c2d988b081c707ac1a58fc881c3000c63d40a78d7e1b044e64099894e032c0da4091824a014203fc5e107de084c46886510eb501ae3c68be504be2f0202dce47288d00ce26a8645095500a60018086801b432c0394009968209e2002c0590905000e014800d0006002404c8235000a00cc661805b04aa074c03f84ad012201ac52c409184da01acaa7407f80060024014800d000a00cc04c8cc300b6074c12a8235024a0084136954f2b2601aa02dc23504ae17fc8d740558362275a019c00d000a002401980210e1204946e092d512da156c8ee40338012016ca0e800d05060a1c0028029000602642e785cd0a7600cc04a81a705aa096c133845d08b6403c2d18635127a01fa019c00900b600341418287000a00a400180990b9e173429d8623046a076c0928571011e0ee42d184ad0d924b3c0538257201e0d6c221933d1de90016014800d001214ec72284d3009e2b6c02d941d000a0a1c1418033053a098c08e83b88067003400282830a76002472284d315b6173c02784cb00521734019820103b615c4a8785450b46256c8ff92d480670034002828700120e2c14185cf0006391402d853b09a62b6c01480990c4608d40bb83a7290e19f44ba8257044a0cac00380331f9e3dfc7218fd08067188c06f80b30e4e1e0c16282c32b8e4a042b040058012000c722805b0a76134c56d804f001a09b400286d70c6a553c2fa955b0d9225346f9816b0241001629d80091c8a134c56d85cf00060034136805b283a173411a92d5047a087c2208225000a3bca014c00d0006002404c85cf0b9a14ec11a870d190a00a4a0e823d00aa09541aa92030122391420184d3088224fc11280070066192406f8cbc80671c34948828705060e842b8812107b61064299895b051200cc04bc0df141d024602a82550e1a00a411e8c85001a00242e680030c4608d40489291024a15c42568419014e57dc22180968123015412a870d005208f4001800d0012026411a806b095a0494010959280d7188c09780a70886025c86f95f71efe00f42c68665113e423202ac0030012026412b8ac50c4900a602d8008801b00a40048003046a016c02a8479001a4ea4a2980b880ab00a438680090006016c11e8445089e012c31182352522049409084ad0bea029a014c00900b600a4060800900aa17d4b3540558052030405d80090096000c04c85cd0a7608d412b8055095a01ac227892d06b6543c657406b8402012c31180a704ba45342a24055aa360022014c0090b9e1734001853b0c4608d423c806b001a391401480a7017200840c781a5120e228c9239275220a3d2c1fe819c8053012c29d809f04ba0c1c0dd914d033215dc20d400d8a76188c256800d014e027c12e8521060d0036311844f09a6112493790f91e8200d40ce400981d20034014840300125074001853b046a015407080e30122553c2fa928321fd024602a800301d208d4a0e800d001200a4070892d0806038c048844724da015408485ab01d208d4001941d001a002411e8709005203840718adf11fa188c182963d01da3d92084c003001249ba071c21f24f649bc31185ab04261d7c97b930924ba188c2238e4324d90386201892d0c461124048821f24de16ac92e93090bc2204c18687652c723ae2048c53b2586078c339889480ab000c00490f88053002400684ad0b9e17340018235005204bc87c84ad0a76188c1f48fbb1bda176c2d185bb1b8d00a6074800d000608d4256862302fe112c26f4009801a12b4074941d0b9e1734001853b0c4608d431a84850012293c01485a30bb60154039952501c6024422280e1235d024622d810927024234873908101223dfa071c4ad046a110c228810901c6437a084c3e9249237b47ad82f51f4901560748003001a00242568623046a095402a8443014d015612a85cf0b9a14ec074941d0c6a000c0068009149e168c2ed84ad0c4608d402a844524f604bc04b8a5b21bd01560048003001a095407484ad0c4608d405340098b9e173429d80e9283a18d42268003001a136432285a30bb624fc2208975089e188c11a82250012015406f826d0506237448040559fa20c347bf400d81d250742e785cd000614ec11a800d0c6a015443784af0212113456d410982120152097d10707d24922084c6350c4604bc46381570dce419c081890080ab18d429d8623025e042402a91cd20ce19142d185db12d217ec409876503de054425f8fe883df3eecb1890de80ab188c097848512ea113422092a924f62b04112801108320152084c623025e12140ab8975089a1104954927b044a004420c80551efe441c88280df29f901560ce8fd120de499492c80df00aa04220cec30d0bc2390c93141578c46055c221817f814e038caad90df05ee47d20abd1cd0c46025c86f9107220a386418c412f8bca1144222827701c6492482790df248e03b601f8e42801b) (q (ReplayFast.packedGroup 6 0x7b401181df100d07b62d9800303da4aa4261896f278e07be29d880c83db100c28341eb8c86054a00fc471003d07960ee877a83c72cc432d8c6a83bf12bc1ba8694839351e45a640af815e40da0dbc3011d79067e45188a917e9058e00185d0809314ec02485f502c502d662f80b4833b48ac352922882c716cc041821f00062254986409d8006027438686350682481a04ec003010e000c704819d02c61c5c30a8623033e4bd4a0882830b2a012c2288445163a327c07c8ec50139067e00181630e2e067c0e781dd01ae2c7cabc832100e60a3c94a81b1889e113422082c6833f000c9558595239a4e4c704819d02c606c40cf8712836309f402580c11bea06b61008544833f0a2431180ed065e0d042b892ed079e2d5470295f7016e327c6a7419d9202058e00186150c62058c0ce8e09121e005400e8c9901d2085c16c419d8006185457a41638006021c00186150a7625bc0b182a700e607742d9832682c7000c70486152726165418e831f095e058c13189b50501058e3a5869525b6419c0b18c9f0e263254533415b82b607243cd836c831f171c001853b0a0a141c0cc92ab279617042ca818f08b6403c14395690aca14720ccc1d71cd1063e2428ca9031e4d642e3845b000625bc2ca8ce8831f14ec138826f0a0a141c2ae8e2111a6403c3bd85b3157903be1ce855e819316ac3944039a182003407790c51ee223fc85e803903c902be18090c6801b0324817800d089a40a2006d037019240bc00684511ead003601e85a907f60324817800d0c46000c31986352002110c816809319a24c24a1680df101612b475692c1154e341428486dd144100360c78ead07f60324817841f205640cc221902d015e4d3c3d592c106d2117c006418f810e094c7f890011fb61d5c3ad92c1019240bc243845f08860da481640c9a06e066475690011fb6063c7ab902f111e0324220902c8333021c0c78f57206a40dc7ed902f046a2c04816844115de40a20c7c18f206a40047ed902901923ab44a58ff1046e2bba0c7c44f205d054e2e880030ba904be9bd893e819340a412283e92066107c81580af895a50e45104009a5ae0024057833b00422dac32c8b68815f002452e810d13822d945b4891b11cd002600485d7031e00040578df506ba0324067d1c7043503260578001031e1c34a288df506ba1dc40e79299010e25ec064880906263a22064c33b0002141433d84af01920df418992c51536502c9af810d0239032644d935f0c1902be0c7870d2532021c00083a5015e0d741478c991c5615c40d640af831e021c3868001015e0f9c70481cd136a2bec25740af831e1c340009299103e18dc04393cd1d56331c9d48571284e4d7c0db40098a76002419d85d7031e1c340008ac506ba008407683cf015e2a144c9940b150e2a0409b865703f649dc0a98ab114fa4d8ca2b8ddf095e04bc24a9345272502be0c7870d00022b141ae8021010e514c07681ff015e27a46078c17055a01d432f910b2b1e2f145fc8c0115a2515c257812f113a0c4c96288711d5502be010826b031e2b141ae8087055a01d40578505033902be0c7945307161c34562835d010e03b40ff80210002515c0a184af0d06227405786ff28be5794667865905e21fcc0de92df17b902be5628001178204dc09792c50cb60c4c0678bf5023e3aaa004c0090bae02a40cc818f279a02bc38680a925aa06c45f680c9033d06c60cf81c301922fc41a98cce833f46ac39882a5031106665428993281607b454086ff02a629e406491bb0ff24f343a4400980122a144c98a751502502c37f815314f246ec3fb87f30f761f8c5408993150a4f34475833d279e101c5398a7d0f3e377c5ef848914fe14dcb2441538672101c475400982a60024642818e815f27a44ec89e506a602ba004c15303320d4c00489d913ca02be37f815b031e1c340ac810d07264e6c4f5965f13be14dc03789e2801301d4004818f0e1a021c1ae896f033a1414a2b8507055a0004057855b10f6067c6748a9b178214dc5df419f8a0e0d7404395f306261fc4755419d82aa0c4c66340af86ba021c0bb8001077602bc0aa8b3f06263afa057c30b12de0d740bb85070a0a515c257869d0a9e18a45ef9389015e16fc20e4009810e0a3c70495f30a0a021c1478001052e1c74715896f001106660c78b6f010e1c3400089e917b6303c5f882ad00ea03245e28199051e0f9c70481cf27964d6448d810d0b2a3ab4130845a8333056c1e0832b033204c40998bd1180219ec0ac8393029e305c39e887b0d1a108c60441539506279c337835300ea054a0ccc1df0f8d054e0a98c0c831f06c4ac59497000225bc0c785950b6633a45cd85d4831f06c457c80211cca063c19a958b03622be4a4b8531118e156c5b081991932261c97a80cf05660e2c0ce83ca83330c2c0c7958b03620084a4b80010022006c00e8b1d09520acc1c5835925a2067a0c7c1990362063c0edc55b0a0d06660d88af9004239920c7c08703320004ac5818f292e253c2ca8e090c0e12149b181bbabee0bbc83a419992de562ca4b81b115f20004674869110be19ec51d957d03322d840cec65b033906c60d88be917d6195c0dd41b183622dac0dd841716d227040fc81351f8106c620b819d069e06c447a81bb83760cec0ed8beb14ee276c2738be483b70cec51d81db13d6) (ReplayFast.packedGroup 6 0xa5630d8bb685233db484d909708524d3a13fc2f71bf505ae0928dbb052100c60b58e991d9600c47ba41d99cca0ef20bec53b03b2121a08cc1b1067d00f608c803d1d2a3c7c0be827d1cea3c420beceeb023200f474a8f130b52188c98188110f622b1c7899147097612fc78e89b10019046600180091ded00f69e280a9050e3b1c054803d04fe1c342f592d50e2e027465494e908862f7c17786a11e0900f678f8f130b6200f4001862301523c5422d8457285a340c31a8633023200348a3851b02f909fe05285ef04fe33d4066427f814a185413183b925ba1c24242844323b901fe282807e83e707cc8dd42778cb2002413b827f052a2f443f38776852b0c0c133427fa95a09de4f482770676139c607427793d2002434f8c0f22160b2c8dd8bd10ffe1e9c6468be906aa2b12138c009000609be195800904ba09b61aa826b83c2099c37e80e713ca2f340138a8081cf0154983866b14e619649aa8bd3021a039a133c9e9181e2f4454290c90595078660681e11825097e5fc8bf51796186c53d425da95a4244195823f0cb24674010833b049a043480a93550ffe276c3d3839907a908f611e89d6849b5744541424193d2264c4f389e5085e275a11fc7010dfa2f9a11ecbc9057a2f3a11cc6e32a1e0e12073c02101cd089eac995ae844b092c626421f881e38ba10ec07b134d085e00481be80bf0a24893400580be0012106c4870872120a0ecc89503b107160b681c4837f06fc8d4420789a64f4a0dfcd55284e081c26281bf0a0613a43cb420989d24fa400e830b26cd081e84e88ab117e469ca139191096a06fc10390bb046a15b41214207a84e464425a81bf0302509c85d41bf837e081c80541bf808e020400e8047037e4082103d09d2ab60bd48bd4205aa06236c4a14203ac1a43520f6c50702f106c619582f71131063e1988c6082f305e478d894b240e484c861912300fe45fc11c80090362000c8fa80430eae1d6c3b192c10f62121c22f818f0a9248420c7d20708a2110c7d68369240901fe90381791e36082412990c3040a47d438981791e36081c0a8875f25ee1d6c96091af242601fc8fe8d612196481422f85e12afe0da42158fad0a7207b203fd123218608148fa871302f23c6c10391af0086484c2d582030b72063c03f9204831f1c4c0bc8f1b22fe081c861820523ea05443ad87672246045c181912722a2063c22280a5126a0c42104c179010e3c6a103c235047200a49c5420582f23c6c90381b1046a338411c41ed88a248420dbc1772761063e89181791e360a2412d9127219647f20bcd0c302f247d49099207031e01b464f81510ebe4bdc3ad92c1235e1114228817d083e4814908825723fa1784abf95f30a72117c215417982f2063e036818f02fa08d40d89206836716fc0a9418fa42645fc8fa90c31f5a01b4447841f240a05f490391fd16ae13c20bed207031e484c22092051e3605f47d6917f111e430a0c7c7130e2105f6389871102f3113c90341638006056e04e93f8827716ac8fc403982b6058c0b090bf089e1104226813b0071058e00e850d001a058486195ef21724fd49f484e1145a43020b0c3010019057e2d9815282b712b4b5d84ad001a005495489f50277040c45e412d8b82054a08ec3c9090d0236046811d063a17040e681dd01f60b6c2c58162823b023412986010b82047463888bd01e6537499495ee823b18040468253019a1704177811d237e4ca4638411d917a107c712942718e103c606680df119503366258ec68167250459382bd14090236300808d0b820194118831d117902362e0808702be03340328231063a04ec18193f90c020774096811d21263b1c48993151ee220f49628c0b04b2013c86380df0062429c31e928b1b1e12b485c934f0f561ecc3d687890fa61cb497b80b32966174c47b8209011a056c19f8161099203c4860415b82f221142ef815a82bf03342e0806504620c7409d860103ba0734043815f0d9a04948d890931d8e00bc02781771ee211ac48980df2a3a0cfc4ff854882bf17040328231063a180445e40cd8b82057c0328231063a18040ee81cd122622f4a8e86cd067e013c23584bb0199057e2e0806504620c7409d93f90c0212b445c88bd0012057c71284d10b66013c04e96031815057e2d880430b824e1c0328231063a04ec0a18601122622e498a8c4b0af21d8c20f87b127ea56047d3411d801222e2066c5c100ca08c409d93f90c0246c409293870bae02740bb8d5907d21ecc647872d0166063c066411b8322066c0f340e58b2216240a940dda692049401240c9a68e190a056ca83132629c46bc8a8080b7000c2d99393278e054c31a81eb12ea509c220844d089e06cc0f68507050e0a0c1bc838b0b6a188c25684030986016c9a3869f0042045408e80c9116e081406e8c0501ca02b47678397052902b649b876d0ed61cac97b85fd10a643d47f6817d012602b2072c30306660d7401c40dda4f63fac76b815f2211032617b80e501920374196811a819349ec06480df1c86214a064d125036e23241b5817d01910476665811d060222dc102823f1d9e0e5c76c405b82da05c402d41ed889e06cc14385b30c6618d40f58283284e07b4a7a80230582201a0f6c5b30c6618d40f5800327264f1c36f81e5054d06cea13844f089a000c00481b30b6618cc31a81eb0dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x33c0b18b9700322da40ae817b0752061ca638c0515da0e649ec4187819e2ec44e88d7916f5058e4e8801916d21a440678bb129062dec99f94cb269905767de8a1c803305ec57681f102ba2e842a08b8d019e2ec44e88019269905765c68b6902f62bb40678abb030e2e5c184868f07262ea40b1815c830f05ec576838f13a2033c23a8bb0819f033c5cb870714da27440bd8341030b058c9aa40cf96d205ec0c28c05075e37d457681f10ae61fd43468ee314da0d743c880cf171906165b4868f0aaa52a20bdcb6902f62e5c0d88021030a0f5a0bdc17b176200845da83ad13a207ec0c38b7b018235c45d48285256e09644d541b182f62874520818780422ed494886d9197e04dc32f8ba11c9221820c2c187172d05ee6f88b9700422ed40bd839b07ad05363fb87f5054a1a340a681bd0309061e1cd8bb482f72eb44e880091be22e5c0108bb50df646ec3ff87a7191a29b20b5ca6d176a2e5c57686fb1ffe061a0b1ca6d021a2bb20adc571005e38d20acc98b14d505561db80210769022689a91650112497a08bc2f905ee3fb2073d12b022e48c2017c04f002e012c0738155140200bc00a801102b208d412880031652357c0ad835b0a020c0c99e84ad27ca2ff41ff83e908e5056e025801501ce0a1c0ac80031652357c128823501ca013c00b81550b02011c00980111f6a1c14705825b26c62ff41f48b3a82b3039c072804b050e0554009801106be175c1ae83b107ba1c1409287170a9643da0aac0e7002e013c0e94123890e06fa073c155008e039c12b804b002a004c43682d71abe08840914155802e01fa08fc15b00e5039e0258017002a0c2c6af807e8123012c00a80131abe21b467a856f1f5e205203fc8b905ee37f202bc45d09e2116a00bc017000601fc1af8056802f01fc073804f00960a0c00b811f08f6024412d823c812301fc02b811f1b96024208fc01701ce012c03f8091002a004c008810702aa047c9fc80570122041c009804b01ce01fc00b801502aa094408fd33d023d05566af81238b3233d208fc0e519a6047a03fc05701220d542eb805701220d541e7807f01ce011c027804b005e005400986231be2049414382830c6625bc8e687050512056433287f102aa048a0accad107b61c3418d8299095e220428f892a8247326cafb407f808e012c02b809101ce013c0098011050e0a0c22e88e10b02069c03f835507ba1c1438b85d680ff0a0c143807f10da098c0918ef504a24cf2091c62d1de901fe470845d077209ec4b986af0d62216202bc07f01ce012c00a80570616357a02bc07f0bae048c04892ed009e011c03993f500fe012c009896f00ae346c0b541238122048c72b80e700960a1c0488047009e00440b18159024a140c1d3829682c7058c03941598fe20242091c5d700ff011c04882570442039c027804b0026039467a92ed27ea01fc28282bc823f31ac07e8a15049e01c48a286f511c50246025804f0122039c08f800304a20564009835b1f6a048c092415981ca039c048804b00264462091c49304b606c2078c2f70599024608f8047000608d4027804b002e2ca494b8123053a121c15f845b086a05ec04884ad02b24654078830482f70a74025804f057e116c00884f12c4e011c08f804b00062ca494b804f05ee05ec26d42bf823e011c001829d0886121c22f801104ae170411980e700960a0c1318017050e048c1dc83cf16524a5c02791cd051208d4017812504c212b415f9107058e589c166c4db01be0b2e1738f6e858f42f47b88e3d1d8d0afe10983e90ebe1e141f182be853b012c08f804f08ba000c59492970539048e08f800301ce012c08a8122853b098413f90f884230b8c8e741598232294c108807709b603c208fc0e7008e012c008811f06ba33c41438283074209646f18cbf065e21ac5238d5b2036186c0ac8b848363121c68d411f86ae004402780470bae3264039401781ce012c7da81b10096039c7da829d002e004c008811f01ce013c02582872a3a025422e8faf090d0a7600b80130022047c1fb80210cbe33020d8c04f009606c414e81a708b90a76073804b050d06c6073804b050e039c027804b012a25440cd8191034e013c02586ef053a0a6422d81e71f2606c214ec0e700960a0a0d8c19b03221bbc01080e7074e077408e83b9033606440f381a7002e004c008811f008e013c025801505ae023417b84db036245b43ce423f881a095c0bac5c10465048e09180210249048e0108011008e095c2e0823301ce013c025801500262a74046811105060a6411e812300de05d2091c02104024f24091423d890e25ca073c0090006039c5e18047047a088412e8256847b039c0048003295a08fc126804706b608f412b8215108507868ce82770499039e0738009008e078412b822100060a7468c82b2857b0bdcafb429d83c2039c023800904ae000c14e870b04420ace0ea827701590a7600080e70012011c0f082570442000c1f381cd0eee0904257867b015a0d2c13cc50502f1090636f89b50e960c92073c2410de61c2c00480030a562d3c13380e72379090600880470012078412b85c10466000c000804b07ce0f849a581cf06764b1413c8371048214ac07842798026039413c41e18012000c0f0426b93d62a1c60a9209182d07860048355065609aa02ac77703c220c402a82b514e2) (ReplayFast.packedGroup 6 0x2ec35a9311270a09f41d78e2b10ae0d7c67f88870482298a070c00301c2113c14f8187192e021c15c80ab2b061214af981ba8573021c00484f8830f03842278021000600a40c38009070612148ec418781c247ac001863301c209f415180ab053e0d7458b83af0052113c18580210e12114424288c7270a12ac9e88125030e272c402429f81c2113c00188b101c2113c04e86330e12000c043837727f24d84671813f08a24c4435a8241062d0386072800301c2027414f85c127fa4fe4704801b19a50a7e14f80e1000622c2070c00301c10a7e001829f01c3038408a835e81c3000c00480e0853f1c242d981eb0dbe000c2ca897501ca18cc7048de3013a334c01182c106464a540bc411d8a621ada06ec29f11b2047459e8ac9037a0ebc06e83930bd2322214fc29f021e328c1908ac8853f06f414f8ca319ca0ae46738de319be0d54564861b18d10ae634f88d8853f0c9c672829f0f460a945648a29023a2814890429f8e0204746c08b3c823b2b2408e8ca31452008467386fb191a1e943fd91bb19bd047666f81ff0042339c51486f9057204741d68cbf1592141c1958ce500ee0a7c89993552b56335c054810718d24b849d692db1ff10ae6672802119ce28a4564807706960ae20a5c1fb29ce0b440a5432786862b22190ca29069a0adc1fa8cde863f207c901431ba7c64fdc1da431980d62012115c39f045506ce2d981b2862f0cac0ab82f705f23f8420f8fde862302840528482860b068c56941598506453a089c481088a120a087c10f060a2e7c5358113139e2eac37c8d3726a9043e1828bb3004204945358b9f15d6043c00c8d37001a0cac5d9802115d60c145cf8bab14d61bfc0ac945c860b0064182865917650c161828a6a861b0e64a8643058ab62eac00c8abb139e05648dd87f7054a2d9c69b949f029e4d540548aeb020e21fa17fc65900310bce4d98547137509ae9448c290562283211cc01728f10896001835d044a08e418b889a84730b1c14382390c660a0417580e5291e18d43b8822505e2213444d4225858e0a1c11c844f00060bac017848508a209b41ae950f024a59ac442822484730b1c140828705d60394a478adf122209ac017823885d70bac31a8615058e000c140826305d250a464b958311360b1c175828104c618d430a82e92852325c001958328a62b4401792d519523a2428292a728ae13ea178c2c70d6a0a1a163c2c705e503869e680e0858f000c00482c705e203fca1380c324490bc600182f085e7556c0018009279a3bfa178d45306bd0bae36182e980060d7a0f4c5f503d102069b7875c800b0204002848685cb046c2b841bd837a2a0a168c1c3272d06f60de89e7181a063486481f2831b303408ec11d067600841e9411d9506063408e8537180e150c60a82d102931a3c385957c823b052408e8be703e205dc0048c1322e61fdc172835507ca2f3a172c38b1a320e7c60a41bd8696304a08ec3d10239052617281bd02ee304c0a4917285cb05dc60991730fee0a94071418d831a2f9a168cbf70cb6304a0c6cc13031a04761e782e505d22fdc175833b0a6e301c178826f023a388416895c685e30f3c5e142eb8042305429a8c071786008460a800904de279c08e9149179e2a0c03b95aa823b2ffc5aa811d27d647ec2048bee85d3150429f82e906750b96ade82e52b390ba60108c1485cb56f4010897085c706fc141800884ff37ec13f95f082bb22f417b815c835f0d2c00c416983fe05a42ec809b035d0b5619581f285a74bb427e42cd96e636f420f8cec83a70f6c2a2409b818209ac136809b0006113c13781d284ef0d5402a426d8346180c1af426b837e030413842279482081632c90248137030404d41d99e8e3cca0eac28103460a0a09bc46908b5003e0168223001d01ae16382cd15b2175c09b802107160cac243825b04da22849008bc300d6182c8b74137858e0b3456c85d716da03940ea81370b66509c227969903b20f741aa81eb04d623ec13b880683b31c3c1db81d906b6557c40f8ace83ab0b3416385d70a0e15741de835504d61964133413783aa0b342eb8b292ab604dc1aa826b044e19646d589e9150a4a5c03b88b4826f075409b82c7059a175c11a955b0e1e0edc0ec835b090e08140b382c709de11bc238881f03ce066c40342059676564c1f441d5859a175c13b919d06aa09aa09bc2c7059a2ca456c85d72ab60b4c00082d5002e0b8c76582771e12075409b820485c710b413bc65904ee2a1216accef05aa0d540da84dd044d0b56a72914e85a7465c8cc84331df50b36001800900b6556c16693cd1df50b36aad86230006002416382cd0596002416985490f5a4bdc42093cd1e050b4e00493cd1e010b360048581279a3aa2165c03700863b0a163d55b053a000c00493cd1d860bf477c429d84de0a7413080fe853b0a7456c8950857f2314282429d8d76242c5438bc713d6305c4418c14850b0bdc188417f82fe4a3211ec39f0e890046008852e83eb0bcc17f41df806a15e20d8c1f50701061e25684a2830b0bdc712417b8c2a3c3a0b5c3bb26b625ea0b1c90f063e077a0aec2e705f23f62067c8cb05ee0b2a00ccbad16d205ec57680cf171a0064b198bb4819f05ec00c816b074205ec00c8fff019e2dec4e888af176237d41958a6d176a1be40c240cf803205eca41816a8033)) (q (ReplayFast.packedGroup 6 0x192c7a84041821a0e4c02042c794160092162ca8d021a2c2a160c06b10110af607281b320f90ae6a1391b6853f0ecc6af4277a84e05e2132c3a30c95052e03b814a845f03ac018804f09ae13440e441098d520422075c03101d604b62d9812c81d700c404580ea8417037c0df41aba52e09fa075c0eb284e06ac041820b02f255440d789908417433413f41ab83d2095c075d427009e06ac0df90f90b5e2454a8790cd02ee553cb1e8fca81c311ec1de408b806208d40418595030101f675a8fe504763fda018c07d01d600c4591826516aa038420990db01d636e40458147805e250a070c03100fa038465485d681c301f414480310b7e03ac0df823500060384797829f23e2094486d932d2256096c0ef80530eb61d9c3e982190606051c27084191646594c00e806704c648ec2748b2924720b7c8e793e1095a12e4258904b0e9a48f20a3c07d053e47c4128803104b64f42070c36f219501f614f90db0062101c0df91f1265a01f411a800304aa0944797912b03be1d6c3b38b2901c20d5486d8db906024a5c82540e181fa31ac03b84211f0e1ef4417881b0d02199c49b407d80fa436c0df932d0062021c79781df0ebe1e141bb8edd247e101c2eb862300ee108407089d3058a1efc35386fb11dd01f686d81bf265a00c40438f2f03be1d8c39183772256014c76e840700fa10843de80190ff2500c53440e78bd63482018c0310bae051c018835d041603ac0a3822507420c0caad8f2f265a00c40df90db048a077c3ad87670616039ca8f8db88417051c018835e828f051c018c2b904aa082c075822f0152115c1418031014a33d46dc422f846a48fc86d85ab037e3cbc01a82130eb61d9c91880eb1f7209dc13e9155215244ac128822e84ef436c17e92168417082c86d8289057208d491881bf247e16acaad8f2f03be1d6c3b3912704a244aa105d0db041608be17b91f0842308bc4e4420b86be1b0c2eb4147a3e2021c65a40eb841606fc00490db247e16ac108915504a63cbc13b875f25ee364407586a5247903ae0df82bd0012000c5e1821122aa082c86d825104a63cbc13b87630e5600d4075817726ae501c0d48fb881d714c40df8009000606f415e820b04a220c486d923f0b5647c41298f2f04ee1d7c97b821122aa36443ad92bf067607c4a2187f50d1a0cecb008f2f01d6051c3a8923b26a2030c7dc4211857a227c22a82bd113e115c10881a526be48ea108c1bf0012082c86d8251042247c215ec1bf0012082c12891f1044214aa13bc1df0b5648fa108c2f52095082e0df8009046a000489590db04ee0a2412d82a7039e0774069820b04aa4cb47978053006a1b4c2dc93632461082e86d81bf23e20bd482580170416084213bc277057347c414fc2f721b509de0df8009000609dc5e1426b86aa2d3a120c26b184a28241358c7e841703dc4a1887d1465076e14382c6830f026cb35418588fa433403f413b85ce42c2097c19707710446017854481d73cbc0a3904a8123043400640698b6204ea009c5c10026054a018c8e10505004e0098111075e22ea009c1110b66082c34f8013048208d4129809105120884111803104fa2c8c05f80bb005a00e407c8069145e57bc22883651b1a0fa48a540318122090412985b3006204bc2c5822105b2088c11a80130b4a05e40ed805712ba57bc67582130ec61ec436581848123061c120812f0b1601a4048815d01d60b620c3c013011a0444097858b0b82540c0c39385064a08cc14bc06105c9061e4bf8589030e3704669418788a201a2009c069030e004c110809101d7088400185b30b161624075895e8027004c2eb418782220ebc54e412f8752044635d931d00d103ae0978de305ba4b6ca81802319a6114431584dd166211f2048c12d00ba082c2e08069012225fc075825106ee4fe42c395f720ea15c4176905681d7378c02e820b0b8201a404880eb02224fd497689b9025f0ea48f5886c82230af467140eba8ce2a7467140918b66113409740698b82057c07580692be611fc591809104fa112c35d4091848201a411080eb164657cc23f80a50c3e09446f1825304160244028829f001d0246120825101d601a4af9847f0c3e2c8c05280d71bc6082c4bf802f001e0804299406981d64fd412082510156519c03483a925da4b6c33d8de301562ca4a81847d00161c6c31584dd166101a612893f528ce4bb403495f3050e0a04072948f10d202444a440eb8482094c8728187075203ac1208251052e094c282969c81d70444120825304a21704119801d00ca03ac1d482d723a103aeb4e80eb2c561aea14fca9d0071044612081110442094c872825123a20bdc40a803905ad090605585d6830f0bf44a340ab80264b7407080030026061ca38830b26c24fe409f801d0156495c16e835f1641061e001800901c2004c38493930b6618dc0018a030b8903a6076808c81c3004c96e80e10dc21c24b0740e18026000c49c80e12352444c00440e181c2000c18580e901b5038696e80138006038402d80131162000c035911305e1004e070805b000600842e08187001201ac009808712c206ee59d82f70ee9004e070800300b618cc3848485118e141c2ad91df201e004c00d8023163a4fe20c3c1870506038402d8709090a231ca74896d0a0d061e07080ab0006016c319853b0e1211442428445017e) (q (ReplayFast.packedGroup 6 0x43c1d6820882670104099822d0042083a116cae315ca0ac44d4420f803204cc105c659042d04ce0208009015637c480d404180320024105820f045a02ac1d08659003229bc4e98b47171e17dc0208b8502662a845d2422d841e082c0bb80190012021c40e83410cb204340bc8217001a2e8c0098072842f2e645be82b113a5083e105832b003202ac17f8a6f13a604344738bae8417002420683af05fe4092104cae3056a26a2081c8d7020628ca0fcc0172c0d079622086bd090d076e07b8388805700ac018404999fa016464880488393026c0ad41b184a254ec1514169a84e48940d8800304da049402581b1000609b495380c301ca509c26781c90ffa1b84309893108aa10fc2b8816883930ba40d8d4270a0e133c22e85070006021ca1380730b82012c1bf80c12cd6543c2b880f3164208c2071c0e31066281c0e48a450a1e28fa071ca4507161e9c0718a1f0362269a071c9a7148a1d0c3c98a0702622ad40ed80e3137d076e1d182c9142107261998a44835314ec15e400f8a76003a0ccc53b0331067629d820e832f14ec657418f8a7613ca0c0c53b10ed05a629d8932828714ec87f412f8a76284a084c53b10ad039e29d884e805b14ec01640db8aa605a2021c1851ba500ee02186a5097600ea041cec91e4a020c31180031e563be40048287089e3c840218451088a3ca479185e10519020e7928ec90bae08d40418f2101b63c4477c82511dbe1d5c3b187b1008615247948f27263a0a7206dc2f71d91020e227844d08823a5c79580831e5102e604d80b8813f141428380db08aa1174361809f01ce13a461f90cd09b9039e38685050cf6179c5ef92d3087d036e3868505028619ec242863301ca0c2c05584af01b601ac65c92ed136a2f7c4b140db8a0a050c33d85070742036c34e83292be62f7a06dc15b25b61372062c2db02b902f64bb818f1561022e31f864102c902262568d5881072c04791407d81ee472a01dc3eb104900de0cb845a805712d425f905e800f00a401580070006090c0c082eb0b8208b41898b4c805700ec0038217050e020c168807d0062012c01b80070056204c3b2815121f6133c0e4402b800e188c50c85fd01d2112c0154083800601f404382d1006200dc93890fd099e0fa42db84b5041249aa03ed26f05a200c403e844b0c46497450c88130eca054487c407da4da00de01b822f0077001c48840378a62001c311807d006e03a425d83e9135e319487e4037806e001c5c1403780fa14c400380030c46021c074803b07d243f4768803718c900ee29880070d76000c01d826d00fa12b4573407d8a62001c001862300fa010c0748087037e09147a284bb18c901f631190fd000e433c48688110f6200a476880370a9100ee10b8287000f188c01d808301b600a403e90fd21f63b44003884110221cac3d885490112211c0df407d810601f418080888107022c04181bf0076000c05e927105c2021c7a240bd8106022c0218217037e09f401d8623005202f40628eef048a390a062c0430c46178c14640bd9e8602f48b1408b8106085c13e803b000643f487d908b0bc6021c87e86231da200dc14640838116085c0018031010606fc13e862324de43e47a09161017b178c376408b811600c410b827d00762de422484c3011202f448490fc817b188c2d796390eb61d7c3e992f7018a497c938890524d502260018031010603ac344808b0076188c8318fe51c86419201dc03b01ce085c01d81bf04fa02f401485b10212077c3ad875f257e4bdc22585b107f6000c31180c50b6e224c0444109807606a401481091d6a3d0402584cf2a5231b2073c453006100ee05e81090c46036c03e803b0b5e00c404580eb042641943af92f72612111c82c40bd8212085c0018fe501d60fec09780bd033a115c073948706e20d7c13f419d80060b8a097c1091fca03ac87e8029042e09f4225908b07f6000c311812f21d9042601482170006188c084827d08a6112c018830121fa43b4845812f9a8e0a2458a837721c904262489279021200c422383010b4e49e406d86231da243b41058cd0821302f406d8107042e188c1fd807d08ae12fc5bf858d0bb6422c0528cf5215903a6084819c818b4c249ef915a80fb000c0628029017a03a41808fa306ee01f2074c003018a188c06d801901d20c0483240e98b6212cc3af92f707d2195c2fe40c580060fec062830b01b600ec31182fd05de03a420f812f23c2446c5a691d7122a08ec9f6858107d2390c5a8412f81ee06fc6af800881d300a46368f252a060dc417140c5805202f41bb9361122e5a7205ec6c3017a00a410b9471050e0a0c04e892d018a01cc22e829908f603a40cb40c580064f1c09681e5255502f601480bd01160fec22e80030c2a1b0c38b8709037e076c1718ad1030200241318299025d02f600180190656185436181bf0012076c17192dd0716096413180c5172627345d78b8903f220b43d087950cae50d4a008b9d15d202f45d340c58716000c004832b2b8e0ec406240db9ef6036c7e583fb21660bf47d9858108b9036e7bd822f1ec102f62ab849b155e14ec05e84591a1e10f420085a301b61b5424e95670996557c5a180030106165a06dc49b01b618da0b1cdd308fa058c03f42178006085a0b1c0f702c50b5e36c86e103d50b461fd822e82cf098c1d381672876) (ReplayFast.packedGroup 6 0x21c0e180511816018408f815d0a0a092c07d888700ae32144b540618006001c096808706260d7c544870d02f5016e0018007042a070c02093f926c204fc03082e5043d00a603b80e0800f000c03c802900e601dc003805b0882113404e8041029d001e03c8029000601cc003815f0c221ff41a0400780e605e402d800680f3000c043807900060024185835d03860d7c38683db25aa001c035809f100a271433296411109027e0358003001201dc220844d0582233a03cc00306ba070c06583cf0e1a02ac1d0802925aa001c3198079008232a49558ad103ae027c0af805b08821134064931b01da1f0c294409f80060104955828900ee188c8e6809f0c12092c40495f71a9e02da03cc003019602ac6f8802903860e84185832b038a06e403c88b52a063aa20dcc32b12ca0cac32c89a7043a26fc08681b8838b00644358a470cb21bfc0f989d28197000c1ae835f01960d0413c41c380ee000c14382250012374a0bdd2d52be5053e14788ce813f01dc028802f002e0c6203bc003010e07140038635089e01dc00181c3090a027c0208009029e32a41f9827d02f60c4c544409f800e113c0ee8485013e32a4402409f800e01dc242844508a2077404f844f00060d7440293d1110a389c97041c5813e071403b41dd8a0e027e03b8225000e01dc0ee806b089e000c22880c106be027c1ae41dd80ee001c227863303ba0bac22884df189a012ca988b1c83bb01dc003844f0c6a18cc00180410386114424284df03ba0d7444288048387089403b414f80060104966800881db2bdc97040778086070c03985c10006010400486152ada01dc102817a80ef000c02080770386001c31a80ed013a0d041f08451013d01de04981c300e6000c02086152ada027414480ab0c464e4c2d282092bde28bc12281df0ebe1e141618077029e2f5c63a420980120104591820584fa098c03a41c3889e001a03ac075122503560cb835a819b1cd41e6406981be10c202fc09b008b370418340058126033401890b900d247e402f802925ce45d44a58cb1090e447c22f825b000a3e9414184b30eb61d9c960836923de35d42f7844308d210d4b3b91f723da254c2338430800b252c014848704b645d402284450016001202fc03123f242e406a91750012094c88f82351f4a16acb18875b0ebe4afc3b392c125ee380c8a5805f2a1647ba02fcd6123da017c44f40d588f2003406a82fb23cd0336024809381263c4c13b815681273c7c01ec3fb019a024c78e8ec7007a070a066cec7019a0bf404140cd82ae3b1c0498f1d2a6200ec775409382ae024c76382fd01064334066409381260fec10240939e32082c04982091e2a0fec78b8e95007a14640398e0081273c5c1058e9502ae13249a787ab08864b0478a80931a0a14243cc80cc8417114478b420988863c5a0e1c4bb038508167898ec7007a070e14783e8807b3a5476381c31dee0104004828705060a64763808d0602003408d803d0bad070e78985a9046a58c43ad87630ebe4b043d892f70d963c7478b84432a163c520cac6fd032a20844198aca832b1cdc3a183cd0386230a0a5c703029500de0ca803683bb0c7c3a541c58136049200fc1dd003d062604d927c803716240c4401180360042005c00b008105ae298816a83830dec257419d8716070200fc063003d033626d80cc831316440ce418191e208320a7c9a700f229ba0a6ce270c5504ee0bc8285027504d617c89248267135413984d8824f10d40c0411d805e049a053c487045e0fecb4e407ba832051a03ac9491306005c008894280bb36540e2404180ba010411285d680bb0104004805d00ea0ab415a810f1bea0ac400c80c7050e029c05482111dd101d6004807b003204741e7865900e9047603d8019081a02ac105407b80ba0aac03d8835023a02ac50f411d80f6017415586ce80f701046fa85d680eb274c6f189c880bb010409a807500f627ec08e8df513e20d3c6fa89f1015627f41cd8387216e017411b911c80f704d403d807500820894014828e80f701d409a804100ba01ec124811d00f2020c1a48e74823b0104112807480f708946fa4075826a01d47db89f680eb0104043807b026a0aec54a8075010629041a986ff081a04cc15780210c2e04341c9873f023a30a203dca41040a04d4520899506a61bfc4d6810d00f6517a09ac01916ee04d40c489c31afe0d2caf287f70fea0a94346820915c60534273814f204a037c10d8363138d082600c8205804208120a6cb77138600240208019026a06246bf95e50fee0a941a581fb15c6056c273810d029e409401280df0726053408e89c6831302ac32c8b7c826b062410b8b7113862ddc00c8135255906265b88b7700320084186822c808300240208209031237c4010820f05560ab43678fe6841f00240c48021041237c4020820f044d08ee32c89fa841f0adc11d8248831308240558041041e0ab40c48b130487196458841898082083c156818918b62a5c2738c528313083c02082ad0cb22a640c482a50fee579462a423b8cb23f9a113c9fb044e19644fe422781560822107c209044e083c05589a6841f082402082270476083c1a3810d00f606e605581b9147d08ee0558a44844f010432c89a5068e1a7c4b2420f841226f4055947e8413002420683af044d04ce32c8a40808300240208133081a)))) (q (q (ReplayFast.packedGroup 6 0xc63540c58006544a061c003134502e60018c34816f000c54a40b3800632ca058c00318ad02ae00189f88143000c614409f8006314204ec003161d02460018c588103000c684407d86aa0b6203cc6a51e0101be143806f00f203fc001810706760e7c0de8125006627ac543814b182101e6138918b002e07d2037c003050e008403c806f0012000403e9357251607d45e1959901ee005c007c16f001d01f6143807904e201ba03cc00300420a1c03c919d04de4d5a03cc287000e03fc03c802117f605dc17e817f1eda51e4027909715c212ec0df909b0886428a03ccdd3065603fc003802102ee0a1c256855d05fa3db485084d121ee425c653908726b22d1451a406f8d4e001a019c07d00f200cc2ad806f04e2201c038808109b234ec0d9859c8103000c20084030ab654ec2618505010204f40a084ef02fa04ba040c1a90a0901f600180790066100423e800900922cb203cc033080200842688079000639c43128b2c80f3000c01984d10ab654ec03c85e90e161d2c03e4079800600cc26884cb0ab6008412e813311d100ce2ad80332aae13541bf845d00d6156c01984d52aae0dfc87b938500de008403c870b07ce179c6e081cd27722aa203cc0210066555c2ad84d506fe117487b80030c4a121c2348027122e00f454e909280672c6c03c80f9262a00ca03ccb1b004201fc03c8bbd08fa0574048864d2b9901fe001826f00e901e60018033283e156c22e8b1b00f2126424b84e9090e01d40018021012217a4ae6895f0672015203cc0330a0a507a019c96d0ab61174a9d806f0042131403c80811a7600cc385809100fd02062628021013a07e4040409d800611a424340818b3a01fa03ec26f11d101e613884c50ab611744b68b1b00e211a40f4880480df154435d8003010201bc38580a104ba01e403e809d013d0286037870b0102008405080918006093419d8cc303f20242050c06f0e1605541b08081095a01e403e809d098a06145c8409f82aa0d8426284ad27522e42040c551010102762a886ad01034d6c0a4815480fb154435d868f0aa201f40a4831a80fb01e42a894bd014a1a5c26288e880f31544403805d086a01c203ac807000601d407f8d1d08fa3aa420f8007037e359455185d700d62ca4072823500f23f5c25f807d08a2111413e90d30fa21a94785407d9abe21b41418023003a0b6413d8faf26c501e60018d1d037e175c11a800714020344180821315de1d6c3af901125824bdc22884431ea6542c6504075aab611f2039c003090d01c6001812280d316a497d882480c3000c0f1405b800602ca01dc00303c1009e0018625002e4a9c02d818d024a4d7c2b8950f1b8243dc09384370076009c7b9405b802e0a1c02d812521ee11b42a283db00c1016e00185710506189400b805b00c2028406b846d128608fc87b82d280c3005c0d6405b8ae2016c87b812480b7000c08a84870c4a005c2208469088610e421a805b12860b34078843080b7024c675806912b900ee0019319002e11b42a282010c4a048407a950f001209bc9ac8faf27fe32f44bd852b2525009e00180410e0a09bc12b895f02e9006e00180172a1e15c4020837f004e073c01d86250402006c12b848712be4dcca338112804f009c01dc017024217d40144027802e13142b884cf024203d407986e5024e14cc1bf80a92a1e0104268862508e2009c48b8836804f000c01380fd05e6062c1c68071270a2552013c00306561d1c4aa866301022984af48b490599006e01d80a9099e131400d804106aa005c4db832b07b62c6c00184cf0c1a254c2188b4914a60ad40139133183900ee00b8121099e134422e90f7007615141ed8286807711b4aa6401b802e05c46b8801b26b604842b8827b01ea03cc09380d903ce0f6c1404029805200ec021909c807700a401e909c8053509c02d803b0052117201dd42700ee016c030827d00e600ec2df81a3002e1154498914d00ea04441ed820080eb095c03e81c680774394b2280310b6e00ec7ce8f4280e71604030cfc500b60a04a0c942700c2039403c826300ea01cc02d4079a8320a0400b948f00e6141c262935b0a0a039c1ef83e108aa072c36b86d5087e3c1c4a1838480c3018403bc0030bad018602d80c100061aec030807100b6005c127807715b2462a03bc00301fa041c12b832b039231ac37a88e3118a2852030c05b00c2095c039c1c916990186140801705360a6429980c10401016e00181f706fe0c1405c80c3004206949ab80e92339010e0218051aab6001c01e809b1746026c9af80c303922ff43c0817f2a620bbc01d9136807b000c17b8007284e06fc028807f22ea03dc01e805b046a15bc6af93cc80b7000ca139175243212d43ba8b0522f90146001942700d6175c594802f050e08d4317858110560fa45fe80f71abd00a62c08286800f429423280071e060bf40f4918c800f119400382b92331001e001806d08ca0fec08291b7160a46cc25a90a5000602c42eb40038006001c0e1830b0b8200a41ae82312c3a263400e82e5018900a602d86150006001c0968087045200a4004840f00a20c4c1df40518006047c0b1863502d100a6003805b04521854001812d0616021c0e180770506004c131829900a200bca818c0b0c4e14cc01483db12be047a028c05b000e000c03b82830532098c1148615025a) (q (ReplayFast.packedGroup 6 0x127a02ac24300aa016402d80ef0171016e02c8cf70cb230da02cc54300b24d34b1987f50d1a19645e28c2b07422a5c11e822b189e056c9e040598cb202c202ac65909ce2a5a028c0211621013e11a8076809b37cc00d89488097226c0da80c2808b05e400d800c8033297c4e1810f0082006409d8194807b01d4001c003012600f40018093008a1104226844f00ee08d413888ce802b04d40bc400381ca041c0258045000616cc026890105ba0b6496d801525521364229855b0aba0a1c0708064809b06cc022800312020114001859d10da2de422984492275012e0228003012601dc083835512020b641d090d0808b01240468045009a000c2d98283050e06cc16b804f024207ac1bc804b0296049ca23404f8b660b5c0d98045009a0a1c14180030752012c0a5812700a1012e85680b509421412022c09300d600f613881be800704b4a138049008a000c02f88cc8007057c2de8077046a16cc16b80450366081c027942700920fec001825b007a08bc01180f70882065c02a88ce808b024c0838043284e16cc92981b301ca063c0af85bd05ae081c027804901b20a1c14180451902012c0cb8931062201ca025c35b07b6000c06b80a2808b0a1c14183a104d20352021d503039221b201ec12f028500a62388072804f594c23b847108ad006e01e8017003600e43178029008a09c401383e126961604a87816b023100a600d803d007200ea013d427007a006c00080170dae0984282845d022e049c07384fa8037012c01e801b050e3ed42c08ba308ba009c039401b80960164092803d0036016ca989319008601cc014405b8096016401e8017231601dc283862500520944089801a80b3026c65f404b807a005c025805900b654c4060918a80b701dc025804304ae00dc01e405980b601cc98c805880b700a40ea862480b300f403081d500360a0a028c0e504f5012ea13804b06b601441418059074e066c01e80171902160403b845b012a029411081070212540c0f381990a01016601e8017190216043178ba30256117422d802729d1014601e809b2a620494053801a809700f41ad804300ee08d4143804d013607240c3802926be04941008c8b088a1aec256801b02da067408283e91bb204dc83b808280871b240f48afd050d00f6a13804303fa00a403884510886001c22f803d14020a4484d913f1ed9010ea1380590096010c043404ba84e001c9d9805100b620ac4f980788087509c00380590052010c0258445015a014417b92a722ea45e4528882b2b4502b68519097213612ec16595a28087016401080ad0182068c021890b085a3b0a056c059284e021e0ab80ac80b3509caad808704a613fc364823512b201647408625111a23549ab890b050e008419b4079a84e06ea02dc00717b201e49d982470d4a434a016c0fd000d004686683bd030a02fc05d814f00b60044167802c80b72a740da800d09ba016a0abc11708b904de15482630341045e09b8072815f045c057413b868e06ba085c6590ca61982022c05f008a4ea49ab40d987f6113c11740c3932e0bf4163408b8116266c061813b131e53e41cc95bd1341022e061808b133a196c4d240c381b2267c09d898f0a6e2682045c99302ae047c4d389a11326055c25680d9133e1a1409d8a6101861c0ca4189950c160f144c7885110aa551c28987f30fea022c0b2868d134a523433386690caa17cc2c2871907e20e7c08541579342266409d898f02ae58cc4d3415793260ebc58d40d99326268409d898f02b2269c1cf815701b258cc4cc8173074251f434d838502c626742a1854f259e4f8c91486a1088a019206cc13b131e266c06c80ee82c712b40ac89a70276263c4a08125073e58cc01283a11331055e0ab89a702b32684347813b131e1554a5489a5061a266a0abc9a10276263c0ab899b29f23cea0abc13b131e520cb198998827700842fc4139868a127a08fc6910611045614988ad0efd03c615a860b27cd0206256808081af00bc30f80d704b614cc3758604819f0ea41d0814e809b113c0df80cf01762de426185b3009a06cc07281ee819f09c4227942715b902b601e8b3a81270124046c5b3022900e60108033024900de072810704a200dc110803900ca057497693f5122e04ea032c29f050500e609c80ad069607b40198148806f041c128803705b200e4436852a806f094408385c1230e057406780370466019414b403784a604b4083822104a203c4049808d230e047c01c846b02ba107c09d80372bde0bbc8df40379f2657cc2388037004d00e616d92970071047e0d58adc81e3094c08382510442589c06f80f1252e055a062d31900e10026092803300120ef463780c480130024128811e818b42540289188814f00bc14081d5018a0ee445d80a6818b444c2ad81b0814f0a8c1508a330dc2075c0ed40818cbe031404040038006029a0a7c003183d052e00181e48293000c15941418006090206ec00301b9043e001810e827f000c0ac413d800606f209cc0030eed04ce001824c80ab000c02a412f800605f2093c0030301048e0018266815b000c05641218006426208fc003229d04560018c3c8227000c4a8411180060bca083c00316510416001870e81fb000c5e140fb800652b207ac00315b103ce0018b2481db000c09c40e98006285206cc00301f9032e001818a8193) (ReplayFast.packedGroup 6 0x37200cd43d0031000600093b280f70a24067406185120182020c289008101e60d8801880eb0a240a7407188f60062037c289022101b6591801880d70a2467a4065800257ba02fc00118e50176aa2801880b7096c00c4059851203b2005c2890015013e14480e880970a2406540478512523a01fc289019100e63f38018806b000487c402d800257da015c00121c900961538018802f000484b400f80024282006c0011fad00260008ec2800b41cc000c0770002001444d801b1d11001611a80010006003400d8009000a003c8f240058002001478483e9095a592c0ec400f8012000c006801b046a000400783e9122a12b4228952101f23b12007c009001a000c11a800f08a203aa007c001003600d4a988db1247611143eb86a511a1002600682350006006c0048017000200140078f0907d212b49ee81d8801f08d4001800d0036003c46080011b7d003e00682350006006c0048017239a0004b538649156e0fa406f8e85095a06dcb1e400d800608d4000800d060233bc57782ef2046114480f400d801a08d40008005060233bc42e8eab15de0bbc811901f1eaa223c221901c801b0004403400991d200060018077000200340048251001e03dc012802b002e2c1a012c0f7030e0a1a007c2fd06020092000c077001200340028257044608844a48dd3130603dc03d80170002003a006c00d00820024015c0ff00360bf48c4400d805612b40068009005a03dc00d8239031201bc8c4402d895a01d4025835500c100ae006802b01ee0024016818700dd00b611a83e9001200ac00d921a805708d400483e911d90036006800926ae1df407e8dd2801b01dc0048235129200346e980f702a2005c3b181290f620222006c2fd22d50026006802b102a0dc4004803900590026004800d005620541b881b5003600b40bb81a3034e09940b384d51d8a03cc05e8778805b0024006802b102a0dc4a87801701890026006802b102a0dc40168009007309941ad4009805a003401c802b102a0dc494b858b11f600241ee81ea8073056c006402d801a00ac1b99297000a0c2c41b819b001a00ac94b8593000a064c12b402b80ee003400d8005005600840d3802d0fce3ebc1108257062a00fc08d94e501a60f64151402d800a003401581a31d32069c0108177046a006c01c8355239a084c3b08823007e00b407e94e51486434c1f4810b227a07447ca403f803603dc0218efd023900e6006802b0336069c0d18191004200141d5801b01ee095caa9831d007200fc1d192db10721354762819f028a277a01fc00d034e068c01081770036539407e8cc314861de201cc14710fa0752015c00d00560d54866815b0072023a015c00d024a12b400682352a1e005c17b9218801b003403f804f001a00ac1d0803180ee041c03e402b801a01d401f827d01820cac1c5802b08a2111403993190196571c01883e9095a0532018c00d007e01d40658111003202a41c580f500c20324023805d2a5a0a2c0598115142d00ae0068075000a00fc728827d00620fa42568061020600aa01fc059007e003403b823500be0d540da805a80bf00fc006805900ea01dc11a8251027e237402dd06707d10166006805580ea01dc07a810700aa012608380e501ea01dc09f837102aa0b6416e80651f5e0074208403f801a34748e6803f03be1d6c3b3824500ee03d40728107008e014c024805586aa0b641b883a10bd22bfc0a44049827e0dc40aa82d9060601941448218808f0c047fa403f800a118a006c2f702c10016002800d2ab6244a002c03f008e51e4256903100da0fa417b955b000900fe006955b1291003602481e92ab601dc8e6903105ee0034b1c87630f6200fc129903100da0bdc02a830f00090156036815d05ee02bc04c800514422092028cc790ff603c200cc05100aa30cc00c8c830bd2016202ac05b00aa014402f851713ed017e0288c5280b3016462a405b95260146028805880ab01540488051013d015604f80b70df602ac41491ba8033006402a405980be016202ac05b1525006602a805b18aa016c035804f0032314c5e08275075e3074010828105922c3412c8ab5072646841b3405b80b6014402c405580aa320a035c0a1185627bc61381fb00b630940a083450721016602a8c5a80a3013c00c8051149228ac02d827517890146035805900a21bfc02d8a8d00420b149aa405180a202c43818a972b220162035c06b079e032454b870700b229240f9406b80420164035830d149501ae38395e506a2127c3ff80210f4e360404e405f80b6016402a8c390272024202dc05500b62a6402c805500b607ec02780192bca1fdc02f835507ca308a02fc05f00aa016c65f8b13008b04341a5804480bf016c02a8bc680b7016c027801900be0d2c010833b021a01141aa829480bf29c402dc6ff075e0a04010825900b6292c32d81830d322a44aa387f30f2a017c08f8a8a80bf0e4ca00405b809e0064010827514561bfc02c95910c362c2202cc055009e00644fd89fd00b200844d681f100b61fdc4ea827513da0f94045405b815607c471b405993f602ac37e89f1068a01644d689031b01016602a802113f9015611d804f003207ec02a865900b207fc54b805b197e0eb41958355184204c4272818301b6313c95b87f30f2a0e5440b8c2a80b719645e240598cb22a5c61b80b10686))) (q (ReplayFast.packedGroup 5 0x6400780070cb6009400d4001803a000c00c80050e06014401c8015002600840128000800b00a40024019800600ac01c8659003100ae00e86f700a2001400e86f7056a03c406380cc8053000c003800f008a212c00b40018002080a013c00104e1009600080328047000465e401f800209aa00ec0010279006e000825e80330004091401780020cea00ac001169d004e000852a802300044f5400f80023042006c00114f5002e0008a84801300044f440078002303a002c0011501000e000800304e2000400181330076008419d804501f5000e007801b0079000603b80050002006c01a8003263a1aea001c0050026000c00080070036556c01a807300b600b4238832b020e008401783af0086080447484e3007e01bc02595db00b1001e02680050026001a002c0050002006c083804d00863a22002c0050002006c00181e9005900160048005000200dc12881a32a62056c0e34009800a000400d802f000e00d4004800b013654c403680750052074a005c00300ae018c03382e48013000400280070036000c01a85bf005e069c228802703a601d40384007800207a412b40058002006c0074001800a000401a40058002001412a803d1222000c8568007005609f4036807b00624b6c030955700e9001e0018055050d001656e8001800a000c003800904a200040078901005a1114005845109be1aec713801f00fa016c33880248017114400884df00820182000c009000a000c228800b00020d54747850680030014228800b0d76000c000800d00ea0062006c00500160a04004825101ca011c008400b80060014003800908a20004128810701760044005800d06aa0f741ed83a100820b6426e8a890b7e4fa40e0815302020212006c003000a001c004825108a20004008827d018200341d480748023016c039400d8656000c1dc8079049e012c030803f24ee137402792db1585000607f8a5504fa11140004009800e0014001825702ba01947c9801508a247a42834007800a041c12a815d08a2001c06082551292057400183a107520042003c5f505b9000600b80d1000e1f440008068800b01fc141828701ca041c001808104a20014480802d1abe2374011801d003e01ac02e400580fe02041288287000608d4002800900aa0ebc7da83550742017c04b8eaa801308d403f808104a200141438049057d001607281070006003400b8005100e002497280531abe21b43d5802305b21d9c03594c08103095c01b847c80ff0954083815d0bea357a032c003005a006c18b806480fb01f415a8080808301041aa83af00fe0ad403e40819572209c522407f92fa197c071407d8102) (q (ReplayFast.packedGroup 1 0x4045800900460d54022801700421964008400180ee000c00c8001003e0014005865b004a0032002c01d00020014013870305a90016001800106aa) (ReplayFast.packedGroup 0 0x770006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37636 : (runProg 6 (evenMask 217) (s37636,get4 s37636 0) p37636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h22 h26 h36 h40 h44 h58 h72 h76 h82 h88 h90 h100 h102 h112 h116 h118 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37636 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R Z7083 u88 88),(R u1 Z3 1)⟩,⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R Z4834 u72 72) u112 112),(R Z7658 u118 118),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R u102 Z1755 102),(R (R Z5406 u22 22) u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6426,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4046 u72 72),(R (R Z7183 u44 44) u82 82),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z4948 u22 22) u76 76) u112 112),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2028,(R Z5661 u124 124),Z2028,Z2028⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6676 u44 44),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4310 u22 22),(R Z7279 u82 82),(R u65 Z450 65)⟩,⟨(R u58 (R u26 Z1308 26) 58),(R (R Z5084 u22 22) u112 112),(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R Z5868 u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨(R u63 Z3271 63),(R Z6802 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z691,(R (R Z4714 u112 112) u124 124),(R Z7508 u88 88),Z691⟩,⟨Z1494,(R Z5243 u112 112),Z1494,Z1494⟩,⟨(R u49 Z2515 49),(R Z6170 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3545,(R Z6913 u82 82),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3832,(R Z7102 u44 44),(R u65 Z27 65)⟩,⟨Z948,(R (R Z4881 u72 72) u124 124),(R Z7698 u40 40),Z948⟩,⟨(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),(R Z5441 u124 124),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52)⟩,⟨Z2855,Z6534,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),(R Z4104 u76 76),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),(R Z4988 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2125,(R Z5734 u112 112),Z2125,Z2125⟩,⟨(R u58 Z3182 58),Z6727,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4444,(R Z7336 u40 40),(R (R Z506 u76 76) u90 90)⟩,⟨Z1388,(R Z5136 u124 124),Z1388,Z1388⟩,⟨Z2338,Z6016,Z2338,Z2338⟩,⟨Z3352,Z6829,Z3352,Z3352⟩⟩,⟨⟨Z713,(R (R (R Z4747 u72 72) u76 76) u112 112),(R (R Z7539 u40 40) u88 88),Z713⟩,⟨Z1528,(R Z5296 u124 124),Z1528,Z1528⟩,⟨(R u113 Z2539 113),(R Z6202 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3614,(R Z6964 u40 40),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,Z7122,(R u1 Z44 1)⟩,⟨Z978,(R (R Z4901 u72 72) u124 124),(R Z7754 u44 44),Z978⟩,⟨(R u102 Z1951 102),Z5488,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2929 49),Z6571,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4181 u124 124),(R Z7232 u82 82),(R u102 Z293 102)⟩,⟨(R Z1204 u22 22),(R Z5035 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2163,Z5751,Z2163,Z2163⟩,⟨(R u63 Z3233 63),(R Z6749 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4528,(R (R Z7404 u40 40) u88 88),(R u79 Z556 79)⟩,⟨(R u26 Z1405 26),Z5177,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2361,Z6079,Z2361,Z2361⟩,⟨Z3437,(R (R Z6864 u40 40) u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4768 u22 22) u72 72),(R Z7571 u40 40),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5323 u22 22) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6280,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3661,(R Z7002 u40 40),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3990 u72 72),(R (R Z7153 u40 40) u44 44),(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),(R Z4924 u76 76),(R Z7803 u44 44),(R Z1048 u22 22)⟩,⟨Z1989,Z5601,Z1989,Z1989⟩,⟨(R u58 Z2986 58),Z6616,(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨Z370,(R Z4268 u22 22),(R Z7253 u82 82),Z370⟩,⟨(R u26 Z1289 26),(R Z5057 u22 22),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2189,(R (R Z5848 u112 112) u124 124),Z2189,Z2189⟩,⟨(R u127 Z3254 127),Z6769,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4644 u124 124),(R (R Z7469 u40 40) u44 44),(R u15 Z634 15)⟩,⟨Z1447,(R Z5201 u22 22),Z1447,Z1447⟩,⟨(R u102 Z2394 102),Z6130,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3493,(R Z6894 u40 40),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4793 u22 22) u72 72),(R (R Z7616 u40 40) u118 118),(R u79 Z753 79)⟩,⟨(R Z1654 u88 88),(R Z5366 u22 22),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2706 49),(R Z6358 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3721,(R Z7044 u82 82),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R Z7087 u88 88),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4838 u72 72),(R Z7669 u40 40),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1770 36),(R (R Z5410 u22 22) u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z2814 63),(R Z6444 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R Z4058 u22 22) u76 76),(R Z7192 u82 82),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1129,(R Z4953 u76 76),Z1129,Z1129⟩,⟨Z2083,Z5690,Z2083,Z2083⟩,⟨(R u63 Z3140 63),(R Z6696 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u26 Z462 26),Z4326,(R (R Z7288 u82 82) u118 118),(R u26 Z462 26)⟩,⟨Z1355,Z5089,Z1355,Z1355⟩,⟨Z2295,(R Z5872 u124 124),Z2295,Z2295⟩,⟨(R u127 Z3292 127),Z6808,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z695,(R Z4724 u124 124),(R (R Z7517 u44 44) u88 88),Z695⟩,⟨Z1499,(R Z5254 u112 112),Z1499,Z1499⟩,⟨(R u113 Z2526 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3553,Z6926,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,Z7108,(R u65 Z31 65)⟩,⟨Z960,(R Z4886 u72 72),(R Z7714 u40 40),Z960⟩,⟨Z1886,Z5451,Z1886,Z1886⟩,⟨(R (R Z2880 u40 40) u52 52),Z6539,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨Z247,(R (R Z4114 u76 76) u124 124),(R Z7216 u82 82),Z247⟩,⟨Z1181,(R Z4999 u76 76),Z1181,Z1181⟩,⟨Z2134,(R Z5739 u112 112),Z2134,Z2134⟩,⟨(R u58 Z3196 58),(R Z6734 u88 88),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4464 u124 124),Z7354,(R Z510 u90 90)⟩,⟨Z1393,Z5142,Z1393,Z1393⟩,⟨Z2343,(R Z6035 u82 82),Z2343,Z2343⟩,⟨Z3375,Z6835,Z3375,Z3375⟩⟩,⟨⟨Z717,(R Z4751 u72 72),(R (R (R Z7547 u40 40) u44 44) u88 88),Z717⟩,⟨Z1535,(R Z5305 u124 124),Z1535,Z1535⟩,⟨(R u49 Z2547 49),(R (R Z6215 u44 44) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3620,(R Z6975 u40 40),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,Z7129,(R u65 Z65 65)⟩,⟨Z987,(R (R Z4905 u22 22) u76 76),(R (R Z7761 u44 44) u118 118),Z987⟩,⟨(R u102 Z1957 102),Z5493,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2955 113),(R Z6584 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4190 u22 22),(R Z7238 u82 82),(R u15 Z309 15)⟩,⟨(R u26 Z1236 26),(R Z5039 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2169,Z5831,Z2169,Z2169⟩,⟨(R u63 Z3238 63),(R Z6753 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z586,(R Z4538 u112 112),Z7412,Z586⟩,⟨(R u26 Z1409 26),(R Z5185 u124 124),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2370 u38 38),(R Z6095 u118 118),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3454,Z6870,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z741 15),(R Z4773 u72 72),(R Z7581 u40 40),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5341 u22 22),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6306,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3670,(R Z7016 u40 40),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4004 u72 72),Z7159,(R u65 Z130 65)⟩,⟨Z1057,(R (R Z4933 u76 76) u112 112),(R Z7819 u40 40),Z1057⟩,⟨Z2004,Z5635,Z2004,Z2004⟩,⟨(R u63 Z3024 63),(R Z6632 u40 40),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,(R Z4272 u22 22),(R Z7261 u82 82),Z406⟩,⟨(R u26 Z1293 26),(R Z5069 u112 112),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2217,(R Z5852 u124 124),Z2217,Z2217⟩,⟨(R u127 Z3258 127),(R Z6777 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4660 u112 112),(R Z7490 u88 88),(R u79 Z648 79)⟩,⟨Z1469,(R (R Z5206 u22 22) u124 124),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6139,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3500,(R Z6899 u118 118),Z3500,Z3500⟩⟩,⟨⟨Z758,(R (R (R Z4797 u22 22) u72 72) u124 124),(R Z7636 u40 40),Z758⟩,⟨Z1659,(R (R Z5371 u22 22) u124 124),Z1659,Z1659⟩,⟨(R u113 Z2739 113),(R (R Z6376 u40 40) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3742,(R (R Z7048 u44 44) u82 82),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R Z7091 u88 88),(R u65 Z19 65)⟩,⟨(R u26 Z878 26),(R Z4848 u72 72),(R Z7678 u44 44),(R u26 Z878 26)⟩,⟨Z1808,(R (R Z5414 u22 22) u112 112),Z1808,Z1808⟩,⟨(R u127 Z2837 127),(R Z6476 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4070 u76 76),(R (R Z7202 u82 82) u88 88),(R u1 Z200 1)⟩,⟨Z1142,(R Z4961 u76 76),Z1142,Z1142⟩,⟨Z2107,(R (R Z5703 u112 112) u124 124),Z2107,Z2107⟩,⟨(R u127 Z3154 127),Z6716,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4356 u112 112),(R Z7310 u88 88),(R u26 Z473 26)⟩,⟨Z1366,(R Z5100 u124 124),Z1366,Z1366⟩,⟨Z2316,Z5982,Z2316,Z2316⟩,⟨Z3317,Z6818,Z3317,Z3317⟩⟩,⟨⟨Z703,(R (R Z4734 u72 72) u76 76),(R (R Z7524 u40 40) u88 88),Z703⟩,⟨Z1504,Z5261,Z1504,Z1504⟩,⟨(R u113 Z2530 113),(R Z6186 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3578,(R Z6947 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,Z7112,(R u1 Z36 1)⟩,⟨Z967,(R Z4893 u72 72),(R Z7734 u40 40),Z967⟩,⟨(R Z1896 u38 38),Z5458,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2885 u40 40) u52 52),Z6547,(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4126 u22 22),(R (R Z7222 u44 44) u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨Z1190,(R Z5005 u76 76),Z1190,Z1190⟩,⟨(R u58 Z2142 58),(R Z5743 u112 112),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨Z3219,Z6738,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z518 15),Z4488,Z7373,(R u15 Z518 15)⟩,⟨(R u26 Z1397 26),(R Z5146 u124 124),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2348,Z6051,Z2348,Z2348⟩,⟨Z3394,Z6842,Z3394,Z3394⟩⟩,⟨⟨Z721,(R Z4756 u72 72),(R Z7553 u88 88),Z721⟩,⟨Z1542,(R Z5310 u124 124),Z1542,Z1542⟩,⟨(R u49 Z2551 49),(R Z6220 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3639,(R Z6980 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z3973 u72 72) u76 76),Z7133,(R Z87 u82 82)⟩,⟨(R u116 Z1005 116),(R Z4914 u76 76),(R Z7778 u40 40),(R u116 Z1005 116)⟩,⟨(R u102 Z1965 102),(R Z5503 u112 112),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u58 Z2971 58),(R Z6596 u118 118),(R u58 Z2971 58),(R u58 Z2971 58)⟩⟩,⟨⟨(R u79 Z341 79),Z4224,(R (R Z7243 u44 44) u82 82),(R u79 Z341 79)⟩,⟨Z1274,(R (R Z5049 u76 76) u124 124),Z1274,Z1274⟩,⟨Z2177,(R Z5837 u124 124),Z2177,Z2177⟩,⟨(R u63 Z3244 63),(R (R Z6757 u40 40) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4546 u124 124),(R Z7429 u44 44),(R Z590 u44 44)⟩,⟨Z1413,(R Z5189 u112 112),Z1413,Z1413⟩,⟨Z2380,Z6106,Z2380,Z2380⟩,⟨Z3460,(R Z6884 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4782 u72 72) u124 124),(R Z7592 u44 44),(R u79 Z745 79)⟩,⟨Z1617,(R (R Z5350 u22 22) u124 124),Z1617,Z1617⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z6318,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩,⟨Z3686,(R (R Z7029 u44 44) u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4024 u72 72),(R Z7168 u118 118),(R u36 Z150 36)⟩,⟨Z1064,(R (R Z4937 u22 22) u76 76),(R (R Z7828 u40 40) u118 118),Z1064⟩,⟨Z2010,(R Z5647 u112 112),Z2010,Z2010⟩,⟨Z3042,(R Z6640 u40 40),Z3042,Z3042⟩⟩,⟨⟨(R u1 Z426 1),(R Z4296 u22 22),(R (R Z7267 u44 44) u82 82),(R u1 Z426 1)⟩,⟨(R u58 (R u26 Z1298 26) 58),(R Z5073 u22 22),(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨Z2229,(R Z5859 u112 112),Z2229,Z2229⟩,⟨(R u127 Z3263 127),Z6787,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4680 u112 112),(R Z7497 u88 88),(R u79 Z659 79)⟩,⟨Z1478,Z5211,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6148,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3517,(R Z6905 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z762 15),(R Z4802 u72 72),(R Z7645 u40 40),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5395 u22 22) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2750 u118 118),Z6402,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3756,Z7056,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,Z7097,(R u65 Z23 65)⟩,⟨Z938,(R (R Z4855 u72 72) u112 112),Z7691,Z938⟩,⟨(R Z1814 u100 100),Z5432,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2847 127),(R Z6516 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4080 u76 76),(R (R Z7206 u82 82) u88 88),(R u65 Z221 65)⟩,⟨Z1167,(R Z4965 u76 76),Z1167,Z1167⟩,⟨Z2113,(R Z5728 u112 112),Z2113,Z2113⟩,⟨(R u127 Z3165 127),Z6721,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4424,Z7321,(R u26 Z478 26)⟩,⟨Z1375,(R Z5125 u124 124),Z1375,Z1375⟩,⟨Z2326,(R Z6001 u40 40),Z2326,Z2326⟩,⟨Z3324,Z6823,Z3324,Z3324⟩⟩,⟨⟨Z708,(R (R Z4739 u72 72) u76 76),(R (R Z7529 u88 88) u118 118),Z708⟩,⟨(R u26 Z1512 26),Z5267,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2534 113),(R Z6195 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3593,(R Z6953 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,Z7118,(R u1 Z40 1)⟩,⟨Z972,(R Z4897 u72 72),(R Z7748 u40 40),Z972⟩,⟨(R u102 Z1901 102),Z5463,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2912,Z6555,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z282 102),Z4160,(R Z7228 u82 82),(R u102 Z282 102)⟩,⟨Z1200,(R Z5009 u76 76),Z1200,Z1200⟩,⟨(R u58 Z2146 58),(R Z5747 u112 112),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R Z3227 u118 118),(R Z6743 u44 44),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4507 u124 124),(R Z7399 u88 88),(R u15 Z531 15)⟩,⟨Z1401,Z5173,Z1401,Z1401⟩,⟨Z2354,Z6063,Z2354,Z2354⟩,⟨Z3420,Z6852,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4764 u72 72) u112 112),(R (R Z7562 u88 88) u118 118),(R u15 Z727 15)⟩,⟨(R Z1549 u90 90),(R Z5315 u22 22),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2610 49),Z6244,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3652,(R Z6994 u40 40),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3980 u72 72),(R Z7145 u40 40),(R u65 Z115 65)⟩,⟨Z1023,(R (R Z4919 u76 76) u124 124),(R (R Z7789 u44 44) u118 118),Z1023⟩,⟨(R (R u102 Z1974 102) u118 118),Z5507,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u58 (R u26 Z2978 26) 58),(R Z6611 u44 44),(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4254 u22 22),(R Z7249 u82 82),(R Z349 u72 72)⟩,⟨(R Z1283 u90 90),(R (R Z5053 u76 76) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2185 u122 122),Z5842,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u127 Z3250 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4624,(R Z7454 u40 40),(R u15 Z620 15)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5193 u22 22),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2384,Z6118,Z2384,Z2384⟩,⟨Z3467,Z6890,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4787 u22 22) u72 72),(R Z7600 u44 44),(R u79 Z749 79)⟩,⟨Z1631,(R Z5360 u22 22),Z1631,Z1631⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),Z6336,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,⟨Z3704,(R Z7040 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4036 u72 72) u112 112),(R Z7178 u82 82),(R u36 Z160 36)⟩,⟨Z1074,(R (R Z4944 u22 22) u76 76),Z1074,Z1074⟩,⟨Z2022,Z5651,Z2022,Z2022⟩,⟨(R u127 Z3062 127),Z6659,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4305 u22 22) u124 124),(R (R (R Z7273 u40 40) u44 44) u82 82),(R u65 Z441 65)⟩,⟨(R u58 (R u26 Z1304 26) 58),(R Z5080 u22 22),(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨Z2240,(R (R Z5864 u112 112) u124 124),Z2240,Z2240⟩,⟨(R u63 Z3267 63),(R Z6795 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z686,(R Z4704 u124 124),(R Z7504 u88 88),Z686⟩,⟨Z1482,Z5219,Z1482,Z1482⟩,⟨(R (R Z2479 u40 40) u44 44),Z6156,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3525,(R Z6909 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z766 15),(R Z4810 u72 72),(R Z7650 u118 118),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5401 u22 22) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2775 u22 22),Z6412,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3761,(R Z7068 u88 88),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3769,(R Z7084 u88 88),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4835 u72 72),(R Z7660 u40 40),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1756 102),(R Z5407 u22 22),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2806,(R Z6430 u44 44),Z2806,Z2806⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z4048 u72 72),(R Z7184 u82 82),(R (R Z190 u72 72) u100 100)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R Z4949 u22 22) u76 76),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2029,Z5662,Z2029,Z2029⟩,⟨Z3124,(R (R Z6683 u44 44) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),(R Z4312 u22 22),(R (R Z7281 u82 82) u118 118),(R u65 Z452 65)⟩,⟨Z1341,(R Z5085 u22 22),Z1341,Z1341⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z5869 u112 112) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3272 63),(R (R Z6804 u88 88) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z692,(R (R Z4715 u112 112) u124 124),(R (R Z7510 u88 88) u118 118),Z692⟩,⟨Z1495,(R Z5245 u124 124),Z1495,Z1495⟩,⟨(R u49 Z2518 49),(R Z6171 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3546,(R (R Z6915 u82 82) u118 118),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3847,Z7103,(R u65 Z28 65)⟩,⟨Z949,(R Z4882 u72 72),(R Z7700 u44 44),Z949⟩,⟨(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),Z5442,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52)⟩,⟨Z2859,Z6535,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4106 u76 76) u112 112),(R (R Z7211 u82 82) u88 88),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),(R (R Z4989 u76 76) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2130,Z5735,Z2130,Z2130⟩,⟨(R u58 Z3188 58),(R Z6729 u118 118),(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨(R Z507 u76 76),Z4452,(R Z7338 u44 44),(R Z507 u76 76)⟩,⟨Z1389,Z5137,Z1389,Z1389⟩,⟨Z2340,(R Z6023 u118 118),Z2340,Z2340⟩,⟨Z3357,Z6831,Z3357,Z3357⟩⟩,⟨⟨Z714,(R (R Z4748 u72 72) u76 76),(R (R Z7541 u44 44) u88 88),Z714⟩,⟨Z1529,Z5297,Z1529,Z1529⟩,⟨(R u113 Z2540 113),(R Z6203 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3616,(R Z6966 u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R Z7123 u44 44),(R u1 Z45 1)⟩,⟨Z981,(R Z4902 u72 72),Z7755,Z981⟩,⟨(R u102 Z1952 102),(R Z5490 u112 112),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u49 Z2932 49),Z6572,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4183 u124 124),(R (R Z7233 u44 44) u82 82),(R Z294 u72 72)⟩,⟨(R Z1205 u22 22),(R Z5036 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2164,(R Z5752 u124 124),Z2164,Z2164⟩,⟨(R u63 Z3234 63),(R (R Z6750 u82 82) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4530,(R Z7405 u88 88),(R u79 Z557 79)⟩,⟨(R u26 Z1406 26),(R Z5181 u124 124),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2364,(R Z6083 u44 44),Z2364,Z2364⟩,⟨Z3439,(R Z6865 u40 40),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z735 15),(R Z4769 u72 72),(R Z7573 u44 44),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5324 u22 22),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6287 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3665,(R Z7004 u44 44),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3992 u72 72),(R Z7154 u40 40),(R u65 Z127 65)⟩,⟨Z1051,(R Z4925 u76 76),(R Z7808 u44 44),Z1051⟩,⟨(R Z1998 u40 40),Z5605,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3018,(R Z6623 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R Z375 u40 40),(R Z4269 u22 22),(R (R Z7255 u82 82) u118 118),(R Z375 u40 40)⟩,⟨(R u26 Z1290 26),Z5058,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2205,(R Z5849 u112 112),Z2205,Z2205⟩,⟨(R u127 Z3255 127),(R Z6772 u40 40),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4648,(R Z7470 u40 40),(R u79 Z645 79)⟩,⟨Z1452,(R Z5202 u22 22),Z1452,Z1452⟩,⟨(R Z2397 u112 112),Z6131,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3495,Z6895,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4794 u22 22) u72 72),(R Z7623 u44 44),(R u79 Z754 79)⟩,⟨Z1655,(R Z5368 u22 22),Z1655,Z1655⟩,⟨(R u49 Z2707 49),(R Z6362 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3733,(R Z7045 u82 82),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3810,(R (R Z7088 u40 40) u88 88),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4845 u72 72) u112 112),(R (R Z7671 u40 40) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1771 36),(R Z5411 u22 22),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u63 Z2815 63),Z6454,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z194,(R (R Z4060 u22 22) u76 76),(R (R Z7195 u40 40) u82 82),Z194⟩,⟨Z1130,(R Z4954 u76 76),Z1130,Z1130⟩,⟨Z2084,(R Z5691 u124 124),Z2084,Z2084⟩,⟨(R u127 Z3151 127),Z6713,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4328,(R Z7300 u40 40),(R u26 Z465 26)⟩,⟨Z1362,Z5091,Z1362,Z1362⟩,⟨Z2300,(R Z5962 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3294 127),(R Z6811 u40 40),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z696,Z4728,(R Z7518 u88 88),Z696⟩,⟨Z1500,Z5255,Z1500,Z1500⟩,⟨(R u113 Z2527 113),(R Z6182 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3572,(R Z6927 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,Z7109,(R u65 Z32 65)⟩,⟨Z964,(R (R Z4887 u72 72) u124 124),(R (R Z7716 u40 40) u118 118),Z964⟩,⟨(R Z1892 u38 38),(R Z5452 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2882 u40 40) u52 52),(R Z6542 u40 40),(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩⟩,⟨⟨Z249,(R (R Z4116 u76 76) u124 124),(R Z7217 u82 82),Z249⟩,⟨Z1187,(R (R Z5000 u76 76) u124 124),Z1187,Z1187⟩,⟨Z2135,Z5740,Z2135,Z2135⟩,⟨Z3197,Z6735,Z3197,Z3197⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4468,(R Z7355 u40 40),(R (R Z511 u76 76) u90 90)⟩,⟨Z1394,Z5143,Z1394,Z1394⟩,⟨Z2344,Z6040,Z2344,Z2344⟩,⟨Z3378,(R Z6837 u118 118),Z3378,Z3378⟩⟩,⟨⟨Z718,(R (R Z4752 u22 22) u72 72),(R (R Z7548 u40 40) u88 88),Z718⟩,⟨Z1536,(R Z5307 u112 112),Z1536,Z1536⟩,⟨(R u49 Z2548 49),(R (R Z6216 u44 44) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3632,Z6976,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R Z7130 u40 40),(R u65 Z66 65)⟩,⟨(R Z993 u52 52),(R Z4906 u76 76),(R Z7764 u118 118),(R Z993 u52 52)⟩,⟨(R u102 Z1959 102),Z5496,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2956 113),Z6587,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4192 u22 22),(R Z7239 u82 82),(R u15 Z314 15)⟩,⟨(R u26 Z1242 26),(R (R Z5040 u76 76) u124 124),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2171,(R (R Z5833 u112 112) u124 124),Z2171,Z2171⟩,⟨(R u63 Z3239 63),(R Z6754 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4540 u112 112),Z7424,(R Z587 u44 44)⟩,⟨(R u26 Z1410 26),Z5186,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2372 u38 38),(R Z6102 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3455,(R Z6874 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z742 79),(R Z4777 u72 72),(R Z7583 u44 44),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5345 u22 22),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z6310,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3680,(R (R Z7017 u40 40) u44 44),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z139,(R Z4006 u72 72),(R Z7161 u118 118),Z139⟩,⟨Z1058,(R Z4934 u76 76),(R (R Z7821 u40 40) u118 118),Z1058⟩,⟨Z2006,Z5642,Z2006,Z2006⟩,⟨(R u63 Z3025 63),(R (R Z6635 u40 40) u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4284 u22 22),(R (R Z7263 u82 82) u118 118),(R u1 Z408 1)⟩,⟨(R u58 (R u26 Z1295 26) 58),Z5070,(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨Z2218,(R Z5853 u112 112),Z2218,Z2218⟩,⟨(R u127 Z3259 127),Z6781,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4664,(R Z7491 u88 88),(R u79 Z656 79)⟩,⟨Z1470,(R Z5207 u22 22),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6140,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3501,(R Z6901 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4798 u22 22) u72 72),(R Z7638 u44 44),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5372 u22 22),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6387 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3745,(R Z7049 u82 82),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R (R Z7093 u88 88) u118 118),(R u65 Z20 65)⟩,⟨(R Z887 u22 22),(R Z4852 u72 72),(R (R Z7680 u44 44) u118 118),(R Z887 u22 22)⟩,⟨Z1809,(R (R Z5415 u22 22) u124 124),Z1809,Z1809⟩,⟨(R u127 Z2840 127),Z6494,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4072 u76 76),(R (R Z7203 u82 82) u88 88),(R u1 Z201 1)⟩,⟨Z1153,(R (R Z4962 u76 76) u112 112),Z1153,Z1153⟩,⟨Z2108,(R Z5704 u112 112),Z2108,Z2108⟩,⟨(R u127 Z3162 127),(R Z6717 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4360,(R (R Z7313 u40 40) u88 88),(R u26 Z475 26)⟩,⟨Z1369,Z5101,Z1369,Z1369⟩,⟨Z2318,Z5990,Z2318,Z2318⟩,⟨Z3318,Z6819,Z3318,Z3318⟩⟩,⟨⟨Z704,(R (R (R Z4735 u22 22) u72 72) u76 76),(R Z7525 u88 88),Z704⟩,⟨(R u26 Z1506 26),(R Z5264 u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2531 113),(R Z6190 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3579,(R Z6948 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R Z7113 u44 44),(R u1 Z37 1)⟩,⟨Z969,(R (R Z4894 u72 72) u112 112),(R Z7741 u40 40),Z969⟩,⟨Z1897,(R Z5460 u112 112),Z1897,Z1897⟩,⟨(R u116 Z2891 116),(R Z6551 u44 44),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4130,(R Z7223 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨Z1191,(R Z5006 u76 76),Z1191,Z1191⟩,⟨Z2143,Z5744,Z2143,Z2143⟩,⟨(R (R Z3224 u118 118) u122 122),Z6740,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z519 15),Z4496,(R (R Z7378 u40 40) u44 44),(R u15 Z519 15)⟩,⟨(R u26 Z1398 26),Z5147,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2349,Z6058,Z2349,Z2349⟩,⟨Z3395,(R Z6843 u44 44),Z3395,Z3395⟩⟩,⟨⟨Z722,(R Z4757 u72 72),(R (R Z7555 u88 88) u118 118),Z722⟩,⟨Z1546,Z5311,Z1546,Z1546⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z6226 u82 82) u118 118),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3641,(R Z6985 u40 40),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3974 u72 72) u76 76),(R Z7135 u118 118),(R u1 Z91 1)⟩,⟨(R u116 Z1006 116),(R Z4916 u76 76),(R (R Z7780 u40 40) u118 118),(R u116 Z1006 116)⟩,⟨(R u102 Z1968 102),(R (R Z5504 u112 112) u124 124),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u58 (R u26 Z2972 26) 58),(R Z6603 u40 40),(R u58 (R u26 Z2972 26) 58),(R u58 (R u26 Z2972 26) 58)⟩⟩,⟨⟨(R u79 Z343 79),Z4232,(R Z7244 u82 82),(R u79 Z343 79)⟩,⟨Z1277,(R Z5050 u76 76),Z1277,Z1277⟩,⟨Z2180,Z5838,Z2180,Z2180⟩,⟨(R u63 Z3247 63),(R Z6758 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4547 u124 124),Z7445,(R Z591 u44 44)⟩,⟨Z1414,(R Z5190 u124 124),Z1414,Z1414⟩,⟨Z2381,Z6108,Z2381,Z2381⟩,⟨Z3462,(R Z6887 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z746 79),(R Z4783 u72 72),Z7593,(R u79 Z746 79)⟩,⟨Z1620,(R Z5351 u22 22),Z1620,Z1620⟩,⟨(R (R u116 Z2695 116) u124 124),(R Z6332 u44 44),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,⟨Z3697,(R Z7032 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4026 u72 72),(R (R Z7174 u82 82) u88 88),(R u36 Z156 36)⟩,⟨Z1070,(R (R Z4939 u22 22) u76 76),(R Z7833 u44 44),Z1070⟩,⟨Z2013,(R (R Z5648 u112 112) u124 124),Z2013,Z2013⟩,⟨(R u127 Z3056 127),(R (R Z6647 u40 40) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4298 u22 22) u112 112),(R Z7268 u82 82),(R u65 Z434 65)⟩,⟨(R u58 (R u26 Z1301 26) 58),(R Z5075 u22 22),(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨Z2236,(R Z5860 u124 124),Z2236,Z2236⟩,⟨Z3264,(R Z6791 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z660 79),(R Z4688 u124 124),(R Z7501 u88 88),(R u79 Z660 79)⟩,⟨Z1479,Z5214,Z1479,Z1479⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6150 u44 44),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3519,(R Z6906 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z763 15),(R Z4806 u72 72),Z7646,(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5398 u22 22),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2755,Z6408,Z2755,Z2755⟩,⟨Z3758,Z7057,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,Z7098,(R u65 Z24 65)⟩,⟨Z939,(R Z4856 u72 72),(R Z7692 u44 44),Z939⟩,⟨(R Z1815 u100 100),Z5436,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2849 127),Z6519,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4092 u76 76),(R (R Z7207 u82 82) u88 88),(R u65 Z225 65)⟩,⟨Z1168,(R Z4979 u76 76),Z1168,Z1168⟩,⟨Z2115,(R Z5730 u124 124),Z2115,Z2115⟩,⟨(R u127 Z3166 127),(R Z6724 u40 40),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z481,Z4426,(R Z7325 u40 40),Z481⟩,⟨Z1376,Z5126,Z1376,Z1376⟩,⟨Z2327,(R Z6003 u40 40),Z2327,Z2327⟩,⟨Z3325,(R Z6824 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z709,(R (R Z4740 u72 72) u76 76),(R (R Z7532 u40 40) u88 88),Z709⟩,⟨(R u26 Z1513 26),(R Z5288 u112 112),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2535 113),(R Z6198 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3595,(R (R Z6954 u44 44) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,Z7119,(R u1 Z41 1)⟩,⟨Z973,(R (R Z4898 u72 72) u112 112),(R (R Z7749 u40 40) u44 44),Z973⟩,⟨(R u102 Z1905 102),Z5481,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6556,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u102 Z283 102),Z4168,(R Z7229 u82 82),(R u102 Z283 102)⟩,⟨Z1201,(R (R Z5010 u76 76) u124 124),Z1201,Z1201⟩,⟨(R u58 Z2153 58),(R (R Z5748 u112 112) u124 124),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R (R Z3228 u118 118) u122 122),Z6744,(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4508 u124 124),(R Z7400 u88 88),(R u79 Z550 79)⟩,⟨Z1402,(R Z5174 u112 112),Z1402,Z1402⟩,⟨Z2355,Z6068,Z2355,Z2355⟩,⟨Z3432,(R Z6856 u40 40),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z730 15),(R Z4765 u72 72),Z7567,(R u15 Z730 15)⟩,⟨(R Z1551 u90 90),(R Z5316 u22 22),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6246,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3654,(R Z6996 u44 44),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3984 u72 72),Z7148,(R u65 Z116 65)⟩,⟨Z1038,(R Z4920 u76 76),(R Z7792 u118 118),Z1038⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5508 u124 124),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u58 (R u26 Z2981 26) 58),(R Z6612 u44 44),(R u58 (R u26 Z2981 26) 58),(R u58 (R u26 Z2981 26) 58)⟩⟩,⟨⟨Z356,(R Z4262 u22 22),(R (R Z7250 u40 40) u82 82),Z356⟩,⟨(R Z1285 u90 90),(R (R Z5054 u76 76) u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2186 u122 122),(R Z5843 u112 112),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u127 Z3251 127),(R Z6765 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4628,(R Z7461 u40 40),(R u15 Z621 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5195 u22 22),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u102 Z2391 102),Z6120,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3488,Z6891,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4788 u22 22) u72 72),Z7601,(R u79 Z750 79)⟩,⟨Z1644,(R (R Z5361 u22 22) u124 124),Z1644,Z1644⟩,⟨Z2700,(R Z6342 u118 118),Z2700,Z2700⟩,⟨Z3706,(R Z7041 u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4040 u72 72),(R Z7180 u82 82),(R u36 Z161 36)⟩,⟨Z1075,(R (R Z4945 u22 22) u76 76),Z1075,Z1075⟩,⟨Z2024,(R Z5652 u124 124),Z2024,Z2024⟩,⟨(R u127 Z3063 127),(R Z6667 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4306 u22 22) u124 124),(R (R Z7274 u40 40) u82 82),(R u65 Z446 65)⟩,⟨(R u26 Z1305 26),(R Z5081 u22 22),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2241,(R Z5865 u112 112),Z2241,Z2241⟩,⟨(R u63 Z3268 63),(R Z6796 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z688,Z4708,(R (R Z7505 u40 40) u88 88),Z688⟩,⟨Z1483,(R Z5220 u124 124),Z1483,Z1483⟩,⟨(R u49 Z2510 49),(R Z6162 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3536,(R (R Z6910 u40 40) u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4811 u72 72) u124 124),(R Z7653 u40 40),(R u15 Z767 15)⟩,⟨Z1712,(R Z5402 u22 22),Z1712,Z1712⟩,⟨(R (R Z2776 u22 22) u38 38),Z6416,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3762,Z7071,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3771,(R Z7085 u88 88),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4836 u72 72) u124 124),(R Z7662 u44 44),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1762 u100 100),(R (R Z5408 u22 22) u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2808 63),(R Z6432 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4050 u76 76),(R (R Z7186 u82 82) u118 118),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R (R Z4950 u22 22) u76 76) u124 124),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u102 Z2059 102),(R Z5685 u124 124),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z3127 63),(R (R Z6684 u44 44) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z455,Z4318,(R (R Z7283 u44 44) u82 82),Z455⟩,⟨Z1343,(R (R Z5086 u22 22) u124 124),Z1343,Z1343⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R Z5870 u112 112),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,⟨(R u63 Z3273 63),Z6806,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z693,(R (R Z4716 u112 112) u124 124),(R Z7512 u88 88),Z693⟩,⟨Z1496,Z5246,Z1496,Z1496⟩,⟨(R u49 Z2524 49),(R Z6172 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3547,Z6920,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R Z7105 u118 118),(R u65 Z29 65)⟩,⟨Z950,(R Z4884 u72 72),(R Z7705 u40 40),Z950⟩,⟨(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),Z5443,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52)⟩,⟨Z2863,Z6536,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4108 u76 76) u112 112),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),(R Z4990 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2131,(R Z5736 u124 124),Z2131,Z2131⟩,⟨(R u58 Z3194 58),(R Z6731 u82 82),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4456 u112 112),Z7339,(R (R Z508 u76 76) u90 90)⟩,⟨Z1390,Z5140,Z1390,Z1390⟩,⟨Z2341,Z6031,Z2341,Z2341⟩,⟨Z3372,(R Z6832 u40 40),Z3372,Z3372⟩⟩,⟨⟨Z715,(R (R (R Z4749 u72 72) u76 76) u124 124),(R Z7542 u88 88),Z715⟩,⟨Z1530,Z5302,Z1530,Z1530⟩,⟨Z2541,(R (R Z6207 u40 40) u82 82),Z2541,Z2541⟩,⟨Z3618,Z6972,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,Z7124,(R u65 Z62 65)⟩,⟨Z982,(R (R Z4903 u72 72) u124 124),(R Z7757 u118 118),Z982⟩,⟨(R u102 Z1954 102),Z5491,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2952 113),(R Z6576 u40 40),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,(R Z4184 u124 124),(R Z7234 u82 82),Z300⟩,⟨(R Z1208 u22 22),(R Z5037 u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2166,(R Z5819 u112 112),Z2166,Z2166⟩,⟨(R u63 Z3235 63),(R Z6751 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4532,(R (R Z7406 u44 44) u88 88),(R Z562 u76 76)⟩,⟨(R u26 Z1407 26),(R Z5183 u112 112),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2367,Z6087,Z2367,Z2367⟩,⟨Z3451,(R (R Z6867 u40 40) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z737 15),(R Z4771 u72 72),Z7574,(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5325 u22 22) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6294 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3666,(R Z7007 u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3998 u72 72),(R (R Z7156 u40 40) u118 118),(R u65 Z128 65)⟩,⟨Z1052,(R Z4926 u76 76),(R (R Z7810 u44 44) u118 118),Z1052⟩,⟨(R Z2001 u40 40),(R Z5606 u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3019 63),(R Z6624 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4270 u22 22),(R (R Z7258 u40 40) u82 82),(R Z377 u40 40)⟩,⟨(R u26 Z1291 26),Z5062,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2212 u44 44),(R Z5850 u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3256 127),(R Z6774 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4652,(R (R Z7472 u40 40) u118 118),(R u79 Z646 79)⟩,⟨Z1465,(R (R Z5204 u22 22) u112 112),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6136,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3496,(R Z6896 u44 44),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4795 u22 22) u72 72) u112 112),(R (R Z7625 u44 44) u118 118),(R u79 Z755 79)⟩,⟨(R Z1656 u88 88),(R (R Z5369 u22 22) u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2719 49),(R Z6363 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3735,(R (R Z7046 u40 40) u82 82),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3813,(R Z7089 u88 88),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4846 u72 72),(R Z7673 u44 44),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1772 36),(R (R Z5412 u22 22) u112 112),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u63 Z2826 63),Z6460,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4062 u76 76),(R (R Z7197 u44 44) u82 82),(R u1 Z195 1)⟩,⟨Z1132,(R Z4955 u76 76),Z1132,Z1132⟩,⟨Z2104,(R Z5696 u124 124),Z2104,Z2104⟩,⟨(R u127 Z3152 127),(R Z6714 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4350,(R Z7308 u88 88),(R u26 Z471 26)⟩,⟨Z1363,(R Z5098 u112 112),Z1363,Z1363⟩,⟨Z2304,(R Z5963 u82 82),Z2304,Z2304⟩,⟨(R u127 Z3299 127),(R Z6813 u44 44),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z697,(R Z4732 u124 124),(R (R Z7520 u88 88) u118 118),Z697⟩,⟨(R u26 Z1501 26),(R Z5256 u124 124),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2528 113),(R Z6184 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3574,(R Z6932 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,Z7110,(R u65 Z34 65)⟩,⟨Z965,(R Z4888 u72 72),(R Z7723 u44 44),Z965⟩,⟨(R Z1893 u38 38),Z5453,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2883 u40 40),(R Z6543 u40 40),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z258,(R Z4120 u76 76),(R Z7218 u82 82),Z258⟩,⟨Z1188,(R Z5001 u76 76),Z1188,Z1188⟩,⟨Z2136,(R Z5741 u124 124),Z2136,Z2136⟩,⟨Z3201,Z6736,Z3201,Z3201⟩⟩,⟨⟨Z512,Z4472,Z7358,Z512⟩,⟨(R u26 Z1395 26),(R Z5144 u112 112),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2345,(R Z6046 u88 88),Z2345,Z2345⟩,⟨Z3380,Z6840,Z3380,Z3380⟩⟩,⟨⟨Z719,(R Z4753 u72 72),(R (R (R Z7550 u40 40) u88 88) u118 118),Z719⟩,⟨Z1540,(R (R Z5308 u112 112) u124 124),Z1540,Z1540⟩,⟨(R u58 (R u49 Z2549 49) 58),(R Z6218 u82 82),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3635,(R Z6977 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,Z7131,(R u65 Z68 65)⟩,⟨(R Z995 u52 52),(R Z4908 u76 76),(R Z7771 u44 44),(R Z995 u52 52)⟩,⟨(R u102 Z1961 102),(R Z5499 u112 112),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2958 113),Z6588,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4208,(R Z7240 u82 82),(R u15 Z320 15)⟩,⟨Z1261,(R Z5041 u76 76),Z1261,Z1261⟩,⟨Z2173,(R Z5834 u112 112),Z2173,Z2173⟩,⟨(R u63 Z3241 63),(R Z6755 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4544,Z7426,(R Z588 u44 44)⟩,⟨Z1411,(R Z5187 u112 112),Z1411,Z1411⟩,⟨(R Z2373 u38 38),(R Z6103 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3456,(R (R Z6876 u44 44) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4780 u72 72) u112 112),Z7584,(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5348 u22 22) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 Z2680 116),Z6311,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3683,(R (R Z7020 u40 40) u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z141,(R Z4008 u72 72),(R Z7163 u44 44),Z141⟩,⟨Z1059,(R (R Z4935 u76 76) u124 124),(R (R Z7823 u40 40) u44 44),Z1059⟩,⟨Z2007,(R Z5643 u112 112),Z2007,Z2007⟩,⟨(R u63 Z3036 63),(R (R Z6636 u40 40) u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4288 u22 22),(R (R Z7265 u40 40) u82 82),(R u1 Z414 1)⟩,⟨(R u26 Z1296 26),(R Z5071 u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2223,Z5856,Z2223,Z2223⟩,⟨(R u127 Z3260 127),Z6783,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4668 u124 124),(R (R Z7494 u40 40) u88 88),(R u79 Z657 79)⟩,⟨Z1471,Z5209,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6143 u40 40),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3505,(R (R Z6903 u82 82) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z760 15),(R Z4800 u72 72),Z7643,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5393 u22 22) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6388 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3746,(R (R Z7051 u82 82) u118 118),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,Z7095,(R u65 Z21 65)⟩,⟨Z917,(R Z4853 u72 72),Z7689,Z917⟩,⟨(R Z1812 u100 100),(R Z5416 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2841 127),Z6495,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4076 u76 76),(R (R Z7204 u82 82) u88 88),(R u1 Z206 1)⟩,⟨Z1154,(R Z4963 u76 76),Z1154,Z1154⟩,⟨Z2110,(R Z5705 u124 124),Z2110,Z2110⟩,⟨(R u127 Z3163 127),Z6719,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4364 u124 124),(R (R Z7315 u44 44) u88 88),(R u26 Z476 26)⟩,⟨Z1370,(R Z5123 u112 112),Z1370,Z1370⟩,⟨Z2319,Z5991,Z2319,Z2319⟩,⟨Z3321,Z6821,Z3321,Z3321⟩⟩,⟨⟨Z705,(R (R Z4736 u72 72) u76 76),(R (R Z7526 u44 44) u88 88),Z705⟩,⟨(R u26 Z1507 26),Z5265,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2532 113),(R Z6192 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3589,(R Z6949 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,Z7114,(R u1 Z38 1)⟩,⟨Z970,(R Z4895 u72 72),(R Z7743 u44 44),Z970⟩,⟨(R u102 Z1899 102),Z5461,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u116 Z2902 116),(R Z6552 u44 44),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4140,(R (R Z7225 u82 82) u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨Z1192,(R Z5007 u76 76),Z1192,Z1192⟩,⟨(R u58 Z2144 58),(R Z5745 u124 124),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z6741 u40 40),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4500 u112 112),(R (R Z7381 u40 40) u118 118),(R u15 Z524 15)⟩,⟨Z1399,(R Z5170 u124 124),Z1399,Z1399⟩,⟨Z2351,Z6059,Z2351,Z2351⟩,⟨Z3397,Z6844,Z3397,Z3397⟩⟩,⟨⟨Z723,(R Z4761 u72 72),(R (R Z7557 u44 44) u88 88),Z723⟩,⟨(R Z1547 u90 90),(R Z5312 u124 124),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2594,(R (R Z6227 u82 82) u118 118),Z2594,Z2594⟩,⟨Z3642,(R Z6987 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3975 u72 72) u76 76),(R Z7138 u40 40),(R u1 Z92 1)⟩,⟨(R u116 Z1016 116),(R (R Z4917 u76 76) u112 112),(R Z7782 u44 44),(R u116 Z1016 116)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5505 u112 112),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u58 Z2976 58),Z6607,(R u58 Z2976 58),(R u58 Z2976 58)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4248 u124 124),(R (R Z7246 u82 82) u118 118),(R u79 Z344 79)⟩,⟨Z1280,(R (R Z5051 u76 76) u112 112),Z1280,Z1280⟩,⟨(R Z2183 u122 122),(R Z5839 u112 112),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u127 Z3248 127),(R (R Z6759 u44 44) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,(R Z4548 u124 124),(R Z7446 u40 40),Z618⟩,⟨Z1425,Z5191,Z1425,Z1425⟩,⟨(R u102 Z2382 102),Z6112,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3463,Z6888,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4784 u22 22) u72 72),(R Z7595 u118 118),(R u79 Z747 79)⟩,⟨Z1629,(R Z5352 u22 22),Z1629,Z1629⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z6334,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,⟨Z3701,(R Z7037 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z158,(R Z4028 u72 72),(R Z7176 u82 82),Z158⟩,⟨Z1071,(R (R Z4940 u22 22) u76 76),(R (R Z7844 u44 44) u118 118),Z1071⟩,⟨Z2015,(R Z5649 u112 112),Z2015,Z2015⟩,⟨(R u127 Z3057 127),(R Z6656 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4300 u22 22) u112 112),(R (R Z7270 u82 82) u118 118),(R u65 Z437 65)⟩,⟨(R u26 Z1302 26),(R Z5076 u22 22),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2237,(R Z5862 u124 124),Z2237,Z2237⟩,⟨(R u63 Z3265 63),(R Z6793 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z669,(R Z4696 u112 112),(R Z7502 u88 88),Z669⟩,⟨Z1480,Z5215,Z1480,Z1480⟩,⟨(R Z2477 u44 44),(R Z6152 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3521,(R Z6907 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z764 15),(R Z4807 u72 72),(R Z7647 u44 44),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5399 u22 22) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2764,Z6410,Z2764,Z2764⟩,⟨Z3759,Z7058,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,Z7099,(R u65 Z25 65)⟩,⟨Z940,(R (R Z4857 u72 72) u124 124),Z7693,Z940⟩,⟨Z1817,(R Z5439 u112 112),Z1817,Z1817⟩,⟨(R u127 Z2850 127),(R Z6526 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4098 u76 76),(R (R (R Z7208 u40 40) u82 82) u88 88),(R u65 Z226 65)⟩,⟨Z1171,(R Z4980 u76 76),Z1171,Z1171⟩,⟨Z2116,Z5731,Z2116,Z2116⟩,⟨Z3175,Z6725,Z3175,Z3175⟩⟩,⟨⟨Z492,Z4428,Z7332,Z492⟩,⟨Z1381,Z5127,Z1381,Z1381⟩,⟨Z2329,(R Z6012 u44 44),Z2329,Z2329⟩,⟨Z3326,Z6825,Z3326,Z3326⟩⟩,⟨⟨Z710,(R (R Z4744 u72 72) u76 76),(R (R Z7534 u44 44) u88 88),Z710⟩,⟨Z1516,(R Z5294 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2537 113),(R Z6199 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3596,(R Z6955 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,Z7120,(R u1 Z42 1)⟩,⟨Z975,(R (R (R Z4899 u72 72) u112 112) u124 124),(R Z7750 u40 40),Z975⟩,⟨(R u102 Z1906 102),(R Z5484 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z6562 u118 118),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4176 u112 112),(R Z7230 u82 82),(R u102 Z291 102)⟩,⟨Z1202,(R Z5011 u76 76),Z1202,Z1202⟩,⟨(R u58 Z2155 58),(R Z5749 u112 112),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z6746 u118 118),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z551 79),Z4512,(R Z7401 u88 88),(R u79 Z551 79)⟩,⟨Z1403,Z5175,Z1403,Z1403⟩,⟨Z2358,Z6071,Z2358,Z2358⟩,⟨Z3433,(R Z6858 u44 44),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4766 u72 72) u124 124),Z7568,(R u15 Z731 15)⟩,⟨(R Z1552 u90 90),(R Z5320 u22 22),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6248,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3656,Z6997,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3986 u22 22) u72 72),(R Z7150 u118 118),(R u65 Z117 65)⟩,⟨(R Z1045 u22 22),(R (R Z4921 u22 22) u76 76),(R (R Z7798 u40 40) u44 44),(R Z1045 u22 22)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5594 u112 112),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u58 (R u26 Z2983 26) 58),Z6614,(R u58 (R u26 Z2983 26) 58),(R u58 (R u26 Z2983 26) 58)⟩⟩,⟨⟨Z359,(R Z4264 u22 22),(R Z7251 u82 82),Z359⟩,⟨(R Z1286 u90 90),(R Z5055 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2187 u122 122),Z5846,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3252 127),Z6767,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4632,Z7464,(R u15 Z622 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5197 u22 22),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u102 Z2392 102),Z6122,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3489,Z6892,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4791 u22 22) u72 72),Z7608,(R u79 Z751 79)⟩,⟨Z1645,(R Z5362 u22 22),Z1645,Z1645⟩,⟨(R u49 Z2701 49),(R Z6343 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3716,(R Z7042 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4042 u72 72) u124 124),(R (R Z7181 u40 40) u82 82),Z162⟩,⟨Z1110,(R (R Z4946 u22 22) u76 76),Z1110,Z1110⟩,⟨Z2025,(R Z5659 u112 112),Z2025,Z2025⟩,⟨(R Z3068 u124 124),(R Z6668 u118 118),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4307 u22 22) u124 124),(R (R (R Z7276 u40 40) u82 82) u118 118),(R u65 Z447 65)⟩,⟨(R u58 (R u26 Z1306 26) 58),(R Z5082 u22 22),(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z5866 u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨(R u63 Z3269 63),(R (R Z6799 u40 40) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z689,(R Z4712 u112 112),(R Z7506 u88 88),Z689⟩,⟨Z1491,Z5221,Z1491,Z1491⟩,⟨(R u49 Z2511 49),(R Z6163 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3540,(R Z6911 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z768 15),(R Z4812 u72 72),(R Z7655 u44 44),(R u15 Z768 15)⟩,⟨(R u36 Z1727 36),(R (R Z5404 u22 22) u112 112),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6420,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3763,(R Z7080 u118 118),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,(R Z7086 u88 88),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4837 u72 72),(R (R Z7668 u40 40) u44 44),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1765,(R Z5409 u22 22),Z1765,Z1765⟩,⟨(R u63 Z2811 63),Z6435,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4052 u76 76),(R (R Z7188 u82 82) u88 88),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R Z4951 u22 22) u76 76),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R Z5689 u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R u63 Z3128 63),(R Z6695 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z459,Z4322,(R (R (R Z7285 u44 44) u82 82) u118 118),Z459⟩,⟨Z1350,(R Z5087 u22 22),Z1350,Z1350⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R Z5871 u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,⟨(R u63 Z3274 63),Z6807,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z694,(R Z4720 u112 112),(R (R Z7515 u40 40) u88 88),Z694⟩,⟨Z1497,Z5247,Z1497,Z1497⟩,⟨(R u113 Z2525 113),(R Z6174 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3551,(R Z6925 u40 40),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3855,Z7107,(R u65 Z30 65)⟩,⟨Z951,(R (R Z4885 u72 72) u112 112),(R (R Z7713 u40 40) u44 44),Z951⟩,⟨Z1871,(R Z5450 u112 112),Z1871,Z1871⟩,⟨Z2874,Z6538,Z2874,Z2874⟩⟩,⟨⟨Z244,(R Z4112 u76 76),(R Z7215 u82 82),Z244⟩,⟨(R Z1180 u88 88),(R Z4991 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2133,Z5737,Z2133,Z2133⟩,⟨(R u58 Z3195 58),Z6732,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4462 u124 124),(R Z7346 u40 40),(R (R Z509 u76 76) u90 90)⟩,⟨Z1392,Z5141,Z1392,Z1392⟩,⟨Z2342,(R Z6034 u82 82),Z2342,Z2342⟩,⟨Z3373,(R Z6834 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z716,(R (R Z4750 u72 72) u76 76),(R (R Z7546 u40 40) u88 88),Z716⟩,⟨Z1534,(R Z5303 u112 112),Z1534,Z1534⟩,⟨(R u58 (R u49 Z2546 49) 58),(R (R Z6214 u44 44) u82 82),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3619,Z6973,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R Z7126 u118 118),(R u65 Z63 65)⟩,⟨Z984,(R Z4904 u76 76),(R Z7759 u44 44),Z984⟩,⟨(R u102 Z1955 102),(R Z5492 u124 124),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2953 113),Z6580,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4188,(R (R Z7236 u82 82) u118 118),(R u15 Z308 15)⟩,⟨Z1235,(R (R Z5038 u76 76) u112 112),Z1235,Z1235⟩,⟨Z2167,(R Z5824 u112 112),Z2167,Z2167⟩,⟨(R u63 Z3237 63),(R Z6752 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z579,Z4536,(R Z7407 u88 88),Z579⟩,⟨(R u26 Z1408 26),Z5184,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2369 u38 38),Z6088,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3452,(R Z6869 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z739 15),(R Z4772 u72 72),Z7578,(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5326 u22 22),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),Z6300,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3668,Z7012,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4000 u72 72),(R Z7158 u44 44),(R u65 Z129 65)⟩,⟨Z1053,(R Z4930 u76 76),(R (R Z7818 u40 40) u44 44),Z1053⟩,⟨(R Z2002 u40 40),(R Z5634 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3023 63),(R Z6631 u40 40),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4271 u22 22),(R (R Z7260 u44 44) u82 82),(R Z378 u40 40)⟩,⟨(R u58 (R u26 Z1292 26) 58),Z5066,(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨(R Z2214 u44 44),Z5851,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3257 127),Z6775,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4656,(R Z7489 u88 88),(R u79 Z647 79)⟩,⟨Z1468,(R Z5205 u22 22),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6138,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3498,Z6897,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4796 u22 22) u72 72),Z7633,(R u79 Z757 79)⟩,⟨(R Z1657 u88 88),(R Z5370 u22 22),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2738 113),(R Z6370 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3739,(R Z7047 u82 82),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3814,(R (R Z7090 u44 44) u88 88),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4847 u72 72) u124 124),Z7674,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1791,(R (R (R Z5413 u22 22) u112 112) u124 124),Z1791,Z1791⟩,⟨(R u127 Z2834 127),(R Z6474 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4064 u76 76),(R Z7198 u82 82),(R u1 Z199 1)⟩,⟨Z1141,(R Z4959 u76 76),Z1141,Z1141⟩,⟨Z2105,(R Z5700 u124 124),Z2105,Z2105⟩,⟨(R u127 Z3153 127),Z6715,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z472,(R Z4354 u112 112),(R Z7309 u88 88),Z472⟩,⟨Z1364,Z5099,Z1364,Z1364⟩,⟨Z2315,(R Z5974 u88 88),Z2315,Z2315⟩,⟨(R (R Z3316 u112 112) u124 124),Z6814,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨Z702,(R (R Z4733 u72 72) u76 76),(R Z7523 u88 88),Z702⟩,⟨Z1503,Z5257,Z1503,Z1503⟩,⟨(R u113 Z2529 113),(R Z6185 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3575,Z6940,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3862,(R Z7111 u40 40),Z35⟩,⟨Z966,(R Z4891 u72 72),Z7733,Z966⟩,⟨(R Z1894 u38 38),Z5457,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2884 u40 40) u52 52),Z6546,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R Z268 u22 22),Z4124,(R (R Z7220 u40 40) u82 82),(R Z268 u22 22)⟩,⟨Z1189,(R Z5004 u76 76),Z1189,Z1189⟩,⟨Z2141,Z5742,Z2141,Z2141⟩,⟨Z3213,Z6737,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z517 15),Z4484,(R Z7365 u44 44),(R u15 Z517 15)⟩,⟨(R u26 Z1396 26),Z5145,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2347,Z6050,Z2347,Z2347⟩,⟨Z3392,(R Z6841 u40 40),Z3392,Z3392⟩⟩,⟨⟨Z720,(R Z4755 u72 72),(R (R Z7552 u44 44) u88 88),Z720⟩,⟨Z1541,(R Z5309 u112 112),Z1541,Z1541⟩,⟨(R u58 (R u49 Z2550 49) 58),(R Z6219 u82 82),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3637,Z6978,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3930,(R Z7132 u44 44),(R u65 Z70 65)⟩,⟨Z1004,(R Z4910 u76 76),(R (R Z7777 u40 40) u44 44),Z1004⟩,⟨(R u102 Z1963 102),(R Z5501 u124 124),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2961 u122 122),(R Z6595 u118 118),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z340 79),Z4212,(R (R Z7241 u40 40) u82 82),(R u79 Z340 79)⟩,⟨Z1273,(R (R Z5047 u76 76) u112 112),Z1273,Z1273⟩,⟨Z2175,(R Z5835 u124 124),Z2175,Z2175⟩,⟨(R u63 Z3242 63),(R Z6756 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4545 u124 124),(R Z7427 u40 40),(R Z589 u44 44)⟩,⟨Z1412,(R (R Z5188 u112 112) u124 124),Z1412,Z1412⟩,⟨(R u102 Z2379 102),(R Z6104 u82 82),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3458,(R Z6879 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z744 79),(R Z4781 u72 72),(R Z7590 u40 40),(R u79 Z744 79)⟩,⟨Z1606,(R Z5349 u22 22),Z1606,Z1606⟩,⟨(R u116 Z2686 116),Z6316,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3684,(R Z7027 u44 44),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z146,(R Z4020 u72 72),(R (R Z7165 u44 44) u118 118),Z146⟩,⟨Z1063,(R Z4936 u76 76),(R (R (R Z7825 u40 40) u44 44) u118 118),Z1063⟩,⟨Z2009,(R Z5645 u124 124),Z2009,Z2009⟩,⟨(R u63 Z3037 63),(R Z6639 u40 40),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4292 u22 22),(R Z7266 u82 82),(R u1 Z415 1)⟩,⟨(R u58 (R u26 Z1297 26) 58),Z5072,(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨Z2224,(R (R Z5858 u112 112) u124 124),Z2224,Z2224⟩,⟨(R u127 Z3261 127),(R Z6786 u40 40),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4672,(R (R Z7496 u44 44) u88 88),(R u79 Z658 79)⟩,⟨Z1473,Z5210,Z1473,Z1473⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6146,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3510,(R Z6904 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z761 15),(R Z4801 u72 72),Z7644,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5394 u22 22),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z6394 u88 88) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3747,(R Z7054 u88 88),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,Z7096,(R u65 Z22 65)⟩,⟨Z922,(R Z4854 u72 72),(R Z7690 u40 40),Z922⟩,⟨(R Z1813 u100 100),(R (R Z5417 u22 22) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2846 127),Z6512,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4078 u76 76),(R (R Z7205 u82 82) u88 88),(R u1 Z213 1)⟩,⟨Z1155,(R (R Z4964 u76 76) u124 124),Z1155,Z1155⟩,⟨Z2112,Z5706,Z2112,Z2112⟩,⟨(R u127 Z3164 127),Z6720,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z477,Z4366,(R Z7316 u88 88),Z477⟩,⟨Z1371,Z5124,Z1371,Z1371⟩,⟨Z2321,Z5999,Z2321,Z2321⟩,⟨Z3322,(R Z6822 u40 40),Z3322,Z3322⟩⟩,⟨⟨Z707,(R (R Z4738 u72 72) u76 76),(R Z7527 u88 88),Z707⟩,⟨Z1510,(R Z5266 u124 124),Z1510,Z1510⟩,⟨(R u113 Z2533 113),(R Z6194 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3591,(R (R Z6952 u40 40) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R Z7116 u118 118),(R u1 Z39 1)⟩,⟨Z971,(R (R Z4896 u72 72) u124 124),Z7744,Z971⟩,⟨(R u102 Z1900 102),(R Z5462 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6554,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4148,(R Z7227 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨Z1199,(R (R Z5008 u76 76) u112 112),Z1199,Z1199⟩,⟨Z2145,Z5746,Z2145,Z2145⟩,⟨(R Z3226 u122 122),Z6742,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4505 u124 124),(R Z7398 u88 88),(R u15 Z529 15)⟩,⟨Z1400,Z5171,Z1400,Z1400⟩,⟨Z2352,Z6062,Z2352,Z2352⟩,⟨Z3399,(R Z6846 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z726 15),(R Z4763 u72 72),(R (R (R Z7559 u44 44) u88 88) u118 118),(R u15 Z726 15)⟩,⟨(R Z1548 u90 90),(R Z5314 u22 22),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2609 49),Z6242,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3649,Z6988,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3976 u72 72) u76 76),(R Z7140 u44 44),(R u1 Z104 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4918 u76 76),(R Z7787 u44 44),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z5506 u124 124),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u58 Z2977 58),Z6608,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u79 Z346 79),Z4252,(R Z7248 u82 82),(R u79 Z346 79)⟩,⟨(R Z1282 u90 90),(R (R (R Z5052 u76 76) u112 112) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2184,Z5840,Z2184,Z2184⟩,⟨(R u127 Z3249 127),(R Z6760 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4552,Z7449,(R u15 Z619 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5192 u124 124),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u102 Z2383 102),(R Z6114 u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3465,Z6889,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4786 u22 22) u72 72),(R Z7598 u40 40),(R u79 Z748 79)⟩,⟨Z1630,(R (R Z5359 u22 22) u112 112),Z1630,Z1630⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),Z6335,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩,⟨Z3703,(R (R Z7039 u82 82) u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4032 u72 72),(R Z7177 u82 82),(R u36 Z159 36)⟩,⟨Z1072,(R (R Z4941 u22 22) u76 76),Z1072,Z1072⟩,⟨Z2016,(R Z5650 u124 124),Z2016,Z2016⟩,⟨(R u127 Z3061 127),Z6658,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4304 u22 22),(R (R Z7272 u40 40) u82 82),(R u65 Z440 65)⟩,⟨(R u58 (R u26 Z1303 26) 58),(R Z5077 u22 22),(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨Z2238,(R Z5863 u112 112),Z2238,Z2238⟩,⟨(R u63 Z3266 63),(R Z6794 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z671,(R Z4702 u124 124),(R Z7503 u88 88),Z671⟩,⟨Z1481,(R Z5218 u112 112),Z1481,Z1481⟩,⟨(R Z2478 u40 40),Z6155,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3524,(R Z6908 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4809 u72 72) u112 112),Z7648,(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5400 u22 22),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2774 u38 38),Z6411,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3760,(R Z7061 u40 40),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3831,(R Z7100 u40 40),(R u65 Z26 65)⟩,⟨Z941,(R Z4858 u72 72),(R Z7695 u118 118),Z941⟩,⟨(R u36 Z1822 36),Z5440,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2852 127),(R Z6527 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4100 u76 76),(R (R Z7209 u82 82) u88 88),(R u65 Z227 65)⟩,⟨Z1174,(R Z4984 u76 76),Z1174,Z1174⟩,⟨Z2121,Z5733,Z2121,Z2121⟩,⟨Z3177,(R Z6726 u44 44),Z3177,Z3177⟩⟩,⟨⟨Z503,Z4440,Z7333,Z503⟩,⟨Z1382,Z5135,Z1382,Z1382⟩,⟨Z2331,Z6015,Z2331,Z2331⟩,⟨Z3327,(R Z6827 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z711,(R (R Z4746 u72 72) u76 76),(R (R Z7537 u88 88) u118 118),Z711⟩,⟨(R u26 Z1519 26),Z5295,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2538 113),(R Z6200 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3613,Z6959,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R Z7121 u40 40),(R u1 Z43 1)⟩,⟨Z976,(R (R Z4900 u72 72) u112 112),(R (R Z7752 u40 40) u118 118),Z976⟩,⟨Z1923,(R Z5486 u124 124),Z1923,Z1923⟩,⟨(R u49 Z2926 49),(R Z6563 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 Z292 102),Z4180,(R (R Z7231 u40 40) u82 82),(R u102 Z292 102)⟩,⟨(R Z1203 u22 22),(R (R Z5034 u76 76) u124 124),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u58 Z2156 58),(R Z5750 u124 124),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u63 Z3232 63),(R Z6748 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4524,(R Z7403 u88 88),(R u79 Z555 79)⟩,⟨Z1404,(R Z5176 u124 124),Z1404,Z1404⟩,⟨Z2360,(R Z6075 u40 40),Z2360,Z2360⟩,⟨Z3434,Z6859,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z732 15),(R Z4767 u72 72),Z7569,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5322 u22 22),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6276 u44 44),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3660,(R Z6999 u118 118),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3988 u22 22) u72 72),(R Z7152 u40 40),(R u65 Z118 65)⟩,⟨(R Z1046 u22 22),(R Z4922 u76 76),(R (R Z7801 u40 40) u118 118),(R Z1046 u22 22)⟩,⟨Z1977,(R Z5596 u124 124),Z1977,Z1977⟩,⟨(R u58 (R u26 Z2984 26) 58),Z6615,(R u58 (R u26 Z2984 26) 58),(R u58 (R u26 Z2984 26) 58)⟩⟩,⟨⟨Z365,(R Z4266 u22 22),(R (R Z7252 u44 44) u82 82),Z365⟩,⟨Z1287,(R (R Z5056 u76 76) u124 124),Z1287,Z1287⟩,⟨(R Z2188 u122 122),(R Z5847 u112 112),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u127 Z3253 127),Z6768,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4636 u112 112),(R Z7468 u40 40),(R u15 Z632 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z5200 u22 22),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2393,Z6128,Z2393,Z2393⟩,⟨Z3491,Z6893,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4792 u22 22) u72 72),(R (R Z7613 u40 40) u44 44),(R u79 Z752 79)⟩,⟨(R Z1653 u88 88),(R Z5365 u22 22),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2705 49),(R Z6357 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3719,(R Z7043 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4044 u72 72) u124 124),(R Z7182 u82 82),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z4947 u22 22) u76 76),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2027,Z5660,Z2027,Z2027⟩,⟨(R u58 Z3075 58),(R Z6675 u44 44),(R u58 Z3075 58),(R u58 Z3075 58)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4308 u22 22) u124 124),(R (R Z7278 u44 44) u82 82),(R u65 Z449 65)⟩,⟨(R u58 (R u26 Z1307 26) 58),(R Z5083 u22 22),(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z5867,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3270 63),(R (R Z6801 u44 44) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z690,(R (R Z4713 u112 112) u124 124),(R (R Z7507 u44 44) u88 88),Z690⟩,⟨Z1493,Z5236,Z1493,Z1493⟩,⟨(R u49 Z2514 49),(R Z6164 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3542,(R (R Z6912 u44 44) u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z787 79),(R Z4827 u72 72),Z7656,(R u79 Z787 79)⟩,⟨(R Z1737 u38 38),(R Z5405 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6423 u40 40),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3764,(R Z7082 u88 88),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37636 ok37636)
