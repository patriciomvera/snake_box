import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s20784 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119856431841296) (lf 90117) (lf 90117)) (node (lf 15839232173) (lf 1135012667535917120) (lf 15839232173) (lf 15839232173)) (node (lf 51133398294557) (lf 6174113800) (lf 51133398294557) (lf 51133398294557)) (lf 2105473)) (node (node (lf 3154255887) (lf 756690502392545308) (lf 3154255887) (lf 3154255887)) (node (lf 103916399583387) (lf 122605478772748) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577781959) (lf 129756868476936) (lf 16577781959) (lf 16577781959)) (lf 3244337)) (node (node (lf 31337759285257) (lf 113260972589096) (lf 31337759285257) (lf 31337759285257)) (node (lf 1035945575395639430) (lf 114355585286180) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507192107217) (lf 9003074038853966594068) (lf 132507192107217) (lf 132507192107217)) (lf 3482023)) (node (node (lf 6510092321) (lf 16912449582) (lf 6510092321) (lf 6510092321)) (node (lf 102158438020456222074355730) (lf 945863680263340100) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905775325369) (lf 936859779342139466) (lf 136905775325369) (lf 136905775325369)) (lf 11544060000))) (node (node (node (lf 1597579) (lf 10469212184) (lf 1597579) (lf 1597579)) (node (lf 11289920813158002606098) (lf 1135026961187078234) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827023) (lf 6174310408) (lf 1827023) (lf 1827023)) (lf 3162371)) (node (node (lf 82209907356971112272592904) (lf 102265050841116) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 139100906021021) (lf 111057050353676) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040960235) (lf 1062950674377408524) (lf 16040960235) (lf 16040960235)) (lf 3178821)) (node (node (lf 14698111115) (lf 864783493874843688) (lf 14698111115) (lf 14698111115)) (node (lf 15772278987) (lf 882796792805621798) (lf 15772278987) (lf 15772278987)) (node (lf 16577880275) (lf 1062960569982205988) (lf 16577880275) (lf 16577880275)) (lf 3506559)) (node (node (lf 1368103) (lf 105565599039546) (lf 1368103) (lf 1368103)) (node (lf 64327135158293) (lf 108858027245638) (lf 64327135158293) (lf 64327135158293)) (lf 16980599003) (lf 13825065027))) (node (node (node (lf 1105927) (lf 1409048) (lf 1105927) (lf 1105927)) (node (lf 135801968418983) (lf 14965571592) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 936849882931986440) (lf 1990887) (lf 1990887)) (lf 3326221)) (node (node (lf 14161191059) (lf 8043735265026314502172) (lf 14161191059) (lf 14161191059)) (node (lf 1564855) (lf 1004393986301149204) (lf 1564855) (lf 1564855)) (node (lf 1639378441600868452) (lf 828743699055018004) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3162451)) (node (node (lf 103364630364308) (lf 105564659515438) (lf 103364630364308) (lf 103364630364308)) (node (lf 114912858300615) (lf 93464864456746) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664576213) (lf 972888582535069752) (lf 139104664576213) (lf 139104664576213)) (lf 1597464)) (node (node (lf 2751782921) (lf 131955220676686) (lf 2751782921) (lf 2751782921)) (node (lf 1098997070630109332) (lf 1098989367538212938) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 114852675792889672121417788) (lf 981901273039798307))) (node (node (node (lf 1138699) (lf 16912449560) (lf 1138699) (lf 1138699)) (node (lf 66524279021593) (lf 114362027737096) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693605) (lf 1062957271447273480) (lf 7315693605) (lf 7315693605)) (lf 3178789)) (node (node (lf 116558702747794) (lf 927836092513239080) (lf 116558702747794) (lf 116558702747794)) (node (lf 1728707) (lf 1062930883168428052) (lf 1728707) (lf 1728707)) (node (lf 7449927727) (lf 7674692292762348781588) (lf 7449927727) (lf 7449927727)) (lf 3408225)) (node (node (lf 1237135) (lf 1080969475228827712) (lf 1237135) (lf 1237135)) (node (lf 62128917192783) (lf 118760075100216) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 7674737355146901635140) (lf 7986667575) (lf 7986667575)) (lf 878301994170105896)) (node (node (lf 1400875) (lf 16643981408) (lf 1400875) (lf 1400875)) (node (lf 136354006221012) (lf 1099000918718709842) (lf 136354006221012) (lf 136354006221012)) (lf 1056863) (lf 9297915697060171284496)))) (node (node (node (node (lf 286739) (lf 138548129792016) (lf 286739) (lf 286739)) (node (lf 3154452497) (lf 981897974907617358) (lf 3154452497) (lf 3154452497)) (node (lf 68725987057693) (lf 846758097832804360) (lf 68725987057693) (lf 68725987057693)) (lf 8658034785)) (node (node (lf 9731956871) (lf 756690505747988508) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150619963546) (lf 122606686879756) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843817) (lf 81366276538380) (lf 843817) (lf 843817)) (lf 3326259)) (node (node (lf 10330428900450345598984) (lf 131952670539816) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 663623) (lf 14496292900) (lf 663623) (lf 663623)) (node (lf 1153054011731837136) (lf 882806686598234148) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3424633)) (node (node (lf 105563922071696) (lf 1080977167783411758) (lf 105563922071696) (lf 105563922071696)) (node (lf 133605361361107) (lf 107758515617860) (lf 133605361361107) (lf 133605361361107)) (node (lf 141303956054201) (lf 1098997070293794896) (lf 141303956054201) (lf 141303956054201)) (lf 1335342))) (node (node (node (lf 1089541) (lf 1134992876326060056) (lf 1089541) (lf 1089541)) (node (lf 1089973376620322978) (lf 1135043453861691488) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12987084341976450596896) (lf 828753594659684360) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3252619)) (node (node (lf 114359947894926) (lf 117658213859356) (lf 114359947894926) (lf 114359947894926)) (node (lf 139100905906333) (lf 115455096930316) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040943819) (lf 936857579513495564) (lf 16040943819) (lf 16040943819)) (lf 3342661)) (node (node (lf 51129237069837) (lf 8855364989270316662824) (lf 51129237069837) (lf 51129237069837)) (node (lf 15906513099) (lf 1004417077253636134) (lf 15906513099) (lf 15906513099)) (node (lf 16309182643) (lf 129756868476964) (lf 16309182643) (lf 16309182643)) (lf 107213927612432)) (node (node (lf 100616656707719) (lf 12483035194) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327135043605) (lf 1062972120894373958) (lf 64327135043605) (lf 64327135043605)) (lf 16846250203) (lf 1597536))) (node (node (node (lf 11208351879) (lf 131948911902744) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651826838) (lf 122606955347976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925315) (lf 891816085010481160) (lf 1925315) (lf 1925315)) (lf 3293461)) (node (node (lf 1220629) (lf 8855419025868775440412) (lf 1220629) (lf 1220629)) (node (lf 869299194305118368) (lf 882786897200971796) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175177957) (lf 6936741465019331723284) (lf 16175177957) (lf 16175177957)) (lf 3342675)) (node (node (lf 221207) (lf 12215222326) (lf 221207) (lf 221207)) (node (lf 114912858267791) (lf 1004411580500721714) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664461525) (lf 118759604584504) (lf 139104664461525) (lf 139104664461525)) (lf 136352529055768)) (node (node (lf 3825541157) (lf 14227865684) (lf 3825541157) (lf 3825541157)) (node (lf 12618104422856248573974) (lf 118761215221840) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 141304224719085) (lf 1117012562409111587))) (node (node (node (lf 5033517067) (lf 1116992771199516696) (lf 5033517067) (lf 5033517067)) (node (lf 136901614297257) (lf 122609640030216) (lf 136901614297257) (lf 136901614297257)) (node (lf 16443613413) (lf 118760543928328) (lf 16443613413) (lf 16443613413)) (lf 3309861)) (node (node (lf 1237015) (lf 1116987276863143976) (lf 1237015) (lf 1237015)) (node (lf 14295801989) (lf 122606686879780) (lf 14295801989) (lf 14295801989)) (node (lf 16175194319) (lf 972885281584218132) (lf 16175194319) (lf 16175194319)) (lf 3514795)) (node (node (lf 1826959) (lf 1080983768879988826) (lf 1826959) (lf 1826959)) (node (lf 7583965201) (lf 1004410481660166204) (lf 7583965201) (lf 7583965201)) (node (lf 16712130743) (lf 909834883042984004) (lf 16712130743) (lf 16712130743)) (lf 981891932425502760)) (node (node (lf 102815948431499) (lf 138555109113976) (lf 102815948431499) (lf 102815948431499)) (node (lf 51133398278219) (lf 129757339123820) (lf 51133398278219) (lf 51133398278219)) (lf 2105583) (lf 864785696119324688)))) (node (node (node (node (lf 1204357) (lf 9150512881256066826256) (lf 1204357) (lf 1204357)) (node (lf 7583686673) (lf 963886874932985940) (lf 7583686673) (lf 7583686673)) (node (lf 12839492372788973043740) (lf 1098959680723648520) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8657838145)) (node (node (lf 927820697673220230) (lf 11544002588) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 68723839311931) (lf 101161445556236) (lf 68723839311931) (lf 68723839311931)) (node (lf 925737) (lf 118757188075532) (lf 925737) (lf 925737)) (lf 3309881)) (node (node (lf 3959660571) (lf 7822239234749645635624) (lf 3959660571) (lf 3959660571)) (node (lf 663561) (lf 129749620613156) (lf 663561) (lf 663561)) (node (lf 7852679251) (lf 1062950674377408548) (lf 7852679251) (lf 7852679251)) (lf 3187075)) (node (node (lf 417827) (lf 102266795671606) (lf 417827) (lf 417827)) (node (lf 8929206032956583854226) (lf 1098986069003329604) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153058410315055288) (lf 134154915053660) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 12215148598))) (node (node (node (lf 1409392645) (lf 819747494782369816) (lf 1409392645) (lf 1409392645)) (node (lf 1499191) (lf 14967046207) (lf 1499191) (lf 1499191)) (node (lf 942183) (lf 846770192460890120) (lf 942183) (lf 942183)) (lf 3318163)) (node (node (lf 5570207763) (lf 136349911810076) (lf 5570207763) (lf 5570207763)) (node (lf 1135011022429847708) (lf 6376095756) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15772246187) (lf 945870276460675084) (lf 15772246187) (lf 15772246187)) (lf 3244363)) (node (node (lf 51131384569869) (lf 981877084186689576) (lf 51131384569869) (lf 51131384569869)) (node (lf 13960298692) (lf 1062954526560845862) (lf 13960298692) (lf 13960298692)) (node (lf 68727597867109) (lf 7305793452179133595690) (lf 68727597867109) (lf 68727597867109)) (lf 13087408144)) (node (node (lf 1035920284480454790) (lf 113262583201856) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 134704470319301) (lf 945866978798223434) (lf 134704470319301) (lf 134704470319301)) (lf 2072701) (lf 16107724912))) (node (node (node (lf 13356032135) (lf 12885426200) (lf 13356032135) (lf 13356032135)) (node (lf 35737953558553) (lf 107764957872136) (lf 35737953558553) (lf 35737953558553)) (node (lf 8929278100447367282850) (lf 118759872757768) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473689)) (node (node (lf 83418980732527781374738436) (lf 1116978477548699676) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1153027620231119008) (lf 1004413777510744084) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175177901) (lf 7674674278363839266836) (lf 16175177901) (lf 16175177901)) (lf 3359067)) (node (node (lf 1319063) (lf 14228488276) (lf 1319063) (lf 1319063)) (node (lf 8191291231262545068174) (lf 122610043469874) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1117027414004498644) (lf 1098979471933538360) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 10469531676)) (node (node (lf 335881) (lf 131955757547606) (lf 335881) (lf 335881)) (node (lf 9076798002144061571270) (lf 1062963868517261392) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153060609606975724) (lf 85771570872336))) (node (node (node (lf 15944059559947) (lf 1116998268757737496) (lf 15944059559947) (lf 15944059559947)) (node (lf 136351858475176) (lf 6376095752) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892455) (lf 118760812396552) (lf 1892455) (lf 1892455)) (lf 3260711)) (node (node (lf 5838675991) (lf 954855485616799784) (lf 5838675991) (lf 5838675991)) (node (lf 5839118407) (lf 122608163455012) (lf 5839118407) (lf 5839118407)) (node (lf 1974385) (lf 8707754996888236507156) (lf 1974385) (lf 1974385)) (lf 3342691)) (node (node (lf 2214830097) (lf 12214255662) (lf 2214830097) (lf 2214830097)) (node (lf 132505178595473) (lf 103360469106748) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577781943) (lf 1098997069488488516) (lf 16577781943) (lf 16577781943)) (lf 1409187)) (node (node (lf 1053936882281627786) (lf 9298023804341949300790) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 999919527894007962) (lf 81365202731016) (lf 999919527894007962) (lf 999919527894007962)) (lf 2056431) (lf 9664053264)))) (node (node (node (node (lf 1204359) (lf 1080943082923098128) (lf 1204359) (lf 1204359)) (node (lf 7583834129) (lf 981902372954128470) (lf 7583834129) (lf 7583834129)) (node (lf 778327) (lf 107756703219720) (lf 778327) (lf 778327)) (lf 17249018097)) (node (node (lf 1140957193) (lf 10469359644) (lf 1140957193) (lf 1140957193)) (node (lf 106115557187741) (lf 122608700391436) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315742795) (lf 129749620129804) (lf 7315742795) (lf 7315742795)) (lf 3350935)) (node (node (lf 10537361555) (lf 7084387486198430908456) (lf 10537361555) (lf 10537361555)) (node (lf 12175328513094792527882) (lf 1004400584578973734) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577896691) (lf 1098986069003108388) (lf 16577896691) (lf 16577896691)) (lf 3506557)) (node (node (lf 1315073083908046852) (lf 12214599734) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 64327672045651) (lf 1004413780866187334) (lf 64327672045651) (lf 64327672045651)) (lf 8389615675) (lf 12886237248))) (node (node (node (lf 4630683653) (lf 92365419511832) (lf 4630683653) (lf 4630683653)) (node (lf 101717107957927) (lf 81370235961352) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925349) (lf 846777889042399240) (lf 1925349) (lf 1925349)) (lf 3178765)) (node (node (lf 5570453523) (lf 8855301932278463594524) (lf 5570453523) (lf 5570453523)) (node (lf 516151) (lf 134148203995148) (lf 516151) (lf 516151)) (node (lf 13429788193594314408036) (lf 118761349333004) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359055)) (node (node (lf 103914654638229) (lf 1134999473396383784) (lf 103914654638229) (lf 103914654638229)) (node (lf 1695823) (lf 1004410480452206634) (lf 1695823) (lf 1695823)) (node (lf 13724936101522781798484) (lf 882806688208945208) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 11544059928)) (node (node (lf 2751782949) (lf 131954281152576) (lf 2751782949) (lf 2751782949)) (node (lf 119311307415701) (lf 111057050501194) (lf 119311307415701) (lf 119311307415701)) (lf 68727329366109) (lf 878307492667850806))) (node (node (node (lf 1677860873) (lf 14630469656) (lf 1677860873) (lf 1677860873)) (node (lf 66524279136281) (lf 122608834625544) (lf 66524279136281) (lf 66524279136281)) (node (lf 827461) (lf 891820483057057800) (lf 827461) (lf 827461)) (lf 3522845)) (node (node (lf 10182981046451145187332) (lf 94569274654760) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 680003) (lf 1004418175557320724) (lf 680003) (lf 680003)) (node (lf 9298240007368016167084) (lf 9002839851673342902292) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3293533)) (node (node (lf 1269911) (lf 16107536496) (lf 1269911) (lf 1269911)) (node (lf 1712209) (lf 1004411580903374904) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 891816086486958140) (lf 8121147495) (lf 8121147495)) (lf 107213658374184)) (node (node (lf 1384614) (lf 131956025983066) (lf 1384614) (lf 1384614)) (node (lf 9076798001593970114710) (lf 122610043732050) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1139548161054703804) (lf 756683905322778640))) (node (node (node (lf 1206980094371930122) (lf 1135026961187029016) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 94905178124558541550600218) (lf 129757338238984) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843815) (lf 118761215098888) (lf 843815) (lf 843815)) (lf 3195179)) (node (node (lf 14429642899) (lf 1134999473395974184) (lf 14429642899) (lf 14429642899)) (node (lf 127008023044231) (lf 108858027065380) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584194641) (lf 9002947938064399990804) (lf 7584194641) (lf 7584194641)) (lf 3260781)) (node (node (lf 4362346521) (lf 14227767342) (lf 4362346521) (lf 4362346521)) (node (lf 102158438020456222141603906) (lf 909834883244310596) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121131065) (lf 118760544108614) (lf 8121131065) (lf 8121131065)) (lf 116559776604244)) (node (node (lf 12617883818) (lf 963875879816708160) (lf 12617883818) (lf 12617883818)) (node (lf 53332555817045) (lf 107756703023112) (lf 53332555817045) (lf 53332555817045)) (lf 2023615) (lf 105562780467216))))) (node (node (node (node (node (lf 155653) (lf 9664462864) (lf 155653) (lf 155653)) (node (lf 3154468903) (lf 9298239982621621616704) (lf 3154468903) (lf 3154468903)) (node (lf 68725718605853) (lf 129749619933192) (lf 68725718605853) (lf 68725718605853)) (lf 8658067577)) (node (node (lf 5301739535) (lf 92369446043676) (lf 5301739535) (lf 5301739535)) (node (lf 138001394393259) (lf 6375637004) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577781927) (lf 134154915053576) (lf 16577781927) (lf 16577781927)) (lf 3162419)) (node (node (lf 10330320810210796666888) (lf 116559507521576) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8486466157489704943750) (lf 122609505796132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1153054011731837136) (lf 828753594659684388) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3277173)) (node (node (lf 10805813393) (lf 954868679756480558) (lf 10805813393) (lf 10805813393)) (node (lf 120410953392339) (lf 1004418178778546244) (lf 120410953392339) (lf 120410953392339)) (node (lf 141303956283609) (lf 972892981789605962) (lf 141303956283609) (lf 141303956283609)) (lf 13087637600))) (node (node (node (lf 1335443) (lf 864776894657298456) (lf 1335443) (lf 1335443)) (node (lf 11289920815357025861650) (lf 9298239996915272777818) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12986944728738600452128) (lf 129749620129800) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3187075)) (node (node (lf 10738606222) (lf 105563585773596) (lf 10738606222) (lf 10738606222)) (node (lf 106115557073053) (lf 114362027737100) (lf 106115557073053) (lf 106115557073053)) (node (lf 16846266603) (lf 118759872757772) (lf 16846266603) (lf 16846266603)) (lf 3227973)) (node (node (lf 14698373275) (lf 8855301938875533361192) (lf 14698373275) (lf 14698373275)) (node (lf 129207314800843) (lf 1004410480183771174) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 114355383959588) (lf 16577880243) (lf 16577880243)) (lf 107212047581200)) (node (node (lf 30239724216359) (lf 113262180548666) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327672045637) (lf 122608834805830) (lf 64327672045637) (lf 64327672045637)) (lf 16980598971) (lf 13826023502))) (node (node (node (lf 2617319431) (lf 376856) (lf 2617319431) (lf 2617319431)) (node (lf 7010591510958326464662) (lf 105014500835336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892547) (lf 118759604289544) (lf 1892547) (lf 1892547)) (lf 3457297)) (node (node (lf 12013723795) (lf 9298113862040845713436) (lf 12013723795) (lf 12013723795)) (node (lf 1581121) (lf 1004396185324437524) (lf 1581121) (lf 1581121)) (node (lf 132507057873069) (lf 846758097832935444) (lf 132507057873069) (lf 132507057873069)) (lf 3227987)) (node (node (lf 103364831715476) (lf 113261241024558) (lf 103364831715476) (lf 103364831715476)) (node (lf 131405666967755) (lf 122606955757610) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104933028069) (lf 8707773031077955321912) (lf 139104933028069) (lf 139104933028069)) (lf 107214597963800)) (node (node (lf 3825541157) (lf 136353267253326) (lf 3825541157) (lf 3825541157)) (node (lf 1098995421161226388) (lf 1099000918181838922) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 139105067245805) (lf 116559172075604))) (node (node (node (lf 2885787659) (lf 864791188308672536) (lf 2885787659) (lf 2885787659)) (node (lf 11511308769138242404392) (lf 114355585286152) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 7852564549) (lf 1098986069003108360) (lf 7852564549) (lf 7852564549)) (lf 3195173)) (node (node (lf 116558232961156) (lf 981879288041783336) (lf 116558232961156) (lf 116558232961156)) (node (lf 1613893) (lf 1062972117538930708) (lf 1613893) (lf 1613893)) (node (lf 7449731119) (lf 972880883537641492) (lf 7449731119) (lf 7449731119)) (lf 3440993)) (node (node (lf 1564823) (lf 981901278542774356) (lf 1564823) (lf 1564823)) (node (lf 53331750412305) (lf 122610043519032) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130803) (lf 972886384317087812) (lf 16712130803) (lf 16712130803)) (lf 927848736896958504)) (node (node (lf 58827831894059) (lf 16912449632) (lf 58827831894059) (lf 58827831894059)) (node (lf 16644776150) (lf 14496292956) (lf 16644776150) (lf 16644776150)) (lf 115457138689183988937637950) (lf 94567664042000)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864770299735310352) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7583686697) (lf 9150566958536455831630) (lf 7583686697) (lf 7583686697)) (node (lf 68725718556701) (lf 936830091722391560) (lf 68725718556701) (lf 68725718556701)) (lf 8658034753)) (node (node (lf 13892722831) (lf 8855193845887406506012) (lf 13892722831) (lf 13892722831)) (node (lf 9224227823600260169882) (lf 105014769303564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8121098341) (lf 828743699054886924) (lf 8121098341) (lf 8121098341)) (lf 3424567)) (node (node (lf 10330428900450345582600) (lf 136350717116456) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 581641) (lf 14967046180) (lf 581641) (lf 581641)) (node (lf 140753663541456) (lf 891813885987192868) (lf 140753663541456) (lf 140753663541456)) (lf 3449251)) (node (node (lf 303139) (lf 1080980466318344238) (lf 303139) (lf 303139)) (node (lf 8929206034056162730178) (lf 122608700588100) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153058410315284696) (lf 118761349414994) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 548910))) (node (node (node (lf 872488965) (lf 94569274605592) (lf 872488965) (lf 872488965)) (node (lf 1089971177395601554) (lf 122606687084582) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 843877) (lf 882796790993436680) (lf 843877) (lf 843877)) (lf 3260675)) (node (node (lf 13959954577) (lf 119857237147676) (lf 13959954577) (lf 13959954577)) (node (lf 864795044787617948) (lf 122609640030220) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16040943787) (lf 118760543928332) (lf 16040943787) (lf 16040943787)) (lf 3162439)) (node (node (lf 33537050976269) (lf 954855486422417448) (lf 33537050976269) (lf 33537050976269)) (node (lf 15906463941) (lf 1004418176765280294) (lf 15906463941) (lf 15906463941)) (node (lf 9224480056519836713138) (lf 129749620588580) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 9663963152)) (node (node (lf 127005875314855) (lf 131953878499386) (lf 127005875314855) (lf 127005875314855)) (node (lf 119311307530437) (lf 1099000917913403462) (lf 119311307530437) (lf 119311307530437)) (lf 16846250171) (lf 16107044899))) (node (node (node (lf 13355835527) (lf 138546786975768) (lf 13355835527) (lf 13355835527)) (node (lf 9076653868811560468630) (lf 122607492284424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 909830483788398600) (lf 1990851) (lf 1990851)) (lf 3326229)) (node (node (lf 15944596496403) (lf 9150566931048665137180) (lf 15944596496403) (lf 15944596496403)) (node (lf 1153027620231151800) (lf 1004410478975811604) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132507057823917) (lf 6936804515414115024916) (lf 132507057823917) (lf 132507057823917)) (lf 3359063)) (node (node (lf 188431) (lf 12483657786) (lf 188431) (lf 188431)) (node (lf 131405532717255) (lf 936846585403932722) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298276040563618513108) (lf 1062968271664152632) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 878294296783290396)) (node (node (lf 2751766537) (lf 131955623329876) (lf 2751766537) (lf 2751766537)) (node (lf 119311441748167) (lf 122610043715664) (lf 119311441748167) (lf 119311441748167)) (lf 141304224719037) (lf 94567663861776))) (node (node (node (lf 11476787339) (lf 1135007169977434136) (lf 11476787339) (lf 11476787339)) (node (lf 136902151184553) (lf 14496292872) (lf 136902151184553) (lf 136902151184553)) (node (lf 15906676933) (lf 1062958370958917640) (lf 15906676933) (lf 15906676933)) (lf 3326245)) (node (node (lf 1677910035) (lf 11274666024) (lf 1677910035) (lf 1677910035)) (node (lf 15369543813) (lf 122606955348004) (lf 15369543813) (lf 15369543813)) (node (lf 16040943823) (lf 9002893894868871446548) (lf 16040943823) (lf 16040943823)) (lf 3539297)) (node (node (lf 8191210140627507527822) (lf 1135026964408533082) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 62128917192721) (lf 909830485197799484) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880279) (lf 972891881875308612) (lf 16577880279) (lf 16577880279)) (lf 107213658783784)) (node (node (lf 129205167038635) (lf 7822284278442500816950) (lf 129205167038635) (lf 129205167038635)) (node (lf 104576584825608357357961242) (lf 134155385634932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105567) (lf 94567664451600)))) (node (node (node (node (lf 1335429) (lf 9298086833846011674640) (lf 1335429) (lf 1335429)) (node (lf 4362412049) (lf 981901273442500692) (lf 4362412049) (lf 4362412049)) (node (lf 1826911) (lf 91262015537160) (lf 1826911) (lf 1826911)) (lf 17249050873)) (node (node (lf 1187857) (lf 981879287236476956) (lf 1187857) (lf 1187857)) (node (lf 68723570860061) (lf 122607894986764) (lf 68723570860061) (lf 68723570860061)) (node (lf 991273) (lf 1098959680723648524) (lf 991273) (lf 991273)) (lf 3359035)) (node (node (lf 6107144219) (lf 819747497601056808) (lf 6107144219) (lf 6107144219)) (node (lf 1663051) (lf 129757338239012) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 891820483057057828) (lf 7852679219) (lf 7852679219)) (lf 3219847)) (node (node (lf 1368227) (lf 105565330604086) (lf 1368227) (lf 1368227)) (node (lf 8929206034056095482002) (lf 1099000917779185732) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410180837560) (lf 1099008065946943596) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 13087719478))) (node (node (node (lf 2483134469) (lf 864783491727163416) (lf 2483134469) (lf 2483134469)) (node (lf 31339772796967) (lf 12817891336) (lf 31339772796967) (lf 31339772796967)) (node (lf 942187) (lf 882798990016725000) (lf 942187) (lf 942187)) (lf 3326211)) (node (node (lf 5570224147) (lf 138548935098396) (lf 5570224147) (lf 5570224147)) (node (lf 1135012671898615964) (lf 14966030348) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1941613) (lf 118761215098892) (lf 1941613) (lf 1941613)) (lf 3260747)) (node (node (lf 85837127663781805736280084) (lf 9150566937645734903848) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15839396042) (lf 1062972118746890278) (lf 15839396042) (lf 15839396042)) (node (lf 68727597867093) (lf 972885283060613162) (lf 68727597867093) (lf 68727597867093)) (lf 927848735286345744)) (node (node (lf 8486322021408760414342) (lf 116561118134336) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117112149942421) (lf 1004418179181199434) (lf 117112149942421) (lf 117112149942421)) (lf 68727732084845) (lf 16643981347))) (node (node (node (lf 13745036271623) (lf 13825064984) (lf 13745036271623) (lf 13745036271623)) (node (lf 66524816023607) (lf 107758515421192) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876069) (lf 103360267517960) (lf 1876069) (lf 1876069)) (lf 3490073)) (node (node (lf 10182981046451145187346) (lf 1134992876326617116) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 565315) (lf 936830092729516052) (lf 565315) (lf 565315)) (node (lf 16980484325) (lf 7748461254658811691028) (lf 16980484325) (lf 16980484325)) (lf 3178845)) (node (node (lf 1319055) (lf 14362706006) (lf 1319055) (lf 1319055)) (node (lf 8781650092566125297806) (lf 122607492628530) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135041812513980628) (lf 9003074058645175894072) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 981891931620196380)) (node (node (lf 3825541129) (lf 136353804124246) (lf 3825541129) (lf 3825541129)) (node (lf 8191327264458147414166) (lf 1098992666073096272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445872513900345131196) (lf 702640713149677584))) (node (node (node (lf 15944059559941) (lf 1135012667535654936) (lf 15944059559941) (lf 15944059559941)) (node (lf 136352328261800) (lf 14966030344) (lf 136352328261800) (lf 136352328261800)) (node (lf 909415) (lf 111056849027080) (lf 909415) (lf 909415)) (lf 3309863)) (node (node (lf 5838659603) (lf 963862685005758504) (lf 5838659603) (lf 5838659603)) (node (lf 47834057990151) (lf 107758515421220) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584211053) (lf 9002920916466635718676) (lf 7584211053) (lf 7584211053)) (lf 3211625)) (node (node (lf 4362346525) (lf 12482723886) (lf 4362346525) (lf 4362346525)) (node (lf 16174948497) (lf 891820491177246788) (lf 16174948497) (lf 16174948497)) (node (lf 16577650871) (lf 972888583474593862) (lf 16577650871) (lf 16577650871)) (lf 1597612)) (node (node (lf 8633913990596238000266) (lf 981884780768084022) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1126021967331868826) (lf 2416017416) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2056415) (lf 79171280027664)))) (node (node (node (node (lf 1335431) (lf 1134986279256850448) (lf 1335431) (lf 1335431)) (node (lf 1369129474180055056) (lf 1080981565830070358) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 778319) (lf 108856349065224) (lf 778319) (lf 778319)) (lf 17249018049)) (node (node (lf 2214731789) (lf 864776894657445916) (lf 2214731789) (lf 2214731789)) (node (lf 139101174472891) (lf 108864469516300) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315742763) (lf 91265639432204) (lf 7315742763) (lf 7315742763)) (lf 3506497)) (node (node (lf 12550643867) (lf 8855274917277769089064) (lf 12550643867) (lf 12550643867)) (node (lf 12175328519691862294538) (lf 860288695038050342) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846332147) (lf 118760543928356) (lf 16846332147) (lf 16846332147)) (lf 3359103)) (node (node (lf 1315106069458231330) (lf 131953610063926) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 51132995624981) (lf 936857580520210502) (lf 51132995624981) (lf 51132995624981)) (lf 8255135803) (lf 12885450816))) (node (node (node (lf 4630814725) (lf 1080956277062172696) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669491) (lf 122605478772744) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990885) (lf 882806686598234120) (lf 1990885) (lf 1990885)) (lf 3195149)) (node (node (lf 10134659219) (lf 9298023790048298139676) (lf 10134659219) (lf 10134659219)) (node (lf 516143) (lf 134155384815628) (lf 516143) (lf 516143)) (node (lf 1639371844329750628) (lf 14496268300) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3440975)) (node (node (lf 846764701413228692) (lf 9150666016837537234984) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 44535523139655) (lf 891817740988891178) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936103172250566740) (lf 8707746009480191049784) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 13087637528)) (node (node (lf 2751782949) (lf 136352327729216) (lf 2751782949) (lf 2751782949)) (node (lf 134704738771093) (lf 122609103241290) (lf 134704738771093) (lf 134704738771093)) (lf 68727329235005) (lf 1080971125167358006))) (node (node (node (lf 2751602697) (lf 786456) (lf 2751602697) (lf 2751602697)) (node (lf 35737953443865) (lf 111063492804616) (lf 35737953443865) (lf 35737953443865)) (node (lf 827429) (lf 909834881834975240) (lf 827429) (lf 827429)) (lf 3359007)) (node (node (lf 117108525670547) (lf 11544100904) (lf 117108525670547) (lf 117108525670547)) (node (lf 1614019) (lf 122610043224084) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 7231970434992514236436) (lf 1957999) (lf 1957999)) (lf 3342685)) (node (node (lf 1269903) (lf 16644407416) (lf 1269903) (lf 1269903)) (node (lf 6510223439) (lf 909828286174543928) (lf 6510223439) (lf 6510223439)) (node (lf 8121147479) (lf 118759873019964) (lf 8121147479) (lf 8121147479)) (lf 11274616867)) (node (node (lf 12349415590) (lf 136354072559706) (lf 12349415590) (lf 12349415590)) (node (lf 136903762043093) (lf 115455097012306) (lf 136903762043093) (lf 136903762043093)) (lf 1153060609204256956) (lf 92368640737296))) (node (node (node (lf 1206980094170578948) (lf 136347495694360) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 94905178124557991190806554) (lf 134148203995144) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6912794663) (lf 114355383959560) (lf 6912794663) (lf 6912794663)) (lf 3309867)) (node (node (lf 12282159239) (lf 100066832859176) (lf 12282159239) (lf 12282159239)) (node (lf 1035945575865442498) (lf 122608834625572) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 925805) (lf 972892978165727252) (lf 925805) (lf 925805)) (lf 3309933)) (node (node (lf 6509830169) (lf 786478) (lf 6509830169) (lf 6509830169)) (node (lf 102157552558725185994768402) (lf 1004413780731969604) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872528070710259515448) (lf 1062968272603676742) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 116561320181844)) (node (node (lf 129754989961386) (lf 981890278326222912) (lf 129754989961386) (lf 129754989961386)) (node (lf 68725987057755) (lf 108856348868616) (lf 68725987057755) (lf 68725987057755)) (lf 1958111) (lf 113259361976336))))) (node (node (node (node (node (lf 90119) (lf 131951059927056) (lf 90119) (lf 90119)) (node (lf 7449468971) (lf 8043735292514105196622) (lf 7449468971) (lf 7449468971)) (node (lf 68725987057749) (lf 81366276538376) (lf 68725987057749) (lf 68725987057749)) (lf 8658067553)) (node (node (lf 5301985295) (lf 7084306414808068325404) (lf 5301985295) (lf 5301985295)) (node (lf 102816351084699) (lf 14965571596) (lf 102816351084699) (lf 102816351084699)) (node (lf 15503777959) (lf 129749620588552) (lf 15503777959) (lf 15503777959)) (lf 3277107)) (node (node (lf 10330428900450345598996) (lf 117659019165736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 581701) (lf 115455096930340) (lf 581701) (lf 581701)) (node (lf 140753663541484) (lf 936839987327189028) (lf 140753663541484) (lf 140753663541484)) (lf 3309941)) (node (node (lf 12953329821) (lf 105559559241774) (lf 12953329821) (lf 12953329821)) (node (lf 133605092925651) (lf 118760409915460) (lf 133605092925651) (lf 133605092925651)) (node (lf 141303956283577) (lf 1062960569982353482) (lf 141303956283577) (lf 141303956283577)) (lf 131952939393136))) (node (node (node (lf 1597587) (lf 981870486713761816) (lf 1597587) (lf 1597587)) (node (lf 133603213631667) (lf 9298276025712291807322) (lf 133603213631667) (lf 133603213631667)) (node (lf 12987084341976450695200) (lf 134148203511816) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3219847)) (node (node (lf 114359947894926) (lf 113260167282716) (lf 114359947894926) (lf 114359947894926)) (node (lf 139101174472877) (lf 114355585286156) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906726091) (lf 891820483057057804) (lf 15906726091) (lf 15906726091)) (lf 3260741)) (node (node (lf 1286173) (lf 9150449844055423057960) (lf 1286173) (lf 1286173)) (node (lf 8634058124478159274122) (lf 1004413778718703654) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 1062963868517138468) (lf 16846315731) (lf 16846315731)) (lf 878294295977984016)) (node (node (lf 88859811084653856798556166) (lf 117660227125306) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132995510293) (lf 1062958376529264710) (lf 51132995510293) (lf 51132995510293)) (lf 16846315739) (lf 14362894422))) (node (node (node (lf 4764803079) (lf 105557411610648) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651925158) (lf 122606686879752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892515) (lf 1062950674377408520) (lf 1892515) (lf 1892515)) (lf 3178773)) (node (node (lf 12013756563) (lf 8043744272225569259548) (lf 12013756563) (lf 12013756563)) (node (lf 96718788228421268288241696) (lf 846758100181942292) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16980484331) (lf 6936723450620822208532) (lf 16980484331) (lf 16980484331)) (lf 3277139)) (node (node (lf 270359) (lf 11543511086) (lf 270359) (lf 270359)) (node (lf 114912858300559) (lf 1004403883919212594) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028053) (lf 972891881070002232) (lf 139104933028053) (lf 139104933028053)) (lf 107215269134360)) (node (node (lf 2751766537) (lf 138552290541646) (lf 2751766537) (lf 2751766537)) (node (lf 1761367) (lf 945870277333106768) (lf 1761367) (lf 1761367)) (lf 139105067245757) (lf 119857706958938))) (node (node (node (lf 5033271307) (lf 954863182198259736) (lf 5033271307) (lf 5033271307)) (node (lf 106115288719529) (lf 122609505796104) (lf 106115288719529) (lf 106115288719529)) (node (lf 7852564517) (lf 909835981346619400) (lf 7852564517) (lf 7852564517)) (lf 3227941)) (node (node (lf 954848892909928580) (lf 94569275064360) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11953940565910645915652) (lf 1099000914557960212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194347) (lf 846758099980615700) (lf 16175194347) (lf 16175194347)) (lf 3473761)) (node (node (lf 1826967) (lf 117659287683158) (lf 1826967) (lf 1826967)) (node (lf 7584096337) (lf 1099000916973879352) (lf 7584096337) (lf 7584096337)) (node (lf 16712130791) (lf 8707755023276515573828) (lf 16712130791) (lf 16712130791)) (lf 954870334661230632)) (node (node (lf 10994736874783047434250) (lf 136355548954736) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16644776148) (lf 14967046236) (lf 16644776148) (lf 16644776148)) (lf 2105595) (lf 11543904272)))) (node (node (node (node (lf 1106053) (lf 927820694518611984) (lf 1106053) (lf 1106053)) (node (lf 4362461201) (lf 1080977167783559246) (lf 4362461201) (lf 4362461201)) (node (lf 12839492374438441861204) (lf 81370034634760) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8657969249)) (node (node (lf 13892706443) (lf 9150341751067296202780) (lf 13892706443) (lf 13892706443)) (node (lf 1548349) (lf 93464864047116) (lf 1548349) (lf 1548349)) (node (lf 991333) (lf 846758097832804364) (lf 991333) (lf 991333)) (lf 3506487)) (node (node (lf 1269787) (lf 138549740404776) (lf 1269787) (lf 1269787)) (node (lf 663621) (lf 6376095780) (lf 663621) (lf 663621)) (node (lf 140753663525072) (lf 936849882931986468) (lf 140753663525072) (lf 140753663525072)) (lf 3506553)) (node (node (lf 319523) (lf 131948912312366) (lf 319523) (lf 319523)) (node (lf 8043744303020015894674) (lf 1062957271447494724) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153058410315284664) (lf 1098997070428012626) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1597486))) (node (node (node (lf 1409359877) (lf 92362064068632) (lf 1409359877) (lf 1409359877)) (node (lf 1089973376418857106) (lf 122607492390962) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 876645) (lf 891803990382395400) (lf 876645) (lf 876645)) (lf 3285391)) (node (node (lf 1204243) (lf 10469769244) (lf 1204243) (lf 1204243)) (node (lf 1135012671898730668) (lf 14496292876) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16846250187) (lf 108857825738764) (lf 16846250187) (lf 16846250187)) (lf 3293511)) (node (node (lf 51129237020685) (lf 8855392010868080934952) (lf 51129237020685) (lf 51129237020685)) (node (lf 15906513093) (lf 122610043371558) (lf 15906513093) (lf 15906513093)) (node (lf 2007157) (lf 1099008059235991588) (lf 2007157) (lf 2007157)) (lf 10939924496)) (node (node (lf 819747502366670982) (lf 136351925076026) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 134704738771155) (lf 936859785985917002) (lf 134704738771155) (lf 134704738771155)) (lf 16846119099) (lf 16107462768))) (node (node (node (lf 11208417415) (lf 12214255640) (lf 11208417415) (lf 11208417415)) (node (lf 1515577) (lf 122607894986760) (lf 1515577) (lf 1515577)) (node (lf 1990819) (lf 936852081955274760) (lf 1990819) (lf 1990819)) (lf 3375385)) (node (node (lf 15944596496389) (lf 9298140883638609985564) (lf 15944596496389) (lf 15944596496389)) (node (lf 9445602264933595545760) (lf 1004411578487455764) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16980517101) (lf 7231952420594004721684) (lf 16980517101) (lf 16980517101)) (lf 3424599)) (node (node (lf 86441664369572614215221262) (lf 12886310976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405532684431) (lf 1004418177570586674) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135043461982863588) (lf 1098997068683182136) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 107213927710748)) (node (node (lf 3825541129) (lf 138552693194836) (lf 3825541129) (lf 3825541129)) (node (lf 119311441748119) (lf 114355585384528) (lf 119311441748119) (lf 119311441748119)) (lf 141304224653501) (lf 9663873040))) (node (node (node (lf 11476885643) (lf 105559559241752) (lf 11476885643) (lf 11476885643)) (node (lf 105565532897448) (lf 14967046152) (lf 105565532897448) (lf 105565532897448)) (node (lf 16443547845) (lf 1098987168514752520) (lf 16443547845) (lf 16443547845)) (lf 3162407)) (node (node (lf 1677910023) (lf 819747494782418984) (lf 1677910023) (lf 1677910023)) (node (lf 1026937276495052932) (lf 122607492284452) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911055) (lf 972886381095862292) (lf 16040911055) (lf 16040911055)) (lf 3162467)) (node (node (lf 1318945) (lf 131952938975328) (lf 1318945) (lf 1318945)) (node (lf 16174948559) (lf 936852082962071612) (lf 16174948559) (lf 16174948559)) (node (lf 16577880247) (lf 118760409890884) (lf 16577880247) (lf 16577880247)) (lf 1080971124227833896)) (node (node (lf 837764100167843978) (lf 864791190456238134) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 138003407855819) (lf 129749620613212) (lf 138003407855819) (lf 138003407855819)) (lf 2105535) (lf 1080958478233501712)))) (node (node (node (node (lf 1597573) (lf 963849491537641488) (lf 1597573) (lf 1597573)) (node (lf 7583834153) (lf 9298140914424935563348) (lf 7583834153) (lf 7583834153)) (node (lf 794719) (lf 101158828146696) (lf 794719) (lf 794719)) (lf 17249050865)) (node (node (lf 1140973577) (lf 94568469757980) (lf 1140973577) (lf 1140973577)) (node (lf 68723839311901) (lf 103360468844556) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605658701864) (lf 114354578292748) (lf 13282196226605658701864) (lf 13282196226605658701864)) (lf 3506491)) (node (node (lf 6107389979) (lf 9150404808059149271080) (lf 6107389979) (lf 6107389979)) (node (lf 12175328519692063694914) (lf 134148203995172) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986896947) (lf 118760409694244) (lf 7986896947) (lf 7986896947)) (lf 3391869)) (node (node (lf 1400995) (lf 113261912113206) (lf 1400995) (lf 1400995)) (node (lf 1744981) (lf 909835989198389318) (lf 1744981) (lf 1744981)) (lf 8389615723) (lf 13087752250))) (node (node (node (lf 4630618117) (lf 954855485616750616) (lf 4630618117) (lf 4630618117)) (node (lf 93696104730989123407855638) (lf 6375440392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106994141370981130044981282) (lf 891806189405683720) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 3422773267) (lf 8043645193033766928412) (lf 3422773267) (lf 3422773267)) (node (lf 532543) (lf 129755190755340) (lf 532543) (lf 532543)) (node (lf 68727060930661) (lf 114355383959564) (lf 68727060930661) (lf 68727060930661)) (lf 3293515)) (node (node (lf 85837127663781805736280076) (lf 1080956277062631464) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15839346884) (lf 1099000915765919782) (lf 15839346884) (lf 15839346884)) (node (lf 112434676557187077582389332) (lf 7305793459875714990136) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 963877532305375248)) (node (node (lf 1035927981061849222) (lf 117660629778496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 134704470319253) (lf 118760812568650) (lf 134704470319253) (lf 134704470319253)) (lf 68727732084829) (lf 16643981379))) (node (node (node (lf 13745036271621) (lf 14227767320) (lf 13745036271621) (lf 13745036271621)) (node (lf 31339772715033) (lf 122608700391432) (lf 31339772715033) (lf 31339772715033)) (node (lf 893029) (lf 1062952873400696840) (lf 893029) (lf 893029)) (lf 3326235)) (node (node (lf 10182981044251920580612) (lf 9298239962830412316700) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 581699) (lf 1004417076045676564) (lf 581699) (lf 581699)) (node (lf 15906676909) (lf 828743701471100948) (lf 15906676909) (lf 15906676909)) (lf 3244381)) (node (node (lf 1564833) (lf 14631141466) (lf 1564833) (lf 1564833)) (node (lf 8781650092566125265038) (lf 882806688410271800) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135043461982748884) (lf 7305793462074738245692) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 107212853477404)) (node (node (lf 12349415590) (lf 138552827412566) (lf 12349415590) (lf 12349415590)) (node (lf 9076798002144061571222) (lf 1099000918584492112) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153060609606975676) (lf 9150287701274697891856))) (node (node (node (lf 9887580933094851559428) (lf 119853210615832) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1531963) (lf 129755190755336) (lf 1531963) (lf 1531963)) (node (lf 974951) (lf 1062960569982205960) (lf 974951) (lf 974951)) (lf 3326247)) (node (node (lf 5838921751) (lf 92365419561000) (lf 5838921751) (lf 5838921751)) (node (lf 98531217821735768159698950) (lf 122608700391460) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211053) (lf 972891878654083092) (lf 7584211053) (lf 7584211053)) (lf 3178861)) (node (node (lf 6509830173) (lf 12885426222) (lf 6509830173) (lf 6509830173)) (node (lf 131955422773392) (lf 891820484734795844) (lf 131955422773392) (lf 131955422773392)) (node (lf 2039929) (lf 909835982554611782) (lf 2039929) (lf 2039929)) (lf 113261241720910)) (node (node (lf 1053944578863022218) (lf 8855365002464456196160) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1126021967331803290) (lf 101158827950088) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2023663) (lf 100065222246416)))) (node (node (node (node (lf 1597575) (lf 9298275985030361579536) (lf 1597575) (lf 1597575)) (node (lf 1369155862459121680) (lf 1080983764853325914) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 1827035) (lf 114354578292744) (lf 1827035) (lf 1827035)) (lf 17248952513)) (node (node (lf 5435957261) (lf 1080949679992455196) (lf 5435957261) (lf 5435957261)) (node (lf 103916399599773) (lf 108858027065356) (lf 103916399599773) (lf 103916399599773)) (node (lf 8255266891) (lf 882806686598234124) (lf 8255266891) (lf 8255266891)) (lf 3522881)) (node (node (lf 14698127515) (lf 7600923341861002149928) (lf 14698127515) (lf 14698127515)) (node (lf 99740291233317385788735498) (lf 1004403883113906214) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662547) (lf 1062958370958917668) (lf 16443662547) (lf 16443662547)) (lf 3383707)) (node (node (lf 10773348921001831055364) (lf 136351656640566) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 64327135158341) (lf 1004418178912763974) (lf 64327135158341) (lf 64327135158341)) (lf 16980599027) (lf 13087801408))) (node (node (node (lf 13221666949) (lf 1116985074618007576) (lf 13221666949) (lf 13221666949)) (node (lf 101717107859607) (lf 12818087944) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876163) (lf 891813885987192840) (lf 1876163) (lf 1876163)) (lf 3244301)) (node (node (lf 10403094675) (lf 8043708243428550230044) (lf 10403094675) (lf 10403094675)) (node (lf 1581247) (lf 81370236092436) (lf 1581247) (lf 1581247)) (node (lf 1639378441600868458) (lf 129756868476940) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3457359)) (node (node (lf 87971467575444) (lf 9298239969427482083368) (lf 87971467575444) (lf 87971467575444)) (node (lf 100949364644900102929465358) (lf 936853737262678058) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028083) (lf 9002893914660080746552) (lf 139104933028083) (lf 139104933028083)) (lf 286744)) (node (node (lf 335911) (lf 138551351017536) (lf 335911) (lf 335911)) (node (lf 134704470204565) (lf 1062960575552520266) (lf 134704470204565) (lf 134704470204565)) (lf 114852675792889672658419772) (lf 1116999922186387510))) (node (node (node (lf 2751668233) (lf 16107044888) (lf 2751668233) (lf 2751668233)) (node (lf 66524816023593) (lf 111057050353672) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852630117) (lf 936856480001851400) (lf 7852630117) (lf 7852630117)) (lf 3490079)) (node (node (lf 117108525670533) (lf 819749701456150568) (lf 117108525670533) (lf 117108525670533)) (node (lf 1630403) (lf 81370236551188) (lf 1630403) (lf 1630403)) (node (lf 7584211023) (lf 7305757411287486660628) (lf 7584211023) (lf 7584211023)) (lf 3318163)) (node (node (lf 1564827) (lf 16912842876) (lf 1564827) (lf 1564827)) (node (lf 7583965263) (lf 936849883938816056) (lf 7583965263) (lf 7583965263)) (node (lf 8121147447) (lf 1062968271932588092) (lf 8121147447) (lf 8121147447)) (lf 11274838056)) (node (node (lf 12349415590) (lf 138553095848026) (lf 12349415590) (lf 12349415590)) (node (lf 136354006221012) (lf 122609640112210) (lf 136354006221012) (lf 136354006221012)) (lf 1056887) (lf 7084306408210998558736))) (node (node (node (lf 1206980094371930116) (lf 138546787385368) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 103916399648939) (lf 134155384815624) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040911047) (lf 1098992666072973320) (lf 16040911047) (lf 16040911047)) (lf 3326251)) (node (node (lf 14429642887) (lf 102265856147496) (lf 14429642887) (lf 14429642887)) (node (lf 963883583311200390) (lf 111057050353700) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1056881) (lf 118757188665364) (lf 1056881) (lf 1056881)) (lf 3342701)) (node (node (lf 4362346513) (lf 16107044910) (lf 4362346513) (lf 4362346513)) (node (lf 102158438002440724053245970) (lf 936856481008582724) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905775554777) (lf 1098997069622706246) (lf 136905775554777) (lf 136905775554777)) (lf 117659288232022)) (node (node (lf 15839109290) (lf 9298140903429819285568) (lf 15839109290) (lf 15839109290)) (node (lf 53332555816989) (lf 114354578096136) (lf 53332555816989) (lf 53332555816989)) (lf 1958079) (lf 116557896908816))))) (node (node (node (node (node (lf 155659) (lf 136349106503696) (lf 155659) (lf 155659)) (node (lf 4362461225) (lf 963883576398102606) (lf 4362461225) (lf 4362461225)) (node (lf 53332555767837) (lf 828743699054886920) (lf 53332555767837) (lf 53332555767837)) (lf 8658034801)) (node (node (lf 9731956875) (lf 7822176177757792567324) (lf 9731956875) (lf 9731956875)) (node (lf 9224227824150620029082) (lf 105014500835340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 991335) (lf 1099008059235991560) (lf 991335) (lf 991335)) (lf 3309875)) (node (node (lf 10330428896601853558792) (lf 11275075624) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4765294601) (lf 122609640030244) (lf 4765294601) (lf 4765294601)) (node (lf 132507124990160) (lf 1062940778772611108) (lf 132507124990160) (lf 132507124990160)) (lf 3252619)) (node (node (lf 12953329809) (lf 113256140750894) (lf 12953329809) (lf 12953329809)) (node (lf 118211795902611) (lf 122610043617348) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641107641) (lf 118761215197264) (lf 136905641107641) (lf 136905641107641)) (lf 376867))) (node (node (node (lf 7158066364012550996100) (lf 85768349646872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837769598262853778) (lf 1135039055815114848) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 106390194929471084095471648) (lf 765703198936973320) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3227907)) (node (node (lf 13959831694) (lf 116558702215196) (lf 13959831694) (lf 13959831694)) (node (lf 139101174472861) (lf 122609505796108) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906726059) (lf 118760409694220) (lf 15906726059) (lf 15906726059)) (lf 3293509)) (node (node (lf 33537051025429) (lf 9298023796645367906344) (lf 33537051025429) (lf 33537051025429)) (node (lf 14027415749) (lf 936853736994242598) (lf 14027415749) (lf 14027415749)) (node (lf 16846315699) (lf 118761349333028) (lf 16846315699) (lf 16846315699)) (lf 94568939913232)) (node (node (lf 88859811120682653817520134) (lf 119859250413626) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327672045589) (lf 1062958370959122502) (lf 64327672045589) (lf 64327672045589)) (lf 16846315707) (lf 14631329882))) (node (node (node (lf 4765048839) (lf 113254932529176) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651925142) (lf 105014769303560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 882808885621522440) (lf 1990891) (lf 1990891)) (lf 3277077)) (node (node (lf 14161436819) (lf 981870487116922908) (lf 14161436819) (lf 14161436819)) (node (lf 141300197728441) (lf 1004406080929234964) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906726061) (lf 6789167512429386874900) (lf 15906726061) (lf 15906726061)) (lf 3293523)) (node (node (lf 778273) (lf 131952938975278) (lf 778273) (lf 778273)) (node (lf 131405666967751) (lf 1004410480989077554) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905641205973) (lf 8707809059874974351416) (lf 136905641205973) (lf 136905641205973)) (lf 131954482479128)) (node (node (lf 335909) (lf 119860995244116) (lf 335909) (lf 335909)) (node (lf 12618104422856248672278) (lf 1004418179583852624) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139105067180221) (lf 119859854442586))) (node (node (node (lf 5033385995) (lf 100062001020952) (lf 5033385995) (lf 5033385995)) (node (lf 136902151184567) (lf 115455096930312) (lf 136902151184567) (lf 136902151184567)) (node (lf 6778560549) (lf 936857579513495560) (lf 6778560549) (lf 6778560549)) (lf 3260709)) (node (node (lf 116558702747780) (lf 1080958479844114472) (lf 116558702747780) (lf 116558702747780)) (node (lf 15369674949) (lf 105014500835364) (lf 15369674949) (lf 15369674949)) (node (lf 16175194343) (lf 8707709960891962720276) (lf 16175194343) (lf 16175194343)) (lf 3490145)) (node (node (lf 1564815) (lf 119858310938714) (lf 1564815) (lf 1564815)) (node (lf 6510223377) (lf 882808887433527356) (lf 6510223377) (lf 6510223377)) (node (lf 16712130775) (lf 9002902928456405270596) (lf 16712130775) (lf 16712130775)) (lf 963877533915988008)) (node (node (lf 10994736881380117200906) (lf 138554572243056) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1794139) (lf 129756868477023) (lf 1794139) (lf 1794139)) (lf 2105591) (lf 819749699845537808)))) (node (node (node (node (lf 1138821) (lf 8855364976076177129488) (lf 1138821) (lf 1138821)) (node (lf 7583834159) (lf 8043744303011894837332) (lf 7583834159) (lf 7583834159)) (node (lf 12839366271999406669852) (lf 1062930883167813640) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8657969217)) (node (node (lf 13892706439) (lf 9297915703657241051164) (lf 13892706439) (lf 13892706439)) (node (lf 35738222026781) (lf 97862910623756) (lf 35738222026781) (lf 35738222026781)) (node (lf 991345) (lf 936830091722391564) (lf 991345) (lf 991345)) (lf 3522871)) (node (node (lf 1946378251) (lf 7084369471799921393704) (lf 1946378251) (lf 1946378251)) (node (lf 565257) (lf 14966030372) (lf 565257) (lf 565257)) (node (lf 1990771) (lf 118759604289572) (lf 1990771) (lf 1990771)) (lf 3539321)) (node (node (lf 352291) (lf 1135039055815114798) (lf 352291) (lf 352291)) (node (lf 8929188018558074372242) (lf 1062972120760156228) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1121531563521802424) (lf 129756868477020) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 12214255651))) (node (node (node (lf 2483101701) (lf 11274616856) (lf 2483101701) (lf 2483101701)) (node (lf 8929061901273685835922) (lf 122608834625599) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 876647) (lf 801734195516096520) (lf 876647) (lf 876647)) (lf 3293443)) (node (node (lf 3422724115) (lf 131951865233436) (lf 3422724115) (lf 3422724115)) (node (lf 1135012671898730652) (lf 14967046156) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16846250155) (lf 1062958370958917644) (lf 16846250155) (lf 16846250155)) (lf 3162443)) (node (node (lf 51131384569877) (lf 9298113868637915480104) (lf 51131384569877) (lf 51131384569877)) (node (lf 129756332376260) (lf 122606687322150) (lf 129756332376260) (lf 129756332376260)) (node (lf 68727597867123) (lf 972885282792177702) (lf 68727597867123) (lf 68727597867123)) (lf 9664225296)) (node (node (lf 1035927981128999074) (lf 138550948364346) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 119311307530389) (lf 936859779543466058) (lf 119311307530389) (lf 119311307530389)) (lf 9298289549712696230074) (lf 16107044931))) (node (node (node (lf 13355901063) (lf 12482723864) (lf 13355901063) (lf 13355901063)) (node (lf 35737953558569) (lf 122608163454984) (lf 35737953558569) (lf 35737953558569)) (node (lf 1597603) (lf 945859281344233480) (lf 1597603) (lf 1597603)) (lf 3424537)) (node (node (lf 46731190542357) (lf 1080949679992864796) (lf 46731190542357) (lf 46731190542357)) (node (lf 1153027620231151776) (lf 909808494965243924) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 139104396091565) (lf 7453313349478921994260) (lf 139104396091565) (lf 139104396091565)) (lf 3473751)) (node (node (lf 1319067) (lf 13825835086) (lf 1319067) (lf 1319067)) (node (lf 8781650092566125297862) (lf 118759201955890) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135043461982863572) (lf 1062950674377703480) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 10469269532)) (node (node (lf 466985) (lf 14362083414) (lf 466985) (lf 466985)) (node (lf 118211661586583) (lf 1062963874087403600) (lf 118211661586583) (lf 118211661586583)) (lf 139104664527037) (lf 6198808649475800924176))) (node (node (node (lf 13624500363) (lf 1080969471201902616) (lf 13624500363) (lf 13624500363)) (node (lf 136352328261814) (lf 12818546696) (lf 136352328261814) (lf 136352328261814)) (node (lf 134156258156740) (lf 936859778536783880) (lf 134156258156740) (lf 134156258156740)) (lf 3211559)) (node (node (lf 3691192343) (lf 864783491727212584) (lf 3691192343) (lf 3691192343)) (node (lf 1630279) (lf 122607894986788) (lf 1630279) (lf 1630279)) (node (lf 1080995317913796814) (lf 891794096254402580) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3309923)) (node (node (lf 2214830105) (lf 138550008840288) (lf 2214830105) (lf 2214830105)) (node (lf 14027448465) (lf 1004418178241675324) (lf 14027448465) (lf 14027448465)) (node (lf 16577781975) (lf 1062968272469459012) (lf 16577781975) (lf 16577781975)) (lf 1135014319756378152)) (node (node (lf 1053944578930204834) (lf 9150449851752004452406) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1126021967331868874) (lf 1099008059235991647) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2056439) (lf 1116987275252531216)))) (node (node (node (node (lf 1138823) (lf 981863890047156240) (lf 1138823) (lf 1138823)) (node (lf 7583637521) (lf 1135023662652194900) (lf 7583637521) (lf 7583637521)) (node (lf 778331) (lf 103358119837704) (lf 778331) (lf 778331)) (lf 17249050817)) (node (node (lf 5435957263) (lf 1135001674567352348) (lf 5435957263) (lf 5435957263)) (node (lf 106115557187757) (lf 107758515421196) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925227) (lf 14495809548) (lf 1925227) (lf 1925227)) (lf 3522875)) (node (node (lf 85232590957988797898440714) (lf 9297978760649094119464) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12175256455500754599946) (lf 134155384815652) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7718199347) (lf 1062957271447273508) (lf 7718199347) (lf 7718199347)) (lf 3416479)) (node (node (lf 1466531) (lf 117659958689846) (lf 1466531) (lf 1466531)) (node (lf 51132995625029) (lf 909835982755938374) (lf 51132995625029) (lf 51132995625029)) (lf 8389615707) (lf 12885426211))) (node (node (node (lf 2483200005) (lf 981877083783626776) (lf 2483200005) (lf 2483200005)) (node (lf 93696104730989123407757334) (lf 14965374984) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892581) (lf 118758664650760) (lf 1892581) (lf 1892581)) (lf 3211529)) (node (node (lf 5570256915) (lf 864776896805077020) (lf 5570256915) (lf 5570256915)) (node (lf 516155) (lf 129749620613132) (lf 516155) (lf 516155)) (node (lf 13429788193594314408036) (lf 1098992666072973324) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342667)) (node (node (lf 103914386186389) (lf 1116985074618466344) (lf 103914386186389) (lf 103914386186389)) (node (lf 15839396036) (lf 882798991828877354) (lf 15839396036) (lf 15839396036)) (node (lf 13724918087124272316500) (lf 972885284000137272) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 107213658325016)) (node (node (lf 1384489) (lf 12885688384) (lf 1384489) (lf 1384489)) (node (lf 134704738771141) (lf 122610043666506) (lf 134704738771141) (lf 134704738771141)) (lf 70926889558109) (lf 16913031292))) (node (node (node (lf 22541666230281) (lf 14362001432) (lf 22541666230281) (lf 22541666230281)) (node (lf 66524279136297) (lf 108864469516296) (lf 66524279136297) (lf 66524279136297)) (node (lf 958565) (lf 1098981670956531720) (lf 958565) (lf 958565)) (lf 3391773)) (node (node (lf 10182981046450943836164) (lf 9298275991627431346204) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 614467) (lf 945837291984273428) (lf 614467) (lf 614467)) (node (lf 16980484269) (lf 8707691946493453205524) (lf 16980484269) (lf 16980484269)) (lf 3277149)) (node (node (lf 1826977) (lf 1409120) (lf 1826977) (lf 1826977)) (node (lf 8781650092016033906830) (lf 1004410481391730744) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 972885284268572732) (lf 2023543) (lf 2023543)) (lf 94569275613224)) (node (node (lf 12349415590) (lf 14630518874) (lf 12349415590) (lf 12349415590)) (node (lf 9076798002144061472918) (lf 118761349439570) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1153060609606910140) (lf 774711504548462608))) (node (node (node (lf 1206973497100812292) (lf 1117012562409111576) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 94905178124558541550665754) (lf 129749620613128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843847) (lf 945870276460675080) (lf 843847) (lf 843847)) (lf 3162411)) (node (node (lf 12282159251) (lf 1080956277062221864) (lf 12282159251) (lf 12282159251)) (node (lf 127008023109831) (lf 108864469516324) (lf 127008023109831) (lf 127008023109831)) (node (lf 8657969261) (lf 936830092528189460) (lf 8657969261) (lf 8657969261)) (lf 3244397)) (node (node (lf 2214797329) (lf 13825065006) (lf 2214797329) (lf 2214797329)) (node (lf 1728595) (lf 1004411581708681284) (lf 1728595) (lf 1728595)) (node (lf 8658034805) (lf 972891882009526342) (lf 8658034805) (lf 8658034805)) (lf 113262785298510)) (node (node (lf 130304812884139) (lf 8855392024062220468288) (lf 130304812884139) (lf 130304812884139)) (node (lf 9224371956382669815962) (lf 103358119641096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023647) (lf 102264245534736)))) (node (node (node (node (lf 1204363) (lf 85764994203672) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 1117012562409160794) (lf 1466419) (lf 1466419)) (node (lf 1827031) (lf 14495809544) (lf 1827031) (lf 1827031)) (lf 1157563659344281792)) (node (node (lf 5435957257) (lf 100066027552796) (lf 5435957257) (lf 5435957257)) (node (lf 139100906021037) (lf 111063492804620) (lf 139100906021037) (lf 139100906021037)) (node (lf 7181262891) (lf 118759604289548) (lf 7181262891) (lf 7181262891)) (lf 3547567)) (node (node (lf 14698111123) (lf 7822284270745919422504) (lf 14698111123) (lf 14698111123)) (node (lf 14698537163) (lf 882810541465698342) (lf 14698537163) (lf 14698537163)) (node (lf 16443662515) (lf 118760812396580) (lf 16443662515) (lf 16443662515)) (lf 3441023)) (node (node (lf 1315106069256880132) (lf 138550679928886) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 46734814781461) (lf 122610043633734) (lf 46734814781461) (lf 46734814781461)) (lf 16980599019) (lf 13825064995))) (node (node (node (lf 13154549893) (lf 1134999473395925016) (lf 13154549893) (lf 13154549893)) (node (lf 135802102669479) (lf 6375637000) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925351) (lf 909828284765110280) (lf 1925351) (lf 1925351)) (lf 3293453)) (node (node (lf 12013707411) (lf 927827291588378652) (lf 12013707411) (lf 12013707411)) (node (lf 1564859) (lf 122605478903828) (lf 1564859) (lf 1564859)) (node (lf 1639378441399517284) (lf 129749620588556) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3490127)) (node (node (lf 103364831715482) (lf 1409070) (lf 103364831715482) (lf 103364831715482)) (node (lf 100949364644900102929432590) (lf 122610043404330) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641320661) (lf 8707755016679445807160) (lf 136905641320661) (lf 136905641320661)) (lf 548888)) (node (node (lf 3825541159) (lf 13825212494) (lf 3825541159) (lf 3825541159)) (node (lf 972894631594852500) (lf 1062960569982378058) (lf 972894631594852500) (lf 972894631594852500)) (lf 114852675792889672658288700) (lf 1116999922857476160))) (node (node (node (lf 79790579942186610048679940) (lf 16643981336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 66524816023577) (lf 122609103093768) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315693637) (lf 118760409694216) (lf 7315693637) (lf 7315693637)) (lf 3522847)) (node (node (lf 85771907383428) (lf 864785697729937448) (lf 85771907383428) (lf 85771907383428)) (node (lf 1663171) (lf 122605479362580) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 7453331363877431509012) (lf 7584210991) (lf 7584210991)) (lf 3375457)) (node (node (lf 1826971) (lf 927847087897952320) (lf 1826971) (lf 1826971)) (node (lf 5436465169) (lf 1004418177973239864) (lf 5436465169) (lf 5436465169)) (node (lf 7986798647) (lf 1098997068951617596) (lf 7986798647) (lf 7986798647)) (lf 13087604776)) (node (node (lf 1507497) (lf 16107044960) (lf 1507497) (lf 1507497)) (node (lf 14564376788) (lf 1062964968028889170) (lf 14564376788) (lf 14564376788)) (lf 1056879) (lf 756683908678221840))) (node (node (node (lf 1140973575) (lf 774711505353768988) (lf 1140973575) (lf 1140973575)) (node (lf 103916399648923) (lf 81370235961356) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040911015) (lf 14496268296) (lf 16040911015) (lf 16040911015)) (lf 3211569)) (node (node (lf 14429905047) (lf 105564391079976) (lf 14429905047) (lf 14429905047)) (node (lf 1035941177349128326) (lf 122609103093796) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 925777) (lf 1062968269248233492) (lf 925777) (lf 925777)) (lf 3285391)) (node (node (lf 6509830161) (lf 16643981358) (lf 6509830161) (lf 6509830161)) (node (lf 102158438020455122562727954) (lf 1004417079266902084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905775554745) (lf 1062958370959097926) (lf 136905775554745) (lf 136905775554745)) (lf 117660831809622)) (node (node (lf 129754989961386) (lf 1080969471202164800) (lf 129754989961386) (lf 129754989961386)) (node (lf 68725718605909) (lf 14495612936) (lf 68725718605909) (lf 68725718605909)) (lf 9445859000902036996286) (lf 117657408552976))))))
set_option maxRecDepth 524288 in
private def p20784 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1af638086bc8d9b1c2c36646f18e2e1c5232fc71d0cbd18ce38e86328da31c7436846cb8e3a1b2a35cc71d0d711a4e38e86928ddf1bfc38146d78dfe1b5a36ac7070da91ac638386b08d031c1c340463d8e0e18f233fc7130cfd10d638884348c431c4431046c18e221b022f1c7210bc51bb638f85e28cbf1c6c2f144358dda10d232ec6f10869196e3778434829b19740a646558cbe0532319c65b0299045e32a8116801718cc005462f8c5e002a315c62b0015189e313800a8c431884005427b856e09ea13bc2b704ed09e615b827887d7105c1f543c788320f1a1e4c41907910cfe20d833e862f0b5c18b431b85ae0c6a18ac2d706290dfe16c837e9c5b10542124423882a108a4f7c18113dd039e20e80e69c270af47094871832a21c270ac2bf1c29386e1708e1a9bdb05fc6f64df9893e37e26f3c5291bcd36e61698db89c5711840cf4dc3856e370a1c4c41d07110d5e210835683db06540f641f1832a07c20f7c19503dd0fbe20e83ee864b0b7c1924555832e15521a8c42106a10d3e210834e86ab10841aa424585820912124c2c10491092e160824a87170b841c5428b857e0a2a0d9c193036506be0c981ae836b064c0da41f3832a07ca113c197044d08ae0cb822a87270b841c9438d85c20e320d6c19303590c0616e830087b3107c1ec43d7883e0f5a1eac41f07a9090e1608242848f0b04123422f832e08ba114c197045108b60cb822c83eb06540fa430385ba0c0a17fc2dd05fd0bee16e82fa85fb0b7417e439185c20e421e8c41f07a10f4e20f83d285970af416542cd857a0b32164c2bd05910fde20e83f687e710741f943f1883a0fc21fac41d07e9387616e8e1c9c330b8470c4df1830a37c26d9c41f1b651bde0cb86f69b830b046e04e29820a389e371864f8e16193a712c0c101c9388e220854c8d171c2c3454e21809205aa70fc11b02753876028848506052fc6221801d036127be20a86110849249608881328cb305d437581330d3e1962214c4150851243e27384e508a1218e37187098e161c22418c863121e20cc1298830921f097c12c890e90c7098412b825d10c5245648a8925025e04c45f84925981a04ac600491598122fdc0968c5290d3179c2f785d0907b21a441e487185be12c42284287857e0a1a33ec6990cf921a6434825b04a22452434c92504aa27ba41ec869107a093c4384e1b81820e421f0c41f07c1386620e841f0715385e241847f0bfd08860c88220871f0b84060838e9c2b168c1434e138c2e0b32708c2e1071d0a2615f82889c1f046c09f4e0d857a06141644e059c0a382e0c7806303cd3826187830b1ac5381e1928343066d381636286389c07027404f8bf49c033804701899304be2672701c25104b226ea700c85f109a094c4284dff8bde17942c84dfd857e146c28f828a9bf700d46fb4df9831e01a40f34df788be0b9233bc45f09360b4c0c78063006a079c33b82e48d4f1b7435346498dba1922325c4690b9e1532314c2d3025a36e431486a90d32192a6fac43f088216ba6d0c4851b4137ce30b85d69be30a9c6f7c617059d37b620a860d06d6109a6f5c187059d167e2cf86130bfd37a616e8421083e0c0a341c06903c902ae3888682814f02ac0a980a6814b022c0524de7818e0e4a11ac2b90469379637086578e2e195a2cfc59f0b3a11426f1c4a909dd06c60c981b09b43064c6d042d1857a186c13382d09bc30af41684ddf830e02aa1c4c5a507120fca6e3c69b0dcf1ba43734dc38b36045413b4d4d883a0afc2d685fe8def14a4063822a8c6f061c05141438a3211442b28550828305040a781428c530ea405780d68b271c4c31b44539886343c0e58ddf1b8635042298dc508d6352c24c819d0cca18a437b859309f612e22c9cdc508d6352c6e38d4d0b7235222c7c5930bce163a6efc02f1a1d370e6218dc71a9a114c6e18d3708d6343c6a581cb064e35246a285b909f2067425e8ddd9b7e19926edc5a10ba13766365871d0c99375e1878d369bab072c0ce4dd38b7212fa6e8c1c70339373e0f081fc833f062c0cf4dcd89f2372e24c84ba9b931a8c6dfc7070ded19de6df86769b8f11b46e2cd371b870c3c6214dc18ae603fc12346af8d5e36fe38886a0833f00cc0cf4dbd89f612ea6ddc6af0e2219826dcc46300720ea41724db7874202c406b4db588ca067a6d9c57301fe0f526d8c175029a109432d871d0dbd36be06b8d9f8cce191e37f86468e1b1abc38886388de7194c374870c8bb70eec070450d86da1306274850881cf16841f940e181ce004407044bd898210b425e45078a0e17a428640bd893212fa05dc0bd017605aa2ecc5d90bca176a33ac1971b3d0d4e21083528c6b18d433a46ad8dba1ab2355c7110d5d188e31186aa8d8b1c4433b462d8c5a1b12312c6250de51a1631686849b5b1ac438386c29b5718c433d46b5897e1abc38886f48cdf1c4c33746318c621ad26d4c66f0e2619e26d3c3b905d919b6388866c85db0b6c1764da58dca190e38086429b47060c09e40f781f603dc01342cf857a0b3a6d0c0510365155605f822a8a9f155421d854e9b3f02fc28f822a9b3b05440ac813e9b37054c0ad813e9b330c141878c689b2f08e4137419d83160672644c049009a05aa5f9cbf31b2e00ac0178c889b2f2fcc602803317e12fce0168031006e2fca6cac1810589) (ReplayFast.packedGroup 6 0x225a73ac3fb0812224a739c0ff07b120a61fd88289ce305ec0844e6f8ab615ea736c0ef0c12390e0bd8e429cb7100c18d471f80b2396a08cc71f0232009a71bc0f51c6d02ee09c80ba9cd7129c0f8481186ce0d6c4084e698552394a733c51f0aa139961c183d48e2b105407887150851397672e811f044d398e234854c9cc3010c0d34e5f80b2042272ec6f70452149c1f94e51867a390635e86e48233046406d813c9c7703fc1eb471b9c5a1c6c2df471d8c0a1c7271bc561046938c600c80de93d30c7c4f44df79ca21aea4f4c5e50bd227961fa89e182b60d4a4edc15b07e9274e07781048cf7121402883008ca318bc33d44c183420772094c4c102521942144c5ab03d60a224e1c71b1c5904a671b812892ff168471d46518ca227924adc3bd05d9201e21c84470aa104a64038129014d242e36686e2900f201c4ad890b13c9201e720880691631b2c38bc6df085104a609483730e2d217e30e8dea8e4303b407582210d0a18aa13cc11104f11c5e4f0871702f6217a38bc9e51c6204a439088b1030627843068df113d21c5c18c86df0d7204a41b789c312fe13040948183059e179c1b789c309ba37dc19f89d305de05046ce83d707b20ebc1f247219c6204a41b789c30e4225fe042897e8e4304a44f084c11bde27a44ce86df0d720dbc4e184dd1bee0cfc19e89d305de0c4c4f084c11bde27a42048187059e17942f389db0e4225fa13cc29304f11c8636889e1082a0aec31980e907ae0f6439083e493b7043408989da9cb703bc0844def830e37ba727c11d027d26ee2148e2702151c0632086fc82531c04094490b89821422094c9e1100e04a426089e50432183410b89bb1216393c7064e598ad617fa72bc4e30679148e29185fe9cab18741674e0f830a383a729c4d704011c5e26083fb0e2e04fa0b8c171133a138614984e082531c04094499d8812181418c4701898219464ad850989a20802094c9e5100e22c40948217121504a64f088070e0210540b884c110be14244f4861705960934132899d057203bc72989e506da270c02c808302121934328864f0c66190c37180a10252108a729c99d01de1834725450990be05c426084090c0a0c64371864f1c82279430e82cb00b20934132850902113906108897e84f3166413c4e3f894e07ba260ce3f0982256a6d8c46d05d913066d88e410982060c0548087053a13440fe81f509620cca71fce4106e636c64f08e3f1b61393630e850a9b63201c4f087011c8213046d882a70c3a06146f089e9049a099442f86051c991bb63768e518d9a0f224edc3f513b539064f28e311c821302727c85f049a0994726c99d01de392e0bf80591c8710a471381089c6706840ec450981de2672260c95b1c86201c2608e33053e133c30a83730a1213940fe81f500de0cca721c4c1054a1c02329c2c50ca60422719c4c1054a38c44f24d958d361b9c21449ad810a0cfa260c4c112b51ed62d683f6898336544f284c106e6390a3d9c4cb08a113066ca88b113d2278440384c10e0326ec106897e8abf158407a83c889832794204860502ea0a343da87b30c3a0a5c4d684c109c3166408882b7081218140ba84150dbe1b8434986570de209e413b8133026a17042df870100c6126c28980af09761bd436280ab086a0794110855f09c2197a6cac8b113d227846ca8e319376083c4bf4d95881218140ba8d95100e061c7198e309b2b10243028d951bd939262af82209c8f193c0824e3386b202a4045835d1385374e08a859b04f136d648785049b6336c44858db51ba6201a6d8ce331b6139160fa81fc9c8713442834e339c663906151895a9c6738cc4f089e90c0a22c40ba8409063236544ad4e3393c238cc71fc367100d38ce71989e1030e02941ad89c28e3b1c7418c4e3386b227844f486051c66201c0bf895b054622c42048e309c670dcc7194e3d89660cda71dc31f07e938e66ee84be9c672794719890a9c6f0d944f04e35824616b41fa4e33841625fa718cd95063138be18983349ba7374c4854e079bca04d2286c4cd0a19374e703890b1ba6279426685069c0f0dcc6e989e49bef1374178833e9b6b084c6da4dd3842a36d64dd82a512b5194e329869a9b63242c4dd820712fd130618c835906ca0d6c4f289c309a213026cac6e10de21b7c349828d052e26b4088859904f2170441ec1e1096607f2418c62d0d491c861bb838313b6165c1f5471f81ba04f238ec5c10e371bc43704717823a276a38ac6330dbd1c4e0a685e28e2313a41aa470b8c0a1c1e2048e2c8d2f1a5c3754703818e14a411640e5801a006407247018b7e11742e046ff85be381a374c4151b61109630484248dbb11746e946bf906220f234fc2d31bed18a601c86288d07127c3414427806e36d21bec45b1ba106660c5819883cf063c0f341e5831e079218ec2d706390c6620a8426846f0ae411b41a7831a069a0d2c18d03490bd616b83188337062c0cd42238322088a15ac2b51b290b1615a82c485cb0b4c17242d985b20df216ac2d505e90de616c837887030b641c0437b85b20dea19ec41b0679195634f86548d3b1a7c34e46978d3e1a5a347c69f0d1d0536374814c8d331ba435f46538dd2194a08bc699022d002e34c800a8cd71a6433546418d321902344c6990d1118be36e862e8db31b7436c463f8dba18fa363c6dd0d8d)) (q (ReplayFast.packedGroup 6 0x1aac3208dbf06760c6a387c4990d7a1aac37a84991d5519f61dd8be5072a0ef41da83bb0e1e2cfc5db849f1de62e0c1f486bd0d6e1acc33e862d14ae2d1c77882751c153bce24f8459006a0b9435086a90d5619ac35e837d160d3bc628f8af1817e08b219dc06506751c3e1da83bd072a055c0af841d0e1e2bd45878b0715fe116401a82e507d21a843608a5715da147c05f822d04fa04fc5788eef826222aa387c3bb077a0e5422d80330e1e2e1a55ac51f156923161f488bd05e22312315c62d0c553bb61d78ec09dd7107c414c8290a6d3ba61c68e191dcf004421d82ec9dcb0ec475d4ee38b0e0f8250bc3b31d81230e20e88c3142a0ff450b4ee1883a108476fc06f09620c9276ec51f04593b2620f83de90fb107c20e8e6090f3107c20e842105f60bf421f80170649216620e8858904b209443e8875081221e243ec3fd080621f2761c58d07c52a7e266837493f337844fc463d899a1412313c63d0c4d18d62688504891b107c20e842114da121c2468311061e0c2c5e58b87173e387417e82fb165a010400b8019087e11040c6832507262edc5ec832d05ae2f945f48aaf07d21264015806506361adc31886350016196c54f80b1017214441188adb16a219d45f54ec1883e10747594ebb8a3a3862759c0c1071939861708de6947b107c414c57507c514ce1878a3688bf126422f8a3c83af064c0eb4425882a1014299842510c615ea412c8251052209a72dc6190b21377604e80768d8f10cc1bf46878d8e1a1a5e7c5b9097a1bf45dec66b1c552eb624f806306361adc33e86410cd6079403b820903392e962d083ee972b07c421f81b0967b019403b4b3b87ca159c1ef4ab584fa08b217ac06509320bd2551c30b1af52a7e23c8e60953708e41154a758ae639ca35ac06509321ad417a4a6f806600bc5fc466f8cde198a530c03b08ce0b9234ec60b058a1a742bd4a5b8372067252bc0b90a2e0dfa2f1cec30bc5294623485529313252c4a6828f11211c3e4c48dd08d3b1a743874a478dde1be2344c6890cb9290e33681a4946700ec5194a3d85ca372425d4a33931206724fac5790a6d262675986688dbb126c36e46bd80ca0fa418d419b83360afe6ee84ba83df28cc51e845b14863afc15f86bd033a07bc3328dbf1d56126c24c8b3b1d922e5235ec1c7147907be15f8a33147a116c0ce86651b7e0c24755849b0932298418581ef167a3b245d6433b80f6100c05e41ef8cca36fc334863f0cc21aac0f78327146628f422d8a6f14b602f424c8e5a857f0afc55a8a431d7e2e940f78a33147a116c0e3819d0cd218fc1848bcf064e2ef40328077013229d215fc1ef14863afc2fe81670bda055415e832d06560d54054850b057e2a6c5518a9f1d8213fc19d89f5041a262215fc5fd0bda07bc196850b02ce0554054832b146628f422d8a431d7e0afc52b81cb01320674334863f1d9a01dc35e80611d751af65218ebf16760c2c52341ef94863afc0f7830f0d7907be5218ebf03de2942519ca3d005e00cc5194af7875a1642545c09900ed29865458ec9153d28f65218ebf1479295e0b385fd06aa295c5308a5b09fe027419d880e947b2bdc1858a3c9db714747084ed987c614442ba85369daf08040fc8ebb894e07d25b9c7e50d9f24fc106894c83df0c141878a5683db0afc16081ef1d7607b235ecb7306162942312c6bd0d9d125631284948de71bcc08247118e2223ea76ac57902513b4e1dd85909da3111c2a64ecf801a00640714ecd80c601da765c43f03693b2615f8ec7896201bc0fa4ec5805e0662761c41b010a0532760c5fd0bda0d64285816706aa2a6c54f833b09fe203a75fc2c11d7b121402881b49b3f00dc0808d9e9d7710fc00b81b49cb7019472d807a9d7301947584eb780d2127c18d4eb580ca01ea759c6a705c93ac6334863f00f512e66df84b89d5f2c9c03b4ae7857e38fa521ca4315cd3ab64dc820d12f93aae22a8dbc9d53147c1144e9d851e26ba74cc06300f52cc600f80e2964f18f4332495b807a256a58fc58704dd2a1e74c819c94872a1c58f830f14852c6e45188a1052222ca543c45b1d3a2c6c0db82c1057a09bc2ba8b310bfa059c2f68155065a2a1c59380a90a16027427f88049d4f198c31286651b7e116c27d8ea69b3f03546cf819896632cc427d819b0cca198c6df86251d4f12ec21784949d4b00dc06a8d9f03393a8e1e5838e9d43145c05c82d89d3f0304071485990b621641fd88609d3b075c58d495b88da256a74dc5ed0bf2163274cc5371d2b1bbc3334b1b85822c6c15e89931d2a23ea74bc03d05d93a56103897096370b0415e826d057a1c4458d4e1b8a3a386a388c711049e09544284711905e094447f437186e21c42749c2b70b32197a748c6190a09148e29385228b8316642e04e57810a395a747c5e70bea1412728c17f0106394421446cb830604fa2efc0830d9e1b2c35e86df067e177c7404e8d824616b41f9471b8c0a1c6a745c17b00b20d9c4dd4e89810e02240134e878222166413b4e858ae2092a741c2a3059d3a060bf8367085139fe0c38e7d84d639f21e3c0f10ab60f1a497c409125d39f630d8de08d1f07440e38c14846f10a411b868f0dd539ee1d683d89c0f05d408983fd1c0e38b2736c2591cd939e608683f4846f0964077855d046d32460978131192139de73a896b07fa) (q (ReplayFast.packedGroup 6 0x2dc16c837c816f107c20e82e11bce02dc23b8487072a0ea41c68e191dce11d2243c7c903963b1433386ef0b7a144c22d8eea88ef1b7477685bc88eb107c21085b488e70e54238cec90b7910c61d68eba873f02c4057839f0f8214a405b439f883e107405680b107261f0216ccebb075a16f205bc41f0842224a01cc47708f216f401c85b70f9202dc24e86dc816f11dc23c839f06fa16f401c85b712d611d4239842b0862107c209841d005a11c46ea86610cd2199c36086490dde0b6405b87c085b302c41d082d901aa0dfc29b853901e215dc2cb86ec873f00e42db847708f216f424683b71dc500e623b8479091200e41ca83a9073e0df475d87c08073123423b84790b7a00e41be858708ee11e420885bc8073122401c848708e125ae20f8421145e3874515448988ee11e42de848d0dba11c477683e100761f041be839d090f10ac218848709122a1a4b4ce950339258e01b80d4891b11dc23c848d0b79224e5a48e1d16311f0620f8421165638745ce448d8f821234449803708e1224e238847908ee1c640e4842b033a19a4353889291830e541ef4893885617ac20f85f707c60f7c2c68395076e0b942db47c9883e108452c8e1d14891f0620f87c107760f7a3e0c5eb083e17dc7614719883e10845ac8e1d16391c3e0e58ec488e3107c210847087c3161c1dd83e08a6714cc54c46dd80162a02364c239045119de1828b868a6b1c3c46a400b80161b2433b832b065214d457a46778cee1b2455f46778e321b240058b0b1dc22bac5878677093a2bd233bc49b00c6115416980350dba2c5c5858eed160e0e5c6fd86770d421aa435182750d8219046df8ef100f612fc576840314ad1b7616983a30dba37246fd471980162b8c43c8ba9060a2fa424e8b8e8e1f288c1fe8a268d9300cc005841d0842067c334863f0d921294194832b064a14d40308ddd16fd1b260cf86651b7e116c0058ee10d922b0c3878ae28d933b840fe85fb0bd614140cf86651b7e116c38c87c10d911c6677081fd033e19946df86690d4e00cc22d83951dc20b9438c83b917d21f0620e84fb1b7a12f44b6896909360fec5a14719971e2ce4387c49b1b791b267648be88cb719ac0cf45bb88f2010c0e081a48a6b0c3c1868a6488e311e423b804195d2387457d400b8016010456f8ad108e22b2c1878a3a891b107c210847908ee2b0470e8acc88e32b9456d845701e62b642888399091a11c456684770a6911c620f842105f611c429ac009065a1264571448d95aa0c4451d40f3883e107405bc3ab1dd1010600580b7008214d4246849d142e17ac2fb858b082610742108a3117d62f641f48a1f14161f24079849906b62fa41968bca891b01042dd8493091918c61848bca8c572fac2bc8b628b7715d41dc83e08a6b2edc24ec3b91d91010605b800b093a3bb402082d308b200d429a85bb17662f0c1cb851105ca1a84315843503162bfa315c41f084211e423b8b251c3a2e622ddc4590c560c3c2dd462b806a0e5c35e86af05c916ee7768a688a6b02dc005849d00823bb429a830f14d114d605b800b093a01044b180b7001612740208535061e29f229ac433001602dc24e8041072e00d422c82e50d421b041f4837f015a0194387849f09321a9437786a90c82125c51e85350b760c3c5258a4f149229e4315827d03ee003c0f9462b81be049403d404180822dea004c3e905ae1af435986310c5a196c004837e8b6f107c210847908ee16d65918e1d16ed03ce1cc83e90a22115c16b86bd0d6618c4377862d0cb614d41bc837f08e611d423b85b50b6e03cc376404197263bb45c183990bd617dc208858d00822ddc0c6c30b14a901067768b8307d2019420f815702be10742108e1d05f60bf45918441001a010400c818d14aa00ac0e0862b168e08b42aa80df04d204fc14e88e28c570b5c38780b90c5512765c3800b016e116401a849d05ca1aa433586c9161606ec0cc46c98b7a19f61858a6c8b7b107c2108b2d1c3a2e7a24ec3a317d50df620f8421166a38745d540b7816e0df45c5830f14e5104620f83e286fb0ee45f2433b965e38745d1400b86760df4449800b016f3b245f2400b801602dc179c3971d922e1a05bcebb083e0f7c5ec400b866a25ac0328ebb00160fa45c18459006a0b94354864100f60494098840316de173c46140b3894e1362005c96b00ca3aec0058b8308b200d417286a90c8219f403d400b866a25ac0ab815f083a02cc005813f16d204c4460400b883a107c50787c108422814234806505ae173c57a85530066110428f8b470e1e02e4364800b00820bcc6f48b768167108420e8a0514260cd423484b312d60194296815702be104c22c803505ca1a8435486a50d561b0432086d70d7a1c3c219849d06fe02cc05b867d1182104403a813f0b621814041817f051a16f42a987190a3e28b40a6467d8cfa0cd24b5cb7b12c70c3c52f489388da3a5a33ec41d0cfa284c4b1840909ae285233ec41d080e102c4b384d714410df67648ada86770e5433e8adf15a20cec571889307622b2c22c803505ca1aa4335837d157d224e56f815702be04f420e8ad907d2224c55f845b12d63bbc563496b806607dc5d68ac2912710744498967026239d456385cf12d5067e22d819e8e1f0fa452b433b80ca0e5422a84990e1e2b641d88acb006a0b9435086a90d46) (ReplayFast.packedGroup 6 0xf624a1c94306b62512502c0ef140936be06788989ac305ec0778dae88ef195c23b4561810a03d607a85609387270c2e0456185e215846b04de983e201ac0514da58c0a390a583c3ab07b113266d28b070992141a6f3c35b129d37761ad88e0899313241b98b069503071c54044c98fca1324367462780b2349203dc62700f51bce379857a899313243f24dd984ca1fd41858e6c9b9b15747494dc9849a077a4a9c60908511326583895306b2132428349539082255c6cf8953160d32be657812892a713a46e381290992254a6e3c26b03bd254e4a780590bd2136c2fa85750c1239b47408a4912921b8c189826510521b346f088b115be05444a98dbd94260f641f283ab066936be71484229b5303fc1254da589922c1a6cfc7e511b6082449f4d999122033c4a84d9581de193c0e881088cb3196418c4d9384ce16326bdc957046e25226b7c5e90bea09ac2c64d6589fe39b26b0cdf7067d34960788adf1bb20422689c409052a0ad2685c0c9078503e607c839099db33a41828cec95bf03c456f4d0983a2071c60e423581de08d2682c21f04692eb61fa83ef023e38425b7c609046d2b7e178855b079108de0bd823695ab183421449619c122dba3f4c7e90fda2b544b04947975a2b7c4b08207128d33c6187830b1a2532ce01d82e4992b18447214b0792b23254631894d030e318c21c843709de0dbc5834caf9cda2522583cb0718c532764a68c95841e24fa2d9c5b30cbd31b61f2838307c5319e07f824898c725044ac4c5d8c9e1c7a62cc3650fd52f9601d819c9487290c3304bc398060c2c65744b9897219925d9c17f08523694050427f818a09fa5d6cadf11cd0d861b088e4975700cc5938ecc800300cc0008b27964e06725d4c30b19e105166408d6f060e35ea085cdbb0635041e0858145020d04ce0a48132821f043c31747e38fc6239c3f68209128d2e764e0880506c6277a5cccbf5061e3272583c439086e2c1c054465382f2194a5c7c12305152e2e02881b096ff06f46094b7793722c744ef44258aba10925b7cd9918bd2da6636830518c509fe13f822c96b30e441ec47138aba03bc3894b4d82f20d6c57f4b49992a026460e4b478c122cce0bd8428964b34245928c148fc72ccc10582170fc52cfe0778e429673236c59ac20b127d06966d481a496671f5c10888d8965b0d1c2774b2b89f613fc6924b29983e34541838d1a964b0c1c6854b239c5210a258ec18115fd2c660b080a2960f022c27749ef86160c3c6b242b593de371c15a4aff8c22365415a4afb830e3782575cd3b061e3112574cc4501323282571c5791b25250649f82110fc91fa64a08211041e1fa24a0c94104321f8a03ec63f167901e62c383e4800301f4000807895bf253410a88da90c7218c2144ad5841a251a568c48f02512b360a7815b01452b1e061822a8277060c09d4ac38a2602bc1114ac1868e22c222fc03508bd2afe06b8007800e01ea544c18301452a1e00b81f0950306f46824a6f89f625620cdc461033526ee0bd89ba8e2b05ec38a46ff89521bfa4fac45713e929661b980a6949f11846e644258c061092525c1c71d4d177e1af85de94930d8c728471f82ee1c7a522c3671c95285e50b872682bb03140ae4a3d8066067251dc037033928c601a82e4945f18746f0482981f620a233bc5730ced02961b780a4945b00ec5374a2b85263a1a4cec3af1d451a0e0ba899c85a70b4c6fd418f831e1a0a213c18b084d0ad630882b494470ed470d437181160dc250bc2090ead1a3e0e7868e942b018c24d81e4942715cc71d4a0f830a3a0a11ac55d0469283618c8e41067d282e1c1811d07e5281602e82551ce125ae02782fc901f05640a8813c901b203c406835f06d22832406c80f101a0d7440c48c589520c92407c36706ca0d6c40748b188fa0bfa449c04b02d520a60d482488f931f2404f809d17fd1f2663c809919651f060c1808902d51bb63e0830b0f821bb41848c5c8f831f043768c588f830c3c1888d608e331f944a7836312ad1bb6186830518cd05760af815d0d8f148c11646ad8842022c0b546779ce603fc1d683d68c631b5436145b7914626cc06788508b6b0a946f7457789d6114229bc5f106a512762f485f10ba11236309858a89130dbc0458187015102960c180a4859b0614166447782ea04ca218c6091cdd0f1e304817b11620f1a1c6c04102ae057c1c684311dca2abc5ec800b019204f40058be5025a107c20e84210c620c9c4628bb688630e3433b8040882302c40578b4c8727107c20e851d07250e7e01b8daf03390e361cf847515320e7c23a847715ea116c208838d006e10c45c1819d0cd2192405880d7025a2e2a243ce970db911de1cf8475038e2bd223ac3b71d91104620886dc88e71824703441187763b221f0c04108220f82238c3e90d8e1af2208c41116560e34596803908e20edc59a8b2f08ae14442398a89064e0cb45928b3300131264004447380820c2459444719d922cb2208cb2d008203cc1f0c30516450636020818d073f0c14020438d80820e541858ec914d90df63568668816f0e6c5ec4041816e107c2108040816f11c405b87c1071a0df428887c9005e072c22d841f072a16f40ce86670dde20a21c6c7c903960e3436e84730b7a0eec1f081df12050e3623987c903960e7c6cf87190b7a0b662c38410816f)))) (q (q (ReplayFast.packedGroup 6 0x26c41b18a0d05de08943cc84e909b6389c50980ff0c1713443ba42c58c1220640958e8a844b09bc39d899282db200c70d88230f9a1fe43058611058a1a6c373816d044a025c3e84225969a204a0b6c7d5103a204434140538bd204cc0298a0f1c31043e0648e8a82130aa42f885e91ca1014e28081330bd217d40298e1904ca0b2c6f08297054a05b40a88247043e043c0848899042222ba084c1290212279c4ef89ab0f561ebc2708096821308444c08e07021225ca087c7d102521fdc4048803021328ac34b80978c061c1a029c5010266025c70c8297054a04240948e4b00a6266c108897080a7014c07782b9115e25f44d589e70102044430189df08121ba2029c2591c0e0dac029410995a22012029c17f12a61b7c20a8053133622bc4be89ab057203bc0408224812f39ec7038e7b03be093471085e9059e05b409485010be2043c725836b012e027c3048108821f392c0ef824d021d39ee09485011cdd212e425820d10e5177e4d885df1369202e40589b6930f020c04089869cf3077c11e81d89ceb14044014e739c0e200a710c26f03bd36266a285791b1137363d0879f09c2268a38fc99f0e3e21826b2c89f1b9a228257fce3b15fd26864c98dcd134105c644c878b0f0e05c44b948b587f622d257fc20d1132344c4c0429182fe083457f8973052226025cec18108511c9e0c08aff10120a443fb4109882a25f44cd8b9d115e0aec07781090e4e19344ec8633063e39e2087c0531c42266a029c17f12a61b8c34586df0c121054108878b0f0e22644b882b901de359411b82351646025402980550b7602bc319810f0ce539be24788049ca3135c2eb4e218c1238cc11b4d578bfa17ec6ab8e21036937ce15284d71be5392e421821110b938ee12f820d108538a606383909c4f26dc4ba89b5136218240bf84769c3704a43fc825f0f9938666fd85011765382e02583d89c131814506460b90120a543e8417d841a05f4305881f052a212a703c97b0422277a5d9cbb30fe137ee7568de7843208444ba4bb3900a083c3fc48198c1201641b38a4502962eca3f9c7f31bf608646f347f38fe620626fdc9ff041a26326f3c2111309202e106897a8fe71fcc107880a99eb0c2c6554c7998f233d46a24ddd86be26fa6e1c35b0ff51efe402836713bd1d0e2fe85fb03fa077c0ec826f047a05ac14089fc84a70fac12987428f7b1efc12887bc938710244e145e3915a25ec4f189bf1332178c4d4460f8c1e0b126ccc28d040127f60368d768f73080409945e382de0aec08885990aba106c2f1460b8c160b12280c9fd014e140425087b89af708e40ec4d6f81160d426abc04d0ef131a66b78311061231a2411c18102ea05ec4114c519aae0c3c6284d77895607d24d3c1130222269a6b7cc79061635da6b5cc79061e35aa67ac10119e9341623e82fa9633054458c4b398ef207622eec5f50bb927f652c8133014e07f425587b986de1ee22eec3d90bba0b842bb48bb91760ff44fe4a879af20c2c63f494f8f3a04a412f8740929707f4100829d03e9240e436816f116d22c64d889ad12e91dd61f283e30bea17743ba83d9075611bc4874829832a07f23dcc4ef08fe07623c0c981135a27123bcc5fd0be217ec2f487788efb083c4bd404b80960bfa3bcce1703691dd673d83e28e9b0edc19b4745861e2ffa39ccdc10e060f62393c3fd02261ba2367c0cf1205177636783d88a8303bc68244c98a3a15041f280fc87d71d1412c87b88267130452c8132829317d44148dc101fe22c43bb83d88267132409984c10f022dcc27384e909ca17a426d85f51cfe39f41358d6f02da16440a4853f07b61ce439387790eea252c2ee877c829309ac2f482cb051a17d42c881d71cfa06140a8814f1ade39fc1ef874d07d605243bc474d8bea14f428e82b107b237f454382fe82931ce4393845102921d323c0c78112ad252e1ad87748f03367c2f4878115f6250e49f88db040e25323c0cd9f0982139c3c081af09d2236c1b98de715011e0626084e90266099c3c089411a12236a4a0c37309811dfe2e785528efb1dfc3be890e88ef0d6c17889410851052620380cf02ee01641b384231bf61b840a48476928339044d6401b80360bfa3c0c9431bb903d6042835b01e91c66220844709dd1bce077855d0de508960888632826708940998a5912b103ee123824501f606c238bc5f10bd213342e846cf9b320f5a260c13312b108963f286cf0252255c42087e50e2e367c09985e9059637840b6895909d205440a784c90982139c27484e5051a17d4123821f0eee089430485f109b6253c38c894b1492254c18986df07ee1a4c6e189548e77182439d44c18c121c642608d7a844b08943c047179082367c126860904ca25243f280ef1489189e17f8a748267327456889411cfe2ce2082c16f1c5a1b8c370864f0cae04cc082457789da15da2efc1770c4d1776078808305e2177c19f83c90d72177438b4dfb880e033c21181039c4e040a3c1c4fb19fd1e063b9877108a103f61ea83d101fa0bfa3bdc2e105ba0f423bbc19705c214a4228473b898208da39cc7390e7611423bac7750eee11423bcc7810f0611421f5c7790ef6114208ac59b022a0faa6ccc38507c9257e6cc88408e5314742a847278e521c9c228494392860d6c103895e81f30f5c07c83d09bef01ac0f8494582b2) (ReplayFast.packedGroup 6 0xf6c2c547ff8c362bea3fdc1771cbd1f6630985d08fab0a9c42f43918ace0f5a07ec437087603f407c839100320bfa3dec4a506491ee617d8d050f4312042ff479f9bf62eca3ccc219041e1f623c8c48f12111e3e21b82ec8037111400d4781886e10fc26c47758552135c2ec40d98be2179428240d38c32142a001c0d90006034a3a8c1c50e4d1d3e440888b041e22123a4c30b1af91c1e16e87068e87096c12788668e7f2214493829312311cf630686051405197645b8a01080627ea1f5ca1d144e100c467438787d60e1a255c4ab0cb908d612c82348e73138c4d6472788c228f2390c57318cd1c7e2428b8a8e2f03bc390471587b20f8a383c47d08a1040e0bd81028de73a5429d46e9881a1a8e36a86a286c30d844734699840e08544c5469788fe06ba34ac9ed04aa21b21f5c3eb040e08544c64387870e2482346c83b1066083c416428f851e248a32ec47f09dd182e46e88e5105639b4474436186c223822f1c47d1659177e46f8b1d11c916561828bfa8a8307440e38b7e8a0323c448f820f1259132628084c9182606fc60a44c983921322280c1d30396139e0e08d0289b711fc0d844c9837630a21e7c3cf07ed11e628885388863082c42243eb93fe082c4c2428f92360a3c4454387926a083c47a436394ea0f8a19fc34b1bc5094e2948e2882e705cc129433d9c82395a162c3e5160e0f8a148c2590de5094e4118902829b094c0a6427788b62eaa129c25304be0faa11bc31f06a105ce411817902e6209a112c3e5070e0f8a0d3c6830d2e09e20a6c7bd0e9105263048863086104261838ca680cf17f42fd84ab03ea27f4035816a80a704cc02984d10266019c084813300ce17a45078237029a08dc09980670bd2283c405823706ce04a411b817712a61b7c35c8609082a0894099805300ce20a42f48a0f09d2136c2fa81a7029226f471389a1116203fc177877507ad089611b813300ce17a4507880b046e0d9c09482370292089211bc5010bd204cc0338a0f0ff21404401850100a613a46e185010bd204cc0338a0f1c360524393422584be0a420a4c06702660a743dc406780a604cc03384cf0292087e1528200834f1e340b6c20d0f3905260d38149029b210c1068850829314040c481a70266019c02984cf09d2139c27284db025205b40a6821f049a38ec70081491c4d087e02980670266133c41481a7025214040c4816d029a087c451820d1131087e40584e909ce13942fa821f0bbe1e7422884c90e2d087e1068977058a2d320a6c0530266087c0a641a78a021f340b6850100a6386c27481a6843f04cc0fe8d7700d61d0a0d3c8030fa21fec3fb87f9051e2d320b6c13300a6019c267829f0f7105362658200822f134441440b5832a07e2033c06710b6019c02984e9016a377403388ad00a605b403380b509d2261c4f1812902ee17a409984db0bea045c1268259059637844df897b13320a3414b815108360aec0a6411780a605b403380b513c613a44c3812902ee04cc4df841b0c0617a426d85f512f60aec08b826505963784146829702a205364d482470222166410f870304ee1a5434c814d067e03c41778a75139d045e4bd82bb083617c42f484db133203bc2f18297059e053c143821f0dee08d43468699029a0cf4089831307ee275a05ace7500cf05b4029813300ce02d4430836709d213c408b882082e30a5c10041178d061b8c34584090c0a05fc2f485f109b617d4429873d0e7e13840418a0d109e0bbc14b82cb059e0934132814f02a22134143821f0dee38dc1ec8856816b14043e6406782da069c094822506ce04cc02984e902e205ec4a986df0d72182420a84db1132229415d808114920cfc17780b5113e096403340b58bd2136c2fa82650596378414b81511142091c74987030ab629d445440678ea21d3c0bd89530dc61c2434586df0c12105444f8d650aba03bc11b823504ea197c2bd863308f2144c05a85970b2a14c403381170cb905c60bd89530dbe1ae434986090bd204cc02984e909e217c426d85f506c6093412c82cb1bc20a5c0a7815102e20aec0408dcd14920cfc18982d705de150430582468a831e3c270899086c705ec4a986df0d721a4c30485e90266014c27885f109b617d41b1808314920cfc18982ef0a8209941658de1052e053c0a88171048e0aec305c21f0e0628ac53a83f7134a269c38a45418c1205ec2fa85410f221e4c02c8d25148a265c074860b07ad150662e86e286c71b8c34585e909d213c42f8879f0f4213844d1829705960b3c132814f132a15041434225834e0d9c4598129034e04cc0b6805302f6254c36f86b90c1217a427484db0bea1e044e2898105de020c15d8225049a09641658de1133e0a5c0a889af048e0444381871514ea2752112c4e9138a05ec4a986e30c9e18240bd85e90bea1c7c02c8d25148a09944ea80e9059637041ec82970e05069e0b68501025220243e880530266140427487f10ff60d6c042817b0812136c70482ef0c1205ec2f484db0bea376423b82cb1bc21cec3ff829702a21ce43fa417d8e0629d20b6c50100a613a40b6880b0a02014c274816d02520894425817d10a1011e02381a682fb38ec106817d103e211c34d83630dce1a0a112c50100a613a40b6812915fe228c26d850100a613a4099816d0252208c57f89bd081218243ce89750102)) (q (ReplayFast.packedGroup 6 0x17a42c8496988b6116422a8d1692a714f42a18450925b0a8c70648f18426242246fc4810ace0c0a1eac56707a91a6634c8983041627da18cc17507fa0c62408c1211021219e105897490c705fc4a94831826614123e9c7d30fae01743e547d380b6016441546798ae636a210ec6790cfe08723e1c34100a104d60888293026905f60be8dc08f7b0e8c518477b854a0b3a38dc41f1cb11ac61c18e8c879f06141e7462188ca37422fdc39708ce28c22d4c2b901de19522b0c2730491142e274836d0a15151e30e82ca8a6f0a94431451980a2284a286c4370882154a11bc61b046d094e1298a748a0702e4433442b86621ef419b433b8ad2091a15fc461057e1c9a03ec07d0cd10b5e00f800f01bd06962718560815302a4406418b961e29cc559818b06162e8a0c5c1c5067600cc20f84211c3a2cbc0c58bbb1dc22d0c10181a48317019416b8099067600cc0c580770c721884215800a8677107c2108043008a0cea216c46512d211e2215c0b1015e2d4c43e8bdc86ff17ec2f58505065a142a0f2c0b1074214441bf41a580c6140c216842b034a0792281c19d0a06198421786c503c9140e521819c89d718742824433881205d438d441382a237821fbc56707a104862a3853f08a1047e090811e81f303e43da43cf854639521a9c6a3081d0d365b88b67074a2b1218ec5a5063a0fd21a5c8cf06d21f4a07cc8df01f20d644f44323830e0b2207cc8df064603e4219841506b20c7c496898705c214741c182f707961f0c1a589e50b5216941a98469065d0d2e21984eb06a623c2191c0f9082a10645088417082a106450c831f082e105420c8a1908660d6449683ad076223c211bc2670599058e2d2845106460fd207cc98b01f2059c0458237069610cc20b8413082a0d643e387c5102e287c2b38369143a13a440c85ff0a0611a4251845105ee058c195834e8697105c20a823701f2022c40b839508660d641b48a1d09d20d2c23485028697059c2098433082e1054045881706d2287427488190aea14342a54237846e03e40ad897f02ce104c2198819072a0d2c2a583e50a6d0d2e11b8359063e0d3c17b82dd01f2059c209843310320e542b385ff0b520d4c198423781f205841ca84330bea13b4275834d07b20b8428e835302c503e646f83591346237c07c823707960d2c1ac892c846f0d6411b435388da0bb4009845082c70c3441840f98866105c20c8359079e058c07c850f0a3e14744d0834b176a2f5c5a780b907021b0c358888b155903e62fa84eb072a10cc07c88f108da0bb4009870682c70e54219841306b20d4c1aa816305ee23c416f846d05da004c4cc431d85be11a418e43cf86b20f3c4d141639032147428c816307a90f3e4d2843306b20fdc28e85f50ef613ac27683cf08a12696219853788da23c21fbc5f513420f541a583f6879f17c41ac853702b20c7c1e783508a6f004c2fa839506b20f5c1a582ed0661047e08f802687ef05640b0853707ed268e18f835293430f4c1e881610bea0d524ccc32108a1265e1a783510bea26560b083d8931b16841fb498b883210544e74987869e0d442f889da925b0fbc1f885f113c11ed620d8415137d048e09187b48b4b16942d484509237022c1aa48df882e10544eb48b3882e106420a8a1890db106c20c8415063e281a25bc66b0e4d129620a84a5082e275a252c41b082a0c7c4df4433916624b418888df10da10cc1ca83a7123510ce4368457094a13e42dc88b10dae1b6437c8705096e10cc29c498596f2222c4c286b690630c245ba44a5861a129441849858cd6067c579497787462f8a478c30d17091296478832b094a0c4453544a591be12941ca886d125a0e9c188891a925b0c4453844a591be21b4252892d062228d2496c92d11160c4452e492d8d661b5c1888a71082e1054207812d12373a5c51c44a5882e10541dc83ab094a1b0c45b8aa917b62ec456b89199116242e09686b312071b5c20744a58836105c20a86b10daa12945588aa114fe103c18b8069025e01845468a9503ee39aa252c6d50d62105c20a888b17722214567431d894a1142034c41b082e01a424f831c91bf21b4459846b11be23c61888a768cb7222c32d86b691bf0c4446f8a3f14ba229435586f5149d237e188830911be10dc51f843b05ce13e4481890b063e23c2485c2fb14d60f2c5334903953a2f3c5d048f194d6299c1e5838a91bf0c443188a709117106c20b888a9163105c20a88b0916f105c20c851106f122ce18688318622294a318c417083214441cc88310c620de2418c417082a16e41cc840c8d3f105c20c839d0a2220c434f48b18b721032454c03b150520c64188378914b106c20b8499062922860e48a3a9117019418b4881825a2204318840e910b04b42074881882e1064058837a8da70c5c35586d290db0c4453d48678a2e0882431c6170595089e00c81a9044d217e2338a5a87932b5448583c890b7183418c48278a7a150c2bb47b3858215a42ff44c389861eca028c051104d215e2b3858c90a732240da484b9a620c2c6194847995a0c2c600482399e2208a422c7db00b220ba413c48505fd208e60c83051835207e02e805b0f9920762b783d68a4b148c11445218a4a14842ff456b8ad617fc29283d89033146c28c85fe9027168c145456596c62d840b545638aca158c22848118ace) (q (ReplayFast.packedGroup 6 0x114600a8450897b16e425e471383fa04ca16ec17505b9196616189ec870b00ec42f42db870a0b6a326c6111739192e2d083f48c4f00cc31045dd88c61ef22c1c45b114115f6308873c81f303e456944e381f22df223dc0f914c5113e07c8bcc889703e45a5444981f22d72221c0f9160110f607c8aa4885703e45e8442381f22eba209c0f917890dce07c8bd286e303e45cd435f81f22f22178c2b90e250b8612a8d9485bf05d432c42dd8c0a270a0c8c1910e2d0b6e2208626812f05bc04b42ab88fe355a05ac0b50ee10a9e0c981d8848b03e45b6424384d62b12106c1851c9d060650b878882db204c1554149848a090c2f38412821b0f6c1c840f58afa160c2ff40df8bea17a42c540d38802102c2038a20803b0c141858c46802b005400e873104221e3200ac015036e2fc42a04015802a034c3ce8e7f0ebd034e00e820f0f19021630683c480b704cc069402184d614da00ec7b10042005400e826b05b60b7437683730f3a1e341068730803b00840a4801d088606d40ee40218292008400e844303661502010c05b02921db43b080850e4a00841ac835f14021d8a010c0210e6e03bc3fd81770c9e1b8c3b580211b4a3254211876f0f3a37c450687690e9502163ac847b0e6e03bc16e83710ec60214271841b0572008400a876b1ce205ec1ad80f51b4a19343278c950ece1dbc31986e30f3a0f6c3ea810d08461d944c680de80bb138c07a405b80b60b6c16e86ed06e61d1c02e876c80b705b402d8736829300540a4826905b60b7441181c70ebd05b602e816c8293077c0a4876d0e8e008416d82dd00ba060461d414983be052400a8a59054e2fc40a6405b80b61c8a153c16114060b741708a7500420b7415387370e4a2acc16f42a780420b7410987350e461ccc02e82a685bf016461e42a785e230f2119cd35061630ea117c30f03030c1461e4149802a1e7430d81df17e2104c0a6402586ae0dd2010c74100420524126801508960094221822d030215a4117879d1cfe03ea117c18105ba0b8453a802102f21ea4308878d041e08ca0c0c021002a08bc73f818084670b743d887a90f4a1e341b884770f4506060c0879c845f1d7c12a879282db016439240218f1a00840a4801508960094116873105a205b2010c7310f1a05243c9801d088606d4012844b045e0164010844903ea08cc16d82dd040630b41828c2a846730bc1198c2682930524128879302920a9c3988a6b0f460b741708a750f4a05e43c687a90c2211da153c149041a1e320c0c2510f25052612680150f3a186c0a482ca829b15a412441498f3a0a5c3b941238c0a38b206fc0df07f2101c3a940df8eaa10043e34015802a0f9423d40158252048c00a82db05be133419a401585ba0b840a4812305be00544cb842a802b0b74170814914ea1ea43048123004a0b6c00a8359029a1e7430b818106ea10f422785dd0dc61c243ca852d0786192c2ea82a701bd192e16e82df05c217bc2f889948bbb2d1c4318722889f185c1268de0887b113c21e82dd05be05440a985dd06ad0606325814d86b20b74170814914ea1ea4161814d0301192e091844b004a0b6c00a82df05c21e7430b8187059e37c406f83c30c960cd20c0c2dd05c229d430482db173a1b8c38487950a5a0f0c0648181091e1d1a0c0c18105ba0b8453a8609164603bc3dd47958af615743dd43c582f62c8a0a4c1490f490cbe029834e8293052400a802501be0f141f1832e8ab7185c57d432f85b60b841df414982461d042ad814906b21ea43ca873106d60cbc3d8479586b20b7416f8d6f085505263d480f105b60b84304817b02922c8c2968d0a8ab70934521894e865f0b6c16f84cd065d048e3db812908f60b7417087410f1a048c12c83630f25048e3a081290f520f8c20a855b0c062c6c16e82df05c229d43c980ef148a1cc45878b4d0cbe3a4c2cb879502461e9a5a6c2dd09be138c3d883710f452c3e32686df134a0c445a3455b85ba0b842ad855d161d2d0e130812888ef138c23b4a6b85ba0b7c5354925852624923ddc48f0f751dee30b877a965f0bc439c4b2d840207f414b81f483cf019424f81e696370aec3c64b0f8f2629d43d24b0788ce2f9257fc58f02510e0620c841707012b5e2338a3293ef186c6f549ed93ee27b2562c61b05952ace3b382f10ec511ee16e82db12c1011e23d804694e716342f785d28857283401082db085526564ca8356931b0b7c170898c94030b7416f8a0094d70dbc6b74a6787be2cec1ec4a5b847e06ca527c2a51ca5290e0c282a71c2528e61f289608ed31da41fe876a944f166438e4a1189c21a0a2e0c2930b81283616f82e11749280e16e82df09d20d5a500c4e9069d27fe76e8703018a039a168c2670ad2091c0a882d093fb10dc2208db493ef0a5458d49ed9d3a2c6a4f4c36d00a127961b6850693c307dc15949db86de01424eacec7066923d647a820d1241273e14e8e1e938b2b4448449af82ea0ff432c471d881205d438e49ad8c2616342c8854507bd12be257828303e923be4778739123926a67208738934f23fc484820f11d5128625084a30bfd269607782591ce1268e47f87db1343083447548f18f3223c24ccc4690a3a154a478c9b911e220123ccc7990ff2085c47f4799842a1e624c5c4d5098e11424c3c6130b21260e525819e887310e4768497f8bea) (ReplayFast.packedGroup 6 0x9f4381404d809a012405440c7818e14a454d42d98b460a6c2ea41c98ad2364a027c599052610ca001c003009d0706001873c81eb000c07a41bf800614920dec003094106ee001856a8317000c363416b800614820b4c0031031059600187b882bf000c429415780061eca089c0030f8103ce00185228177000c05d40d58006385a068c0030b3d02de00185fe8153000c0b540418006013c17f403b9d5e067a01cce2b00663aba005c113135d000e001818a801311a40544007801a38c2001c003016e00241de838d000e0e540058aef16ae116c1ad400b80120e3400180b7077606fc02040098006057c20f83e30006057c00381688007000c00482d90bee001c2f5858d001602dc1ca8759168604a42bc862b162e0eac5198b928013000c36e800b020202dc1c681bf00120edc05b839514aa2b5c52040098006001c004400b800e002c5ab830f1499002e00380b70bd6107c2fb80d50071000e001838d02ae06ec05b800b0dba0ef41dd81bc8017001c2fb816500060e340d0824902ae06ec22d80b7072a28ec7528669015a19241c984110a3e03ca001c1570016072400185f7000e17ac2c6845b016e0e545198ed51725002e001815708b6001c05b839516ae2d9401d8cb30d5219ac310400382ae001c0e086dd00062d9454980d10c8e199c213400383821b7405b815708b60e540e485830cd21924001812d00162aea0e0c0b70bee001c2f5858d077205a6315812881ab0edc76140d1800e02dc1ca841f083a04b401880d101aa02c43b38b4482af055c52040d5816e0e5405780d482af055c36e815f083e0f8c0ab86dd02d21d640af8007016e0e5420e862b10ee21ec5858beb07f61bcc3874169816e0e341dd81c10081057e00380b70bd617dc769858c82af001c05b85eb0bee0324179830902ae2bdc2c6415781920bcc184887d02ae0594003802d016e0e540b4841f02be0f8c5a88565015e03541878649170e1c147728beb0a2627d2184c0b705b20c3c5c183b717b10bce00380c9083e17dc1bb82d9071a070417983e906120d744d6885886bb107c1f1887906162e7a184c0b7061e2dec1db875e85e7001c1c681a1083a077441b42d9800e02dc2f5841f0bee16341f183c0854f1aac3608470831b0a9c20483fb115503ce4b180ad04561042020cb0b016e0ef40de4039800e057c0b4816502ae1592004c16902ca055c0af80f2800f001c0d080090b7a19f4004c0070342010416c80b7031a0eac18580070342010401c80b7072a29f453484570a2228dc1848a65065a0c9c53c800914bd063600381a103190b660d0838c800f001c16c8b0a800f001c05b838d03760bcc1db8ee517b20d745e5832d064e2fa45578bb709321c9c6dd86bc86bb0c4453642d985b2001a179c007071a06ec20f81bd0b0e0f8a0dec45b016e0e545198b868153129c2e781f709b1002e05b80c9006e067433386ef00160eac557400b816e0e5420f83c11db22aaa003c75907c202dc17980a9037a001c57a8a850016032431483c310fa2bb2003c35d000e2a621aec0b7072a32cc354866b033e14ca1adc1bb146502a61bf875902ae057c0de835b001604b4064813d000e05a40ab842106ba0cb40548b0286bb17cc2f585d1162613ec2dc88d486b705a40ab842106b6028c1ba435b82d2055c21080a9154d001e05b8395001600cc096819f0cd20e7c31f800685e71d642108b17038e0bcc5c9837f1576002c0968001012602741ba8bd485e702dc1ca8cb30d5219ac0cf8aba81e71594536810115b502de3b480f305e611b405b839b090d0bce17980b781e63aec3b080b717060e940708ad8816f03cc75d846d016e3a5c56c40b781e63aec23a80b681e717ac2f9835b01e617421adc76106b61d94461435b883a034c1ad83f907fe234a1adc41d01a6233420288c681e71d8420e876901e60d743b5876d06b6034c20384cd14390d6e20e835b118d1db61fc83ff0802234c26688ce8ed71dac200841d084222f42038a0886bb1da4079841d08421db4200840706ba28223b6c76901e61d841ae876b883a108445f83f9117903ce3b7876b1d821db41d380f28edb2b945ea83a50ed91dbe1cc839717aa1db61968b928ed72f845e383a3065a2e0a3b4c761083a27244e383fd114d1d9e7308b5e8ecb272420e83fb138d03ce56d8ae507320e8c56c80f315951d8e74b83348ec31d9c3b087630552255a3b1c7650ec60ffc3b389e28ec71d8c3b3c7650ec2107420283f913ba0aa44aa4765883a271c3b289cd0ec20aa44a8476587f627223b1c41d13ad1d860ab815f027d1d7e5db83e917b10f1607883c48eb3115c22d8b168eab1814522472d898a134c2b142a7915a100c4eb41818cf20c0a08bc72d0f1208440c081170f59060615381808ea711a43bf404f809e224a3a5c06f096207c203ec099005e01f43a8421d843a28523a3c9751362264c0d289b48b2f05f402887208247165c1fd865f0dbe048a3a0c5f50bd21632060c03d01820ecc071473d88fa1e8200ac01512a51cde00a898a8e6b00544fe4733802a2042090c01502410c7600a831c82c700540b145a5802a1692398c0151b69047e00a811e8ac700542b14725802a209a261c015098515de00a85768e4700547444119802a046238bc015121d167e00a859e828700540a140f7802a03da013c015004d))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c1b383e5072a0db406c84f10bae07fc3ed8b9908be026476f8c390d62282c32c445f95d2026422f460b8c8a33343158cd888bf30ec5fa845f187d0d9e30588e506ce1f5a3e9c5470fa612b60fe84ad06691f4e30e88308c171f4c30548778806287a439c50710e627a44b048739d1e396c2838dc504ae1c84124896106da25aa2c1c5831a651dce0f0874f920e243444181a711f907360e181cd18391c4600b87b6849f093c38844b989720672280c7730e9e1402437c0d50f492136028884c877b0ef419a400b8c1a002a435c4e10e1517fe2ff8248909b1c8417d896b090209223c9cd6b06220c3462f41d383a61e4a12dcaa31901095660f830b1a35093e12a8851049e213212ac25b04aa264a424c403102d20e634788da83a7070c0e947d586de246a3c4c0c504590b3630d82cc8f0b111c3ea40cf8d32033c08d45a18b4237ca3abca59128d16962d283f28e3310dc71142578252095c09488fb04b220ba0c5c22d0e32062a346c7890eae082c3c242158d1a0854424820710dd031606180c4906b120c2cf87808863111c3db4215842a10c2419c83910650a1647e8835120d098676b828503f1097e12f89a684af098412b486792ae32bc420486585460502431c8db166a256242fc469037a170c26c4859826602da42ac94d1082096c46d48539c6a1c0a249c12909261e4212fc25f042a219a41ccb1d10711e7626b81fd04020a7c76345538c2e1e720b4c1690aa5212e19286b10459206615e85b502662062256c74b052e3b1a0b4c71902d112a625484ac907f1f6c484836b120d11c624d8470906f10fc5964835921a0b74441482d8b9e37ba413c183139d097e4dc820712f9097612e882f11fe097c094481d8e0a09b240cc59f1bdd1f1e30d8a0e8f831f0448487db042223aa3e0c7c10412085c4be47c1900a082c3f8467d8f6208b212bc2571099175630985d485830b0433e474f84b6093c435425184a22422363ccbb025633f234cc7c70f8208543a745018d8e1dca08dc6990a0101b608d806c902717bc2f2858a902321c419a47c78f8e22e23fec4b10669094610788ed04a220b23d4c20f11f11dbe3b787a913d6095442a47fb88b6000201dc06500751f5621d84d8852b1f1c14a898f040e24f23e3c74f040e22723e0c74f0416226a262c4c5049515c66fa80d48adb063c6d58eb6898715b42b884c31d1d1c2e0ba870a85b3185c16c47bd94b2045a06ac1a101a91eee24180b68f7335b46b883a719d11ede0fe87b103e91ece62081c51a191ec60fe827d04010b6e1f182db07c90efe14f8703077d1eb64d88e5712e9031606280a88edf1dbc41a4701967a1c046e547a984b6093c43247738ee621ca363c6c7107d0876101821c8ef335dc00b87788f4f1e9c629473f9d7a0762036c06d03e9196632c873e8f4f0c2c6ac47a1895e07f22ebc6150bad199e33380b68e6b186439a44e792ba1e844a642dd85260b720dcc1b909ce30520dcc1b9038a070c61447a5809a06c23d1c1d1038e307a3d0c29511211e762d080b682db05b4159479587c615cc16247939a1e072c621403b806600ea06ac1ef01a91e364b5871f1d0a0bea219c4330559047e08f83f081630e6c058477f925e221a2a5c4690a951dce493825513e1046608981188ee320e4490825112251dbe48f825112211db62038405111d0976094826104ba214202ec90511f623ac483805d12011dae292885702c9146628c867883a7074c60f476987860f923b3c81d0369191e0b486468b57061451741a592fa266c4e081a513a1169e6d7884285170a2c2d385aa8ecb20946c3410997fe04246554119810e04623b0c53508120fec46446878d0e3a823afcd3b188a0c1c69f463d8c2a18f23acc40911691d162d68b8e89a71854282443988d210e426c44c589a613142ff474182d2398a0b3c3f10b5d05560aa81670145072630d81c88e7b01340d6471b81aa057a0f6c1ed02a61c6a1c5cbad07151c6e6fb843f02bd19f62ff80b68b2b19f418785948e2b000c17e47058c26055a379c03d1b4d1b761f189608d8f094448b467d994a0c2c5fc44a38946169c22846678e3615bc228464d99ea2ffa323c16b078516ae2d584508203040464046458c8a0e941d38d3c8c8b34e41d48d508c570e8c66a462987520e9c6b6462183820bfa2ffc5710ada1142256c4ad016d040e0818b328bef15fc2c280b68be7307c1878d148bd7129c22845bd865a029a1e3c85d13a20f1c4ef459f8b8e173405b45818b02162405b4583861e30da2bcc9ef18c20c14635456b90960c141878c348a47089438a401d803a148c6aa45658e8a329a09dcacd027514ee3a08e908a67120c52d45298c2a20c2080c10119fd14962f785e50b19148e1878c4881a3158c06845218b9205a2288c36d05f512f61b389b6894303540da4487817e009a23ac7fd0f9a033c3e844719c0a3b32219c183023604f2210cc9d12b1107620e8668883f16941f7441d8062192431f8abe86670dd41994411887e07d21ffceb10331084e104821312e90fe60fe828104010fa62328a3a87c300cc593839f80662cf2085c49902150e4e7638e8d1dbd0e36256832486ff16941fa42a788ba16e425e8a470a7502c6058812d00620a9c32280d68073019401c435d98e20c2c6b9435b80562a2a19ec33d0d050c261b2864c85e7) (ReplayFast.packedGroup 6 0xffc446476d89ae1e7419a476b85fa0bec006878e8b7b16f4000401b9366006c4e5425384a637023b4c4e70039102e2058407080a225a1d0c3a1073230341858cee881725bc20588948eb30c2c6bf43d986c60f623aac4ab016d17ce4118595175615aa2c1c583175617ca3a4c00103f91d0e19283348e8317bc2f2885e8e6b26044f3820f137916ce22d845708aa34b2279c2bd159a1cf21bfce7706fd084e27985b2840f084c10347158eb222ea270c4e1012d1a663f387ef0f962dbc3f54697825221044ab8b6f12911a560de84ee8cdf105420c841b140d07360e687b284671db411989388c8f0cb4000462b9bfa0aba2f5c32d0b5d178e63e8099196d16be2688000836b03540da417782ee028218dc31b136d162e0d786971bea1eea13dc11104f515f66c481288427084c4d142078fb61fe410387f0813f027c3aa4571838e0744602455389a21e7a293cc090396330a27fc7430d29011e3378046897b0a6470741ed857a154a0adc15b03d9128e2228734890f065c2434485832a17aa091c4170245120e74d876a863b11a418e43ff92660ff449b437f92de259c2018894844b089421d838e86d30da446888d707f6232a06dc03307fd009e06e80db004d0da63ee840907fa289204fc09f013a3002023cd63008e34ba1b1c5e709790c6e0bf87f885e31aac18b42d38e36076214ac2691671023e38f808e850f33f46c883a11b150896759811d06fd079e3a48c8283770ebc1b1416b88b6116422b8d1882cf13fc3b041398f7e0da41b28802818f1ab438a400383b209ca000c0030002029a05ac2c70c3d006e10789788003000c049801b00020af42da818713ee09ac133861b03ee0a5c58c8acd0c6e1ab439e80890a82131c19480b50b2a208c2b580c7175502d602082fd11be188422085af07e20f2c1c1850d0b15000626b800103ee006c0018093016a1654411856b018e071c5d540c788b6208a05acacd163205541ac86bf070e1c7c1b780b503060a7409e811300820bf4220826d15e219e205ac6bf049a08542be8b331c8202d2000c01b04be06dc00180930d7e00742ca8823145a0ca4411845b0332000433481310c7e0e7c0b540b58d320bbc028854111de2c7414a8d130f51006e00180c7016a18dc0448187057a2c6456686ad058e0a5c2da816704e218dc04485b509aa131c194801b0dba29d44b0857318da1c0c2b8824a8037006c0288ac10271059e5668187057a076413288770e7e128424189611bea0ca404d40b5818e000c31b8b191bd6179c05a8167007f25841f283e307b208941d7803f0e45059e39f8492818f09cc0b381f7018e15ac41185950006024c0db8276818f031c139416b9ad20c146ba416784e6135c0298167018e09bc0018b1902aa02d40ec81ab0c3e06ec1f1416792c2031e063800282bb0074063c9db03b1026e1f18c6d0c5501ae42e87cd0422210a001c7c10006031c37640038f82000c135879e80071f04194806b000616540fb856b00c6208c51684d7036e076402981a103de1e7c16382650e82116c1438bab033a084404082050136026433086690d8a1aac31f8e9902ba127c0f38069063604442cd812910ba266c4f3860305e10576632830518b5000e26a84d706b201ac14684b300061c7c2a08273052e0a8c4394139858202ec293870302ba059a05dc6790f19000e26385e309ae01ac08b81d90e7e014475e8ebf090a08f411f834908a2187c0b580b706a2128c1f282af0c8e02ec09b813900050a1e411803305a6116c0ce8bab0cc219a404c86c50d4e063c63985dd18b5031e39f879e80d707e4035879f04d61f02035c7c109ae07640d081ef0f3e1cfc13286ed06520dd4029835702b6054c035815f059e3b5c22087190bca0a1c4b080c70aaa1da243dc18d101121e60e381d1184906060038af1030121de15e826502be0762439c883120e243451388fc8edb1db42fc47dd90ee28a23ebc17508511f4e0e881c718411dfe566815e80070374001473f84ca1cfa3aaccb5013231ea39dc265167115ee304857a8d7f07641348ebc837706ec39b43518cf636cc75e434f847e09ba047c351069e023c26d437f871e3acc220837e8d630c7c6fa4659836a09a40d840f783b209a40af40bf8c8a038c07b80bf0495012638f81ad0d2e01241ab44ef89de02da322c00f166113be06a84ee8c5725141f845718ae206c22fcc77f125500961948024897b17bc2fa85f90ccd0cf6094895712921cec42042d396d20c3c1858d668467102c444408d936e26f445189b1067a25d2001c003015201040468026845f08bc11941b98c56134425e81dd05a6186452c81170e6a3a3c28288730b1a139409081b9049e1c841ef44bd8c56134416986190c56283c2a38297054a07740dc81cf09790e161ef862107b106e652c81dd05a606e441787db0aea2bac02c8c3b1852305452583848c5707742ebca591b3d12f6278845e818b12f43fc40918032024406244c38b8a03d225bc0ef0ea9117e48688fd120e1d6c3ae886b11050b4e1b384d105a607741b3845f0d7e1c841f1887288bf296408b8a2f02a2095c261824886cf075441c42d385a60774268883885a7141c1ac81dd10e606e43e98a5907ca0e541b3828d15d62e6422f809918760b4c35484b71829117e3ee8b1d0fbd0d9e0ee8507037221cc1f1872114b2)) (q (ReplayFast.packedGroup 6 0x9c15e8acd16321ab405383590192093405d82ef10562364470887f11ba1ce40b780ef1c8e1aea05dc04701ba038458c810d030e009c13382bd159a1ab402e400b830e011c30d82cf004e099c279800b01ba029c1ac85b503fa0a5c0f085410e9d011e013800b01ba0af4566818716321ab4051800f14b2011c10081fd165a160c13882c701c20a5c21f844701e6060401e833e808f002c05d8027057a2b340c38b190d5a00f4007800d0226150429987a509b610fc02381ed0e85044e00580bb004e037415e8acd030e2c6435680a706b200f452c809311d2239c46c88e110fe181c08982ef0e721ae436f87d711c9044e4b485f281c70ebc07040bb804e003c0068b950a82236a023c0dd0016009c1388047057a2b340c38b190d5a09c401e8011001e003407080e305b600e41f181bb05fe02ec21f884a81c7024c3d18112808f08c40708395057a2b340c38b190d5a00f400685db076a1c646d987a5060615040234027857a2b340c3800d1cfe099401380e30e3221da071c2bd1bde185c2e284a103b1002e01e82bd14b200040058e7f004e20b421c400b8016296401e800101ba0af4566818716321ab405180e104e2038c3c0804b067d038e15e8acd030e2c643568013002229646f786170536171c0c5886f0989002e0078a59007a000473580dd057a2b340c38b190d5a032430d8267059e13cc14680e30a820af4566818716321ab40538a590652192c00540e38a820a3452c803d000203243c282b10aaa1d1400540dd9be2037407182bd1cfe153c01340e394b200f40ae80010569008e009802301c5057652c88628017239c471887f06c2002c472415b83fa08040f482ae828b08cc2fc413f94b21f6a09bc0b7047606fa08cc2f707ad044e0b5856481e708fc3aa40bb8e3e02ea00dc0a7014a009c73f8a590c8e006c08985d50b4603cc08489888227006c0528a590c8e009c73f80f30212139a079c0a500360cb40ae401b80360294013826901e6171c2e68113030604dc1694113804e02941b78a590c8e09a473f81a903b103ce0528a590c8e009c1348e7f0f0203cc15940a5814a042405380a50036009c07085d91cfe0804273836f14b22b340ec80510f4e0074060832707720fc429a40a5804e0514309813f0306006c09b80a504d22a2408980f7010e046421b838d0ec505160a280271cfe0ab400d813f026e060c05282691512044c0ec80f7010e056c08c8437087e110474b8555066a1d141924145804e006c09f8183026e2a2414e808703fa104407b413f804e39fc00d80e1031a029a079c18301e504260c18acd027d011e0a2810916521c9c56b8046804f009c00d80a706de0cb40ec80511472029c1b78a590c8e07640288193065a04640b68227067f06ec4b04227844e09ba08ccb19159a060c08c8a8882db076456682d7000e0cfc6cb8e6b02d90cfe0ec8acd14b2061c39d883510ed044e22280f2804f009c08981e7814e0d6413281d903421a5a089c027030e028c0438acd106e21da01cc3b90669009e52c8421004e006c52c820101c21914767877515120a7430f8112804f296421081d903262c64566801b004e006c05381d905ae09bc11f836f072a014452c8093040207f425584af016e187c2d8829f0f3a0cd40fa80c10772125c12d8455097e1be4377845503ce11e401c42b585460802089c1d903fa160c6bb82b4804f044c5448087004d0ad605b823f09410aae1558c910d8d0aae6718ca3025a356a00dc01b014d07ae2358000834b11f419f4067861632a200dc0671af606940f5801b14b21084113ca59030e37bc3c080f280cf019c13281a502bd019e0f58227034a07640d0836f02762b3402880671cfe1da470a89890039089e196801a83d7006c52c81a503b22b346d1836f03d6099411f82390566167c255816c83d7006c0ec836f14b206945668da30352061c07982ab106906a60c98a59056609bc2e685c70e5a1a520d2c01b14b2191a079c77f03b101364d48b32807332e469380391b05006e00d81871cfa01342f8406786b21a5a026c01b04ca061c0ec8acd014608040268583058e128200dc01b0402057a00dc01b02be07646cb80670f620abc11386c90c260a54079401b8036057e52c84208037006c0af818d84d20a3458c8359049a296435f810d06de1d1c0d28b1d0ef9057e0af826f0036076458c835914b20dbc028879514260f040948377091e0f1a0afc1d904de06ac0d481fd08de0dbc028896105b6204200dc1fd0036076452c87348037006c35f826900ce07ac0fe828d16322b341ac824d14b20dbc193815f055e0a0c71a85810722063415a415f8c9621a43ec848d095e16741ef801f16b1006e0ec826f035606a4137835914b20dbc1f2851905fe2a1c094801b03ce0e841d38783078d019e0fe8b19159a076452c818315120aa441380870b06019c2f4843f02be03dc11f80b5016d07ae0ec81eb04d207f452c87351d7a07f43b682830b0225823b6c76d055d1e3e52c801a83d707f40ec8a5903d61cd61b784aa83d707640fe89d504de11bc0c98a59053e07ac141861f058114d66ae8d5f09f616e429a418d831a1cd22f8ca590252123c4ac42b58e8e069415a877c871b376c1c685d08bd3209c72245d38bd217c42e9478d88c238e439341c183820c022c1c0870f4115962c1856487ff) (q (ReplayFast.packedGroup 6 0x4be4ce83cb088214443c2406188920d6c0e1807d082e1054030812f16f20ea4277412f80fa070c1ad844900c2115c273852708ae0184273852080d3105c20a888480c3106c20b8415152e2a841d48db915621a8435280ab0d561b5c0348317062a103c5468061092e04bc0f98a9504ea09f45618a8e89df36e45dc84ef0d49149e1d38b888a43105c20a888b12162e22277c12d1205139e1d484d488930d6c03e832d0891132e20b841514ba2464538444988d610f4211844f082e105444586b30c5a1b5c22480f9074e2212224ce9707660e5445b841286b701f4194843d06b60cac271435b889e1774354866b033e110a0e7c417082a17741d186e88387070c196843d0656108c23d806511161c341ad41c38386132c27185af0892073c56b844289ab222c3578a308387139c2d7807d03862d541948b791116135435b41c389ce16bc265807d08c600d419482e50d421aac4458b5b006a118c19482e50d421aa4355866b1116070c57e44e789962a5c2d78a91039e2b5c54144cb80fa132c267c4cf152d13563358af3038711940e18a3c899f138c194898489970e8c2278ab106522ee444586b70cd6189c58644c58cd61b6a261ca6108850dce1d183a915b901f603e8bef06e629ec19684c280fb2c5453d807d09870c3c5c8407d957229ec1b9832700fa2f0225fc7ff04ad12e60008200878f006c0ea43c189660af2147c28f12761a74491419d88c238e40ce4391981e0f04601433f998e33546698c8b078e333a143c391050e0cfc1cc8cfa896f0e1c47a813e82ab14b42ec40b382aa02ca052c1550149050e0aa81428037055400d413782aa04da0e0c155038112a60aa87a4894f05542c540c782aa031a250c15509dd03de0aa80f6893f0554261436182aa0d8224ac1550f1112460aa8740891b0554254448782aa1882233c1550e35102e0aa85f6880305542c043e782aa1cf2068c15501a103d60aa80f4837b05540de416582aa05921bfc1550d5902de0aa80b681530554054434b881205d43418de50269044e1d2811283170edc6d8409182aa062c00f809082c305847054331901609da186c16f13a50af636f86930579094e1ed825285e3099429b42c7899e134a0b4c15502d10af66e7827884073b1c0ff418f8e2e3a420b3ccc302ce336c04e8ce70a4e33940c78ce1191a042c1938cde831f0c446044167861e3022089c3a3067d027604e8c0906220cb4670409d813a13441868ce1013a133466d8ce5065232340a08cdf08b20dfc2058a3107ce38d435086ab1c7e3adc664409d99ca063c0898ce1101a080c18f8c8d0282027415e84d702ce0d2c163881a857b31643f642038662044e0c78cdb19ca0ca41ba8c8d0282337c19c806502262244101831707fa10043f5896d042e2b5c66142038d6e19ac3f181b7160e330a089ccdf19b60ce467280011996330c03284670386044c5838ad70cc21004178418f99b6024c0048cc9057a0ca41b78c8d19be00d476686390d8a063c1018cc500a20c1466e42bd861a33820f7ce970876267203dc06500f505560aa8e3303dd055615e815511e2250c2fe85ed0c6912162d781fc890316bc100447d8a3a267223cc3cb1db510e602984ea88232b346d143eb87621ca21e3c49f1bf236ac35e43c1825a32121d0c4fb01321c021c8c287074e0e6c6c6438d8f7218a41d28d90810b021456f4385811e20321b1c5850c3d042e230810a823315bc08c41eb899607aa004ca5900110d8659d838481ef03dc0ef4295852a077a05fc73f03bd008e01180be85331afc0ef41238c0a048a138c5450fb107c652c81f1040107e64268a1283e300240fc41bf832620f40d341a9807a0ecc71240b3803609b2036c15504e10026253829903e2005c00487810e9602cc235833106de0bfc03681a9030e06fa14cc29903ee16f41c642d989aa17fa14cc5bd03bd002626b80091c7e0b640af419586c6158c1f1406d894e01b436581f71c7e0a642104009814e0cb42348009016617241b085c315ce129c0ca81330a4202dc333848509021b721bbc1dd04b900261bb81df00120e36191825e86ef17ac0534361832a11a430984a70b86158c573885885af0b5c243430d861a336a164c8f100020b2219fcc1106c20cfc608410b80ca1c9c08584990226100c3c6419988b61adc355866b0dea06642488dca867f324c1bb8d01065a0cfa1bbc4fb08aa0264015870119e60c9c19f4361861e33aa19fc31119f1019e0338bfc86070bdc1fb4079877601e216dc76107d50b4e0ef81ac858f102442442bf9d7a1d9a158cecb03e90ab658c824a8557081c52c89a684ef277c52c8802814b029413942718036077a119c7150cb908c63678882844f0edc03c41ed8e4e0afc331842f092907a61268a59037725244ae89570fca12dc42040418bae1f8c05387810fc60554566836f065a06ec02041bf93c21da20ddc757030e1e92020c155159a024c3ab8187035201042ca856b0a8209dc41141a9894e37a20c9c59905261c720a1c0b701ea201c0a1417d8e421c7c0be418d8ba6134a0c0c461097105b635182e482d714942e8415d909a29d2089c0331d7228f2086c5871ccd03ce0ef883881bb0504155889081771bdc7468e5c810b18945974047875e3a7a013c3650109002e0c38027008e099c279854100160374023818704ce) (ReplayFast.packedGroup 6 0x1603e8035008a0b8c0028419082a02e41ba831f066a11a404e889112ca124406883ef00d214741c185cf0a9613642b3861b0379027601a8375008a0b8c18f833509ae16bc00280f9072a1a3c04e40f994a2266428d83ee813b0184022803315ae058c55e406980c20114171803316d602741a6806916e103460308033025604c456e40b9882a1fca03ec061006a10543da836f06da01f408e813d030a1fca03ec061006a1ed41b6836f082e105450e8817043227ec432896680c301f407c80b9008a0b8c002851d01a20e3c3da803506de045c070851d023a0cd4234812f063a36746cd82f700c103e605c807d01a201141718005174a0fbc19a851b14a1034603e80b9006a01141718005083210541da83bb07de0fc42f785e5029e0564732866f06de0db41de88151436124410c85af13f101f605c8035000a106c20b8415141201f41b683bd143a001420b84151446106450c83bb083628243e2848f143e14fc181873712cd01f620b8415083228640028a23017200cc0688db3176a2f5c33a807c81a3105c20a841b141200d4002807906de0db440b8a1d0432259c4fd892d01c101f65a7888b1b5a01f205cc7b5017200d40028417082a0d04068831f144629d44f940d1800a034418f8a2281a300d41a080b90192034418f8035000a105c20a836f06da01e440b8a1d042e077c49840d1800a14b420b81470bc210541e883f707a617bc0ac83f3143e0a4443a40b990da22ca056c03506da1ed201ac0b901f20114002841708321054068842b023200d412285cf025e110c2098a610d421b041bc837b14ae143c056844b14a219d476e83bb1b663a3450c40358232113c0228033082e10540988034825f0ed428e87528233113c022839708260d7c05c80f9000a14744ce8371060e11ea068c04505c638f201ac035081d02e60228033082e105422c844f074a04b41a98a30808b00cc00280b912b611b402280f901a20bb423d844300220c2c1af81cb06e211e4209844f073604b420b841500d2103c21186db065619ac393842a81a3001420b8415072a0ec4227888108250116193832d000a256c0688acf15c2011455e40d181a2132c097811902c72c340348afc825f2fb40348bbe8233105c20a80450e1e2ee4334812d0db2103a068c00508da0e54176801101a22ee4586804517d903461ca800507360344097851d1c22058c1e58119061629dc0228a5c82c72ed40228be6825f2ec40228bde82332e9c0228b9681a3001451f8b09160a0c2c28e8e1107962be205cc0b916f2133c5c68b8509c600cc27d8a53061602640e88b7506821f0c0978b21043a0e4c59b40b9899e38ba030c1630aee10fc08c835707b20eb41f283ed01e900ce002803314fe01844ad8a9680fb145c05c838080c30c3c51a4033946a00b421e830f152e0c9c1968aa115062adc0cc88a4800b00cc5418a35006601f40308005156e0c9c55088a50d6e19ac387407d80662a5c03e803315620e8c454807d08c600cc0028ab7156205b44584061806610f201ac6d70d4a130a019c00500fa00cc215844f088600d407c83a7025a1074213403586be16e40e784e3006a104c1d9806103de0dc2030c30b08f5011620d81f2806b18c4227403380c200cc03e80d1006a117417286a50dae22c4354866b1c562c32019c06101a201f4019819d064e011406481c2808b00cc0ce8327177206a456783b3008a2ed20e1cafd17722b3c45884c5084d06a6019806101a201f40d48bb1116e1b0c36a88b1177106a6193819d80c2034403e8af3171222c436d866b0c4d00ce030807d01a2117420d849905ea1adc35586410cd61bd40198af3073e1c9c10b84ba8067106c17a86b30dae22c431688b717b62c3420d82f50d6e19ac3208033084e3ad456e812503510186068807d083606740e1897700c22e220f9c2f5177a1ada0e1c1c3033a01f40688005171200d434f8bdb17120cd409781c5860a2e820e1c19d01a2106c030cb0d1c56198435582f500c106761ca807d01a2117420d85b907460e641d3819d008a2e0419386b5176106761d185b908ba106c5c283270d6a2ed2022c0d100fa16e422e841b008a06740e1832703e5070e20d83271d2e10ec4ce86b5172d06760028b75025e0cd2022c5b908ba070c57985b90066294c3a8837d0836106402281c505aa10bc0ce41c3864e070a0f9c6b5159d070e20d86b506162972034c0650836105c369806881a300140688b8d064e2efc32d8b1081a300145f3807d08c600141828ba701a22f7c1e5812f177e230426a412f87960d0433740d1800a01f41ce88b70c5a1a942ee8bec80c30c9c5dc40058892001403e81c303e6115c54b806115922e2444586b30c5a03445c08399116d034627180d116ea0c2c52940d1875e26741e5812f0882111c21d844d05f60d1c06883dc800b115c0f9835b00fa118c00284d5072a0e741d1837317b60c545d0899d079611042268301044a039218ac30714e1001622b81f300c2070c03e8a7f000a0e8c5584005956210f420d8417083210541d486a10d4a188c35586c10dae0c5c18a88b7081a00142178aa90b620b540978a9c88af07cc224807d170a118c4bb84d515590ea65308a8283e70184224835b038601f45508b79159e2ee40f98b97060e29720f9c1cf0746177435086c1116e2ec42d88423176a)))) (q (q (ReplayFast.packedGroup 6 0x16c0ef805b026600f4005826b04ca058c0ec8e4d03420d6434c8ebd0b2a026443341638016318a0abc0490ffd053e191804980922b440a740499cfe01240208906829f012452c89de829b0a8c0f84049829a16d452c804903e20a5c1518129091e053a024c14d13ee0a5c3e382671cfe16d452c804910ba2184410884f06ca06fa024c17b029e0124371864f02ae058c0b582bd09660b720b5c90d140a267a0b1c89f140a220a0abc8fd140a26420a7c8af1356279c16e83c10e1505360a68e7f0082236a0a6c1e700b5051e16d848f06d1050e23081ec828315041c28d0880c3310c0a181411a9611540308d4101f6327a0a0c143096605046eb4061861e01820a1c3111a8905061968d4a827b0544051413788660502098c20100b504be40f8844816b162405a40198032384208ec81d04e500b6018802d17ed04663438502821b0f9c08e84a681f700ac1d040d581aa33341878c0681ab33040e38c8b19aa035466880fb19ae042c1938cce81ab0d6406a40fb865a0356603831119a1016e46d8b350bae2562024c36515a901060db80410a82016c02480d51b4204cc3ea87e28093012406ac2670d1d012602081b70a82012407d810d054a186c06a82970d6104360208541036e368407d84ed0c360b3c0a9835500920ca410040fb836e06bc2a0405b8082186c28540418082186c0db805b094615044188505035e06c4272871105a1016e07d854100b6099c0db818709e503ee1ba80fa80b7186c57d81090231010602d80410219046640681cc821b029c07dc80d1a11016e268805b008306dc34785eb00821ef434640418bd606dc020872d01f5042657d837481f7206454f4017849a077c12685ab14b2045c0848619021a3a3c06c84a30a76141412784e501f6147c38b846d0372044c00b894b10a90436268824d1071042612685ab04b903e627f877081eb08c441740e7840207f414e89d481870abc3d882b2806f00dc1f486690c921984360842d03ca100c6db40bb8e9621c425887b70a5502465ff8c71183e32040858c7e80c30c9c69b401f803e37bc0f8815e803f173c04885cb0b8a01840ab871304fa2ad400f8d7680c302442a180450b8a173c13880610a3e172c33a8ac71d5208ac37b83d5053e004400c81c105da257c67640918a3e024411580191d520a6c14f85cb0b8a09bc0da8366812302ec04e823b04820d9c04880bb013a090411d8061054a0ddc229409181760274120823b0aae03d4030851f04fe172c2e785c50a5a030c04883eb01ce0d9c154829f054a08b400c81c114b205cc0ed81d3150e09741ff848f051d030e05d851f0aa20274120823b06ce018414f8ef1077d02ee2e5851f0b8a014c05d85f5045a006406181130ac20a9409940f58ae602740308db30e0602ee14f813280c3042452c80610b96173c2e2828d0a3e065c05d846d076e029c58c810d0aa2050c1ac814d15f61c94255868f03be07f442a85de8177042452c80610b96173c2e2833706de0cd405d85690b0e26b424684a10e4102ee2e580610a3e065c1f183e50ae619dc2a4809d091a1c1a030c0f90b9e1d341f28ea905362c7c28f822b053e173c13e8119003e0a8413a80bb0dee19d42e2827101ea257c030833e82333aa414d85cb0a3e08ac00c86f7158e173c2e281971c0209c42a180f50aee0d8207cc1190a8a147c754829f0536172c2e785c501f208ac00c826f036a07543ab41198a3e08ac00c86f7158e172c2e2810906de0d82084c5cf01f303e42a4854307c903e60488337066a172c2e2851f032e046408480f9025e055a07cc1970a3e17142e58091066a0464084833701f204be38b837481f303e408cc091066a147c2e585c5032e16c433a8ea9045602ec14d801f0dfe027407a81190642065208cc335003e006419b8487064a125c21f826f1c020dd40dc8bf309e206cc592875f036e0602048c51f023208b4008818b0a3e0464114812f013a09042e585c5026e04c404881db099220fa048c0910a3e0464114812f013a09042e585c5026e055c02281db06ce1324152818904ba12546a283450279024628f8119045204bc04e85cb0b8a04dc0988045048202440c482a506cd04be098851f023208b400f89ff025d04f66878d491a96327c0858d408263147c23685cb032e1cc208cc1190a3e11b40cb871709a504be23681970aee23141994119853e0a6c3f4411381aa06c2084c57706420b02030c51f032e1bfc462846d0aed011603080451cd237c426687e881f30f8c2b9809c800b001410940d3800a16a2068c0051d2502e60028632816f001432a40ad800a197a04ec5cb0b8a02da022c09d09a60112054c1df03b2102c1a7409d9cd204ca03ec61302d50116734804480d303640ab40618212296415480459be2108201ac349015100ce3dc838d022633f2002c4a5082a105c002807d118e00d420d8a09008a00cc1b7881712ce0db450e806105c6034419a834d09ae07dc0698b41177208442b64033882e1054002807d118e106c5048061006a0114019836f06da205c50e821715ae01a404e812d157901a60228005082e105401a841b14120dbc40b836d143a085c56b806100d22af204ec035082e105420d800514120d040e2804480d3105c20a807d000a231c019812d008a00cc22c84d5177100160568005006a106c20a836f137d) (q (ReplayFast.packedGroup 6 0x46a06ac32d026d01d619681411a220cb46508c450056024c4ad80d51a9e04b41938d4300ca01d431f8669033d0506113895b065a33fc6948cbd1b1e320409681cb028104ee19681b70276256c0ef8227197a363c0a0812d19fd0506113832d197a024c3fd8d2882770cb41b7801b188a0c2c09d83c6827b01946a78d5301aa04b403a863f0cd20fa4688413b80a234fa09bc1d11889047e043863702b5047609b82b2822700e41f2406380c6194450a40fb88aa03ea058c5a30b8a080c19a409f899a063204dc25f14b2081a047c33d04ad019e15182cc805f157412c857a8017027415740018002134400084cd001600bc13281e9000100be000802594b22dca00cc3ab07960062000c0250f3e002c1358129005e0f941f18067004a045c63181eb0002135c26386f307560cac174819510ca39bc04f81470136047c17c841e805f002c135802e80cf00942f58c62804b029c2f5804902bd002e0128113023a016c2f580010016023c0f586f306561c7c26b8d090f3e04f44328141028a019c1d580b0811f009402d85eb0e3e31a2012c0250bd6016a012c00b023a2a04089808f00b607ac00084d706561bcc09d8865044e04f40a283ab0282178c5a480b1191e009465840b1813231bc63b80b1181505063e787df08121f8209ec09f1a46360401d8cb48277044c2a9408f822604740058a811212023c3cc411d89a2016a005c05b06b2044c2d784d106562034005883e822729642de805a81ef184c53940bf810e252a047c08f01ee09ac05f85af00b502fe05f808f01ee09ac024832b065a0504047804901ee09ac19687c90fb503de01780bf899a023c02484d1049a016c13281ba805f124c047802f0bd602fc634805103b102fe04785af065617ac05f832e805f00bc047c04b09ae03ca025c1df009620e426884890f81012e025883909a203dc053880d088a10fc21b808f02521c646c440f7907224b4259835906ea053c14682970d1e21ca025c1df01ee20e4268811306ea18dc025896082271e4c07bc1df06560cb423580a7022e20e426884c7125a1cdc406808f0afa14744ad841f18f21d92047c61b011d03d607b80f101e903de078814501ee33dc1888c0c81ef099c47d8145049a0d644178d61120d03c648483cf00b5039e26e860d1491033e30d8856819300d457f408b94b2097a013c4b3004e16d4191829705460a12013ca59004e23dc491883b06b20bbc49a861116661b7c35c873906de24a2013c02706b20bbc490860d01ce2ccc36f86b906de23ba013c2ef01ce05e41ac871f14b2083c013884d0e42022c479838701e20f242ab813d0491009e10782ef01ce0d6452c825111da03bc1c38309004e018458e86e301921b342af848f11e604a41ed80cf051a04ea073ca590429006617d82fd08820062071c5ef015102ee12c830c811f158c2c840798b4e25e2034c053058d00de0e881c7184500d65718060805f01246314025873200da009c253142500460178dd4800b13dc00240078e3e1502001c00700060b5a007c6051d01002e0478540800705240018a5900160094009816b01ee00f4007800d040207f4034823d047e08e405d80e7095e00440d5805309a601e40c482af02a625841fc80350a3102ee251865880d303dc01e80e700d2076407b82010016004c0b580c30cf209cc07b820103fa003c257800302d600f400685690c32128c0e0807912c101a607b81fd0402000c0b5800f0c2a0a7c05d8d7700d102ee0ec800b002309cc0094003802603dc01e874909720004005816b0022003c00684af02a2000c05d811309b61c7c08e80b512c102ee009816b001e03dc005803d0002053400884b902a2000c11f8749095e00940d5807912c21f0c19a4079802600f4007807901c611bc05d833482a719ec36e40038f3e0ab42b4800282a310c433e400b802605ac132800b0f8203dc0078149040207f414b861d1aee14120a4c16d0025009601e801301ee16bc01e8336802700940ef871f002600f437640258026029c0ef803d02e5004e347818101ee14dc49681df02d60d640128149002607f43d88772802705ac0c08025029200f40dc868f01ee14dc49681df0026003c2598285052e098419182c90512054416c402583be1c7c0c184b30d1e060407b8537125a077c01e800d050a0a5c26d83230a8e0b240a980248307060407b81df0d1e0d640fe81e104020a5c29b892d0e9d060634781df055505b601e85af01ed05ae07b816b0302060c0b6803d04de16bc21c418382d607640c0816d01ee00f4007800d09721d241378297056106060b680f7007a12140b5816d01ee00f4007800d052a0a644b08401095e12020b6c1df02d703dc01e800d02d605b4496868f0a6e060410081fd052e07840c1818b0ffe20fc3a7418b8a6e24b412b874f06b2380c6ef87da830706b40dc418182da00f4006818105a606e20c0c16b01ee05b4496868f0a6e12cc3e081f1052e0a120b9c1b90f8105b601e80f70b5e05ac07b803d095a08020b5c26d007a097c0dc8da1049e00f4117416386de3b7a0a6c16b01ee05340b1416b81ee00f40b5800101cd05ae07b892d0f3d058e12f80f7007a039c00081de81ef03dc02d803d03be07640b1801b00f20ed41a8896082c7058c5b940f782c62dcc079805b159a006c0708183008a143407b854e82c7) (ReplayFast.packedGroup 6 0xce0018804805b000c3e8402b80062002011c003022d00760068e908013002400e8c4700460cb462a402389f6115400e8c4717ee00241938c53189612646e586f50df61aac31f86bd189e03040b38915005a3ad200ecc1700660b8c01586690d4e2b5c00e8c5118a62fdc2ee85fb074a315c0b3847d189d002660b8023189a00d40048200804700646268035001229bc62a40098012008a01acc4d006a31540538022806b30c424d8c4d09f2071c0cd4033838e305a015c45b0e1e28f45fb402989e200a407880e101e900a6006821f001a14a2013c00d1d1d008e0068138803f003421c401b93d200660068506802700344f240119012200c1fd8800801b000426880f28017000c3cf400781d603b43174003814e000c2fa85ef001a0044054806c8007001c0058335003e001c4a08003017e2a22001c0030026001c005846e8027007c00c8941001a001c52c81f103fa047c15784af02c600440ef81d906c600a46a640038006006c03781630026004422080190a9a007c0fa85ad03be076423f840a8037008c4a04003803e001c4a08829159a00640068451000614742d281630c5607fa001c01f000e25044148451159a0064006800b00360e240b181ff055e0a2c3bb80030785006e00f8b190032250400680070016296407081f103fa030c08f84af004e02cc052801b049600ac019811a805702d4200802986861282013cb19001a002c12380270c1601b41274027801a1e3a011c00703f9007e003894100161ff40fe40198032004c00f8587001625840038a590046069419a402392820064009801f0016001c058840a803f004c006801904e62504003805301c60274100401983be0042009c06d0023022c006c14f00920044006800710522bec2f3818701462c640ab800b007d00360c38b19159a0dfc006815714b20062008c0491632061c566837f00b607740288007001615e40c38b19159a0dfc024805b03ba01440eb8afb0bce028c0ab800b06b2024c117859512c2023c1f18523048e165c0ae872305e609d401484710ad50036024868e800f00340458007001a004c00087ff029e156c25f8297009605f41f14007801a004c000800b045e001c0084013800203ca008c0010016009c117400d8002077a005c00b001a00f40238b1900160cb4193800d00720f7c59d86f3086e0dbc533816105fe2a24072400d801a002c008868f0fa6089c02188790aea15c41d384fb054d0036006801114b213ec484400d8016077c113806c8017004c0248011064e0cb41b78023001a00a401e8035003e00ac13680370b0a0124049800b023a16c42e284870099002e2bf8a59082207640fe84ab08160a0c005402b8076004a00fc03500460bac015801306de296400f854f0b0a05a200fc035004600a40158011064e0dbc04985b1003e14643b5804d88aa0d7405e86fb0dfa18fc3358b3d17fe1c3c64b4035802600d4021c01b009209ca011c02b002601241968db1014a010c01582ed002636c4193836f102610ec21b8049016615a4026838b050e3b3c32c8022809b36cc28c885301f9010e01580131b62006c0248a59023500ae01580358aea004401a8bff192e292c3874035864e004401a8d1f01f6307a01ac983002100ae009804904e60cb40158d9900260124126835914b22b445bb402b8026006c4ad832d007606dc01a8db300920044193836f01ba024408e85cb0b8a0594185802a80770124137403783e2037201ac0490762006c139401380c2077c00984bf049d00ae6558d731af2042c68d401383be20e4009858f12b615a41b781f9135a1ffc1968b1908220804061833a80270dbc1968a590026061c0848acd1632028c2f380870492077c07988370951004e0ef825c80230cb41b78011049a004c01580351c02213412d40358056004c008824d06de29640c381091632028c2f38089006a0f5c426824d057e077412b4035959a2c640c3802b065a031c12d402b80260354008824d06de29641f183e50756057458c8e010212179c162801980a207744e2401380260cb4008824d0b1e256c080897f1bfe1ffc1938acd07ea368c6c78825130e1c14054824e802700441268327065a0dbc015801908da0b9c29283df019e2b340ef83f50026024c3b780f90a02101465f8d85007634aa015c011049a0c9c196836f00fa0edc1ef824d159a1ffc0ef864b049e004e426801280331bcc008824d0ffe37245668da301aa0044126832d06de220c00c884d049d00665e183910eb204b45d44011865a00dc00c80110282077a008c0110aea0c9c1968093003600d46228d431942044c0644019802229643c84011864e0cb41b7835914b2024c09d801900920354484813700223264690802b00ca0c2c27e80771a3a18e431d80510cda164c33f8d07008616ec02f820f0099004609b813b14b203544848019009201d4196836f06b2024c2d9830b00b613f400881f10cca0a343408145009a05e409e41458276006402480d500b607c41468359106504f652c890909fa0dbc1ac8093009a183c34d86e714b2242418484b6809b2474490804d043504de06a8075064e0cb40498c871806308c63a846507c103561968036819300ac09e4019865a3114650802b1a9e0c9c6a180751aa604ec1b78a590126035409480c9061604f469f83b90032120c6a3861b0732))) (q (ReplayFast.packedGroup 6 0x15740914005803a006c0028017000e004400980011302012c15281291086085c5a388eb0dc60bc4384897102aa00ba002c029002e004c003860d0022001409487c704860a3414b801b0f0e1e2c421889912e61024088801901960b7a002c017002605fc0038011000a24b40208b470dbe1b84349865704221e1c3c588990812007c4b982930029007e00b800102e1001613280410026093400b80070c1a001400f810f10c9001600380130812084400480070022004c0028970803f001c1088898803b379c0034005800a2dba00ccded0dc2195c0bf8021019a2492002c55d057237b437086f10dc61c24345864f0dbe183412c8235134a35840178513015e015424585bb0ce619c432486ef0d0a035c29c8223000a170200aca2b124a02bc09a80310041002600a893f002a001c004800f043200d2004c00900ea226400ac00b002e001c0048097000e00540948013041608440c28039007624b43bd817b049a09940238425007d0056003800900261834008801b006e00b415180670076090c11b824d007e024459f4009801204a400580150096005a00ac015000e084400e8013080e05d4003801110b61b8432b8125072a0064023401d801204a400a800b000e007401b82970486082c01c401d802a006e1088006803301240378924802b0024094893f002a012c00540159302001c008801302ea101c42d8035001204a41ca86e10cae24fc10c800f002a0494121829700f224944b94009891e001e008804d001e010c0098007003e002400e801b052e0a8c0138a110079002602180010401001e026800f002600940bf80430a6e012c022824d0252008c01e8609168e1b8c37286eb0c9e190c00480071c86041c0a5812b02ed001e012809500ae001c13280330176049c0694009808a00f4021804d001e012c09480250026002404c84730b420062004c04d001e010c1528008809b0b0c005404b854a0202003c0071211010e00389588083001c035403d800e22ba019c0071335009e00389aa804b001c0194023800e217200fc00713cd007600387aa8037001c3d74019800e276200bc0070981002e003800a8027001c0494011810e001e0038028801b011c01e802d034e0122003c00d0022001c2ba81b709e2006c2bc85950286208a003c01f09e20cc400f800700320d640ef824d163a0a3400f8509011500460ef801b00220934013805b001a08040fe828d0026007c029806900ba180400b864d058a0f941f183cd01d205641dc880f108e0fcc0478233104a016432940178022003410081fd0026007c00b8e7904dd005e0088013004e006400684f1058a095412d845b033e19946df8dcb064e0d72009c1d900b618646e3801d04d21de4009829d0095004e3bc828108cd004609980610049003e00580078026214402180590016003c00388a3002e2142007c63d00220102003c04300ee26dc011808908521b943218083014201c4039812510a2010c4db802300ee02243cb879b001e15d430c804f002a06dc00e897509ca11dc4da806d0b6e3a2c08180ef000e1a441314017808601dc4db8023011210a437286430106028419c86df0d721e5c3cd8125008a26f40268017137636943d6803101da03ac03d404d80ee26dc01180890852010c3728643010602840928339000226e4026821701ce019406d8b2a804718243028129002226f2007c07710a226f4021800f00b204a473689930dbe1ae400c800112ea0db44d8808d004e021439c8313136a0bbc07f8dbc8027004c4d84021881237b437086f10cae1b7c34986eb06d6181415b85c11456044409a8599034e01c42df85130322008c05c807f00c5004600a807d0022008400540118002004424e82c680fb000403e84210266007203ec01104d601f2040c011013e020400a826b00150206008800101ed00460088081013637fc6f980f281370044135801481030044040849f0b0e2b12040c0810023004400540818102005204bc211005902060108132802314f42a1800d002101d600082b480c30034275405d801a141202dc00d01b1013e00684a28083014c014401b80360762000c00103be00a603a800d026200a4475805d009e00a402d804101360a94486405d8052016c15582a31105013e014805b01360a5c47e4041808200a4108801502521d6c3ae882f09c2241a020c03900530a3400a805b01360a8c152829700ea04a4278804104120124023802d00a2017c01d8b4304ee05bc3018409012e1b8c36f804f020a0b8434980290a5e14c406582791456156411081e30d11010602d809b00ea13c414b82a5054622644b987870f162604435897a8053166415d8693015a081413c401580ea18640068505002a037c747858d09d2010404d802903920f6c02e4015801a128c30c850509ca00540308041027e268402d84f111fe0f3c01482cb052e117a020c0410135008e15d8081016d0046011818e8007000c0084093800639ca048c003025d023e001887a8117000c5b9408980060c6a043c003027101ae001806a80ef000c062407580061f02037c00308e90056011801480db008c39940618046048202fc0030e5d0146001872a809b000c1ba404b80060622024c0030fed011e00188088087000c3fc403f80061fd201ec003100500ee00187cc8073000c3ed403780061f9201ac0030fe1) (q (ReplayFast.packedGroup 3 0xff418c86e30dbe193c34986d1002a01242cd8dd304f6045409580bb078a046200ac0170b4637ca006c00f002e00040b88005008e001c0088013005a1a0c36f86930812000c02f80510c1a012400681110526064c24d82df096a13d406880311456145476680af0c7202ac7248434801f01d400b4003809a003c0028003008e293c00b400380260014001802d002e0044000834b02e20122001c003097a002a001c005002a00d400b8e69009a003c0c282a30c3608dc73e810d041a00fc01c80030346326a00ac129000a005c0038013006a0aec26f803b02f6082c01c800b030a24b4151877b04ca0834023803f0056) (ReplayFast.packedGroup 1 0x2c000824d002e14dc00640018006002400280170026001c30680110002002c007802d001a012c15285a1025207ec015803b03c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20784 : (runProg 6 (evenMask 217) (s20784,get4 s20784 0) p20784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h26 h36 h44 h52 h68 h70 h76 h82 h87 h88 h90 h100 h102 h110 h112 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s20784 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4821 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z5749 u112 112),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2355,(R (R (R Z6727 u68 68) u70 70) u110 110),Z2355,Z2355⟩,Z3264⟩,⟨⟨(R u15 Z308 15),(R Z5058 u87 87),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1481,(R Z6032 u70 70),Z1481,Z1481⟩,⟨(R u113 Z2634 113),(R (R Z6876 u44 44) u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3547⟩,⟨⟨Z579,(R (R Z5227 u26 26) u90 90),Z579,Z579⟩,⟨(R Z1815 u100 100),(R Z6207 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2888,Z7172,Z2888,Z2888⟩,Z3830⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5430 u26 26) u87 87) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2109,Z6547,Z2109,Z2109⟩,⟨Z3107,(R Z7799 u110 110),Z3107,Z3107⟩,(R (R Z4298 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1259 u26 26),(R Z5865 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6760 u68 68) u82 82) u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3317⟩,⟨⟨Z375,(R (R Z5103 u26 26) u90 90),Z375,Z375⟩,⟨Z1536,(R Z6071 u70 70),Z1536,Z1536⟩,⟨(R u113 Z2727 113),(R Z6980 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3632⟩,⟨⟨(R u79 Z659 79),(R Z5264 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1900 102),Z6255,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2952 113),(R Z7270 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3885⟩,⟨⟨Z917,(R (R Z5521 u26 26) u90 90),Z917,Z917⟩,⟨Z2146,(R Z6587 u110 110),Z2146,Z2146⟩,(R u127 Z3153 127),(R (R Z4391 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z4938 u22 22) u26 26) u76 76) u90 90),Z88,Z88⟩,⟨Z1382,(R (R Z5964 u68 68) u82 82),Z1382,Z1382⟩,⟨(R u113 Z2531 113),(R Z6822 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3380⟩,⟨⟨(R u65 Z441 65),Z5173,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6108,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7041 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3697⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z5316 u22 22) u87 87),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z2004,(R Z6335 u110 110),Z2004,Z2004⟩,⟨Z2997,(R Z7662 u44 44),Z2997,Z2997⟩,(R (R (R Z4068 u26 26) u76 76) u90 90)⟩,⟨⟨(R u52 Z980 52),(R (R Z5563 u26 26) u90 90),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z2185 u110 110),Z6627,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3201,Z4653⟩⟩,⟨⟨⟨Z194,(R (R (R Z4978 u26 26) u76 76) u90 90),Z194,Z194⟩,⟨Z1414,(R Z6002 u68 68),Z1414,Z1414⟩,⟨(R u49 Z2548 49),(R Z6846 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3488⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5200 u22 22),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6163,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2824 63),Z7121,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3759⟩,⟨⟨(R u79 Z751 79),(R Z5370 u22 22),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2038,(R Z6474 u44 44),Z2038,Z2038⟩,⟨(R u63 Z3037 63),Z7734,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4204⟩,⟨⟨Z1023,(R (R (R Z5582 u26 26) u90 90) u112 112),Z1023,Z1023⟩,⟨(R (R Z2291 u76 76) u112 112),Z6672,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,(R u63 Z3235 63),Z4783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4825 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1188 24),(R Z5828 u112 112),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2364,(R Z6737 u68 68),Z2364,Z2364⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z331 79),(R Z5069 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1497,(R Z6040 u70 70),Z1497,Z1497⟩,⟨(R u52 (R u36 Z2657 36) 52),(R (R Z6884 u70 70) u82 82),(R u52 (R u36 Z2657 36) 52),(R u52 (R u36 Z2657 36) 52)⟩,Z3561⟩,⟨⟨(R Z590 u44 44),(R (R Z5232 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R (R Z6215 u44 44) u82 82),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R Z2909 u88 88),(R Z7228 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3860⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5485 u87 87),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2115,(R Z6555 u110 110),Z2115,Z2115⟩,⟨Z3116,(R Z7826 u44 44),Z3116,Z3116⟩,(R (R (R Z4314 u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4920 u76 76),Z35,Z35⟩,⟨(R Z1283 u90 90),(R Z5871 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2479 u44 44),(R Z6767 u68 68),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3322⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z5109 u26 26) u90 90),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1546,(R Z6079 u70 70),Z1546,Z1546⟩,⟨(R u113 Z2738 113),(R Z7002 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3641⟩,⟨⟨Z680,Z5289,Z680,Z680⟩,⟨(R u102 Z1953 102),Z6268,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2958 113),(R (R Z7285 u44 44) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z3988 u22 22)⟩,⟨⟨Z951,(R (R (R Z5528 u26 26) u90 90) u112 112),Z951,Z951⟩,⟨Z2156,Z6596,Z2156,Z2156⟩,(R u127 Z3164 127),(R (R (R Z4408 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4963 u76 76) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1392,(R Z5972 u68 68),Z1392,Z1392⟩,⟨(R u113 Z2535 113),(R Z6830 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3418⟩,⟨⟨Z459,Z5184,Z459,Z459⟩,⟨(R Z1653 u88 88),Z6131,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u102 Z2791 102),Z7071,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3706⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5327 u22 22) u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2010,Z6416,Z2010,Z2010⟩,⟨Z3008,(R (R Z7678 u44 44) u110 110),Z3008,Z3008⟩,(R Z4116 u76 76)⟩,⟨⟨(R u52 Z985 52),(R (R (R Z5568 u26 26) u90 90) u112 112),(R u52 Z985 52),(R u52 Z985 52)⟩,⟨(R Z2214 u44 44),(R Z6635 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3214,Z4701⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4989 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1429,(R Z6008 u68 68),Z1429,Z1429⟩,⟨(R u113 Z2572 113),(R (R Z6851 u44 44) u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3495⟩,⟨⟨Z512,(R Z5206 u22 22),Z512,Z512⟩,⟨(R u102 Z1756 102),(R Z6172 u82 82),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u127 Z2840 127),(R Z7132 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3763⟩,⟨⟨(R u79 Z755 79),(R Z5409 u22 22),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z2049 36),Z6496,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3051 127),(R Z7744 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4236⟩,⟨⟨Z1057,(R (R Z5586 u26 26) u90 90),Z1057,Z1057⟩,⟨Z2300,(R Z6684 u44 44),Z2300,Z2300⟩,(R u127 Z3250 127),(R Z4788 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1192 24),(R Z5839 u112 112),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2373 u38 38),(R Z6747 u68 68),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z349 u87 87),(R (R (R Z5074 u22 22) u26 26) u90 90),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1504,(R Z6055 u70 70),Z1504,Z1504⟩,⟨(R u52 (R u36 Z2666 36) 52),(R (R Z6896 u44 44) u70 70),(R u52 (R u36 Z2666 36) 52),(R u52 (R u36 Z2666 36) 52)⟩,Z3586⟩,⟨⟨(R u15 Z621 15),Z5240,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z6227 u82 82),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u49 Z2920 49),(R Z7236 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5509 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2134,Z6567,Z2134,Z2134⟩,⟨(R Z3122 u116 116),(R (R Z7845 u44 44) u110 110),(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R (R Z4370 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4924 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1341,(R Z5934 u44 44),Z1341,Z1341⟩,⟨(R u49 Z2515 49),(R Z6782 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3326⟩,⟨⟨(R u1 Z415 1),(R (R Z5113 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1551 u90 90),(R (R Z6087 u70 70) u110 110),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2745 113),(R Z7016 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3665⟩,⟨⟨Z691,(R Z5303 u112 112),Z691,Z691⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),Z6286,(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨Z2976,Z7444,Z2976,Z2976⟩,(R (R Z3996 u26 26) u90 90)⟩,⟨⟨(R Z966 u87 87),(R (R Z5534 u26 26) u90 90),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2170,Z6607,Z2170,Z2170⟩,Z3177,(R (R Z4412 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1400,(R Z5990 u68 68),Z1400,Z1400⟩,⟨(R u113 Z2540 113),(R (R Z6834 u44 44) u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3436⟩,⟨⟨Z481,(R Z5188 u112 112),Z481,Z481⟩,⟨(R Z1657 u88 88),Z6140,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u102 Z2795 102),Z7111,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3733⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5333 u22 22) u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2025,(R Z6432 u44 44),Z2025,Z2025⟩,⟨(R Z3015 u90 90),(R Z7684 u110 110),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R (R Z4135 u26 26) u90 90)⟩,⟨⟨(R u52 (R u24 Z989 24) 52),(R (R Z5574 u26 26) u90 90),(R u52 (R u24 Z989 24) 52),(R u52 (R u24 Z989 24) 52)⟩,⟨Z2236,Z6647,Z2236,Z2236⟩,(R Z3224 u110 110),(R (R Z4754 u26 26) u90 90)⟩⟩,⟨⟨⟨Z249,(R Z5010 u76 76),Z249,Z249⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z6015 u68 68) u110 110),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2594,(R (R Z6858 u44 44) u68 68),Z2594,Z2594⟩,Z3503⟩,⟨⟨(R u15 Z519 15),(R Z5215 u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u36 Z1770 36),(R Z6192 u82 82),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2859,Z7143,Z2859,Z2859⟩,Z3774⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5418 u26 26) u87 87) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2066,(R Z6519 u110 110),Z2066,Z2066⟩,⟨(R u127 Z3062 127),(R Z7762 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R (R Z4258 u22 22) u26 26) u90 90)⟩,⟨⟨(R Z1072 u87 87),Z5607,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R Z2343 u110 110),(R (R Z6713 u68 68) u70 70),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u127 Z3254 127),(R (R (R Z4799 u26 26) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4898 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1202 24),(R Z5853 u112 112),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6754 u68 68) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u24 Z365 24),(R (R (R Z5088 u26 26) u87 87) u90 90),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1529,(R Z6064 u70 70),Z1529,Z1529⟩,⟨(R u49 Z2706 49),(R (R Z6915 u70 70) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3613⟩,⟨⟨(R u79 Z645 79),Z5247,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1894 u38 38),Z6244,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2940 113),(R Z7256 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3878⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R (R Z5517 u26 26) u90 90) u112 112),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2142,Z6572,Z2142,Z2142⟩,(R u63 Z3128 63),(R (R Z4378 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4933 u76 76) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1369,(R Z5959 u68 68),Z1369,Z1369⟩,⟨(R u113 Z2526 113),(R Z6818 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3372⟩,⟨⟨(R u1 Z426 1),Z5145,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6099 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2775 u22 22),(R (R Z7022 u44 44) u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3680⟩,⟨⟨Z709,(R Z5309 u112 112),Z709,Z709⟩,⟨Z1977,Z6312,Z1977,Z1977⟩,⟨(R Z2990 u26 26),(R Z7648 u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R (R Z4058 u22 22) u76 76)⟩,⟨⟨(R u24 Z971 24),(R (R Z5539 u26 26) u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2177,(R Z6615 u110 110),Z2177,Z2177⟩,Z3194,Z4428⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1404,(R Z5996 u68 68),Z1404,Z1404⟩,⟨(R u52 (R u49 Z2544 49) 52),(R Z6839 u68 68),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,Z3458⟩,⟨⟨(R Z485 u26 26),(R (R Z5193 u22 22) u87 87),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6148,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2801,Z7117,Z2801,Z2801⟩,Z3747⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5337 u22 22) u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2030,Z6460,Z2030,Z2030⟩,⟨(R u63 Z3023 63),(R Z7701 u110 110),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4196 u87 87)⟩,⟨⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R Z5578 u26 26) u90 90),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2241,(R Z6656 u44 44),Z2241,Z2241⟩,(R Z3228 u110 110),(R Z4769 u87 87)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z5050 u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1471,(R Z6024 u68 68),Z1471,Z1471⟩,⟨(R u52 (R u49 Z2598 49) 52),(R (R Z6864 u44 44) u68 68),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,Z3519⟩,⟨⟨(R u79 Z551 79),(R Z5221 u87 87),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1811,(R Z6199 u82 82),Z1811,Z1811⟩,⟨(R u52 Z2871 52),Z7157,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3814⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5424 u26 26) u87 87) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2104,Z6539,Z2104,Z2104⟩,⟨(R u52 Z3086 52),(R (R Z7787 u44 44) u110 110),(R u52 Z3086 52),(R u52 Z3086 52)⟩,(R Z4286 u22 22)⟩,⟨⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z5739 u112 112),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2349,(R (R Z6721 u68 68) u70 70),Z2349,Z2349⟩,(R u127 Z3259 127),(R (R Z4815 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4822 u26 26) u90 90) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1130 24),Z5751,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2358,(R (R Z6729 u68 68) u70 70),Z2358,Z2358⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z309 15),(R (R Z5059 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1482,(R (R Z6035 u70 70) u82 82),Z1482,Z1482⟩,⟨(R u113 Z2635 113),(R (R Z6877 u44 44) u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3553⟩,⟨⟨(R Z587 u44 44),(R (R Z5228 u26 26) u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1817,(R Z6208 u82 82),Z1817,Z1817⟩,⟨(R Z2906 u116 116),(R Z7176 u82 82),(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3847⟩,⟨⟨(R u79 Z786 79),(R Z5457 u87 87),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2110,Z6548,Z2110,Z2110⟩,⟨Z3109,(R Z7803 u44 44),Z3109,Z3109⟩,(R (R Z4300 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4910 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1260 u26 26),Z5867,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2476 u44 44),(R (R Z6762 u68 68) u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3318⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),(R (R Z5104 u26 26) u90 90),(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨Z1540,(R Z6074 u70 70),Z1540,Z1540⟩,⟨(R u113 Z2731 113),(R (R Z6987 u44 44) u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3635⟩,⟨⟨(R u79 Z660 79),Z5265,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1911,Z6256,Z1911,Z1911⟩,⟨(R u113 Z2953 113),(R (R Z7274 u82 82) u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3976 u76 76)⟩,⟨⟨Z922,(R (R Z5524 u26 26) u90 90),Z922,Z922⟩,⟨Z2153,(R Z6588 u110 110),Z2153,Z2153⟩,(R u127 Z3154 127),(R (R Z4392 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z4952 u26 26) u76 76) u87 87) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1388,(R Z5966 u68 68),Z1388,Z1388⟩,⟨(R u113 Z2532 113),(R (R Z6824 u44 44) u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3395⟩,⟨⟨(R u65 Z446 65),Z5177,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1606,Z6112,Z1606,Z1606⟩,⟨Z2783,(R Z7042 u82 82),Z2783,Z2783⟩,Z3701⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z5319 u22 22) u87 87),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z2006,(R Z6336 u110 110),Z2006,Z2006⟩,⟨Z3002,Z7665,Z3002,Z3002⟩,(R Z4072 u76 76)⟩,⟨⟨(R u24 Z981 24),(R (R Z5564 u26 26) u90 90),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z2187 u110 110),Z6628,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3208,(R Z4658 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4980 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1416 u26 26),(R Z6003 u68 68),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2549 49),(R Z6847 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3489⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5203 u22 22),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1712,Z6164,Z1712,Z1712⟩,⟨(R u63 Z2826 63),(R Z7123 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3760⟩,⟨⟨(R u79 Z752 79),(R Z5398 u22 22),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2039,(R Z6476 u44 44),Z2039,Z2039⟩,⟨(R u127 Z3045 127),(R Z7736 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4224⟩,⟨⟨Z1038,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1038,Z1038⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R Z6675 u44 44) u110 110),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,(R u63 Z3247 63),(R (R Z4784 u22 22) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4855 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1189 24),Z5830,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2367,(R Z6741 u68 68),Z2367,Z2367⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z335 79),Z5070,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1499,(R Z6042 u70 70),Z1499,Z1499⟩,⟨(R u52 Z2658 52),(R Z6889 u70 70),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3575⟩,⟨⟨(R Z591 u44 44),(R (R Z5233 u26 26) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R (R Z6216 u44 44) u82 82),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7229 u82 82),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3861⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5491 u87 87),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2130,(R Z6556 u110 110),Z2130,Z2130⟩,⟨(R Z3118 u116 116),(R (R Z7833 u44 44) u110 110),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R (R (R Z4315 u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4921 u22 22) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1285 u90 90),Z5890,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2509 49),(R Z6769 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3323⟩,⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),(R (R Z5110 u26 26) u90 90),(R (R (R Z405 u68 68) u70 70) u88 88),(R (R (R Z405 u68 68) u70 70) u88 88)⟩,⟨(R Z1547 u90 90),(R Z6080 u70 70),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2739 113),(R (R Z7004 u44 44) u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3642⟩,⟨⟨Z688,(R Z5294 u112 112),Z688,Z688⟩,⟨(R u102 Z1956 102),Z6272,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2961,(R (R Z7288 u82 82) u110 110),Z2961,Z2961⟩,(R (R Z3993 u26 26) u90 90)⟩,⟨⟨Z952,(R (R Z5529 u26 26) u90 90),Z952,Z952⟩,⟨Z2164,Z6600,Z2164,Z2164⟩,(R u127 Z3165 127),(R (R Z4409 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4965 u76 76) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1393,(R Z5980 u68 68),Z1393,Z1393⟩,⟨(R u113 Z2537 113),(R Z6831 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3420⟩,⟨⟨Z460,Z5185,Z460,Z460⟩,⟨(R Z1654 u88 88),Z6132,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2792,Z7107,Z2792,Z2792⟩,Z3716⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5328 u22 22) u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2015,Z6423,Z2015,Z2015⟩,⟨Z3012,(R Z7680 u44 44),Z3012,Z3012⟩,Z4124⟩,⟨⟨(R u52 Z986 52),(R (R Z5569 u26 26) u90 90),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2217,(R Z6636 u44 44),Z2217,Z2217⟩,Z3216,(R (R Z4735 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4990 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1438,(R (R Z6011 u44 44) u68 68),Z1438,Z1438⟩,⟨(R u113 Z2573 113),(R Z6854 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3496⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5208 u26 26) u87 87) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u102 Z1757 102),(R Z6176 u82 82),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u127 Z2846 127),Z7136,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3764⟩,⟨⟨(R u79 Z757 79),(R Z5411 u22 22),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2050,Z6503,Z2050,Z2050⟩,⟨(R u127 Z3056 127),(R Z7749 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4240 u112 112)⟩,⟨⟨Z1058,Z5601,Z1058,Z1058⟩,⟨Z2318,(R Z6688 u44 44),Z2318,Z2318⟩,(R u127 Z3251 127),(R (R Z4795 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1199 24),(R Z5843 u112 112),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2401,(R (R Z6748 u68 68) u82 82),Z2401,Z2401⟩,(R u127 Z3291 127)⟩,⟨⟨Z353,(R Z5083 u22 22),Z353,Z353⟩,⟨Z1510,(R Z6056 u70 70),Z1510,Z1510⟩,⟨(R u52 (R u36 Z2667 36) 52),(R Z6900 u70 70),(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩,Z3589⟩,⟨⟨(R u15 Z622 15),(R Z5243 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1871,(R Z6228 u82 82),Z1871,Z1871⟩,⟨(R u49 Z2921 49),(R Z7248 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3868⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5510 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2135,Z6568,Z2135,Z2135⟩,⟨(R Z3123 u116 116),(R Z7848 u44 44),(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R (R Z4372 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4926 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1343,(R (R Z5954 u68 68) u70 70),Z1343,Z1343⟩,⟨(R u49 Z2518 49),(R Z6783 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3327⟩,⟨⟨(R u1 Z421 1),(R (R Z5114 u26 26) u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1552 u90 90),(R (R Z6088 u70 70) u110 110),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2753,(R (R Z7017 u44 44) u70 70),Z2753,Z2753⟩,Z3666⟩,⟨⟨Z694,Z5305,Z694,Z694⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),Z6288,(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨Z2977,(R Z7448 u44 44),Z2977,Z2977⟩,Z4020⟩,⟨⟨Z967,(R (R Z5535 u26 26) u90 90),Z967,Z967⟩,⟨Z2171,Z6608,Z2171,Z2171⟩,Z3182,(R (R Z4413 u26 26) u90 90)⟩⟩,⟨⟨⟨Z146,(R (R (R Z4971 u26 26) u76 76) u90 90),Z146,Z146⟩,⟨Z1401,(R Z5991 u68 68),Z1401,Z1401⟩,⟨Z2541,(R (R Z6835 u68 68) u110 110),Z2541,Z2541⟩,Z3437⟩,⟨⟨(R Z482 u26 26),(R Z5189 u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6143,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2796 102),Z7112,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3742⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5334 u22 22) u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2027,(R Z6436 u110 110),Z2027,Z2027⟩,⟨(R Z3016 u90 90),Z7687,(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4172⟩,⟨⟨(R u52 Z990 52),(R (R Z5575 u26 26) u90 90),(R u52 Z990 52),(R u52 Z990 52)⟩,⟨Z2237,Z6651,Z2237,Z2237⟩,Z3225,(R Z4764 u112 112)⟩⟩,⟨⟨⟨Z258,(R Z5011 u76 76),Z258,Z258⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z6016 u68 68) u110 110),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u52 (R u49 Z2595 49) 52),(R (R Z6859 u68 68) u110 110),(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,Z3505⟩,⟨⟨(R u15 Z525 15),(R Z5216 u87 87),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1783,(R Z6195 u82 82),Z1783,Z1783⟩,⟨(R u52 Z2860 52),Z7151,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3794⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5419 u26 26) u87 87) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z2072 102),Z6534,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z3063 127),(R Z7771 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R (R Z4260 u22 22) u26 26) u90 90)⟩,⟨⟨Z1074,(R Z5643 u112 112),Z1074,Z1074⟩,⟨(R Z2344 u110 110),(R (R (R Z6714 u68 68) u70 70) u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3255 127),(R (R Z4809 u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4900 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z5857 u112 112),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6755 u68 68) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u24 Z367 24),(R Z5091 u87 87),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1530,(R Z6066 u70 70),Z1530,Z1530⟩,⟨(R u49 Z2707 49),(R (R Z6928 u70 70) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3618⟩,⟨⟨(R u79 Z647 79),Z5255,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1896 u38 38),Z6246,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2943 113),(R (R Z7260 u44 44) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3880⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z5518 u26 26) u90 90),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2143,Z6575,Z2143,Z2143⟩,(R u63 Z3140 63),(R (R Z4379 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4934 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1371,(R Z5960 u68 68),Z1371,Z1371⟩,⟨(R u113 Z2527 113),(R Z6819 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3373⟩,⟨⟨(R u65 Z434 65),Z5147,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6100 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z7027 u44 44) u70 70) u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3683⟩,⟨⟨(R Z718 u70 70),Z5310,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1978,Z6314,Z1978,Z1978⟩,⟨(R Z2991 u26 26),Z7650,(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R (R Z4060 u22 22) u76 76)⟩,⟨⟨(R u52 Z974 52),(R (R Z5540 u26 26) u90 90),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2178,(R Z6616 u110 110),Z2178,Z2178⟩,Z3196,Z4460⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1411,(R Z5998 u68 68),Z1411,Z1411⟩,⟨(R u52 (R u49 Z2545 49) 52),(R Z6840 u68 68),(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,Z3460⟩,⟨⟨Z492,(R (R (R Z5194 u22 22) u26 26) u90 90),Z492,Z492⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6152 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2806,Z7118,Z2806,Z2806⟩,Z3749⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5338 u22 22) u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z2035 36),Z6463,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z3024 63),(R (R Z7723 u44 44) u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4197 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R Z5579 u26 26) u90 90),(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z2271,(R Z6659 u110 110),Z2271,Z2271⟩,(R Z3229 u110 110),(R (R Z4770 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5052 u76 76) u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1473,(R Z6027 u68 68),Z1473,Z1473⟩,⟨(R u49 Z2610 49),(R (R Z6865 u68 68) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3524⟩,⟨⟨(R u79 Z555 79),(R (R Z5222 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1812 u100 100),(R Z6200 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u52 (R u24 Z2872 24) 52),(R Z7158 u44 44),(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩,Z3816⟩,⟨⟨(R u15 Z765 15),(R (R (R (R Z5427 u26 26) u87 87) u90 90) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2105,Z6540,Z2105,Z2105⟩,⟨(R Z3094 u44 44),(R Z7789 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4288 u22 22)⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R Z5743 u112 112),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2351,(R (R Z6722 u68 68) u70 70),Z2351,Z2351⟩,(R u127 Z3260 127),(R (R Z4818 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4823 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1133 24),Z5818,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2360,(R (R Z6731 u68 68) u82 82),Z2360,Z2360⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z320 15),Z5062,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1490,(R (R Z6036 u70 70) u82 82),Z1490,Z1490⟩,⟨(R u113 Z2636 113),(R (R Z6879 u68 68) u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3559⟩,⟨⟨(R Z588 u44 44),(R (R Z5229 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z6211 u82 82),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7181 u82 82),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3848⟩,⟨⟨(R u79 Z787 79),(R (R Z5460 u87 87) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2112,(R Z6551 u44 44),Z2112,Z2112⟩,⟨Z3110,(R Z7813 u110 110),Z3110,Z3110⟩,(R Z4302 u22 22)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4916 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1274,Z5868,Z1274,Z1274⟩,⟨(R Z2477 u44 44),(R (R Z6763 u68 68) u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3320⟩,⟨⟨(R (R Z401 u68 68) u70 70),(R (R Z5107 u26 26) u90 90),(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨Z1541,(R Z6075 u70 70),Z1541,Z1541⟩,⟨(R u113 Z2732 113),(R Z6992 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3637⟩,⟨⟨Z671,Z5266,Z671,Z671⟩,⟨Z1923,Z6264,Z1923,Z1923⟩,⟨(R u113 Z2955 113),(R Z7276 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3984⟩,⟨⟨Z940,(R (R Z5526 u26 26) u90 90),Z940,Z940⟩,⟨Z2154,Z6594,Z2154,Z2154⟩,(R u127 Z3162 127),(R (R Z4400 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4955 u76 76) u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1389,(R Z5968 u68 68),Z1389,Z1389⟩,⟨(R u113 Z2533 113),(R Z6827 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3412⟩,⟨⟨(R u65 Z449 65),Z5178,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1629,Z6127,Z1629,Z1629⟩,⟨(R u102 Z2787 102),Z7057,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3703⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5323 u22 22) u87 87) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2007,Z6404,Z2007,Z2007⟩,⟨Z3003,(R Z7668 u44 44),Z3003,Z3003⟩,(R Z4080 u76 76)⟩,⟨⟨(R u24 Z982 24),(R (R Z5565 u26 26) u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2189,Z6631,Z2189,Z2189⟩,Z3210,(R Z4694 u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4984 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1425,(R Z6004 u68 68),Z1425,Z1425⟩,⟨(R u49 Z2550 49),(R Z6848 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3491⟩,⟨⟨(R Z510 u90 90),(R (R Z5204 u22 22) u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1737 u38 38),Z6168,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2834 127),(R Z7124 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3761⟩,⟨⟨(R u79 Z753 79),(R (R Z5404 u22 22) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z2047 36),Z6492,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z3049 127),Z7739,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4228⟩,⟨⟨(R Z1046 u22 22),(R (R Z5584 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z6676 u44 44) u110 110),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,(R u127 Z3248 127),(R (R (R Z4785 u22 22) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4879 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1190 24),(R Z5832 u112 112),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2369 u38 38),(R (R Z6744 u68 68) u110 110),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z341 79),Z5071,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1500,(R Z6043 u70 70),Z1500,Z1500⟩,⟨(R u52 (R u36 Z2661 36) 52),(R Z6890 u70 70),(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩,Z3578⟩,⟨⟨Z618,(R (R Z5234 u26 26) u90 90),Z618,Z618⟩,⟨(R u52 (R u36 Z1830 36) 52),(R (R Z6219 u82 82) u110 110),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z7231 u82 82),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z3863⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5503 u87 87) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2131,Z6563,Z2131,Z2131⟩,⟨(R Z3119 u116 116),(R Z7836 u44 44),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R (R Z4316 u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4922 u76 76) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1286 u90 90),Z5902,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2510 49),(R Z6770 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3324⟩,⟨⟨Z406,(R (R (R Z5111 u26 26) u90 90) u112 112),Z406,Z406⟩,⟨(R Z1548 u90 90),(R (R Z6083 u44 44) u70 70),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2743 113),(R (R Z7005 u70 70) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3649⟩,⟨⟨Z689,Z5295,Z689,Z689⟩,⟨(R u102 Z1962 102),(R Z6276 u44 44),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2965,(R Z7292 u82 82),Z2965,Z2965⟩,(R (R Z3994 u26 26) u90 90)⟩,⟨⟨(R Z964 u87 87),(R (R Z5530 u26 26) u90 90),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2165,Z6602,Z2165,Z2165⟩,(R u127 Z3166 127),(R (R Z4410 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1394,(R Z5984 u68 68),Z1394,Z1394⟩,⟨(R u113 Z2538 113),(R Z6832 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3432⟩,⟨⟨Z470,Z5186,Z470,Z470⟩,⟨Z1655,Z6136,Z1655,Z1655⟩,⟨(R u102 Z2793 102),Z7108,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3719⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5329 u22 22) u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2022,Z6428,Z2022,Z2022⟩,⟨(R Z3013 u90 90),(R Z7681 u44 44),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4128 u22 22)⟩,⟨⟨(R u24 Z987 24),(R (R Z5571 u26 26) u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2219,(R Z6639 u110 110),Z2219,Z2219⟩,Z3218,(R (R (R Z4737 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5008 u76 76) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z6012 u44 44) u68 68),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2575 113),(R Z6855 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3498⟩,⟨⟨(R u15 Z517 15),(R Z5209 u87 87),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1762 u100 100),(R Z6184 u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z2849 127),(R Z7140 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3765⟩,⟨⟨Z758,(R (R Z5412 u22 22) u112 112),Z758,Z758⟩,⟨(R u102 Z2059 102),Z6507,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3057 127),(R (R Z7759 u44 44) u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4244⟩,⟨⟨(R Z1070 u87 87),(R Z5604 u112 112),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2338,(R Z6695 u110 110),Z2338,Z2338⟩,(R u127 Z3252 127),(R Z4796 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4890 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1200 24),Z5846,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6752 u68 68) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u24 Z359 24),(R (R Z5084 u22 22) u112 112),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1516,(R Z6059 u70 70),Z1516,Z1516⟩,⟨(R u52 Z2669 52),(R (R Z6910 u70 70) u82 82),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3595⟩,⟨⟨(R u15 Z634 15),Z5245,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1892 u38 38),(R Z6231 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2927 49),(R (R Z7252 u44 44) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3874⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5513 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2136,Z6570,Z2136,Z2136⟩,(R u63 Z3126 63),(R (R Z4376 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4930 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1364,(R (R Z5955 u68 68) u70 70),Z1364,Z1364⟩,⟨(R u49 Z2524 49),(R Z6784 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3328⟩,⟨⟨(R u1 Z423 1),Z5143,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6094 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2764,(R (R Z7018 u70 70) u110 110),Z2764,Z2764⟩,Z3668⟩,⟨⟨Z695,(R Z5307 u112 112),Z695,Z695⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),Z6292,(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨Z2986,Z7643,Z2986,Z2986⟩,Z4028⟩,⟨⟨(R Z969 u87 87),(R (R Z5536 u26 26) u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2172,(R Z6611 u44 44),Z2172,Z2172⟩,Z3183,(R (R Z4415 u26 26) u90 90)⟩⟩,⟨⟨⟨Z152,(R (R (R Z4972 u26 26) u76 76) u90 90),Z152,Z152⟩,⟨Z1402,(R Z5992 u68 68),Z1402,Z1402⟩,⟨(R u52 (R u49 Z2542 49) 52),(R Z6837 u68 68),(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,Z3449⟩,⟨⟨(R Z483 u26 26),Z5191,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6144,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2798 102),(R Z7114 u110 110),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3745⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5335 u22 22) u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2028,Z6455,Z2028,Z2028⟩,⟨(R Z3017 u90 90),Z7688,(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z4176 u112 112)⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z5576 u26 26) u90 90),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2238,Z6652,Z2238,Z2238⟩,(R Z3226 u110 110),Z4766⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5047 u76 76) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1447,(R Z6022 u68 68),Z1447,Z1447⟩,⟨(R u52 (R u49 Z2596 49) 52),(R Z6861 u68 68),(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,Z3506⟩,⟨⟨(R u15 Z531 15),(R (R Z5218 u87 87) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1791,(R Z6196 u82 82),Z1791,Z1791⟩,⟨(R u24 Z2863 24),(R Z7153 u44 44),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3810⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5420 u26 26) u87 87) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6535,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3071,(R Z7772 u110 110),Z3071,Z3071⟩,(R Z4282 u22 22)⟩,⟨⟨(R Z1075 u87 87),Z5729,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2345 u110 110),(R (R Z6719 u68 68) u70 70),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 Z3257 127),(R (R Z4813 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4903,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z5863 u112 112),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6757 u68 68) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u24 Z369 24),(R Z5099 u87 87),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1534,(R Z6067 u70 70),Z1534,Z1534⟩,⟨(R u49 Z2717 49),(R Z6972 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3619⟩,⟨⟨(R u79 Z648 79),Z5260,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1897,Z6248,Z1897,Z1897⟩,⟨(R u113 Z2946 113),(R Z7263 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3881⟩,⟨⟨(R Z887 u22 22),(R (R Z5519 u26 26) u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2144,Z6580,Z2144,Z2144⟩,(R u127 Z3151 127),(R (R Z4380 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4935 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1375,(R (R Z5962 u68 68) u82 82),Z1375,Z1375⟩,⟨(R u113 Z2528 113),(R Z6820 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3375⟩,⟨⟨(R u65 Z437 65),Z5167,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6103 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7029 u44 44) u70 70),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3684⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z5311,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z2001,Z6322,Z2001,Z2001⟩,⟨Z2992,Z7651,Z2992,Z2992⟩,(R (R (R Z4065 u26 26) u76 76) u90 90)⟩,⟨⟨(R u52 (R u24 Z977 24) 52),(R (R Z5541 u26 26) u90 90),(R u52 (R u24 Z977 24) 52),(R u52 (R u24 Z977 24) 52)⟩,⟨Z2182,Z6622,Z2182,Z2182⟩,Z3199,Z4464⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1412,(R Z5999 u68 68),Z1412,Z1412⟩,⟨(R u49 Z2546 49),(R Z6841 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3465⟩,⟨⟨Z503,(R Z5195 u22 22),Z503,Z503⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6155 u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2814 63),Z7119,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3756⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5339 u22 22) u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z2036 36),Z6467,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z3025 63),(R Z7725 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4199 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R Z5580 u26 26) u90 90),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6660 u110 110),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,(R u63 Z3233 63),Z4773⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5053 u76 76) u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1478,(R Z6028 u68 68),Z1478,Z1478⟩,⟨(R u113 Z2632 113),(R Z6868 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3525⟩,⟨⟨(R u79 Z556 79),(R (R Z5223 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1813 u100 100),(R Z6203 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u52 (R u24 Z2877 24) 52),(R (R Z7163 u44 44) u110 110),(R u52 (R u24 Z2877 24) 52),(R u52 (R u24 Z2877 24) 52)⟩,Z3817⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5428 u26 26) u87 87) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2107,Z6543,Z2107,Z2107⟩,⟨Z3100,(R Z7790 u44 44),Z3100,Z3100⟩,(R Z4290 u22 22)⟩,⟨⟨(R (R (R Z1125 u70 70) u82 82) u88 88),Z5746,(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2352,(R (R Z6724 u68 68) u70 70),Z2352,Z2352⟩,(R u127 Z3261 127),(R (R Z4819 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4824 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1187 24),(R Z5824 u112 112),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2361,(R Z6736 u68 68),Z2361,Z2361⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z328 79),Z5066,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1496,(R Z6038 u70 70),Z1496,Z1496⟩,⟨(R u52 (R u36 Z2655 36) 52),(R Z6883 u68 68),(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩,Z3560⟩,⟨⟨(R Z589 u44 44),(R (R (R Z5231 u26 26) u90 90) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u36 Z1822 36),(R Z6212 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z7186 u82 82),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3854⟩,⟨⟨(R u79 Z792 79),(R (R Z5484 u87 87) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2113,(R Z6552 u44 44),Z2113,Z2113⟩,⟨Z3113,(R (R Z7823 u44 44) u110 110),Z3113,Z3113⟩,(R (R (R Z4313 u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4917 u76 76) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1282 u90 90),(R Z5870 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2478,(R Z6764 u68 68),Z2478,Z2478⟩,Z3321⟩,⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),(R (R Z5108 u26 26) u90 90),(R (R (R Z402 u68 68) u70 70) u88 88),(R (R (R Z402 u68 68) u70 70) u88 88)⟩,⟨Z1542,(R Z6076 u70 70),Z1542,Z1542⟩,⟨(R u113 Z2733 113),(R (R Z6996 u44 44) u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3639⟩,⟨⟨Z677,Z5267,Z677,Z677⟩,⟨(R u102 Z1951 102),Z6266,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2956 113),(R (R Z7278 u44 44) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z3986 u22 22)⟩,⟨⟨Z941,(R (R Z5527 u26 26) u90 90),Z941,Z941⟩,⟨Z2155,Z6595,Z2155,Z2155⟩,(R u127 Z3163 127),(R (R Z4404 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4958 u76 76) u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1390,(R Z5970 u68 68),Z1390,Z1390⟩,⟨(R u113 Z2534 113),(R Z6829 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3417⟩,⟨⟨(R u65 Z452 65),(R Z5183 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1645,Z6128,Z1645,Z1645⟩,⟨(R u102 Z2789 102),Z7070,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3704⟩,⟨⟨(R u15 Z730 15),(R (R Z5324 u22 22) u87 87),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2009,Z6412,Z2009,Z2009⟩,⟨Z3005,Z7676,Z3005,Z3005⟩,(R Z4112 u76 76)⟩,⟨⟨(R u52 (R u24 Z983 24) 52),(R (R Z5567 u26 26) u90 90),(R u52 (R u24 Z983 24) 52),(R u52 (R u24 Z983 24) 52)⟩,⟨(R Z2212 u44 44),Z6632,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3212,(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4987 u76 76) u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1427,(R Z6007 u68 68),Z1427,Z1427⟩,⟨(R u49 Z2551 49),(R Z6849 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3493⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5205 u22 22),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u102 Z1755 102),(R Z6170 u82 82),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u127 Z2837 127),Z7126,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3762⟩,⟨⟨(R u79 Z754 79),(R (R Z5408 u22 22) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z2048 36),Z6495,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z3050 127),Z7740,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4232⟩,⟨⟨(R Z1048 u22 22),(R (R Z5585 u26 26) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2295,(R Z6683 u44 44),Z2295,Z2295⟩,(R u127 Z3249 127),(R Z4786 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1191 24),Z5838,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2370 u38 38),(R Z6746 u68 68),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z344 79),Z5072,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1503,(R Z6051 u70 70),Z1503,Z1503⟩,⟨(R u52 (R u36 Z2664 36) 52),(R Z6894 u70 70),(R u52 (R u36 Z2664 36) 52),(R u52 (R u36 Z2664 36) 52)⟩,Z3579⟩,⟨⟨(R u15 Z620 15),Z5236,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R (R Z6220 u82 82) u110 110),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2912,(R (R Z7233 u44 44) u82 82),Z2912,Z2912⟩,Z3864⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5507 u87 87),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2133,Z6564,Z2133,Z2133⟩,⟨(R Z3121 u116 116),(R (R Z7844 u44 44) u110 110),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4369 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1287,Z5918,Z1287,Z1287⟩,⟨(R u49 Z2514 49),(R Z6780 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3325⟩,⟨⟨(R u1 Z414 1),(R (R Z5112 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1549 u90 90),(R (R Z6084 u44 44) u70 70),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2744 113),(R Z7007 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩,⟨⟨Z690,Z5297,Z690,Z690⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6280 u110 110),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2966,(R Z7357 u44 44),Z2966,Z2966⟩,(R (R Z3995 u26 26) u90 90)⟩,⟨⟨(R Z965 u87 87),(R (R Z5531 u26 26) u90 90),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z2166,Z6603,Z2166,Z2166⟩,Z3175,(R (R Z4411 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1399,(R Z5988 u68 68),Z1399,Z1399⟩,⟨(R u113 Z2539 113),(R Z6833 u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3434⟩,⟨⟨Z472,(R Z5187 u112 112),Z472,Z472⟩,⟨(R Z1656 u88 88),Z6139,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2794,Z7110,Z2794,Z2794⟩,Z3721⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5332 u22 22) u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2024,(R Z6431 u44 44),Z2024,Z2024⟩,⟨(R Z3014 u90 90),(R Z7683 u110 110),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R (R Z4133 u26 26) u90 90)⟩,⟨⟨(R u52 (R u24 Z988 24) 52),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u52 (R u24 Z988 24) 52),(R u52 (R u24 Z988 24) 52)⟩,⟨Z2230,Z6646,Z2230,Z2230⟩,Z3221,Z4751⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5009 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z6014 u68 68) u110 110),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6856 u68 68),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3500⟩,⟨⟨(R u15 Z518 15),(R Z5211 u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1765,(R Z6188 u82 82),Z1765,Z1765⟩,⟨(R Z2855 u87 87),(R Z7141 u110 110),(R Z2855 u87 87),(R Z2855 u87 87)⟩,Z3773⟩,⟨⟨(R u15 Z759 15),(R (R Z5414 u22 22) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z2060 102),Z6512,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3061 127),(R Z7761 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4252⟩,⟨⟨(R Z1071 u87 87),Z5606,(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R Z2342 u110 110),Z6711,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u127 Z3253 127),(R Z4797 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4894 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1201 24),(R Z5849 u112 112),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6753 u68 68) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u24 Z363 24),(R Z5087 u22 22),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1528,(R Z6063 u70 70),Z1528,Z1528⟩,⟨Z2700,(R (R (R Z6912 u44 44) u70 70) u82 82),Z2700,Z2700⟩,Z3596⟩,⟨⟨Z643,Z5246,Z643,Z643⟩,⟨(R Z1893 u38 38),(R Z6232 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2932 49),(R Z7255 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5515 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2141,Z6571,Z2141,Z2141⟩,(R u63 Z3127 63),(R (R Z4377 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4932 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1366,(R (R Z5956 u68 68) u70 70),Z1366,Z1366⟩,⟨(R u113 Z2525 113),(R (R Z6788 u44 44) u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3352⟩,⟨⟨(R u1 Z424 1),(R Z5144 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6095 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2774 u38 38),(R Z7021 u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3670⟩,⟨⟨Z703,(R Z5308 u112 112),Z703,Z703⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),Z6311,(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨(R Z2989 u26 26),(R Z7647 u44 44),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R Z4056 u76 76)⟩,⟨⟨Z970,(R (R (R Z5538 u26 26) u90 90) u112 112),Z970,Z970⟩,⟨Z2176,(R Z6612 u44 44),Z2176,Z2176⟩,Z3189,(R (R Z4420 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R (R (R Z4973 u26 26) u76 76) u90 90),Z158,Z158⟩,⟨Z1403,(R Z5994 u68 68),Z1403,Z1403⟩,⟨(R u52 (R u49 Z2543 49) 52),(R Z6838 u68 68),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,Z3452⟩,⟨⟨(R Z484 u26 26),Z5192,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6147,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2799 102),Z7116,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3746⟩,⟨⟨(R u79 Z746 79),(R (R (R (R Z5336 u22 22) u26 26) u90 90) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2029,Z6456,Z2029,Z2029⟩,⟨Z3018,(R Z7692 u44 44),Z3018,Z3018⟩,(R Z4190 u22 22)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z5577 u26 26) u90 90) u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2240,(R Z6655 u44 44),Z2240,Z2240⟩,(R Z3227 u110 110),(R Z4768 u22 22)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z5049 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1470,(R Z6023 u68 68),Z1470,Z1470⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z6863 u68 68),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,Z3517⟩,⟨⟨(R u79 Z550 79),(R Z5219 u87 87),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1808,(R Z6198 u82 82),Z1808,Z1808⟩,⟨(R u52 Z2870 52),(R Z7154 u110 110),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3813⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5423 u26 26) u87 87) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2083,Z6536,Z2083,Z2083⟩,⟨(R u52 Z3082 52),(R Z7777 u44 44),(R u52 Z3082 52),(R u52 Z3082 52)⟩,(R Z4284 u22 22)⟩,⟨⟨Z1111,Z5735,Z1111,Z1111⟩,⟨Z2347,(R (R Z6720 u68 68) u70 70),Z2347,Z2347⟩,(R u127 Z3258 127),(R (R Z4814 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4906 u76 76) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,(R Z5864 u112 112),Z1235,Z1235⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6759 u44 44) u68 68) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u24 Z372 24),(R (R Z5102 u26 26) u90 90),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1535,(R Z6070 u70 70),Z1535,Z1535⟩,⟨(R u49 Z2719 49),(R (R Z6977 u44 44) u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3620⟩,⟨⟨(R u79 Z657 79),Z5261,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1899 102),Z6254,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2947 113),(R (R Z7267 u44 44) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3883⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5520 u26 26) u90 90),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2145,(R Z6584 u44 44),Z2145,Z2145⟩,(R u127 Z3152 127),(R (R Z4389 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),(R Z4936 u76 76),(R (R (R Z87 u68 68) u70 70) u82 82),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨Z1376,(R (R Z5963 u68 68) u82 82),Z1376,Z1376⟩,⟨(R u113 Z2530 113),(R Z6821 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3378⟩,⟨⟨(R u65 Z440 65),(R Z5168 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6104 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7032 u70 70) u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3686⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R (R (R Z5313 u22 22) u26 26) u87 87) u90 90),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z2002,(R Z6332 u44 44),Z2002,Z2002⟩,⟨Z2994,Z7658,Z2994,Z2994⟩,(R (R (R Z4067 u26 26) u76 76) u90 90)⟩,⟨⟨(R u52 Z979 52),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u52 Z979 52),(R u52 Z979 52)⟩,⟨(R Z2184 u110 110),Z6623,(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3200,Z4548⟩⟩,⟨⟨⟨Z162,(R (R (R Z4977 u26 26) u76 76) u90 90),Z162,Z162⟩,⟨Z1413,(R Z6000 u68 68),Z1413,Z1413⟩,⟨(R u49 Z2547 49),(R (R Z6843 u44 44) u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3467⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5197 u22 22),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6156 u110 110),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2815 63),Z7120,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3758⟩,⟨⟨(R u79 Z750 79),(R Z5365 u22 22),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z2037 36),Z6472,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z3036 63),(R Z7726 u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R (R Z4200 u26 26) u90 90)⟩,⟨⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R Z5581 u26 26) u90 90) u112 112),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6667,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,(R u63 Z3234 63),(R Z4780 u112 112)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z5057 u22 22),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1479,(R Z6031 u70 70),Z1479,Z1479⟩,⟨(R u113 Z2633 113),(R (R (R Z6874 u44 44) u68 68) u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3546⟩,⟨⟨(R u79 Z557 79),(R (R Z5224 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1814 u100 100),(R Z6204 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u52 (R u24 Z2878 24) 52),(R Z7165 u44 44),(R u52 (R u24 Z2878 24) 52),(R u52 (R u24 Z2878 24) 52)⟩,Z3823⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5429 u26 26) u87 87) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2108,Z6544,Z2108,Z2108⟩,⟨Z3101,(R Z7792 u110 110),Z3101,Z3101⟩,(R Z4292 u22 22)⟩,⟨⟨(R (R Z1126 u70 70) u88 88),(R Z5747 u112 112),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2354,(R (R (R Z6726 u44 44) u68 68) u70 70),Z2354,Z2354⟩,(R u127 Z3263 127),(R (R Z4820 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20784 ok20784)
